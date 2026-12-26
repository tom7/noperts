#include "leaf-search.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <numbers>
#include <optional>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "center.h"
#include "chart.h"
#include "exact-leaf.h"
#include "linear.h"

// The constants and slopes of the nine numbers, in this order: first the
// constants of all numbers, then the slopes for the first parameter, ...
static constexpr int NUM_COEFFICIENTS = NUM_LINEAR * NUM_WITNESS;
using Coefficients = Vector<NUM_COEFFICIENTS>;

// Smallest Bernstein coefficients relative to the largest one. Those of a leaf
// must be a bit larger than 0, so that they can be rounded.
static constexpr double LEAF_MARGIN = 1e-3;

static constexpr double IMPOSSIBLE = -1e300;

namespace {

// Polynomials of degree n on [-1, 1], from their values at n + 1 points.
struct Basis {
  std::vector<double> nodes;
  // Row i gives the Bernstein coefficient i from the values.
  std::vector<std::vector<double>> to_bernstein;
};

Basis MakeBasis(int n) {
  Basis basis;
  for (int i = 0; i <= n; i++) {
    basis.nodes.push_back(std::cos(std::numbers::pi * (i + 0.5) / (n + 1)));
  }

  // The values of the Bernstein polynomials at the nodes, and the inverse by
  // elimination.
  const int size = n + 1;
  std::vector<std::vector<double>> values(size, std::vector<double>(size));
  std::vector<std::vector<double>> inverse(size, std::vector<double>(size));
  for (int i = 0; i < size; i++) {
    const double t = (1.0 + basis.nodes[i]) / 2.0;
    double binomial = 1.0;
    for (int j = 0; j < size; j++) {
      values[i][j] = binomial * std::pow(t, j) * std::pow(1.0 - t, n - j);
      binomial = binomial * (n - j) / (j + 1);
      inverse[i][j] = i == j ? 1.0 : 0.0;
    }
  }
  for (int column = 0; column < size; column++) {
    int pivot = column;
    for (int i = column + 1; i < size; i++) {
      if (std::abs(values[i][column]) > std::abs(values[pivot][column])) {
        pivot = i;
      }
    }
    std::swap(values[pivot], values[column]);
    std::swap(inverse[pivot], inverse[column]);
    const double scale = 1.0 / values[column][column];
    for (int j = 0; j < size; j++) {
      values[column][j] *= scale;
      inverse[column][j] *= scale;
    }
    for (int i = 0; i < size; i++) {
      if (i == column) continue;
      const double factor = values[i][column];
      for (int j = 0; j < size; j++) {
        values[i][j] -= factor * values[column][j];
        inverse[i][j] -= factor * inverse[column][j];
      }
    }
  }
  basis.to_bernstein = std::move(inverse);
  return basis;
}

const Basis &GetBasis(int n) {
  static constexpr int MAX_DEGREE = 9;
  static const std::vector<Basis> *bases = []() {
    auto *all = new std::vector<Basis>;
    for (int i = 0; i <= MAX_DEGREE; i++) all->push_back(MakeBasis(i));
    return all;
  }();
  CHECK(n <= MAX_DEGREE);
  return (*bases)[n];
}

Point PointAt(const Box &box, const Point &t) {
  Point point = box.Center();
  for (int i = 0; i < NUM_PARAMETERS; i++) point[i] += box.Half(i) * t[i];
  return point;
}

Witness WitnessAt(const Coefficients &coefficients,
                  const Vector<NUM_LINEAR> &linear) {
  Witness witness = {};
  for (int k = 0; k < NUM_LINEAR; k++) {
    for (int j = 0; j < NUM_WITNESS; j++) {
      witness[j] += linear[k] * coefficients[k * NUM_WITNESS + j];
    }
  }
  return witness;
}

// The Bernstein coefficients of all the inequalities of a kind on a box, as
// functions of the coefficients of the witness.
class BoxProblem {
 public:
  BoxProblem(const Chart &chart, const Kind &kind, const Box &box);

  // Changes the coefficients until all the Bernstein coefficients are positive,
  // by Newton steps for the sum of their logarithms. Returns the smallest one,
  // relative to the largest one of the same inequality.
  double Improve(Coefficients *coefficients) const;

  double Margin(const Coefficients &coefficients) const;

 private:
  struct Node {
    // 1, and the place in the box, from -1 to 1.
    Vector<NUM_LINEAR> linear;
    PointSystem system;
  };

  // For each inequality, all the Bernstein coefficients.
  using Values = std::vector<std::vector<double>>;

  // Applies the matrices to_bernstein, or their transposes, to arrays with
  // `width` numbers for each node.
  void Transform(int width, bool transpose, std::vector<double> *values) const;

  Values GetValues(const Coefficients &coefficients) const;
  static double RelativeMargin(const Values &values,
                               std::vector<double> *largest);
  double Score(const Coefficients &coefficients, const Values &values,
               const std::vector<double> &shifts) const;
  // Returns false if there was no real progress.
  bool Step(const std::vector<double> &shifts, Coefficients *coefficients,
            Values *values, double *damping) const;
  // As in center.cc: the size of coefficient i in the score.
  double Weight(int i) const {
    return (double)nodes.size() *
      (i % NUM_WITNESS < NUM_VIEW ? num_rows + NUM_FACES : num_rows);
  }

  std::array<const Basis *, NUM_PARAMETERS> basis;
  std::vector<Node> nodes;
  int num_rows = 0;
};

BoxProblem::BoxProblem(const Chart &chart, const Kind &kind, const Box &box) {
  // The last parameter changes fastest.
  std::vector<Point> places = {Point{}};
  for (int i = 0; i < NUM_PARAMETERS; i++) {
    basis[i] = &GetBasis(chart.degree[i]);
    std::vector<Point> longer;
    for (const Point &place : places) {
      for (double t : basis[i]->nodes) {
        longer.push_back(place);
        longer.back()[i] = t;
      }
    }
    places = std::move(longer);
  }
  for (const Point &t : places) {
    nodes.push_back(
        {.linear = {1.0, t[0], t[1], t[2], t[3]},
         .system = MakePointSystem(chart, kind, PointAt(box, t))});
  }
  num_rows = (int)nodes[0].system.rows.size();
}

void BoxProblem::Transform(int width, bool transpose,
                           std::vector<double> *values) const {
  std::vector<double> line;
  size_t stride = width;
  for (int axis = NUM_PARAMETERS - 1; axis >= 0; axis--) {
    const auto &matrix = basis[axis]->to_bernstein;
    const size_t n = matrix.size();
    line.resize(n * width);
    for (size_t block = 0; block < values->size(); block += stride * n) {
      for (size_t offset = 0; offset < stride; offset += width) {
        double *base = values->data() + block + offset;
        std::fill(line.begin(), line.end(), 0.0);
        for (size_t i = 0; i < n; i++) {
          for (size_t j = 0; j < n; j++) {
            const double factor = transpose ? matrix[j][i] : matrix[i][j];
            const double *from = base + j * stride;
            double *to = line.data() + i * width;
            for (int k = 0; k < width; k++) to[k] += factor * from[k];
          }
        }
        for (size_t i = 0; i < n; i++) {
          std::copy_n(line.data() + i * width, width, base + i * stride);
        }
      }
    }
    stride *= n;
  }
}

BoxProblem::Values BoxProblem::GetValues(const Coefficients &coefficients)
  const {
  Values values(num_rows + NUM_FACES, std::vector<double>(nodes.size()));
  for (size_t n = 0; n < nodes.size(); n++) {
    const std::vector<double> left =
      LeftSides(nodes[n].system, WitnessAt(coefficients, nodes[n].linear));
    for (size_t r = 0; r < left.size(); r++) values[r][n] = left[r];
  }
  for (std::vector<double> &v : values) Transform(1, false, &v);
  return values;
}

double BoxProblem::RelativeMargin(const Values &values,
                                  std::vector<double> *largest) {
  double margin = 1e300;
  largest->clear();
  for (const std::vector<double> &v : values) {
    const auto [low, high] = std::minmax_element(v.begin(), v.end());
    largest->push_back(std::max(*high, 1e-12));
    margin = std::min(margin, *low / largest->back());
  }
  return margin;
}

double BoxProblem::Margin(const Coefficients &coefficients) const {
  std::vector<double> largest;
  return RelativeMargin(GetValues(coefficients), &largest);
}

double BoxProblem::Score(const Coefficients &coefficients, const Values &values,
                         const std::vector<double> &shifts) const {
  double score = 0.0;
  for (size_t r = 0; r < values.size(); r++) {
    for (double x : values[r]) {
      if (x + shifts[r] <= 0.0) return IMPOSSIBLE;
      score += std::log(x + shifts[r]);
    }
  }
  for (int i = 0; i < NUM_COEFFICIENTS; i++) {
    score -= 0.5 * Weight(i) * coefficients[i] * coefficients[i];
  }
  return score;
}

bool BoxProblem::Step(const std::vector<double> &shifts,
                      Coefficients *coefficients, Values *values,
                      double *damping) const {
  Coefficients gradient;
  SymmetricMatrix<NUM_COEFFICIENTS> hessian = {};
  for (int i = 0; i < NUM_COEFFICIENTS; i++) {
    gradient[i] = -Weight(i) * (*coefficients)[i];
    hessian[i][i] = Weight(i);
  }

  std::vector<Witness> witness;
  for (const Node &node : nodes) {
    witness.push_back(WitnessAt(*coefficients, node.linear));
  }

  std::vector<double> jacobian, inverse(nodes.size());
  for (int r = 0; r < num_rows + NUM_FACES; r++) {
    // A wall depends only on the view.
    const bool is_wall = r >= num_rows;
    const int used = is_wall ? NUM_VIEW : NUM_WITNESS;
    const int width = NUM_LINEAR * used;
    jacobian.assign(nodes.size() * width, 0.0);
    for (size_t n = 0; n < nodes.size(); n++) {
      const Node &node = nodes[n];
      const Witness d = is_wall ?
        WallGradient(node.system.walls[r - num_rows]) :
        RowGradient(node.system.rows[r], witness[n]);
      for (int k = 0; k < NUM_LINEAR; k++) {
        for (int j = 0; j < used; j++) {
          jacobian[n * width + k * used + j] = node.linear[k] * d[j];
        }
      }
    }
    Transform(width, false, &jacobian);

    Coefficients part_gradient = {};
    SymmetricMatrix<NUM_COEFFICIENTS> part = {};
    for (size_t n = 0; n < nodes.size(); n++) {
      inverse[n] = 1.0 / ((*values)[r][n] + shifts[r]);
      const double *d = jacobian.data() + n * width;
      for (int i = 0; i < width; i++) {
        const double x = inverse[n] * d[i];
        part_gradient[i] += x;
        const double y = x * inverse[n];
        for (int j = 0; j <= i; j++) part[i][j] += y * d[j];
      }
    }
    auto Place = [used](int i) { return i / used * NUM_WITNESS + i % used; };
    for (int i = 0; i < width; i++) {
      gradient[Place(i)] += part_gradient[i];
      for (int j = 0; j <= i; j++) hessian[Place(i)][Place(j)] += part[i][j];
    }
    if (is_wall) continue;

    // The second derivatives of the row.
    Transform(1, true, &inverse);
    for (size_t n = 0; n < nodes.size(); n++) {
      const auto &row = nodes[n].system.rows[r];
      for (int k = 0; k < NUM_LINEAR; k++) {
        for (int l = 0; l < NUM_LINEAR; l++) {
          const double x =
            inverse[n] * nodes[n].linear[k] * nodes[n].linear[l];
          for (int i = 0; i < NUM_VIEW; i++) {
            const int p = k * NUM_WITNESS + i;
            for (int j = 0; j < NUM_MOTION; j++) {
              const int q = l * NUM_WITNESS + NUM_VIEW + j;
              hessian[std::max(p, q)][std::min(p, q)] -= x * row[i][j];
            }
          }
        }
      }
    }
  }

  const double score = Score(*coefficients, *values, shifts);
  for (int attempt = 0; attempt < 40; attempt++) {
    SymmetricMatrix<NUM_COEFFICIENTS> matrix = hessian;
    for (int i = 0; i < NUM_COEFFICIENTS; i++) {
      matrix[i][i] += *damping * (1.0 + hessian[i][i]);
    }
    Coefficients next = gradient;
    if (SolveInPlace<NUM_COEFFICIENTS>(&matrix, &next)) {
      for (int i = 0; i < NUM_COEFFICIENTS; i++) next[i] += (*coefficients)[i];
      Values next_values = GetValues(next);
      const double next_score = Score(next, next_values, shifts);
      if (next_score > score) {
        *coefficients = next;
        *values = std::move(next_values);
        *damping = *damping < 1e-7 ? 0.0 : *damping * 0.1;
        return next_score - score > 1e-3;
      }
    }
    *damping = *damping == 0.0 ? 1e-4 : *damping * 6.0;
  }
  return false;
}

double BoxProblem::Improve(Coefficients *coefficients) const {
  static constexpr int MAX_ROUNDS = 30;
  Values values = GetValues(*coefficients);
  std::vector<double> largest;
  double margin = RelativeMargin(values, &largest);
  double damping = 0.0;
  double last = IMPOSSIBLE;
  std::vector<double> shifts(values.size());
  for (int round = 0; round < MAX_ROUNDS && margin <= LEAF_MARGIN; round++) {
    // Give up if this is too slow.
    if (round >= 4 && margin < last * 0.93) return margin;
    if (round % 2 == 0) last = margin;
    for (size_t r = 0; r < shifts.size(); r++) {
      shifts[r] = std::max(-margin, 1e-3) * 1.15 * largest[r];
    }
    for (int i = 0; i < 2; i++) {
      if (!Step(shifts, coefficients, &values, &damping)) break;
    }
    margin = RelativeMargin(values, &largest);
  }
  if (margin <= LEAF_MARGIN) return margin;

  // Go on to larger margins; then fewer digits are enough.
  std::fill(shifts.begin(), shifts.end(), 0.0);
  for (int i = 0; i < 4; i++) {
    if (!Step(shifts, coefficients, &values, &damping)) break;
  }
  return RelativeMargin(values, &largest);
}

// The linear function that is closest to the centers at 16 points of the box.
// Where the center can't be continued to one of them, the start is used.
Coefficients LinearFit(const Chart &chart, const Kind &kind, const Box &box,
                       const Witness &start) {
  static constexpr int NUM_POINTS = 1 << NUM_PARAMETERS;
  static constexpr double DISTANCE = std::numbers::sqrt2 / 2.0;
  Coefficients coefficients = {};
  for (int corner = 0; corner < NUM_POINTS; corner++) {
    Point t;
    for (int i = 0; i < NUM_PARAMETERS; i++) {
      t[i] = ((corner >> i) & 1) != 0 ? DISTANCE : -DISTANCE;
    }

    Witness witness = start;
    double done = 0.0, step = 1.0;
    for (int i = 0; i < 60 && step > 0.004 && done < 1.0; i++) {
      const double next = std::min(1.0, done + step);
      Point s = t;
      for (double &x : s) x *= next;
      Witness moved = witness;
      if (MoveToCenter(MakePointSystem(chart, kind, PointAt(box, s)), 0.0, 60,
                       &moved)) {
        witness = moved;
        done = next;
        step *= 1.5;
      } else {
        step *= 0.4;
      }
    }
    if (done < 1.0) witness = start;

    for (int j = 0; j < NUM_WITNESS; j++) {
      coefficients[j] += witness[j] / NUM_POINTS;
      for (int i = 0; i < NUM_PARAMETERS; i++) {
        coefficients[(i + 1) * NUM_WITNESS + j] +=
          witness[j] * t[i] / (DISTANCE * DISTANCE * NUM_POINTS);
      }
    }
  }
  return coefficients;
}

// The witness with the smallest number of digits that passes the exact test.
std::optional<Leaf> Round(const Chart &chart, const Box &box, int kind,
                          const BoxProblem &problem,
                          const Coefficients &coefficients) {
  static constexpr int MIN_DIGITS = 4, MAX_DIGITS = 24;
  // The view and the motion can be scaled.
  double largest_view = 0.0, largest_motion = 0.0;
  for (int i = 0; i < NUM_COEFFICIENTS; i++) {
    double &largest = i % NUM_WITNESS < NUM_VIEW ? largest_view :
      largest_motion;
    largest = std::max(largest, std::abs(coefficients[i]));
  }

  for (int digits = MIN_DIGITS; digits <= MAX_DIGITS; digits++) {
    const double range = (double)((int64_t{1} << (digits - 1)) - 1);
    Leaf leaf{.kind = kind};
    Coefficients rounded;
    for (int i = 0; i < NUM_COEFFICIENTS; i++) {
      const int j = i % NUM_WITNESS;
      const double scale =
        range / (j < NUM_VIEW ? largest_view : largest_motion);
      rounded[i] = std::round(coefficients[i] * scale);
      leaf.a[j][i / NUM_WITNESS] = (int64_t)rounded[i];
    }
    if (problem.Margin(rounded) <= 0.0) continue;
    SetDigits(&leaf);
    if (LeafIsCorrect(chart, box, leaf)) return leaf;
  }
  return std::nullopt;
}

// How far the start can be continued along an axis on both sides, by linear
// functions of the parameter; at most max_reach.
double Reach(const Chart &chart, const Kind &kind, const Point &center,
             const Witness &start, int axis, double max_reach) {
  static constexpr int HALVINGS = 14;
  static constexpr std::array<double, 5> PLACES = {-1.0, -0.5, 0.0, 0.5, 1.0};
  double reach = max_reach;
  for (int i = 0; i < HALVINGS; i++) {
    auto SystemAt = [&](double t) {
      Point point = center;
      point[axis] = std::clamp(point[axis] + t * reach, 0.0, 1.0);
      return MakePointSystem(chart, kind, point);
    };
    Witness low = start, high = start;
    bool ok = MoveToCenter(SystemAt(-1.0), 0.0, 60, &low) &&
      MoveToCenter(SystemAt(1.0), 0.0, 60, &high);
    for (double t : PLACES) {
      if (!ok) break;
      Witness witness;
      for (int j = 0; j < NUM_WITNESS; j++) {
        witness[j] = ((1.0 - t) * low[j] + (1.0 + t) * high[j]) / 2.0;
      }
      ok = Smallest(LeftSides(SystemAt(t), witness)) > 0.0;
    }
    if (ok) return reach;
    reach *= 0.5;
  }
  return reach;
}

}  // namespace

std::optional<Leaf> FindLeaf(const Chart &chart, const Box &box,
                             const std::vector<Start> &starts,
                             double *margin) {
  static constexpr size_t MAX_TRIES = 10;
  // First without improvements, which is much faster.
  struct Candidate {
    int kind = 0;
    BoxProblem problem;
    Coefficients coefficients = {};
    double margin = 0.0;
  };
  std::vector<Candidate> candidates;
  for (size_t i = 0; i < std::min(starts.size(), MAX_TRIES); i++) {
    const Start &start = starts[i];
    const Kind &kind = chart.kinds[start.kind];
    Candidate candidate{.kind = start.kind,
                        .problem = BoxProblem(chart, kind, box)};
    candidate.coefficients = LinearFit(chart, kind, box, start.witness);
    candidate.margin = candidate.problem.Margin(candidate.coefficients);
    candidates.push_back(std::move(candidate));
  }
  std::stable_sort(candidates.begin(), candidates.end(),
                   [](const Candidate &a, const Candidate &b) {
                     return a.margin > b.margin;
                   });

  double best = IMPOSSIBLE;
  for (Candidate &candidate : candidates) {
    candidate.margin = candidate.problem.Improve(&candidate.coefficients);
    best = std::max(best, candidate.margin);
    if (candidate.margin <= LEAF_MARGIN) continue;
    std::optional<Leaf> leaf = Round(chart, box, candidate.kind,
                                     candidate.problem, candidate.coefficients);
    if (leaf.has_value()) return leaf;
  }
  if (margin != nullptr) *margin = best;
  return std::nullopt;
}

int SplitAxis(const Chart &chart, const Box &box,
              const std::vector<Start> &starts) {
  static constexpr double MAX_REACH = 0.25;
  int best_axis = 0;
  double best_volume = 0.0;
  for (const Start &start : starts) {
    double volume = 1.0, longest = 0.0;
    int axis = 0;
    for (int i = 0; i < NUM_PARAMETERS; i++) {
      const double reach = Reach(chart, chart.kinds[start.kind], box.Center(),
                                 start.witness, i, MAX_REACH);
      volume *= reach;
      const double length = box.Half(i) / reach;
      if (length > longest) {
        longest = length;
        axis = i;
      }
    }
    if (volume > best_volume) {
      best_volume = volume;
      best_axis = axis;
    }
  }
  if (!starts.empty()) return best_axis;

  // Nothing is known; take the longest side.
  for (int i = 1; i < NUM_PARAMETERS; i++) {
    if (box.Half(i) > box.Half(best_axis)) best_axis = i;
  }
  return best_axis;
}
