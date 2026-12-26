#include "center.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <vector>

#include "arcfour.h"
#include "chart.h"
#include "formulas.h"
#include "linear.h"
#include "randutil.h"

static constexpr double IMPOSSIBLE = -1e300;

PointSystem MakePointSystem(const Chart &chart, const Kind &kind,
                            const Point &point) {
  const SevenFaces<double> solid(chart.family, point);
  std::array<Three<double>, NUM_FACES> normals;
  for (int f = 0; f < NUM_FACES; f++) normals[f] = solid.Normal(f);

  PointSystem system;
  int last_vertex = -1;
  // The velocity of the vertex for each number of the motion.
  std::array<Three<double>, NUM_MOTION> velocity;
  for (const Inequality &inequality : kind.inequalities) {
    if (inequality.IsWall()) {
      const bool is_front = inequality.f >= 0;
      const Three<double> &n = normals[is_front ? inequality.f : inequality.g];
      const double sign = is_front ? 1.0 : -1.0;
      system.walls.push_back({sign * n[0], sign * n[1], sign * n[2]});
      continue;
    }

    if (inequality.v != last_vertex) {
      last_vertex = inequality.v;
      const Four<double> vertex = solid.Vertex(last_vertex);
      for (int j = 0; j < NUM_MOTION; j++) {
        Vector<NUM_MOTION> unit = {};
        unit[j] = 1.0;
        velocity[j] = Velocity(point[3], unit, vertex);
      }
    }
    const Three<double> &front = normals[inequality.f];
    const Three<double> &back = normals[inequality.g];
    auto &row = system.rows.emplace_back();
    for (int j = 0; j < NUM_MOTION; j++) {
      const double front_speed = Pair(front, velocity[j]);
      const double back_speed = Pair(back, velocity[j]);
      for (int i = 0; i < NUM_VIEW; i++) {
        row[i][j] = back[i] * front_speed - front[i] * back_speed;
      }
    }
  }
  return system;
}

std::vector<double> LeftSides(const PointSystem &system,
                              const Witness &witness) {
  std::vector<double> left;
  left.reserve(system.rows.size() + system.walls.size());
  for (const auto &row : system.rows) {
    double sum = 0.0;
    for (int i = 0; i < NUM_VIEW; i++) {
      for (int j = 0; j < NUM_MOTION; j++) {
        sum += row[i][j] * witness[i] * witness[NUM_VIEW + j];
      }
    }
    left.push_back(sum);
  }
  for (const auto &wall : system.walls) {
    left.push_back(wall[0] * witness[0] + wall[1] * witness[1] +
                   wall[2] * witness[2]);
  }
  return left;
}

Witness RowGradient(const std::array<Vector<NUM_MOTION>, NUM_VIEW> &row,
                    const Witness &witness) {
  Witness gradient = {};
  for (int i = 0; i < NUM_VIEW; i++) {
    for (int j = 0; j < NUM_MOTION; j++) {
      gradient[i] += row[i][j] * witness[NUM_VIEW + j];
      gradient[NUM_VIEW + j] += row[i][j] * witness[i];
    }
  }
  return gradient;
}

Witness WallGradient(const Vector<NUM_VIEW> &wall) {
  return {wall[0], wall[1], wall[2]};
}

double Smallest(const std::vector<double> &v) {
  return *std::min_element(v.begin(), v.end());
}

// The view and the motion could be multiplied by any positive numbers. The
// squares fix their sizes, without changing the directions at the maximum.
static double Score(const PointSystem &system, double shift,
                    const Witness &witness) {
  double score = 0.0;
  for (double x : LeftSides(system, witness)) {
    if (x + shift <= 0.0) return IMPOSSIBLE;
    score += std::log(x + shift);
  }
  const double num_rows = (double)system.rows.size();
  const double num_all = num_rows + (double)system.walls.size();
  for (int i = 0; i < NUM_WITNESS; i++) {
    score -= 0.5 * (i < NUM_VIEW ? num_all : num_rows) * witness[i] *
      witness[i];
  }
  return score;
}

bool MoveToCenter(const PointSystem &system, double shift, int max_steps,
                  Witness *witness) {
  Witness &x = *witness;
  double score = Score(system, shift, x);
  if (score == IMPOSSIBLE) return false;
  const double num_rows = (double)system.rows.size();
  const double num_all = num_rows + (double)system.walls.size();

  // The score isn't concave. The damping makes the matrix positive definite.
  double damping = 0.0;
  for (int step = 0; step < max_steps; step++) {
    Vector<NUM_WITNESS> gradient;
    SymmetricMatrix<NUM_WITNESS> hessian = {};
    for (int i = 0; i < NUM_WITNESS; i++) {
      const double size = i < NUM_VIEW ? num_all : num_rows;
      gradient[i] = -size * x[i];
      hessian[i][i] = size;
    }

    for (const auto &row : system.rows) {
      const Witness d = RowGradient(row, x);
      const double left = shift + d[0] * x[0] + d[1] * x[1] + d[2] * x[2];
      for (int i = 0; i < NUM_WITNESS; i++) {
        gradient[i] += d[i] / left;
        for (int j = 0; j <= i; j++) {
          hessian[i][j] += d[i] * d[j] / (left * left);
        }
      }
      for (int i = 0; i < NUM_VIEW; i++) {
        for (int j = 0; j < NUM_MOTION; j++) {
          hessian[NUM_VIEW + j][i] -= row[i][j] / left;
        }
      }
    }
    for (const auto &wall : system.walls) {
      const double left =
        shift + wall[0] * x[0] + wall[1] * x[1] + wall[2] * x[2];
      for (int i = 0; i < NUM_VIEW; i++) {
        gradient[i] += wall[i] / left;
        for (int j = 0; j <= i; j++) {
          hessian[i][j] += wall[i] * wall[j] / (left * left);
        }
      }
    }

    double norm = 0.0;
    for (double g : gradient) norm += g * g;
    if (norm < 1e-18) return true;

    bool improved = false;
    for (int attempt = 0; attempt < 40 && !improved; attempt++) {
      SymmetricMatrix<NUM_WITNESS> matrix = hessian;
      for (int i = 0; i < NUM_WITNESS; i++) {
        matrix[i][i] += damping * (1.0 + hessian[i][i]);
      }
      Vector<NUM_WITNESS> next = gradient;
      if (SolveInPlace<NUM_WITNESS>(&matrix, &next)) {
        for (int i = 0; i < NUM_WITNESS; i++) next[i] += x[i];
        const double next_score = Score(system, shift, next);
        if (next_score > score) {
          const double gain = next_score - score;
          x = next;
          score = next_score;
          if (damping == 0.0 && gain < 1e-12) return true;
          damping = damping < 1e-9 ? 0.0 : damping * 0.2;
          improved = true;
          break;
        }
      }
      damping = damping == 0.0 ? 1e-6 : damping * 5.0;
    }
    if (!improved) return true;
  }
  return true;
}

// From a random view and motion: a shift makes all left sides positive, and
// then it becomes smaller.
static bool StartFromAnywhere(const PointSystem &system, ArcFour *rc,
                              Witness *witness) {
  for (int i = 0; i < NUM_WITNESS; i++) {
    (*witness)[i] = OneRandomGaussian(rc) * (i < NUM_VIEW ? 0.6 : 0.3);
  }
  double last = 0.0;
  for (int round = 0; round < 60; round++) {
    const double smallest = Smallest(LeftSides(system, *witness));
    if (smallest > 1e-9) return MoveToCenter(system, 0.0, 200, witness);
    if (round > 25 && smallest < last * 0.98 && smallest < -1e-3) return false;
    last = smallest;
    if (!MoveToCenter(system, -smallest * 1.2 + 1e-6, 6, witness)) return false;
  }
  return false;
}

// Finds the maximum of
//
//   sum_r weight_r log(row_r . x) - sum_r weight_r |x|^2 / 2,
//
// where all the row_r . x are positive. Returns false if there is no such x.
// This one is concave. A shift that becomes smaller leads to the region.
template <int N>
static bool LinearCenter(const std::vector<Vector<N>> &rows,
                         const std::vector<double> &weights, Vector<N> *x) {
  double total = 0.0;
  for (double weight : weights) total += weight;

  auto Dot = [](const Vector<N> &a, const Vector<N> &b) {
    double sum = 0.0;
    for (int i = 0; i < N; i++) sum += a[i] * b[i];
    return sum;
  };
  auto SmallestSide = [&](const Vector<N> &y) {
    double smallest = 1e300;
    for (const Vector<N> &row : rows) {
      smallest = std::min(smallest, Dot(row, y));
    }
    return smallest;
  };
  auto ScoreOf = [&](const Vector<N> &y, double shift) {
    double score = -0.5 * total * Dot(y, y);
    for (size_t r = 0; r < rows.size(); r++) {
      const double left = Dot(rows[r], y) + shift;
      if (left <= 0.0) return IMPOSSIBLE;
      score += weights[r] * std::log(left);
    }
    return score;
  };

  double last = -1e300;
  for (int round = 0; round < 60; round++) {
    const double smallest = SmallestSide(*x);
    const bool inside = smallest > 1e-9;
    if (!inside && round > 12 && smallest < last * 0.9) return false;
    last = smallest;

    const double shift = inside ? 0.0 : -smallest * 1.1 + 1e-7;
    double score = ScoreOf(*x, shift);
    for (int step = 0; step < (inside ? 30 : 4); step++) {
      Vector<N> direction;
      SymmetricMatrix<N> hessian = {};
      for (int i = 0; i < N; i++) {
        direction[i] = -total * (*x)[i];
        hessian[i][i] = total;
      }
      for (size_t r = 0; r < rows.size(); r++) {
        const double left = Dot(rows[r], *x) + shift;
        for (int i = 0; i < N; i++) {
          const double d = weights[r] * rows[r][i] / left;
          direction[i] += d;
          for (int j = 0; j <= i; j++) hessian[i][j] += d * rows[r][j] / left;
        }
      }
      if (!SolveInPlace<N>(&hessian, &direction)) return false;

      double gain = 0.0;
      for (double length = 1.0; length > 1e-9; length *= 0.5) {
        Vector<N> next = *x;
        for (int i = 0; i < N; i++) next[i] += length * direction[i];
        const double next_score = ScoreOf(next, shift);
        if (next_score > score) {
          gain = next_score - score;
          score = next_score;
          *x = next;
          break;
        }
      }
      if (gain < 1e-6) break;
    }
    if (inside) return true;
  }
  return false;
}

// From a random view with the correct front faces, and a motion for it. This
// often finds other centers.
static bool StartFromView(const PointSystem &system, ArcFour *rc,
                          Witness *witness) {
  // Views in all parts of the cell, by random weights.
  std::vector<double> wall_weights;
  for (size_t f = 0; f < system.walls.size(); f++) {
    wall_weights.push_back(0.02 + std::pow(RandDouble(rc), 3.0));
  }
  Vector<NUM_VIEW> view;
  for (double &x : view) x = OneRandomGaussian(rc);
  if (!LinearCenter<NUM_VIEW>(system.walls, wall_weights, &view)) return false;

  std::vector<Vector<NUM_MOTION>> rows;
  for (const auto &row : system.rows) {
    Vector<NUM_MOTION> &r = rows.emplace_back();
    for (int j = 0; j < NUM_MOTION; j++) {
      r[j] = row[0][j] * view[0] + row[1][j] * view[1] + row[2][j] * view[2];
    }
  }
  Vector<NUM_MOTION> motion;
  for (double &x : motion) x = 0.01 * OneRandomGaussian(rc);
  if (!LinearCenter<NUM_MOTION>(rows, std::vector<double>(rows.size(), 1.0),
                                &motion)) {
    return false;
  }

  std::copy(view.begin(), view.end(), witness->begin());
  std::copy(motion.begin(), motion.end(), witness->begin() + NUM_VIEW);
  return MoveToCenter(system, 0.0, 200, witness);
}

std::vector<Start> FindStarts(const Chart &chart, const Point &point,
                              const std::vector<Start> &given, int tries,
                              ArcFour *rc) {
  static constexpr size_t MAX_STARTS = 16;
  std::vector<PointSystem> systems;
  for (const Kind &kind : chart.kinds) {
    systems.push_back(MakePointSystem(chart, kind, point));
  }

  std::vector<Start> starts;
  auto Add = [&](int kind, const Witness &witness) {
    const double margin = Smallest(LeftSides(systems[kind], witness));
    if (margin <= 0.0) return;
    for (const Start &start : starts) {
      double distance = 0.0;
      for (int i = 0; i < NUM_VIEW; i++) {
        distance = std::max(distance, std::abs(start.witness[i] - witness[i]));
      }
      if (start.kind == kind && distance < 1e-3) return;
    }
    starts.push_back({.kind = kind, .witness = witness, .margin = margin});
  };

  for (const Start &start : given) {
    Witness witness = start.witness;
    if (MoveToCenter(systems[start.kind], 0.0, 100, &witness)) {
      Add(start.kind, witness);
    }
  }
  for (int kind = 0; kind < (int)systems.size(); kind++) {
    for (int i = 0; i < tries; i++) {
      Witness witness;
      if (StartFromView(systems[kind], rc, &witness)) Add(kind, witness);
      if (i % 2 == 0 && StartFromAnywhere(systems[kind], rc, &witness)) {
        Add(kind, witness);
      }
    }
  }

  std::stable_sort(starts.begin(), starts.end(),
                   [](const Start &a, const Start &b) {
                     return a.margin > b.margin;
                   });
  if (starts.size() > MAX_STARTS) starts.resize(MAX_STARTS);
  return starts;
}
