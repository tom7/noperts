#include "leaf-lp.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <numbers>
#include <vector>

#include "base/logging.h"
#include "box.h"
#include "shadow.h"
#include "simplex.h"
#include "solid.h"
#include "vec3.h"

// The largest coordinate after scaling. The tolerances are made for this.
static constexpr double SIZE = 7.0;

// Only for solids with more vertices it pays to look for the relevant ones.
static constexpr int FEW_VERTICES = 8;

// If there are more vertices than this, only the most promising ones are used.
static constexpr int MANY_VERTICES = 16;
static constexpr int MAX_PROMISING = 12;

static constexpr int MAX_ITERATIONS = 8000;
static constexpr double MIN_REDUCED_COST = -1e-10;

// Typically there are a few hundred iterations. If a face of a solid is
// parallel to the view, there can be thousands, most of them with little
// progress. The point doesn't have to be optimal, so they end earlier.
static double Tolerance(int iteration) {
  if (iteration < 1000) return MIN_REDUCED_COST;
  if (iteration < 2000) return -1e-5;
  if (iteration < 3000) return -1e-4;
  return -1e-3;
}

// The right-hand sides are 0 except for one, which would allow cycles. So
// they are replaced by small numbers without obvious relations.
// If this fails, try again with larger ones.
static constexpr std::array<double, 2> PERTURBATION_SIZES = {1e-9, 3e-8};
static constexpr std::array<double, 8> PERTURBATIONS = {
  1.37, 2.11, 0.73, 1.91, 1.13, 0.57, 2.39, 1.71};

LeafLP::LeafLP(const Solid &solid) :
  num_vertices(solid.NumVertices()), solid(solid) {
  int64_t largest = 1;
  for (const Int3 &v : solid.vertices) {
    for (int64_t x : v) largest = std::max(largest, std::abs(x));
  }
  scale = largest / SIZE;
  vertices = ScaledVertices(solid, SIZE);
  for (const std::vector<Int3> &list : solid.other_lists) {
    other_vertices.emplace_back();
    for (const Int3 &v : list) {
      other_vertices.back().push_back(Scale(ToDouble(v), 1.0 / scale));
    }
  }
  outer.resize(1 + other_vertices.size());
  for (size_t k = 0; k < solid.cell_axes.size(); k++) {
    cell_axes.push_back(ToDouble(solid.cell_axes[k]));
  }
  CHECK(2 * solid.NumMultipliers() <= MAX_MULTIPLIERS);

  corner.resize(num_vertices);
  self.resize(num_vertices);
  square.resize(num_vertices);
}

// |Q|^2 (R v - v)
static Vec3 Displacement(const std::array<double, 4> &quat, const Vec3 &v) {
  const auto &[t, x, y, z] = quat;
  const Vec3 u = {x, y, z};
  return Add(Add(Scale(v, -2.0 * Dot(u, u)), Scale(u, 2.0 * Dot(u, v))),
             Scale(Cross(u, v), 2.0 * t));
}

// At a single pose the outer shadow is given by its edges, with normals e_k,
// and the inner one sticks out by g_k there, for a certain inner vertex. For
// the best translation it sticks out by the maximum of sum_k l_k g_k for
// weights l_k with sum_k l_k e_k = 0, sum_k l_k = 1; at most three aren't 0.
void LeafLP::FindPromising() {
  std::vector<double> importance(num_vertices, 0.0);
  Simplex small;
  for (int v = 0; v < NUM_VIEW_CORNERS; v++) {
    // The edges, from the corners in cyclic order.
    const Vec3 &n = views[v];
    const Vec3 a = Cross(n, Vec3{0.0, 1.0, 0.0});
    const Vec3 b = Cross(n, a);
    const Outer &shadow = outer[0][v];
    const int num = shadow.num;
    std::vector<Vec3> corners(num);
    Vec3 middle = {0.0, 0.0, 0.0};
    for (int j = 0; j < num; j++) {
      corners[j] = {shadow.z[0][j], shadow.z[1][j], shadow.z[2][j]};
      middle = Add(middle, Scale(corners[j], 1.0 / num));
    }
    std::vector<std::pair<double, int>> order(num);
    for (int j = 0; j < num; j++) {
      const Vec3 x = Add(corners[j], Scale(middle, -1.0));
      order[j] = {std::atan2(Dot(b, x), Dot(a, x)), j};
    }
    std::sort(order.begin(), order.end());

    std::vector<Vec3> normals(num);
    std::vector<double> heights(num);
    for (int k = 0; k < num; k++) {
      const Vec3 &x = corners[order[k].second];
      const Vec3 &y = corners[order[(k + 1) % num].second];
      Vec3 e = Cross(Add(y, Scale(x, -1.0)), n);
      if (Dot(e, Add(x, Scale(middle, -1.0))) < 0.0) e = Scale(e, -1.0);
      normals[k] = Scale(e, 1.0 / std::sqrt(Dot(e, e)));
      heights[k] = Dot(normals[k], x);
    }

    for (int r = v; r < num_corners; r += NUM_VIEW_CORNERS) {
      std::vector<double> excess(num);
      std::vector<int> vertex(num);
      for (int k = 0; k < num; k++) {
        double best = -1e9;
        for (int s = 0; s < num_vertices; s++) {
          double g = normals[k][0] * corner[s][0][r] +
            normals[k][1] * corner[s][1][r] + normals[k][2] * corner[s][2][r];
          g += contact ?
            size[r] * (Dot(normals[k], self[s][v]) - heights[k]) :
            -size[r] * heights[k];
          if (g > best) {
            best = g;
            vertex[k] = s;
          }
        }
        excess[k] = best;
      }

      // The rows: the two coordinates of the sum, and the sum of the weights.
      small.Reset(std::array<double, 3>{1e-9, 1.7e-9, 1.0});
      std::array<int, 3> basis = {-1, -1, -1};
      Simplex::Phase phase = Simplex::FEASIBILITY;
      for (int iteration = 0; iteration < 200; iteration++) {
        int entering = -1;
        double least = -1e-9;
        auto Column = [&](int k) {
          return std::array<double, 3>{Dot(a, normals[k]), Dot(b, normals[k]),
                                       1.0};
        };
        for (int k = 0; k < num; k++) {
          const std::array<double, 3> column = Column(k);
          double cost = phase == Simplex::OPTIMALITY ? -excess[k] : 0.0;
          for (int i = 0; i < 3; i++) cost += small.Price(phase, i) * column[i];
          if (cost < least) {
            least = cost;
            entering = k;
          }
        }
        if (entering < 0) {
          if (phase == Simplex::OPTIMALITY) break;
          phase = Simplex::OPTIMALITY;
          continue;
        }
        const int leaving = small.Enter(Column(entering), -excess[entering]);
        if (leaving < 0) break;
        basis[leaving] = entering;
      }
      for (int i = 0; i < 3; i++) {
        if (basis[i] >= 0) {
          importance[vertex[basis[i]]] += std::max(0.0, small.Value(i));
        }
      }
    }
  }

  std::vector<int> best;
  for (int s = 0; s < num_vertices; s++) {
    if (importance[s] > 1e-6) best.push_back(s);
  }
  std::stable_sort(best.begin(), best.end(), [&](int x, int y) {
    return importance[x] > importance[y];
  });
  if (best.size() > MAX_PROMISING) best.resize(MAX_PROMISING);
  relevant = 0;
  for (int s : best) relevant |= SingleVertex(s);
}

void LeafLP::FindRelevant() {
  relevant = SingleVertex(num_vertices) - 1;
  if (num_vertices <= FEW_VERTICES) return;
  if (num_vertices > MANY_VERTICES) {
    FindPromising();
  } else {
    FindShadowCorners();
  }
}

bool LeafLP::UseAllShadowCorners() {
  if (num_vertices <= MANY_VERTICES) return false;
  const VertexSet before = relevant;
  FindShadowCorners();
  relevant |= before;
  return relevant != before;
}

// The corners of a shadow of the inner solid, for some corner of the box.
void LeafLP::FindShadowCorners() {
  relevant = 0;
  std::vector<Vec3> rotated(num_vertices);
  for (int r = 0; r < num_corners / NUM_VIEW_CORNERS; r++) {
    for (int v = 0; v < NUM_VIEW_CORNERS; v++) {
      // The coefficients are the cross products of the images with n.
      const int k = r * NUM_VIEW_CORNERS + v;
      for (int s = 0; s < num_vertices; s++) {
        rotated[s] = {corner[s][0][k], corner[s][1][k], corner[s][2][k]};
        if (contact) rotated[s] = self[s][v];
      }
      for (int s : ShadowCorners(rotated, views[v])) {
        relevant |= SingleVertex(s);
      }
    }
  }
}

void LeafLP::SetOuter(const std::vector<int> &corners,
                      const std::vector<Vec3> &list, int v,
                      Outer *result) const {
  result->num = (int)corners.size();
  for (int j = 0; j < result->num; j++) {
    const Vec3 z = Cross(list[corners[j]], views[v]);
    for (int i = 0; i < 3; i++) result->z[i][j] = z[i];
  }
}

void LeafLP::UseAllLists() {
  num_lists = (int)outer.size();
  for (int l = 1; l < num_lists; l++) {
    const std::vector<Vec3> &list = other_vertices[l - 1];
    for (int v = 0; v < NUM_VIEW_CORNERS; v++) {
      Outer *shadow = &outer[l][v];
      SetOuter(ShadowCorners(list, views[v]), list, v, shadow);
      shadow->shift.clear();
      for (int s = 0; s < num_vertices; s++) {
        const Vec3 difference = Add(vertices[s], Scale(list[s], -1.0));
        shadow->shift.push_back(Cross(difference, views[v]));
      }
    }
  }
}

void LeafLP::SetBox(const Box &box) {
  largest_coordinate = NO_BOUND;
  num_lists = 1;
  const std::array<std::array<int, 2>, NUM_VIEW_CORNERS> view_corners =
    ViewCorners(solid, box);
  for (int v = 0; v < NUM_VIEW_CORNERS; v++) {
    const auto &[p, q] = view_corners[v];
    views[v] = {1.0, p / (double)UNIT, q / (double)UNIT};

    const std::vector<int> corners = solid.exact_vertices.empty() ?
      ShadowCorners(solid.vertices, Int3{UNIT, p, q}) :
      ShadowCorners(vertices, views[v]);
    SetOuter(corners, vertices, v, &outer[0][v]);
    for (int s = 0; s < num_vertices; s++) {
      self[s][v] = Cross(vertices[s], views[v]);
    }

    for (int i = 0; i < 3; i++) {
      Vec3 e = {0.0, 0.0, 0.0};
      e[i] = 1.0;
      for (int s = 0; s < num_vertices; s++) {
        const Vec3 half_turn =
          Add(Scale(e, 2.0 * vertices[s][i]), Scale(vertices[s], -1.0));
        const Vec3 g = Cross(half_turn, views[v]);
        for (int j = 0; j < 3; j++) square[s][j][v * 3 + i] = g[j];
      }
    }
  }

  constant_coordinate = box.chart - 1;
  const int identity = IdentityCorner(box);
  contact = identity >= 0;
  num_corners = 0;
  std::array<std::array<double, 4>, NUM_ROTATION_CORNERS> quats;
  for (int r = 0; r < NUM_ROTATION_CORNERS; r++) {
    if (r == identity) continue;
    const std::array<int, 4> q = RotationCorner(box, r);
    std::array<double, 4> &quat = quats[num_corners / NUM_VIEW_CORNERS];
    double largest = 0.0;
    for (int i = 0; i < 4; i++) {
      quat[i] = q[i] / (double)UNIT;
      if (i > 0) largest = std::max(largest, std::abs(quat[i]));
    }
    // Near the identity the values are proportional to |u|.
    const double factor = 1.0 / largest;

    double squares = 0.0;
    for (double x : quat) squares += x * x;
    for (int s = 0; s < num_vertices; s++) {
      Vec3 image = Displacement(quat, vertices[s]);
      if (!contact) image = Add(image, Scale(vertices[s], squares));
      image = Scale(image, factor);
      for (int v = 0; v < NUM_VIEW_CORNERS; v++) {
        const Vec3 y = Cross(image, views[v]);
        for (int i = 0; i < 3; i++) corner[s][i][num_corners + v] = y[i];
      }
    }
    for (int v = 0; v < NUM_VIEW_CORNERS; v++) {
      size[num_corners + v] = squares * factor;
      norm[num_corners + v] = contact ? 0.0 : squares * factor;
    }
    num_corners += NUM_VIEW_CORNERS;
  }

  FindRelevant();

  // The multipliers can't help at the identity.
  num_multipliers = 0;
  if (contact) return;
  for (int k = 0; k < solid.NumMultipliers(); k++) {
    for (double sign : {1.0, -1.0}) {
      Multiplier &multiplier = multipliers[num_multipliers];
      double largest = -1.0e9, size = 0.0;
      for (int r = 0; r < num_corners; r++) {
        const auto &[t, x, y, z] = quats[r / NUM_VIEW_CORNERS];
        const Vec3 u = {x, y, z};
        const Vec3 &n = views[r % NUM_VIEW_CORNERS];
        double excess = 0.0;
        if (k < (int)cell_axes.size()) {
          excess = sign * Dot(cell_axes[k], u) -
            solid.cell_bounds[k] * std::abs(t);
        } else {
          const auto &[m0, m1, m2, m3] =
            solid.cell_reflections[k - cell_axes.size()];
          const Vec3 m = ToDouble({m1, m2, m3});
          const Vec3 factor = Add(Scale(n, (double)m0), Cross(m, n));
          excess = sign * (t * Dot(n, m) + Dot(u, factor)) -
            std::sqrt(2.0 * Dot(n, n)) * std::abs(t);
        }
        // The same factor as for the form.
        excess *= norm[r] / (t * t + Dot(u, u));
        multiplier.value[r] = excess;
        largest = std::max(largest, excess);
        size = std::max(size, std::abs(excess));
      }

      if (largest > 1e-12) {
        for (int r = 0; r < num_corners; r++) multiplier.value[r] /= size;
        multiplier.inequality = k;
        multiplier.factor = sign / size;
        num_multipliers++;
      }
    }
  }
}

// Writes the prices as a point of the original program.
void LeafLP::ReadPoint(Simplex::Phase phase) {
  minus_margin = simplex.Price(phase, 0);
  const int last = (int)support.size() - 1;
  for (int i = 0; i < 3; i++) {
    double sum = 0.0;
    for (int k = 0; k < last; k++) {
      point_c[i][k] = simplex.Price(phase, 1 + 3 * k + i);
      sum += point_c[i][k];
    }
    point_c[i][last] = -sum;
  }

  point_h[0] = phase == Simplex::OPTIMALITY ? 1.0 : 0.0;
  for (int p = 0; p < num_used_multipliers; p++) {
    point_h[0] -= simplex.Price(phase, first_multiplier_row + p);
  }
  for (int v = 1; v < NUM_VIEW_CORNERS; v++) {
    point_h[v] = simplex.Price(phase, first_h_row + v - 1);
  }
}

LeafLP::Column LeafLP::FindColumn(Simplex::Phase phase) {
  ReadPoint(phase);
  Column best = {.reduced_cost = MIN_REDUCED_COST};
  auto Consider = [&](Kind kind, int index, double reduced_cost) {
    if (reduced_cost < best.reduced_cost) best = {kind, index, reduced_cost};
  };

  // The form at the corners, minus the margin.
  std::array<double, NUM_CORNERS> value;
  for (int r = 0; r < NUM_CORNERS; r++) {
    value[r] = minus_margin - norm[r] * point_h[r % NUM_VIEW_CORNERS];
  }
  for (int p = 0; p < num_used_multipliers; p++) {
    const double y = simplex.Price(phase, first_multiplier_row + p);
    for (int r = 0; r < NUM_CORNERS; r++) {
      value[r] += y * multipliers[p].value[r];
    }
    Consider(SLACK, p, y);
  }

  std::array<double, NUM_SQUARES> squares = {};
  for (int k = 0; k < (int)support.size(); k++) {
    for (int i = 0; i < 3; i++) {
      const double x = point_c[i][k];
      const std::array<double, NUM_CORNERS> &y = corner[support[k]][i];
      for (int r = 0; r < NUM_CORNERS; r++) value[r] += x * y[r];
      const std::array<double, NUM_SQUARES> &g = square[support[k]][i];
      for (int r = 0; r < NUM_SQUARES; r++) squares[r] += x * g[r];
    }
  }
  for (int r = 0; r < num_corners; r++) Consider(CORNER, r, value[r]);
  for (int r = 0; r < NUM_SQUARES; r++) {
    if (r % 3 != constant_coordinate) {
      Consider(SQUARE, r, point_h[r / 3] - squares[r]);
    }
  }

  if (largest_coordinate < NO_BOUND) {
    const double bound =
      phase == Simplex::OPTIMALITY ? largest_coordinate : 0.0;
    for (int k = 0; k < (int)support.size(); k++) {
      for (int i = 0; i < 3; i++) {
        const double x = point_c[i][k];
        Consider(BOUND, 6 * k + 2 * i + (x > 0.0), bound - std::abs(x));
      }
    }
  }

  // The maximum over the outer vertices, for all vertices of the support in
  // parallel. (This is the inner loop of the whole search.)
  static constexpr int LANES = 8;
  const int num_blocks = ((int)support.size() + LANES - 1) / LANES;
  for (int v = 0; v < NUM_VIEW_CORNERS; v++) {
    std::array<double, MAX_VERTICES> farthest;
    farthest.fill(-1e300);
    for (int block = 0; block < num_lists * num_blocks; block++) {
      const int list = block / num_blocks, b = block % num_blocks;
      const Coefficients<MAX_VERTICES> &z = outer[list][v].z;
      const std::vector<Vec3> &shift = outer[list][v].shift;
      const double *x = &point_c[0][b * LANES];
      const double *y = &point_c[1][b * LANES];
      const double *w = &point_c[2][b * LANES];
      std::array<double, LANES> reach;
      std::array<int64_t, LANES> which = {};
      for (int l = 0; l < LANES; l++) {
        reach[l] = x[l] * z[0][0] + y[l] * z[1][0] + w[l] * z[2][0];
      }
      for (int j = 1; j < outer[list][v].num; j++) {
        for (int l = 0; l < LANES; l++) {
          const double r = x[l] * z[0][j] + y[l] * z[1][j] + w[l] * z[2][j];
          which[l] = r > reach[l] ? j : which[l];
          reach[l] = r > reach[l] ? r : reach[l];
        }
      }
      for (int l = 0; l < LANES; l++) {
        const int k = b * LANES + l;
        if (list > 0 && k < (int)support.size()) {
          reach[l] += Dot(Vec3{x[l], y[l], w[l]}, shift[support[k]]);
        }
        if (reach[l] > farthest[k]) {
          farthest[k] = reach[l];
          best_list[v][k] = list;
          best_outer[v][k] = which[l];
        }
      }
    }

    double sum = 0.0, sum_self = 0.0;
    for (int k = 0; k < (int)support.size(); k++) {
      sum += farthest[k];
      if (contact) {
        const Vec3 c = {point_c[0][k], point_c[1][k], point_c[2][k]};
        sum_self += Dot(c, self[support[k]][v]);
      }
    }
    Consider(OUTER, v, point_h[v] - sum);
    if (contact) Consider(CONTACT, v, sum_self - point_h[v]);
  }
  return best;
}

double LeafLP::MakeColumn(const Column &which) {
  std::fill(column.begin(), column.end(), 0.0);
  const int num = (int)support.size();
  // Add f times the vector, which belongs to the vertex number k of the
  // support. The last one is minus the sum of the others.
  auto AddVector = [&](int k, double f, const Vec3 &x) {
    if (k < num - 1) {
      for (int i = 0; i < 3; i++) column[1 + 3 * k + i] += f * x[i];
    } else {
      for (int o = 0; o < num - 1; o++) {
        for (int i = 0; i < 3; i++) column[1 + 3 * o + i] -= f * x[i];
      }
    }
  };
  // Add f H_v, where H_0 is 1 minus the multipliers. Returns the constant.
  auto AddH = [&](int v, double f) {
    if (v > 0) {
      column[first_h_row + v - 1] += f;
      return 0.0;
    }
    for (int p = 0; p < num_used_multipliers; p++) {
      column[first_multiplier_row + p] -= f;
    }
    return f;
  };

  const int index = which.index;
  switch (which.kind) {
  case CORNER:
    column[0] = 1.0;
    for (int k = 0; k < num; k++) {
      const Coefficients<NUM_CORNERS> &y = corner[support[k]];
      AddVector(k, 1.0, {y[0][index], y[1][index], y[2][index]});
    }
    for (int p = 0; p < num_used_multipliers; p++) {
      column[first_multiplier_row + p] = multipliers[p].value[index];
    }
    return AddH(index % NUM_VIEW_CORNERS, -norm[index]);

  case OUTER:
    for (int k = 0; k < num; k++) {
      const Outer &shadow = outer[best_list[index][k]][index];
      const Coefficients<MAX_VERTICES> &z = shadow.z;
      const int64_t j = best_outer[index][k];
      AddVector(k, -1.0, {z[0][j], z[1][j], z[2][j]});
      if (!shadow.shift.empty()) {
        AddVector(k, -1.0, shadow.shift[support[k]]);
      }
    }
    return AddH(index, 1.0);

  case SQUARE:
    for (int k = 0; k < num; k++) {
      const Coefficients<NUM_SQUARES> &g = square[support[k]];
      AddVector(k, -1.0, {g[0][index], g[1][index], g[2][index]});
    }
    return AddH(index / 3, 1.0);

  case CONTACT:
    for (int k = 0; k < num; k++) {
      AddVector(k, 1.0, self[support[k]][index]);
    }
    return AddH(index, -1.0);

  case BOUND:
    {
      Vec3 e = {0.0, 0.0, 0.0};
      e[index / 2 % 3] = index % 2 == 1 ? 1.0 : -1.0;
      AddVector(index / 6, -1.0, e);
      return largest_coordinate;
    }

  case SLACK:
    column[first_multiplier_row + index] = 1.0;
    return 0.0;
  }
  LOG(FATAL) << "Bad kind";
}

bool LeafLP::Solve(VertexSet support_mask, bool with_multipliers,
                   double give_up, LeafSolution *solution) {
  support.clear();
  for (int s = 0; s < num_vertices; s++) {
    if (support_mask >> s & 1) support.push_back(s);
  }
  const int num = (int)support.size();
  if (num < 2) return false;
  num_used_multipliers = with_multipliers ? num_multipliers : 0;
  first_h_row = 1 + 3 * (num - 1);
  first_multiplier_row = first_h_row + NUM_VIEW_CORNERS - 1;
  const int num_rows = first_multiplier_row + num_used_multipliers;
  column.resize(num_rows);

  Outcome outcome = FAILED;
  for (double size : PERTURBATION_SIZES) {
    num_solved++;
    column[0] = 1.0;
    for (int i = 1; i < num_rows; i++) {
      column[i] = size * PERTURBATIONS[i % 8] * (1.0 + i % 11 * 0.07);
    }
    simplex.Reset(column);
    outcome = RunSimplex(give_up);
    if (outcome != FAILED) break;
  }
  if (outcome != OPTIMAL) return false;

  // The point is still the one of the last prices.
  solution->margin = simplex.Objective(Simplex::OPTIMALITY);
  solution->c.assign(num_vertices, Vec3{0.0, 0.0, 0.0});
  for (int k = 0; k < num; k++) {
    solution->c[support[k]] = {point_c[0][k], point_c[1][k], point_c[2][k]};
  }
  solution->multipliers.assign(solid.NumMultipliers(), 0.0);
  for (int p = 0; p < num_used_multipliers; p++) {
    const double y = simplex.Price(Simplex::OPTIMALITY,
                                   first_multiplier_row + p);
    solution->multipliers[multipliers[p].inequality] +=
      std::max(0.0, y) * multipliers[p].factor * scale / solid.multiplier_unit;
  }
  return true;
}

LeafLP::Outcome LeafLP::RunSimplex(double give_up) {
  Simplex::Phase phase = Simplex::FEASIBILITY;
  for (int iteration = 0; iteration < MAX_ITERATIONS; iteration++) {
    // The objective decreases to the largest margin.
    if (phase == Simplex::OPTIMALITY &&
        simplex.Objective(phase) <= give_up) {
      return GAVE_UP;
    }

    const Column entering = FindColumn(phase);
    const double tolerance = phase == Simplex::OPTIMALITY ?
      Tolerance(iteration) : MIN_REDUCED_COST;
    if (entering.reduced_cost < tolerance) {
      const double cost = MakeColumn(entering);
      if (simplex.Enter(column, cost) < 0) return FAILED;
      continue;
    }
    if (phase == Simplex::OPTIMALITY) return OPTIMAL;

    // Otherwise the margin would be unbounded, which can't be.
    if (simplex.Objective(phase) > 1e-6) return FAILED;
    phase = Simplex::OPTIMALITY;
  }
  return FAILED;
}
