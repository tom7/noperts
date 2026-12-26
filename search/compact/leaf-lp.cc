#include "leaf-lp.h"

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <limits>
#include <numbers>
#include <optional>
#include <utility>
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
// The program begins with this many of them, and adds a few at a time, until
// the margin is good enough.
static constexpr int NUM_FIRST = 8;
static constexpr int NUM_ADDED = 2;
static constexpr double GOOD_MARGIN = 0.05;
// Vertices that are nearer to the outer shadow than this count as inside.
static constexpr double MIN_DISTANCE = 1e-6;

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
  // With exact lists, this is the size of the rounded ones.
  int64_t largest = solid.exact_lists.empty() ? 1 : MAX_COORDINATE;
  for (const Int3 &v : solid.vertices) {
    for (int64_t x : v) largest = std::max(largest, std::abs(x));
  }
  scale = largest / SIZE;
  other_vertices = ScaledLists(solid, SIZE);
  vertices = std::move(other_vertices[0]);
  other_vertices.erase(other_vertices.begin());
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

void LeafLP::FindRelevant() {
  relevant = SingleVertex(num_vertices) - 1;
  if (num_vertices <= FEW_VERTICES) return;

  // The corners of a shadow of the inner solid, for some corner of the box.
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
  largest_coordinate = LARGEST_COORDINATE;
  num_lists = 1;
  const std::array<std::array<int, 2>, NUM_VIEW_CORNERS> view_corners =
    ViewCorners(solid, box);
  for (int v = 0; v < NUM_VIEW_CORNERS; v++) {
    const auto &[p, q] = view_corners[v];
    views[v] = {1.0, p / (double)UNIT, q / (double)UNIT};

    const std::vector<int> corners = solid.exact_lists.empty() ?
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

  view = {1.0, 0.0, 0.0};
  view_scale = 1.0;
  if (contact) {
    view = {0.0, 0.0, 0.0};
    for (const Vec3 &n : views) view = Add(view, Scale(n, 1.0 / views.size()));
    double width = 1.0 / UNIT;
    for (const Vec3 &n : views) {
      for (int i = 1; i < 3; i++) {
        width = std::max(width, std::abs(n[i] - view[i]));
      }
    }
    view_scale = 1.0 / width;
  }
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
            (double)solid.ReflectionBound(k - cell_axes.size()) *
            std::sqrt(solid.flip_root * Dot(n, n)) * std::abs(t);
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
      const double x = view_scale * simplex.Price(phase, 1 + 3 * k);
      point_c[i][k] = x * view[i] +
        (i > 0 ? simplex.Price(phase, 1 + 3 * k + i) : 0.0);
      sum += point_c[i][k];
    }
    point_c[i][last] = -sum;
  }

  if (contact) {
    point_h.fill(0.0);
    for (int k = 0; k <= last; k++) {
      const Vec3 c = {point_c[0][k], point_c[1][k], point_c[2][k]};
      for (int v = 0; v < NUM_VIEW_CORNERS; v++) {
        point_h[v] += Dot(c, self[support[k]][v]);
      }
    }
    return;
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

  const double bound =
    phase == Simplex::OPTIMALITY ? largest_coordinate : 0.0;
  for (int k = 0; k < (int)support.size(); k++) {
    for (int i = 0; i < 3; i++) {
      const double x = point_c[i][k];
      Consider(BOUND, 6 * k + 2 * i + (x > 0.0), bound - std::abs(x));
    }
  }

  // The maximum over the outer vertices, for all vertices of the support in
  // parallel. (This is the inner loop of the whole search.)
  static constexpr int LANES = 8;
  const int num_blocks = ((int)support.size() + LANES - 1) / LANES;
  std::array<double, NUM_VIEW_CORNERS> shadow_excess = {};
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

    double sum = 0.0;
    for (int k = 0; k < (int)support.size(); k++) {
      if (contact) {
        const Vec3 c = {point_c[0][k], point_c[1][k], point_c[2][k]};
        const double excess = farthest[k] - Dot(c, self[support[k]][v]);
        Consider(CONTACT, k * NUM_VIEW_CORNERS + v, -excess);
        shadow_excess[v] += std::max(excess, 0.0);
      }
      sum += farthest[k];
    }
    if (!contact) {
      Consider(OUTER, v, point_h[v] - sum);
      shadow_excess[v] = sum;
    }
  }
  if (contact) {
    // H_0 = 1, as two inequalities. (Without the second one, the margin of a
    // box that can't be closed would be 0, which tells nothing about it.)
    const double one = phase == Simplex::OPTIMALITY ? 1.0 : 0.0;
    Consider(NORM, 0, one - point_h[0]);
    Consider(NORM, 1, point_h[0] - one);
  }

  // The values with the true outer shadow in place of the bounds H.
  point_margin = std::numeric_limits<double>::infinity();
  for (int r = 0; r < num_corners; r++) {
    const int v = r % NUM_VIEW_CORNERS;
    const double form = value[r] - minus_margin + norm[r] * point_h[v];
    point_margin = std::min(point_margin, form - size[r] * shadow_excess[v]);
  }
  return best;
}

double LeafLP::MakeColumn(const Column &which) {
  std::fill(column.begin(), column.end(), 0.0);
  last_vector = {0.0, 0.0, 0.0};
  const int num = (int)support.size();
  // Add f times the vector, which belongs to the vertex number k of the
  // support. The last one is minus the sum of the others.
  auto AddVector = [&](int k, double f, const Vec3 &x) {
    const Vec3 y = {view_scale * Dot(view, x), x[1], x[2]};
    if (k < num - 1) {
      for (int i = 0; i < 3; i++) column[1 + 3 * k + i] += f * y[i];
    } else {
      last_vector = Add(last_vector, Scale(x, f));
      for (int o = 0; o < num - 1; o++) {
        for (int i = 0; i < 3; i++) column[1 + 3 * o + i] -= f * y[i];
      }
    }
  };
  // Add f H_v, where H_0 is 1 minus the multipliers. Returns the constant.
  auto AddH = [&](int v, double f) {
    if (contact) {
      for (int k = 0; k < num; k++) AddVector(k, f, self[support[k]][v]);
      return 0.0;
    }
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
    {
      const int k = index / NUM_VIEW_CORNERS, v = index % NUM_VIEW_CORNERS;
      const Outer &shadow = outer[best_list[v][k]][v];
      const Coefficients<MAX_VERTICES> &z = shadow.z;
      const int64_t j = best_outer[v][k];
      AddVector(k, 1.0, self[support[k]][v]);
      AddVector(k, -1.0, {z[0][j], z[1][j], z[2][j]});
      if (!shadow.shift.empty()) AddVector(k, -1.0, shadow.shift[support[k]]);
      return 0.0;
    }

  case NORM:
    {
      const double sign = index == 0 ? 1.0 : -1.0;
      AddH(0, -sign);
      return sign;
    }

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
  // With contact, the bounds H aren't variables.
  first_multiplier_row = first_h_row + (contact ? 0 : NUM_VIEW_CORNERS - 1);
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
    basis.assign(num_rows, std::nullopt);
    outcome = RunSimplex(give_up);
    if (outcome != FAILED) break;
  }
  if (outcome == FAILED) num_failed++;
  if (outcome != OPTIMAL) return false;

  // The point is still the one of the last prices.
  solution->margin = simplex.Objective(Simplex::OPTIMALITY);
  solution->true_margin = point_margin;
  solution->optimal = true;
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

// Takes a vertex of the mask, then always the one that is farthest from those
// that it has.
VertexSet LeafLP::SpreadVertices(VertexSet mask, int num) const {
  // The squared distance from the chosen ones.
  std::vector<double> distance(num_vertices, 0.0);
  for (int s = 0; s < num_vertices; s++) {
    if (HasVertex(mask, s)) distance[s] = Dot(vertices[s], vertices[s]);
  }
  VertexSet chosen = 0;
  for (int i = 0; i < num; i++) {
    const int next = (int)(std::max_element(distance.begin(), distance.end()) -
                           distance.begin());
    if (distance[next] == 0.0) break;
    chosen |= SingleVertex(next);
    for (int s = 0; s < num_vertices; s++) {
      if (!HasVertex(mask, s)) continue;
      const Vec3 d = Add(vertices[s], Scale(vertices[next], -1.0));
      distance[s] = i == 0 ? Dot(d, d) : std::min(distance[s], Dot(d, d));
    }
  }
  return chosen;
}

// The weights of the columns average the corners of the box, and the outer
// vertices. In the average the rotated inner vertices of the support are inside
// of the outer shadow (if the margin isn't positive). A vertex that isn't
// inside would increase the margin.
VertexSet LeafLP::UsefulVertices(VertexSet mask, int num) const {
  std::array<double, NUM_CORNERS> corner_weight = {};
  std::array<double, NUM_SQUARES> square_weight = {};
  std::array<double, NUM_VIEW_CORNERS> outer_weight = {};
  Vec3 last = {0.0, 0.0, 0.0};
  for (int row = 0; row < (int)basis.size(); row++) {
    if (!basis[row].has_value()) continue;
    const auto &[which, vector] = basis[row].value();
    const double weight = simplex.Value(row);
    last = Add(last, Scale(vector, weight));
    if (which.kind == CORNER) corner_weight[which.index] += weight;
    if (which.kind == SQUARE) square_weight[which.index] += weight;
    if (which.kind == OUTER) outer_weight[which.index] += weight;
  }

  // A point of the average of the outer shadows for the inner vertex s that is
  // far in direction d.
  auto Farthest = [&](const Vec3 &d, int s) {
    Vec3 sum = {0.0, 0.0, 0.0};
    for (int v = 0; v < NUM_VIEW_CORNERS; v++) {
      if (outer_weight[v] == 0.0) continue;
      Vec3 best = {0.0, 0.0, 0.0};
      double reach = -std::numeric_limits<double>::infinity();
      for (int l = 0; l < num_lists; l++) {
        const Outer &shadow = outer[l][v];
        for (int j = 0; j < shadow.num; j++) {
          Vec3 z = {shadow.z[0][j], shadow.z[1][j], shadow.z[2][j]};
          if (!shadow.shift.empty()) z = Add(z, shadow.shift[s]);
          if (Dot(d, z) > reach) {
            reach = Dot(d, z);
            best = z;
          }
        }
      }
      sum = Add(sum, Scale(best, outer_weight[v]));
    }
    return sum;
  };

  std::vector<std::pair<double, int>> useful;
  for (int s = 0; s < num_vertices; s++) {
    if (!HasVertex(mask, s)) continue;
    Vec3 image = Scale(last, -1.0);
    for (int i = 0; i < 3; i++) {
      for (int r = 0; r < num_corners; r++) {
        image[i] += corner_weight[r] * corner[s][i][r];
      }
      for (int r = 0; r < NUM_SQUARES; r++) {
        image[i] -= square_weight[r] * square[s][i][r];
      }
    }

    // The distance of the image from the outer shadow, from below, with the
    // method of Frank and Wolfe for the nearest point.
    double distance = 0.0;
    Vec3 nearest = Farthest(image, s);
    for (int step = 0; step < 50; step++) {
      const Vec3 d = Add(image, Scale(nearest, -1.0));
      const double length = std::sqrt(Dot(d, d));
      if (length < MIN_DISTANCE) break;
      const Vec3 far = Farthest(d, s);
      distance = std::max(distance,
                          Dot(d, Add(image, Scale(far, -1.0))) / length);
      const Vec3 move = Add(far, Scale(nearest, -1.0));
      const double square = Dot(move, move);
      if (square == 0.0 || Dot(d, move) <= 0.0) break;
      nearest = Add(nearest,
                    Scale(move, std::min(1.0, Dot(d, move) / square)));
    }
    if (distance > MIN_DISTANCE) useful.emplace_back(-distance, s);
  }

  std::sort(useful.begin(), useful.end());
  if ((int)useful.size() > num) useful.resize(num);
  VertexSet result = 0;
  for (const auto &[distance, s] : useful) result |= SingleVertex(s);
  return result;
}

bool LeafLP::SolveRelevant(bool with_multipliers, double give_up,
                           LeafSolution *solution) {
  // With contact, only a few vertices are relevant.
  if (contact || NumVerticesIn(relevant) <= NUM_FIRST) {
    return Solve(relevant, with_multipliers, give_up, solution);
  }

  VertexSet mask = SpreadVertices(relevant, NUM_FIRST);
  bool success = false;
  for (;;) {
    // With more vertices the margin can be larger, so it can't give up.
    LeafSolution next;
    if (!Solve(mask, with_multipliers, -1e9, &next)) {
      if (success) {
        solution->optimal = false;
        break;
      }
      return Solve(relevant, with_multipliers, give_up, solution);
    }
    success = true;
    *solution = std::move(next);
    if (solution->margin > GOOD_MARGIN) break;
    const VertexSet more = UsefulVertices(relevant & ~mask, NUM_ADDED);
    if (more == 0) break;
    mask |= more;
  }
  return success && solution->margin > give_up;
}

LeafLP::Outcome LeafLP::RunSimplex(double give_up) {
  Simplex::Phase phase = Simplex::FEASIBILITY;
  // An error of the bound for the outer shadow counts so many times for the
  // margin. Near the identity this is large.
  double largest_norm = 1.0;
  for (int r = 0; r < num_corners; r++) {
    largest_norm = std::max(largest_norm, norm[r]);
  }
  for (int iteration = 0; iteration < MAX_ITERATIONS; iteration++) {
    // The objective decreases to the largest margin.
    if (phase == Simplex::OPTIMALITY &&
        simplex.Objective(phase) <= give_up) {
      return GAVE_UP;
    }

    const Column entering = FindColumn(phase);
    const double tolerance = phase == Simplex::OPTIMALITY ?
      std::min(Tolerance(iteration) / largest_norm, MIN_REDUCED_COST) :
      MIN_REDUCED_COST;
    if (entering.reduced_cost < tolerance) {
      const double cost = MakeColumn(entering);
      const int row = simplex.Enter(column, cost);
      if (row < 0) return FAILED;
      basis[row] = BasisColumn{entering, last_vector};
      continue;
    }
    if (phase == Simplex::OPTIMALITY) return OPTIMAL;

    // Otherwise the margin would be unbounded, which can't be.
    if (simplex.Objective(phase) > 1e-6) return FAILED;
    phase = Simplex::OPTIMALITY;
  }
  return FAILED;
}
