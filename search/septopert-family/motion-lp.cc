#include "motion-lp.h"

#include <array>
#include <cmath>
#include <vector>

#include "base/logging.h"
#include "yocto-math.h"

namespace family {

Contacts::Contacts(const Solids &solids, const View &view) {
  const vec3 w = normalize(
      vec3{(double)view.dir[0], (double)view.dir[1], (double)view.dir[2]});
  e1 = normalize(
      cross(w, std::abs(w.x) < 0.9 ? vec3{1, 0, 0} : vec3{0, 1, 0}));
  e2 = cross(w, e1);
  const int n = view.rim.size();
  for (const std::array<vec3, 7> &solid : solids.samples) {
    for (int j = 0; j < n; j++) {
      const int a = view.rim[j], b = view.rim[(j + 1) % n];
      const vec3 normal = normalize(cross(w, solid[b] - solid[a]));
      for (int v : {a, b}) {
        const vec3 m = cross(solid[v], normal);
        contacts.push_back(Contact{
            .vertex = v,
            .normal = normal,
            .coeff = {dot(normal, e1), dot(normal, e2), m.x, m.y, m.z}});
      }
    }
  }
}

// The dual is a linear program with six equations: minimize
//   sum_r weight_r speed_r + bound sum_k (p_k + q_k)
// subject to
//   sum_r weight_r = 1,
//   sum_r weight_r coeff_r[k] + p_k - q_k = 0  for k = 0..4,
// all variables nonnegative. We use the simplex method, with the inverse of
// the 6 x 6 basis matrix.
BestMotion FindMotion(const Contacts &contacts, const Vec6 &y, double bound) {
  constexpr double EPS = 1e-11;
  constexpr int MAX_STEPS = 500, BLAND_AFTER = 120;
  const int nc = contacts.contacts.size();
  const int nv = nc + 10;
  // Seven sides at most, two ends, nine solids.
  constexpr int MAX_VARS = 7 * 2 * 9 + 10;
  CHECK(nv <= MAX_VARS);
  double col[MAX_VARS][6], cost[MAX_VARS];
  int first = 0;
  for (int r = 0; r < nc; r++) {
    const Contact &c = contacts.contacts[r];
    col[r][0] = 1;
    for (int k = 0; k < 5; k++) col[r][k + 1] = c.coeff[k];
    const std::array<double, 3> d = Displacement(y, c.vertex);
    cost[r] = c.normal.x * d[0] + c.normal.y * d[1] + c.normal.z * d[2];
    if (cost[r] < cost[first]) first = r;
  }
  for (int k = 0; k < 5; k++) {
    for (int s = 0; s < 2; s++) {
      const int j = nc + 2 * k + s;
      for (double &x : col[j]) x = 0;
      col[j][k + 1] = s ? -1 : 1;
      cost[j] = bound;
    }
  }

  // Start with one contact, held by the bounds.
  int basis[6];
  double inv[6][6] = {}, x[6];
  basis[0] = first;
  inv[0][0] = 1;
  for (int k = 1; k < 6; k++) {
    const bool minus = col[first][k] > 0;
    basis[k] = nc + 2 * (k - 1) + (minus ? 1 : 0);
    inv[k][k] = minus ? -1 : 1;
    inv[k][0] = minus ? col[first][k] : -col[first][k];
  }
  for (int i = 0; i < 6; i++) x[i] = inv[i][0];

  BestMotion best;
  for (int step = 0; step < MAX_STEPS; step++) {
    double price[6] = {};
    for (int i = 0; i < 6; i++)
      for (int k = 0; k < 6; k++) price[i] += cost[basis[k]] * inv[k][i];
    int enter = -1;
    double lowest = -EPS;
    for (int j = 0; j < nv; j++) {
      bool in_basis = false;
      for (int b : basis) in_basis = in_basis || b == j;
      if (in_basis) continue;
      double reduced = cost[j];
      for (int i = 0; i < 6; i++) reduced -= price[i] * col[j][i];
      if (reduced < lowest) {
        lowest = reduced;
        enter = j;
        // Bland's rule cannot cycle.
        if (step >= BLAND_AFTER) break;
      }
    }

    if (enter < 0) {
      best.weight.assign(nc, 0.0);
      for (int k = 0; k < 6; k++) {
        best.rate += cost[basis[k]] * x[k];
        if (basis[k] < nc) best.weight[basis[k]] = x[k];
      }
      for (int k = 0; k < 5; k++) best.motion[k] = -price[k + 1];
      return best;
    }

    double dir[6] = {};
    for (int i = 0; i < 6; i++)
      for (int k = 0; k < 6; k++) dir[i] += inv[i][k] * col[enter][k];
    int leave = -1;
    double ratio = 0;
    for (int i = 0; i < 6; i++) {
      if (dir[i] <= EPS) continue;
      const double t = x[i] / dir[i];
      if (leave < 0 || t < ratio - 1e-15 ||
          (t < ratio + 1e-15 && basis[i] < basis[leave])) {
        ratio = t;
        leave = i;
      }
    }
    if (leave < 0) break;
    const double pivot = dir[leave];
    for (double &z : inv[leave]) z /= pivot;
    x[leave] /= pivot;
    for (int i = 0; i < 6; i++) {
      if (i == leave) continue;
      for (int k = 0; k < 6; k++) inv[i][k] -= dir[i] * inv[leave][k];
      x[i] -= dir[i] * x[leave];
    }
    basis[leave] = enter;
  }
  // Numerical trouble. Report a view that does not work.
  best.rate = -1.0;
  best.weight.assign(nc, 0.0);
  return best;
}

Vec6 Load(const Contacts &contacts, const std::vector<double> &weight) {
  Vec6 load = {};
  for (size_t r = 0; r < weight.size(); r++) {
    if (weight[r] <= 0) continue;
    const Contact &c = contacts.contacts[r];
    const vec3 n = weight[r] * c.normal;
    // The transpose of Displacement.
    switch (c.vertex) {
    case 1: load[0] += n.x; load[1] += n.y; load[2] += n.z; break;
    case 2: load[0] -= n.x; load[2] -= n.y; load[1] -= n.z; break;
    case 4: load[3] += n.x; load[4] += n.y; load[5] += n.z; break;
    case 5: load[3] -= n.x; load[5] -= n.y; load[4] -= n.z; break;
    default: break;
    }
  }
  return load;
}

}  // namespace family
