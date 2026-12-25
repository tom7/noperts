#include "decompose.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "arcfour.h"
#include "base/logging.h"
#include "base/stringprintf.h"
#include "cone.h"
#include "family.h"
#include "motion-lp.h"
#include "randutil.h"
#include "yocto-math.h"

namespace family {

namespace {

// Displacements have length 1 and solids diameter 1. A view is accepted for a
// ray if the best motion gives at least this speed.
constexpr double MIN_RATE = 8e-4;
// The bound on the motions.
constexpr double MAX_MOTION = 100.0;
// Random points used to compare views on a cone.
constexpr int NUM_SAMPLES = 150;
// The size of the integers in the cuts. The rays of a cone are made of 5 x 5
// determinants of them.
constexpr double CUT_SCALE = 1000;
// Passes over the finished tree to make it smaller, and the number of leaves
// of the largest subtrees that they try to replace.
constexpr int ROUNDS = 3;
constexpr int MAX_IMPROVE = 12;

double Dot6(const Vec6 &a, const Vec6 &b) {
  double s = 0;
  for (int k = 0; k < 6; k++) s += a[k] * b[k];
  return s;
}

Vec6 Unit6(Vec6 a) {
  const double n = std::sqrt(Dot6(a, a));
  for (double &x : a) x /= n;
  return a;
}

// Every view of the pool comes with its loads: a displacement y opens the
// view (for the solid at the center, with some motion) if and only if all
// loads are positive on y, and their minimum is the best rate. A load is an
// extreme system of forces on the contacts that is in equilibrium.
struct PoolView {
  View view;
  Contacts contacts;
  std::vector<Vec6> loads;
  Margins margins;

  double Rate(const Vec6 &y) const {
    double rate = 1e9;
    for (const Vec6 &load : loads) rate = std::min(rate, Dot6(load, y));
    return rate;
  }
};

// Removes loads that are nonnegative combinations of others. Approximate: it
// only makes Rate faster.
void PruneLoads(std::vector<Vec6> *loads) {
  constexpr int SWEEPS = 60;
  for (size_t i = 0; i < loads->size() && loads->size() > 1;) {
    // Coordinate descent for the distance to the cone of the others.
    Vec6 rest = (*loads)[i];
    std::vector<double> c(loads->size(), 0.0);
    double dist2 = 1.0;
    for (int sweep = 0; sweep < SWEEPS && dist2 >= 1e-20; sweep++) {
      for (size_t j = 0; j < loads->size(); j++) {
        if (j == i) continue;
        const Vec6 &p = (*loads)[j];
        const double cj = std::max(0.0, c[j] + Dot6(p, rest) / Dot6(p, p));
        for (int k = 0; k < 6; k++) rest[k] -= (cj - c[j]) * p[k];
        c[j] = cj;
      }
      dist2 = Dot6(rest, rest);
    }
    if (dist2 < 1e-18) {
      loads->erase(loads->begin() + i);
    } else {
      i++;
    }
  }
}

// The loads for the solid at the center. Empty if some system of forces does
// no work on odd displacements; then the view opens for none of them.
std::vector<Vec6> FindLoads(const Contacts &contacts, int rim_size) {
  // The contacts of the first solid.
  const int n = 2 * rim_size;
  std::vector<Vec6> loads;
  std::array<int, 6> s = {0, 1, 2, 3, 4, 5};
  for (;;) {
    // Weights of these six contacts with sum 1 and no total force or torque.
    double m[6][7];
    for (int j = 0; j < 6; j++) {
      m[0][j] = 1;
      for (int i = 1; i < 6; i++)
        m[i][j] = contacts.contacts[s[j]].coeff[i - 1];
    }
    for (int i = 0; i < 6; i++) m[i][6] = i == 0 ? 1 : 0;
    bool ok = true;
    for (int c = 0; c < 6 && ok; c++) {
      int p = c;
      for (int i = c; i < 6; i++)
        if (std::abs(m[i][c]) > std::abs(m[p][c])) p = i;
      if (std::abs(m[p][c]) < 1e-10) {
        ok = false;
        break;
      }
      for (int j = 0; j < 7; j++) std::swap(m[p][j], m[c][j]);
      for (int i = 0; i < 6; i++) {
        if (i == c) continue;
        const double f = m[i][c] / m[c][c];
        for (int j = c; j < 7; j++) m[i][j] -= f * m[c][j];
      }
    }
    std::vector<double> weight(n, 0.0);
    for (int i = 0; i < 6 && ok; i++) {
      weight[s[i]] = m[i][6] / m[i][i];
      ok = weight[s[i]] >= -1e-10;
    }
    if (ok) {
      const Vec6 load = Load(contacts, weight);
      if (Dot6(load, load) < 1e-14) return {};
      bool is_new = true;
      for (const Vec6 &old : loads) {
        double d = 0;
        for (int k = 0; k < 6; k++) d += std::abs(old[k] - load[k]);
        is_new = is_new && d >= 1e-9;
      }
      if (is_new) loads.push_back(load);
    }

    // The next subset.
    int i = 5;
    while (i >= 0 && s[i] == n - 6 + i) i--;
    if (i < 0) break;
    s[i]++;
    for (int j = i + 1; j < 6; j++) s[j] = s[j - 1] + 1;
  }
  PruneLoads(&loads);
  return loads;
}

// Views worth trying: near the special views where two of the planes through
// three vertices are seen edge-on, and random ones.
std::set<ViewDir> CandidateViews(const std::array<vec3, 7> &solid,
                                 ArcFour *rc) {
  std::set<ViewDir> dirs;
  auto Add = [&dirs](const vec3 &w, double scale) {
    const ViewDir d = {std::llround(scale * w.x), std::llround(scale * w.y),
                       std::llround(scale * w.z)};
    dirs.insert(d);
    // The mirror image.
    dirs.insert({d[0], d[2], d[1]});
  };

  std::vector<vec3> planes;
  for (int i = 0; i < 7; i++)
    for (int j = i + 1; j < 7; j++)
      for (int k = j + 1; k < 7; k++)
        planes.push_back(
            normalize(cross(solid[j] - solid[i], solid[k] - solid[i])));
  for (size_t p = 0; p < planes.size(); p++) {
    for (size_t q = p + 1; q < planes.size(); q++) {
      const vec3 line = cross(planes[p], planes[q]);
      if (length(line) < 1e-4) continue;
      for (double push : {0.002, 0.005, 0.012, 0.03, 0.07})
        for (int a : {-1, 1})
          for (int b : {-1, 1})
            Add(normalize(line) + (a * push) * planes[p] +
                    (b * push) * planes[q], 1e4);
    }
  }

  constexpr int NUM_RANDOM = 600;
  for (int i = 0; i < NUM_RANDOM;) {
    vec3 w;
    for (int k = 0; k < 3; k++) w[k] = 2 * RandDouble(rc) - 1;
    const double n = length(w);
    if (n > 1 || n < 0.1) continue;
    Add(w / n, 1e3);
    i++;
  }
  return dirs;
}

// Rounds a motion for the displacement y / |y| to one for y, with numbers of
// the given number of bits; the angular velocity and the velocity have their
// own exponents.
std::optional<Motion> RoundMotion(const Contacts &contacts,
                                  const BestMotion &best, double y_length,
                                  int bits) {
  const auto &m = best.motion;
  const vec3 t = m[0] * contacts.e1 + m[1] * contacts.e2;
  std::array<double, 6> z = {m[2] / DIAMETER, m[3] / DIAMETER, m[4] / DIAMETER,
                             t.x, t.y, t.z};
  double big[2] = {0, 0};
  for (int i = 0; i < 6; i++) {
    z[i] *= y_length;
    big[i / 3] = std::max(big[i / 3], std::abs(z[i]));
  }
  // Numbers up to 2^bits - 1.
  const double top = std::ldexp(1.0, bits) - 1;
  Motion motion;
  int shift[2];
  for (int h = 0; h < 2; h++) {
    if (big[h] == 0) return std::nullopt;
    // The largest shift such that big 2^shift rounds to at most top.
    shift[h] = std::ilogb(top / big[h]);
    motion.k = std::max(motion.k, shift[h]);
  }
  motion.e = motion.k - shift[0];
  motion.g = motion.k - shift[1];
  if (motion.k > 63 || motion.e > 63 || motion.g > 63) return std::nullopt;
  for (int i = 0; i < 6; i++)
    motion.w[i] = std::llround(std::ldexp(z[i], shift[i / 3]));
  return motion;
}

class Search {
 public:
  Search(const Center &center, double move)
      : cube(center), move(move),
        rc(StringPrintf("cube %d %d %d", center[0], center[1], center[2])) {
    for (const ViewDir &dir : CandidateViews(cube.solids[0], &rc)) {
      std::optional<PoolView> pv = MakePoolView(dir);
      if (pv.has_value()) pool.push_back(std::move(pv.value()));
    }
  }

  // A tree for the cone, or null if this takes more than max_nodes nodes.
  // Random; another try gives another tree.
  TreePtr Solve(const Cone &cone, int max_nodes) {
    budget = max_nodes;
    return Grow(cone);
  }

  // Decomposes the half space 0 <= y[0] (call this with coordinate = 1). It is
  // first cut into the orthants, because Grow needs pointed cones.
  TreePtr SolveOrthants(const Cone &cone, int coordinate) {
    if (coordinate == 6) {
      constexpr int MAX_NODES = 400, TRIES = 20;
      TreePtr tree;
      for (int i = 0; i < TRIES && tree == nullptr; i++)
        tree = Solve(cone, (i + 1) * MAX_NODES);
      CHECK(tree != nullptr) << "No decomposition found.";
      return tree;
    }
    Row cut = {};
    cut[coordinate] = 1;
    Cone below = cone, above = cone;
    CHECK(below.Clip(Negate(cut)) && above.Clip(cut));
    TreePtr b = SolveOrthants(below, coordinate + 1);
    TreePtr a = SolveOrthants(above, coordinate + 1);
    return Join(cut, b, a);
  }

  // Tries to replace the subtrees that are not too large by smaller ones.
  TreePtr Improve(const TreePtr &tree, const Cone &cone) {
    if (tree->kind != Tree::Kind::CUT) return tree;
    if (cone.Pointed() && tree->leaves <= MAX_IMPROVE) {
      TreePtr other = Solve(cone, tree->leaves * 2);
      if (other != nullptr && other->leaves < tree->leaves) return other;
    }
    Cone below = cone, above = cone;
    CHECK(below.Clip(Negate(tree->cut)) && above.Clip(tree->cut));
    TreePtr b = Improve(tree->below, below);
    TreePtr a = Improve(tree->above, above);
    return Join(tree->cut, b, a);
  }

  static TreePtr Join(const Row &cut, TreePtr below, TreePtr above) {
    auto tree = std::make_shared<Tree>();
    tree->kind = Tree::Kind::CUT;
    tree->cut = cut;
    tree->leaves = below->leaves + above->leaves;
    tree->below = std::move(below);
    tree->above = std::move(above);
    return tree;
  }

  // A leaf, if the view serves the whole cone for displacements up to `move`.
  TreePtr MakeLeaf(const PoolView &pv, const Cone &cone) const {
    const Height height = MakeHeight(cone.Rays());
    std::vector<std::vector<BestMotion>> motions;
    for (const Ray &ray : cone.Rays()) {
      motions.push_back(Motions(pv.contacts, ray));
      if (motions.back().empty()) return nullptr;
    }
    // Fast motions need a stable outline, and slow ones may not have the rate.
    // Try several bounds for the drift of the vertices in the picture.
    for (double factor :
           {1.7, 2.5, 4.0, 6.0, 9.0, 14.0, 22.0, 35.0, 60.0, 100.0}) {
      const double drift = 2 * (move + 3) * factor;
      if (drift > pv.margins.stable) break;
      auto leaf = std::make_shared<Tree>();
      leaf->kind = Tree::Kind::LEAF;
      leaf->leaves = 1;
      leaf->view = pv.view;
      for (size_t i = 0; i < motions.size(); i++) {
        std::optional<Motion> motion =
            ServeRay(pv, height, drift, motions[i], cone.Rays()[i]);
        if (!motion.has_value()) break;
        leaf->motions.push_back(motion.value());
      }
      if (leaf->motions.size() == motions.size()) return leaf;
    }
    return nullptr;
  }

 private:
  // Motions for the ray, with different bounds. Small motions have small
  // errors, but also a smaller rate.
  static std::vector<BestMotion> Motions(const Contacts &contacts,
                                         const Ray &ray) {
    const Vec6 y = Normalize(ray);
    std::vector<BestMotion> motions = {FindMotion(contacts, y, MAX_MOTION)};
    if (motions[0].rate < MIN_RATE) return {};
    for (double bound : {30.0, 10.0, 5.0, 2.5, 1.2, 0.6, 0.3}) {
      BestMotion m = FindMotion(contacts, y, bound);
      if (m.rate > 0) motions.push_back(std::move(m));
    }
    return motions;
  }

  // One of the motions, with as few digits as possible.
  std::optional<Motion> ServeRay(const PoolView &pv, const Height &height,
                                 double drift,
                                 const std::vector<BestMotion> &motions,
                                 const Ray &ray) const {
    constexpr int MIN_BITS = 6, MAX_BITS = 16;
    const double len = Length(ray);
    for (int bits = MIN_BITS; bits <= MAX_BITS; bits++) {
      for (const BestMotion &m : motions) {
        std::optional<Motion> motion = RoundMotion(pv.contacts, m, len, bits);
        if (motion.has_value() &&
            MotionWorksFor(cube, pv.view, pv.margins, height, drift, ray,
                           motion.value()))
          return motion;
      }
    }
    return std::nullopt;
  }

  std::optional<PoolView> MakePoolView(const ViewDir &dir) const {
    std::optional<View> view = MakeView(cube, dir);
    if (!view.has_value()) return std::nullopt;
    Contacts contacts(cube, view.value());
    std::vector<Vec6> loads = FindLoads(contacts, view->rim.size());
    if (loads.empty()) return std::nullopt;
    Margins margins = MakeMargins(cube, view.value(), move);
    // Only slow motions are possible if a small drift changes the outline.
    constexpr double MIN_DRIFT = 1.7;
    if (margins.stable < 2 * (move + 3) * MIN_DRIFT) return std::nullopt;
    return PoolView{std::move(view.value()), std::move(contacts),
                    std::move(loads), std::move(margins)};
  }

  // Looks for views in which one motion serves y in the whole cube at a good
  // rate, and adds them to the pool.
  void AddViews(const Vec6 &y);

  // One attempt to decompose the cone: take a view that serves much of it,
  // cut off the parts that it does not serve, and go on with those.
  TreePtr Grow(const Cone &cone);

  struct Carved {
    // The parts cut <= 0, in the order of the cuts.
    std::vector<Row> cuts;
    std::vector<Cone> parts;
    TreePtr leaf;
    double score = 0.0;
  };
  std::optional<Carved> Carve(const PoolView &pv, const Cone &cone,
                              const Vec6 &inner,
                              const std::vector<Vec6> &samples,
                              double max_score);

  const Cube cube;
  // The size of the displacements, in the units of the coordinates.
  const double move;
  ArcFour rc;
  std::vector<PoolView> pool;
  // The number of calls of Grow that are left.
  int budget = 0;
};

// Shrinks the cone by cutting planes until the view serves the rest. When the
// view does not serve the ray y, the dual solution gives a linear form that
// is negative on y and bounds the rate of the view from above everywhere.
std::optional<Search::Carved> Search::Carve(const PoolView &pv,
                                            const Cone &cone,
                                            const Vec6 &inner,
                                            const std::vector<Vec6> &samples,
                                            double max_score) {
  constexpr int MAX_CUTS = 11;
  // Cut a little deeper than necessary.
  constexpr double DEPTHS[] = {0.0015, 0.004, 0.01, 0.02};
  const double depth = DEPTHS[RandTo(&rc, 4)];

  Carved carved;
  Cone rest = cone;
  std::vector<Vec6> left = samples;
  for (;;) {
    double worst_rate = 1e9;
    Vec6 worst = {};
    std::vector<double> weight;
    for (const Ray &ray : rest.Rays()) {
      const Vec6 y = Normalize(ray);
      BestMotion m = FindMotion(pv.contacts, y, MAX_MOTION);
      if (m.rate < worst_rate) {
        worst_rate = m.rate;
        worst = y;
        weight = std::move(m.weight);
      }
    }

    if (worst_rate >= 1.02 * MIN_RATE) {
      if (left.size() < 2) return std::nullopt;
      carved.score -= 0.3 * left.size() / NUM_SAMPLES;
      if (carved.score >= max_score) return std::nullopt;
      carved.leaf = MakeLeaf(pv, rest);
      if (carved.leaf == nullptr) return std::nullopt;
      return carved;
    }
    if (carved.cuts.size() > MAX_CUTS) return std::nullopt;

    // The form on y, moved along `inner` (which is positive on the cone) so
    // that its value at the worst ray is the rate.
    Vec6 form = Load(pv.contacts, weight);
    const double size = std::sqrt(Dot6(form, form));
    const double height = Dot6(inner, worst);
    if (size < 1e-9 || height < 1e-6) return std::nullopt;
    const double shift =
        (worst_rate - Dot6(form, worst)) / height -
        std::max(depth, 2 * (worst_rate + 1e-4) / height);
    Row cut;
    for (int k = 0; k < 6; k++)
      cut[k] = std::lround(CUT_SCALE * (form[k] + shift * inner[k]) /
                           std::max(size, 0.02));
    auto Value = [&cut](const Vec6 &y) {
      double z = 0;
      for (int k = 0; k < 6; k++) z += cut[k] * y[k];
      return z;
    };
    if (Value(worst) >= -1e-9) return std::nullopt;

    Cone part = rest;
    if (!part.Clip(Negate(cut)) || !rest.Clip(cut)) return std::nullopt;
    // Both must have interior points.
    if (part.Rays().size() < 6 || rest.Rays().size() < 6) return std::nullopt;
    const int num_lost = std::erase_if(
        left, [&Value](const Vec6 &y) { return Value(y) <= 0; });
    carved.score += std::sqrt((num_lost + 0.3) / NUM_SAMPLES);
    if (carved.score > max_score + 1) return std::nullopt;
    carved.cuts.push_back(cut);
    carved.parts.push_back(std::move(part));
  }
}

void Search::AddViews(const Vec6 &y) {
  // Start from the best views in the pool.
  std::vector<std::pair<double, ViewDir>> best;
  for (const PoolView &pv : pool)
    if (pv.Rate(y) >= MIN_RATE)
      best.emplace_back(FindMotion(pv.contacts, y, MAX_MOTION).rate,
                        pv.view.dir);
  std::sort(best.begin(), best.end(), std::greater<>());
  constexpr size_t NUM_STARTS = 5;
  if (best.size() > NUM_STARTS) best.resize(NUM_STARTS);

  for (const auto &[start_rate, start] : best) {
    // Random steps, smaller and smaller, as long as the rate grows.
    vec3 w = normalize(
        vec3{(double)start[0], (double)start[1], (double)start[2]});
    double rate = start_rate;
    std::optional<PoolView> found;
    for (double step : {0.1, 0.03, 0.01, 0.003}) {
      for (int i = 0; i < 40; i++) {
        vec3 v = w;
        for (int k = 0; k < 3; k++) v[k] += step * (2 * RandDouble(&rc) - 1);
        v = normalize(v);
        const ViewDir dir = {std::llround(1e4 * v.x), std::llround(1e4 * v.y),
                             std::llround(1e4 * v.z)};
        std::optional<View> view = MakeView(cube, dir);
        if (!view.has_value()) continue;
        const Contacts contacts(cube, view.value());
        const double r = FindMotion(contacts, y, MAX_MOTION).rate;
        if (r <= rate) continue;
        std::optional<PoolView> pv = MakePoolView(dir);
        if (!pv.has_value()) continue;
        rate = r;
        w = v;
        found = std::move(pv);
      }
    }
    if (found.has_value()) pool.push_back(std::move(found.value()));
  }
}

// The hyperplane in the middle between the two rays (of length 1) that are
// farthest apart.
Row Bisector(const std::vector<Vec6> &rays) {
  Vec6 widest = {};
  for (const Vec6 &r : rays) {
    for (const Vec6 &s : rays) {
      Vec6 d;
      for (int k = 0; k < 6; k++) d[k] = r[k] - s[k];
      if (Dot6(d, d) > Dot6(widest, widest)) widest = d;
    }
  }
  widest = Unit6(widest);
  Row cut;
  for (int k = 0; k < 6; k++) cut[k] = std::lround(CUT_SCALE * widest[k]);
  return cut;
}

TreePtr Search::Grow(const Cone &cone) {
  CHECK(cone.Pointed());
  if (budget-- <= 0) return nullptr;
  if (cone.Rays().empty()) return std::make_shared<Tree>();

  std::vector<Vec6> rays;
  for (const Ray &ray : cone.Rays()) rays.push_back(Normalize(ray));
  std::vector<Vec6> samples;
  for (int i = 0; i < NUM_SAMPLES; i++) {
    Vec6 y = {};
    for (int j = 0; j < 6; j++) {
      const Vec6 &ray = rays[RandTo(&rc, rays.size())];
      const double u = RandDoubleNot1(&rc);
      for (int k = 0; k < 6; k++) y[k] += u / (1 - u) * ray[k];
    }
    if (Dot6(y, y) == 0) y = rays[0];
    samples.push_back(Unit6(y));
  }

  // Views that seem to serve everything, and others, by the number of samples
  // they serve.
  std::vector<std::pair<double, const PoolView *>> full, partial;
  for (const PoolView &pv : pool) {
    int num = 0;
    for (int i = 0; i < NUM_SAMPLES; i++) {
      if (pv.Rate(samples[i]) > 1e-3) num++;
      if (i == 40 && num < 2) break;
    }
    if (num == NUM_SAMPLES) {
      double rate = 1e9;
      for (const Vec6 &ray : rays) rate = std::min(rate, pv.Rate(ray));
      if (rate >= MIN_RATE) full.emplace_back(-rate, &pv);
    }
    if (num > 2) partial.emplace_back(-num, &pv);
  }
  auto Less = [](const auto &a, const auto &b) { return a.first < b.first; };
  std::stable_sort(full.begin(), full.end(), Less);
  std::stable_sort(partial.begin(), partial.end(), Less);

  constexpr size_t MAX_FULL = 25;
  for (size_t i = 0; i < full.size() && i < MAX_FULL; i++) {
    const PoolView &pv = *full[i].second;
    TreePtr leaf = MakeLeaf(pv, cone);
    if (leaf != nullptr) return leaf;
  }

  // The sum of the rows is positive in the interior of the cone.
  Vec6 inner = {};
  for (const Row &row : cone.Rows()) {
    Vec6 h;
    for (int k = 0; k < 6; k++) h[k] = row[k];
    h = Unit6(h);
    for (int k = 0; k < 6; k++) inner[k] += h[k];
  }
  inner = Unit6(inner);

  // Compare some views; more if none of them works.
  constexpr size_t ENOUGH = 14, MAX_VIEWS = 80;
  std::optional<Carved> best;
  for (size_t i = 0; i < partial.size() && i < MAX_VIEWS; i++) {
    if (i >= ENOUGH && best.has_value()) break;
    std::optional<Carved> carved =
        Carve(*partial[i].second, cone, inner, samples,
              best.has_value() ? best->score : 1e9);
    if (carved.has_value()) best = std::move(carved);
  }
  if (!best.has_value()) {
    // Look for better views for the middle of the cone, and halve it.
    Vec6 middle = {};
    for (const Vec6 &ray : rays)
      for (int k = 0; k < 6; k++) middle[k] += ray[k];
    AddViews(Unit6(middle));
    const Row cut = Bisector(rays);
    Cone below = cone, above = cone;
    if (!below.Clip(Negate(cut)) || !above.Clip(cut)) return nullptr;
    TreePtr b = Grow(below);
    if (b == nullptr) return nullptr;
    TreePtr a = Grow(above);
    if (a == nullptr) return nullptr;
    return Join(cut, b, a);
  }

  TreePtr tree = best->leaf;
  for (int i = (int)best->cuts.size() - 1; i >= 0; i--) {
    TreePtr part = Grow(best->parts[i]);
    if (part == nullptr) return nullptr;
    tree = Join(best->cuts[i], part, tree);
  }
  return tree;
}

}  // namespace

Certificate Decompose(const Center &center, double move) {
  Search search(center, move);
  Certificate certificate;
  certificate.half = {1, 0, 0, 0, 0, 0};
  // The other half space is not needed: the mirror image of a motion that
  // serves y serves -y.
  Cone half;
  CHECK(half.Clip(certificate.half));
  TreePtr tree = search.SolveOrthants(half, 1);
  for (int i = 0; i < ROUNDS; i++) tree = search.Improve(tree, half);
  certificate.tree = tree;
  return certificate;
}

namespace {

// Base 128, the lowest digit first; the sign is in the lowest bit.
void PutInt(int64_t x, std::vector<uint8_t> *out) {
  uint64_t z = x < 0 ? 2 * (uint64_t)(-(x + 1)) + 1 : 2 * (uint64_t)x;
  while (z >= 128) {
    out->push_back(z % 128 + 128);
    z /= 128;
  }
  out->push_back(z);
}

void PutTree(const Tree &tree, std::vector<uint8_t> *out) {
  switch (tree.kind) {
  case Tree::Kind::EMPTY:
    out->push_back(0);
    return;
  case Tree::Kind::LEAF:
    out->push_back(1);
    for (int64_t x : tree.view.dir) PutInt(x, out);
    for (int h : tree.view.hold) PutInt(h, out);
    PutInt(tree.motions.size(), out);
    for (const Motion &motion : tree.motions) {
      PutInt(motion.k, out);
      PutInt(motion.e, out);
      PutInt(motion.g, out);
      for (int64_t x : motion.w) PutInt(x, out);
    }
    return;
  case Tree::Kind::CUT:
    out->push_back(2);
    for (int64_t x : tree.cut) PutInt(x, out);
    PutTree(*tree.below, out);
    PutTree(*tree.above, out);
    return;
  }
}

}  // namespace

std::vector<uint8_t> Encode(const Certificate &certificate) {
  std::vector<uint8_t> out;
  for (int64_t x : certificate.half) PutInt(x, &out);
  PutTree(*certificate.tree, &out);
  return out;
}

}  // namespace family
