#include "decompose.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <utility>
#include <vector>

#include "arcfour.h"
#include "base/logging.h"
#include "base/stringprintf.h"
#include "cone.h"
#include "family.h"
#include "fit.h"
#include "motion-lp.h"
#include "randutil.h"
#include "rule.h"
#include "yocto-math.h"

namespace family {

namespace {

// Displacements have length 1 and solids diameter 1. A view is tried for a
// ray if the best motion gives at least this speed.
constexpr double MIN_RATE = 8e-4;
// The bound on the motions.
constexpr double MAX_MOTION = 100;
// Random points used to compare rules on a cone.
constexpr int NUM_SAMPLES = 150;
// The size of the integers in the cuts.
constexpr int CUT_SCALE = 1000;
constexpr int MAX_CUTS = 11;
// The number of calls of Grow for one tree. If this is not enough, the cone is
// cut a few times, and then the box is halved.
constexpr int MAX_NODES = 60;
constexpr int CUT_DEPTH = 3;
// Boxes with smaller sides are not halved.
constexpr int MIN_HALF = 4;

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

double Value(const Form &cut, const Vec6 &y) {
  double z = 0;
  for (int k = 0; k < 6; k++) z += cut[k] * y[k];
  return z;
}

// A view comes with its loads: a displacement y opens the view (for the solid
// at the center, with some motion) if and only if all loads are positive on y,
// and their minimum is the best rate. A load is an extreme system of forces on
// the contacts that is in equilibrium.
struct PoolView {
  View view;
  Contacts contacts;
  std::vector<Vec6> loads;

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

ViewDir RoundView(const vec3 &w) {
  constexpr double SCALE = 1e4;
  const vec3 u = normalize(w);
  return {std::llround(SCALE * u.x), std::llround(SCALE * u.y),
          std::llround(SCALE * u.z)};
}

// Views worth trying: near the special views where two of the planes through
// three vertices are seen edge-on, and random ones.
std::set<ViewDir> CandidateViews(const std::array<vec3, 7> &solid,
                                 ArcFour *rc) {
  std::set<ViewDir> dirs;
  auto Add = [&dirs](const vec3 &w) {
    const ViewDir d = RoundView(w);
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
                (b * push) * planes[q]);
    }
  }

  constexpr int NUM_RANDOM = 600;
  for (int i = 0; i < NUM_RANDOM;) {
    vec3 w;
    for (int k = 0; k < 3; k++) w[k] = 2 * RandDouble(rc) - 1;
    const double n = length(w);
    if (n > 1 || n < 0.1) continue;
    Add(w);
    i++;
  }
  return dirs;
}

// The hyperplane in the middle between the two rays (of length 1) that are
// farthest apart.
Form Bisector(const std::vector<Vec6> &rays) {
  Vec6 widest = {};
  for (const Vec6 &r : rays) {
    for (const Vec6 &s : rays) {
      Vec6 d;
      for (int k = 0; k < 6; k++) d[k] = r[k] - s[k];
      if (Dot6(d, d) > Dot6(widest, widest)) widest = d;
    }
  }
  widest = Unit6(widest);
  Form cut;
  for (int k = 0; k < 6; k++) cut[k] = std::lround(CUT_SCALE * widest[k]);
  return cut;
}

TreePtr MakeLeaf(int rule, const Cone &cone) {
  auto leaf = std::make_shared<Tree>();
  leaf->kind = Tree::Kind::LEAF;
  leaf->rule = rule;
  leaf->rays = cone.Rays();
  return leaf;
}

TreePtr MakeCut(const Form &cut, TreePtr below, TreePtr above) {
  auto tree = std::make_shared<Tree>();
  tree->kind = Tree::Kind::CUT;
  tree->cut = cut;
  tree->below = std::move(below);
  tree->above = std::move(above);
  return tree;
}

// Leaves with the same rule.
struct Group {
  Rule rule;
  std::vector<Tree *> leaves;
};

// The search for the solids of one box.
class BoxSearch {
 public:
  explicit BoxSearch(const Box &box)
      : solids(box),
        rc(StringPrintf("box %d %d %d %d %d %d", box.center[0], box.center[1],
                        box.center[2], box.radius[0], box.radius[1],
                        box.radius[2])) {
    for (const ViewDir &dir : CandidateViews(solids.samples[0], &rc))
      if (std::optional<PoolView> pv = MakePoolView(dir))
        pool.push_back(std::move(pv.value()));
  }

  // One attempt to decompose the cone: take a rule that serves much of it, cut
  // off the parts that it does not serve, and call `sub` for those. Null if
  // one of the calls gives null.
  using Sub = std::function<TreePtr(const Cone &)>;
  TreePtr Step(const Cone &cone, const Sub &sub);

  // A tree for the cone, or null if this takes more than max_nodes steps.
  // Random; another try gives another tree.
  TreePtr Grow(const Cone &cone, int max_nodes) {
    int budget = max_nodes;
    const Sub grow = [&](const Cone &part) -> TreePtr {
      if (budget-- <= 0) return nullptr;
      return Step(part, grow);
    };
    return grow(cone);
  }

  // The index of a rule that serves the rays, or -1.
  int FindRule(const std::vector<Ray> &rays) const {
    for (int i = (int)rules.size() - 1; i >= 0; i--)
      if (rules[i].test.Serves(rays)) return i;
    return -1;
  }

  // Looks for new rules that serve two groups.
  void Unite(std::vector<Group> *groups) const;

  std::vector<FittedRule> rules;

 private:
  // How to cut a cone for one rule.
  struct Carved {
    // The parts cut <= 0, in the order of the cuts.
    std::vector<Form> cuts;
    std::vector<Cone> parts;
    // The rest, and the rule that serves it.
    Cone rest;
    int rule = -1;
    // Small is good.
    double score = 0.0;
  };
  struct Task {
    const Cone *cone;
    // Positive on the cone.
    Vec6 inner;
    std::vector<Vec6> samples;
  };

  std::optional<PoolView> MakePoolView(const ViewDir &dir) const;
  // Looks for views in which one motion serves y in the whole box at a good
  // rate, and adds them to the pool.
  void AddViews(const Vec6 &y);
  std::vector<Vec6> RandomPoints(const std::vector<Vec6> &rays);

  // Cuts the cone. False if the cut gives a part without interior points, or
  // if the score is hopeless.
  static bool AddCut(const Form &cut, double max_score, Carved *carved,
                     std::vector<Vec6> *left);
  // Shrinks the cone by cutting planes until the old rule serves the rest.
  std::optional<Carved> CarveOld(int rule, const Task &task, double max_score);
  // Shrinks the cone by cutting planes until the view has a rule for the
  // rest. This makes the new rule.
  std::optional<Carved> CarveNew(const PoolView &pv, const Task &task,
                                 double max_score);

  const Solids solids;
  ArcFour rc;
  std::vector<PoolView> pool;
};

std::optional<PoolView> BoxSearch::MakePoolView(const ViewDir &dir) const {
  std::optional<View> view = MakeView(solids, dir);
  if (!view.has_value()) return std::nullopt;

  // Only slow motions are possible if a small drift changes the outline.
  constexpr double MIN_DRIFT = 3.4 * MOVE;
  const vec3 w = normalize(vec3{(double)dir[0], (double)dir[1],
                                (double)dir[2]});
  for (const Side &side : Lefts(view->outline)) {
    for (const std::array<vec3, 7> &solid : solids.samples) {
      const vec3 a = solid[side.a];
      const double area = dot(cross(w, solid[side.b] - a), solid[side.c] - a);
      if (area * DIAMETER / 4 < MIN_DRIFT) return std::nullopt;
    }
  }

  Contacts contacts(solids, view.value());
  std::vector<Vec6> loads = FindLoads(contacts, view->rim.size());
  if (loads.empty()) return std::nullopt;
  return PoolView{std::move(view.value()), std::move(contacts),
                  std::move(loads)};
}

void BoxSearch::AddViews(const Vec6 &y) {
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
        const ViewDir dir = RoundView(v);
        std::optional<View> view = MakeView(solids, dir);
        if (!view.has_value()) continue;
        const Contacts contacts(solids, view.value());
        const double r = FindMotion(contacts, y, MAX_MOTION).rate;
        if (r <= rate) continue;
        std::optional<PoolView> pv = MakePoolView(dir);
        if (!pv.has_value()) continue;
        rate = r;
        w = normalize(v);
        found = std::move(pv);
      }
    }
    if (found.has_value()) pool.push_back(std::move(found.value()));
  }
}

std::vector<Vec6> BoxSearch::RandomPoints(const std::vector<Vec6> &rays) {
  std::vector<Vec6> out;
  for (int i = 0; i < NUM_SAMPLES; i++) {
    Vec6 y = {};
    for (int j = 0; j < 6; j++) {
      const Vec6 &ray = rays[RandTo(&rc, rays.size())];
      const double u = RandDoubleNot1(&rc);
      for (int k = 0; k < 6; k++) y[k] += u / (1 - u) * ray[k];
    }
    out.push_back(Dot6(y, y) == 0 ? rays[0] : Unit6(y));
  }
  return out;
}

bool BoxSearch::AddCut(const Form &cut, double max_score, Carved *carved,
                       std::vector<Vec6> *left) {
  if (carved->cuts.size() == MAX_CUTS) return false;
  Cone part = carved->rest;
  if (!part.Clip(Negate(cut)) || !carved->rest.Clip(cut)) return false;
  if (part.Rays().size() < 6 || carved->rest.Rays().size() < 6) return false;
  const int lost = std::erase_if(
      *left, [&cut](const Vec6 &y) { return Value(cut, y) <= 0; });
  if (left->size() < 2) return false;
  // More parts are worse, and large ones too.
  carved->score += std::sqrt((lost + 0.3) / NUM_SAMPLES);
  carved->cuts.push_back(cut);
  carved->parts.push_back(std::move(part));
  return carved->score - 0.3 * left->size() / NUM_SAMPLES < max_score;
}

std::optional<BoxSearch::Carved> BoxSearch::CarveOld(int rule,
                                                     const Task &task,
                                                     double max_score) {
  const RuleTest &test = rules[rule].test;
  Carved carved = {.rest = *task.cone, .rule = rule};
  std::vector<Vec6> left = task.samples;
  // |y|_1 <= ratio inner . y on the cone.
  double ratio = 0;
  for (const Ray &ray : task.cone->Rays()) {
    const Vec6 y = Normalize(ray);
    ratio = std::max(ratio, L1(y) / Dot6(task.inner, y));
  }
  while (!test.Serves(carved.rest.Rays())) {
    double least = 1e9;
    Vec6 worst = {};
    for (const Ray &ray : carved.rest.Rays()) {
      const Vec6 y = Normalize(ray);
      const double rate = test.Rate(y);
      if (rate < least) {
        least = rate;
        worst = y;
      }
    }
    const auto [form, loss] = test.WorstForm(worst);
    const double size = std::sqrt(Dot6(form, form));
    const double shift = loss * ratio * 1.05 + 1.5 / CUT_SCALE * size;
    Form cut;
    for (int k = 0; k < 6; k++)
      cut[k] =
        std::lround(CUT_SCALE * (form[k] - shift * task.inner[k]) / size);
    if (!AddCut(cut, max_score, &carved, &left)) return std::nullopt;
  }
  carved.score -= 0.3 * left.size() / NUM_SAMPLES;
  return carved;
}

std::optional<BoxSearch::Carved> BoxSearch::CarveNew(const PoolView &pv,
                                                     const Task &task,
                                                     double max_score) {
  // Cut a little deeper than necessary.
  constexpr double DEPTHS[] = {0.0015, 0.004, 0.01, 0.02};
  const double depth = DEPTHS[RandTo(&rc, 4)];

  Carved carved = {.rest = *task.cone};
  std::vector<Vec6> left = task.samples;
  for (;;) {
    double worst_rate = 1e9;
    Vec6 worst = {};
    std::vector<double> weight;
    for (const Ray &ray : carved.rest.Rays()) {
      const Vec6 y = Normalize(ray);
      BestMotion m = FindMotion(pv.contacts, y, MAX_MOTION);
      if (m.rate < worst_rate) {
        worst_rate = m.rate;
        worst = y;
        weight = std::move(m.weight);
      }
    }
    if (worst_rate >= 1.02 * MIN_RATE) break;

    // The dual solution gives a linear form that is negative on `worst` and
    // bounds the rate of the view from above everywhere. We move it along
    // `inner`, so that its value at `worst` is the rate.
    const Vec6 form = Load(pv.contacts, weight);
    const double size = std::sqrt(Dot6(form, form));
    const double height = Dot6(task.inner, worst);
    if (size < 1e-9 || height < 1e-6) return std::nullopt;
    const double shift =
      (worst_rate - Dot6(form, worst)) / height -
      std::max(depth, 2 * (worst_rate + 1e-4) / height);
    Form cut;
    for (int k = 0; k < 6; k++)
      cut[k] = std::lround(CUT_SCALE * (form[k] + shift * task.inner[k]) /
                           std::max(size, 0.02));
    if (Value(cut, worst) >= -1e-9) return std::nullopt;
    if (!AddCut(cut, max_score, &carved, &left)) return std::nullopt;
  }

  carved.score -= 0.3 * left.size() / NUM_SAMPLES;
  if (carved.score >= max_score) return std::nullopt;
  std::optional<FittedRule> rule =
    FitRule(solids, pv.view, pv.contacts, carved.rest.Rays());
  if (!rule.has_value()) return std::nullopt;
  carved.rule = rules.size();
  rules.push_back(std::move(rule.value()));
  return carved;
}

TreePtr BoxSearch::Step(const Cone &cone, const Sub &sub) {
  CHECK(cone.Pointed());
  if (const int old = FindRule(cone.Rays()); old >= 0)
    return MakeLeaf(old, cone);

  std::vector<Vec6> rays;
  for (const Ray &ray : cone.Rays()) rays.push_back(Normalize(ray));
  Task task = {.cone = &cone, .inner = {}, .samples = RandomPoints(rays)};
  // The sum of the walls is positive in the interior of the cone.
  for (const Form &wall : cone.Walls()) {
    Vec6 h;
    for (int k = 0; k < 6; k++) h[k] = wall[k];
    h = Unit6(h);
    for (int k = 0; k < 6; k++) task.inner[k] += h[k];
  }
  task.inner = Unit6(task.inner);

  // The number of samples that satisfy the condition; 0 if it is small.
  auto Count = [&task](int least, const auto &condition) {
    constexpr int FIRST = 40;
    int num = 0;
    for (int i = 0; i < NUM_SAMPLES; i++) {
      if (condition(task.samples[i])) num++;
      if (i == FIRST && num < least) return 0;
    }
    return num;
  };
  auto Less = [](const auto &a, const auto &b) { return a.first < b.first; };

  // Views that seem to serve everything, and others.
  std::vector<std::pair<double, const PoolView *>> full, partial;
  for (const PoolView &pv : pool) {
    const int num =
      Count(2, [&pv](const Vec6 &y) { return pv.Rate(y) > 1e-3; });
    if (num == NUM_SAMPLES) {
      double rate = 1e9;
      for (const Vec6 &ray : rays) rate = std::min(rate, pv.Rate(ray));
      if (rate >= MIN_RATE) full.emplace_back(-rate, &pv);
    }
    if (num > 2) partial.emplace_back(-num, &pv);
  }
  std::stable_sort(full.begin(), full.end(), Less);
  std::stable_sort(partial.begin(), partial.end(), Less);

  constexpr size_t MAX_FULL = 6, MAX_PARTIAL = 80, MAX_OLD = 8;
  for (size_t i = 0; i < full.size() && i < MAX_FULL; i++) {
    const PoolView &pv = *full[i].second;
    if (auto rule = FitRule(solids, pv.view, pv.contacts, cone.Rays())) {
      rules.push_back(std::move(rule.value()));
      return MakeLeaf((int)rules.size() - 1, cone);
    }
  }

  // Compare some old rules, and some views.
  std::vector<std::pair<int, int>> old;
  for (int i = 0; i < (int)rules.size(); i++) {
    const RuleTest &test = rules[i].test;
    const int num =
      Count(4, [&test](const Vec6 &y) { return test.Rate(y) > 0; });
    if (num > 8) old.emplace_back(-num, i);
  }
  std::stable_sort(old.begin(), old.end(), Less);
  std::optional<Carved> best;
  double max_score = 1e9;
  for (size_t i = 0; i < old.size() && i < MAX_OLD; i++) {
    if (auto carved = CarveOld(old[i].second, task, max_score)) {
      max_score = carved->score;
      best = std::move(carved);
    }
  }
  // A new rule must be better than an old one.
  constexpr double NEW_COST = 0.2;
  if (best.has_value()) max_score -= NEW_COST;
  for (size_t i = 0; i < partial.size() && i < MAX_PARTIAL; i++) {
    if (auto carved = CarveNew(*partial[i].second, task, max_score)) {
      max_score = carved->score;
      best = std::move(carved);
    }
  }

  if (!best.has_value()) {
    // Look for better views for the middle of the cone, and halve it.
    Vec6 middle = {};
    for (const Vec6 &ray : rays)
      for (int k = 0; k < 6; k++) middle[k] += ray[k];
    AddViews(Unit6(middle));
    const Form cut = Bisector(rays);
    Cone below = cone, above = cone;
    if (!below.Clip(Negate(cut)) || !above.Clip(cut)) return nullptr;
    TreePtr b = sub(below);
    if (b == nullptr) return nullptr;
    TreePtr a = sub(above);
    if (a == nullptr) return nullptr;
    return MakeCut(cut, std::move(b), std::move(a));
  }

  TreePtr tree = MakeLeaf(best->rule, best->rest);
  for (int i = (int)best->cuts.size() - 1; i >= 0; i--) {
    TreePtr part = sub(best->parts[i]);
    if (part == nullptr) return nullptr;
    tree = MakeCut(best->cuts[i], std::move(part), std::move(tree));
  }
  return tree;
}

void BoxSearch::Unite(std::vector<Group> *groups) const {
  struct Part {
    PoolView view;
    std::set<Ray> rays;
  };
  std::vector<Part> parts;
  for (const Group &group : *groups) {
    std::optional<PoolView> view = MakePoolView(group.rule.dir);
    CHECK(view.has_value());
    Part part = {.view = std::move(view.value())};
    for (const Tree *leaf : group.leaves)
      part.rays.insert(leaf->rays.begin(), leaf->rays.end());
    parts.push_back(std::move(part));
  }
  auto Hopeful = [](const PoolView &view, const std::set<Ray> &rays) {
    for (const Ray &ray : rays)
      if (view.Rate(Normalize(ray)) < MIN_RATE) return false;
    return true;
  };

  // The small groups are at the end.
  for (int i = (int)groups->size() - 1; i > 0; i--) {
    for (int j = i - 1; j >= 0; j--) {
      std::set<Ray> all = parts[i].rays;
      all.insert(parts[j].rays.begin(), parts[j].rays.end());
      const std::vector<Ray> rays(all.begin(), all.end());
      std::optional<FittedRule> rule;
      int from = -1;
      for (int k : {j, i}) {
        const PoolView &pv = parts[k].view;
        if (rule.has_value() || !Hopeful(pv, all)) continue;
        rule = FitRule(solids, pv.view, pv.contacts, rays);
        from = k;
      }
      if (!rule.has_value()) continue;
      if (from == i) parts[j].view = parts[i].view;
      parts[j].rays = std::move(all);
      std::vector<Tree *> &leaves = (*groups)[j].leaves;
      (*groups)[j].rule = rule->rule;
      leaves.insert(leaves.end(), (*groups)[i].leaves.begin(),
                    (*groups)[i].leaves.end());
      groups->erase(groups->begin() + i);
      parts.erase(parts.begin() + i);
      break;
    }
  }
}

class Decomposer {
 public:
  Certificate Decompose(const Box &box) {
    constexpr int ROUNDS = 4;
    Certificate out = {.box = box};
    std::vector<Cone> cones;
    for (int s = 0; s < 32; s++) {
      Cone cone;
      for (int k = 0; k < 6; k++) {
        Form wall = {};
        wall[k] = k == 0 || (s >> (k - 1) & 1) ? 1 : -1;
        CHECK(cone.Clip(wall));
      }
      out.trees.push_back(Merge(box, Solve(box, cone, 0), cone));
      cones.push_back(cone);
    }
    for (int round = 0; round < ROUNDS; round++)
      for (int s = 0; s < 32; s++)
        out.trees[s] =
          Improve(box, Merge(box, out.trees[s], cones[s]), cones[s]);

    std::vector<TreePtr *> trees;
    for (TreePtr &tree : out.trees) trees.push_back(&tree);
    out.rules = ChooseRules(box, trees);
    return out;
  }

 private:
  BoxSearch &Get(const Box &box) {
    std::unique_ptr<BoxSearch> &search = searches[box];
    if (search == nullptr) search = std::make_unique<BoxSearch>(box);
    return *search;
  }

  // A tree whose leaves have the indices of the rules in the search of their
  // box.
  TreePtr Solve(const Box &box, const Cone &cone, int depth) {
    constexpr int MAX_DEPTH = 60;
    CHECK(depth < MAX_DEPTH) << "No decomposition found.";
    if (!MeetsCubes(box)) return std::make_shared<Tree>();
    BoxSearch &search = Get(box);
    if (TreePtr tree = search.Grow(cone, MAX_NODES)) return tree;

    const auto &h = box.radius;
    if (depth < CUT_DEPTH || std::max({h[0], h[1], h[2]}) <= MIN_HALF) {
      TreePtr tree = search.Step(cone, [&](const Cone &part) {
        return Solve(box, part, depth + 1);
      });
      CHECK(tree != nullptr) << "Too large numbers.";
      return tree;
    }

    // The parameters in the order of their effect on the solid.
    constexpr double EFFECT[3] = {1.0, 0.8, 0.9};
    auto tree = std::make_shared<Tree>();
    tree->kind = Tree::Kind::HALVES;
    for (int k = 1; k < 3; k++)
      if (EFFECT[k] * h[k] > EFFECT[tree->axis] * h[tree->axis])
        tree->axis = k;
    const auto [lower, upper] = Halves(box, tree->axis);
    tree->below = Solve(lower, cone, CUT_DEPTH - 1);
    tree->above = Solve(upper, cone, CUT_DEPTH - 1);
    return tree;
  }

  // Replaces subtrees by leaves where one rule serves all.
  TreePtr Merge(const Box &box, const TreePtr &tree, const Cone &cone) {
    switch (tree->kind) {
    case Tree::Kind::CUT: {
      if (const int rule = Get(box).FindRule(cone.Rays()); rule >= 0)
        return MakeLeaf(rule, cone);
      Cone below = cone, above = cone;
      CHECK(below.Clip(Negate(tree->cut)) && above.Clip(tree->cut));
      TreePtr b = Merge(box, tree->below, below);
      return MakeCut(tree->cut, std::move(b), Merge(box, tree->above, above));
    }
    case Tree::Kind::HALVES: {
      auto out = std::make_shared<Tree>(*tree);
      const auto [lower, upper] = Halves(box, tree->axis);
      out->below = Merge(lower, tree->below, cone);
      out->above = Merge(upper, tree->above, cone);
      return out;
    }
    default: return tree;
    }
  }

  // Tries to replace the subtrees that are not too large by smaller ones.
  TreePtr Improve(const Box &box, const TreePtr &tree, const Cone &cone) {
    constexpr int MAX_LEAVES = 12;
    switch (tree->kind) {
    case Tree::Kind::CUT: {
      const int num = NumLeaves(tree);
      if (num <= MAX_LEAVES) {
        TreePtr other = Get(box).Grow(cone, 2 * num);
        if (other != nullptr) other = Merge(box, other, cone);
        if (other != nullptr && NumLeaves(other) < num) return other;
      }
      Cone below = cone, above = cone;
      CHECK(below.Clip(Negate(tree->cut)) && above.Clip(tree->cut));
      TreePtr b = Improve(box, tree->below, below);
      return MakeCut(tree->cut, std::move(b),
                     Improve(box, tree->above, above));
    }
    case Tree::Kind::HALVES: {
      auto out = std::make_shared<Tree>(*tree);
      const auto [lower, upper] = Halves(box, tree->axis);
      out->below = Improve(lower, tree->below, cone);
      out->above = Improve(upper, tree->above, cone);
      return out;
    }
    default: return tree;
    }
  }

  // Chooses few rules that serve all leaves of the trees that are for this
  // box, and changes the indices in the trees. Does the same for the halves.
  std::vector<Rule> ChooseRules(const Box &box,
                                const std::vector<TreePtr *> &trees) {
    std::vector<Tree *> leaves;
    std::function<void(TreePtr *)> Visit = [&](TreePtr *tree) {
      auto copy = std::make_shared<Tree>(**tree);
      *tree = copy;
      switch (copy->kind) {
      case Tree::Kind::OUTSIDE: break;
      case Tree::Kind::LEAF: leaves.push_back(copy.get()); break;
      case Tree::Kind::CUT:
        Visit(&copy->below);
        Visit(&copy->above);
        break;
      case Tree::Kind::HALVES: {
        const auto [lower, upper] = Halves(box, copy->axis);
        copy->below_rules = std::make_shared<std::vector<Rule>>(
            ChooseRules(lower, {&copy->below}));
        copy->above_rules = std::make_shared<std::vector<Rule>>(
            ChooseRules(upper, {&copy->above}));
        break;
      }
      }
    };
    for (TreePtr *tree : trees) Visit(tree);
    if (leaves.empty()) return {};

    // Greedy: always the rule that serves most of the rest.
    const std::vector<FittedRule> &rules = Get(box).rules;
    std::vector<std::vector<int>> served(rules.size());
    for (size_t i = 0; i < rules.size(); i++)
      for (size_t k = 0; k < leaves.size(); k++)
        if (rules[i].test.Serves(leaves[k]->rays)) served[i].push_back(k);
    std::vector<Group> groups;
    std::vector<bool> done(leaves.size(), false);
    for (;;) {
      int best = -1;
      size_t most = 0;
      for (size_t i = 0; i < rules.size(); i++) {
        std::erase_if(served[i], [&done](int k) { return done[k]; });
        if (served[i].size() > most) {
          best = i;
          most = served[i].size();
        }
      }
      if (best < 0) break;
      Group group = {.rule = rules[best].rule};
      for (int k : served[best]) {
        done[k] = true;
        group.leaves.push_back(leaves[k]);
      }
      groups.push_back(std::move(group));
    }
    for (const bool d : done) CHECK(d);

    Get(box).Unite(&groups);
    std::vector<Rule> out;
    for (const Group &group : groups) {
      for (Tree *leaf : group.leaves) leaf->rule = out.size();
      out.push_back(group.rule);
    }
    return out;
  }

  std::map<Box, std::unique_ptr<BoxSearch>> searches;
};

}  // namespace

Certificate Decompose(const Box &box) {
  return Decomposer().Decompose(box);
}

int NumLeaves(const TreePtr &tree) {
  switch (tree->kind) {
  case Tree::Kind::OUTSIDE: return 0;
  case Tree::Kind::LEAF: return 1;
  default: return NumLeaves(tree->below) + NumLeaves(tree->above);
  }
}

}  // namespace family
