#include "solve5d.h"

#include <algorithm>
#include <cmath>

#include "base/logging.h"
#include "bignum/big.h"
#include "bignum/big-overloads.h"
#include "solid.h"
#include "model.h"

// A solid.h that defines SOLID_STRICT_LEAVES asks for certificate leaves with a positive slack (Lean's Box.ValidBy 0).
// They also exclude the fits with contact.
#ifdef SOLID_STRICT_LEAVES
static constexpr bool kStrictLeaves = true;
#else
static constexpr bool kStrictLeaves = false;
#endif

namespace solve5d {

// Sine of the angle between the direction u and the nearest face plane. (Edge directions lie in two of these planes.)
static double RimChangeDistance(const geom5d::vec3 &u) {
  static const std::vector<geom5d::vec3> normals = [] {
    std::vector<geom5d::vec3> out;
    for (int i = 0; i < NUM_VERTICES; i++) for (int j = 0; j < i; j++) for (int k = 0; k < j; k++) {
      geom5d::vec3 n = yocto::cross(Vertex(j) - Vertex(i), Vertex(k) - Vertex(i));
      const double len = yocto::length(n);
      if (len < 1e-9) continue;
      n = n / len;
      double lo = 0, hi = 0;
      for (int l = 0; l < NUM_VERTICES; l++) { const double d = yocto::dot(n, Vertex(l) - Vertex(i)); lo = std::min(lo, d); hi = std::max(hi, d); }
      if (lo < -1e-9 && hi > 1e-9) continue;
      bool old = false;
      for (const auto &m : out) old = old || std::abs(yocto::dot(m, n)) > 1 - 1e-12;
      if (!old) out.push_back(n);
    }
    return out;
  }();
  double best = 1;
  for (const auto &m : normals) best = std::min(best, std::abs(yocto::dot(m, u)) / yocto::length(u));
  return best;
}

namespace {
// The double-precision screen of exact5d::TribCapLeafValid (same
// constraints, at the triangle corners and the box corners).
bool TribCapScreen(const exact5d::TribCap &cap, const geom5d::TriangleD &td, const geom5d::BoxD &b) {
  double fr[6][3];
  for (int f = 0; f < 6; f++)
    for (int a = 0; a < 3; a++) fr[f][a] = exact5d::TDouble(cap.frame[f][a]);
  auto dot = [](const double *u, const double *v) { return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]; };
  const double mu0 = cap.mu0.ToDouble(), R = cap.R.ToDouble(), t0 = cap.t0.ToDouble(), s0 = cap.s0.ToDouble();
  for (int m = 0; m < 8; m++) {
    double w[3];
    for (int a = 0; a < 3; a++) w[a] = b.center[a] + ((m >> a) & 1 ? b.radius[a] : -b.radius[a]);
    double wf[3];
    for (int f = 0; f < 3; f++) wf[f] = dot(w, fr[3 + f]) / dot(fr[3 + f], fr[3 + f]);
    if (cap.kind == 0) {
      for (int f = 0; f < 3; f++) if (std::abs(wf[f]) > R * mu0) return false;
    }
    for (int k = 0; k < 3; k++) {
      const double P[3] = {td.corners[k][0], td.corners[k][1], td.corners[k][2]};
      const double a = dot(P, fr[0]) / dot(fr[0], fr[0]);
      const double c1 = dot(P, fr[1]) / dot(fr[1], fr[1]), c2 = dot(P, fr[2]) / dot(fr[2], fr[2]);
      if (!(a > 0)) return false;
      if (cap.kind == 0) {
        if (std::abs(c1) > mu0 * a || std::abs(c2) > mu0 * a) return false;
      } else {
        const double mm = -c1;
        if (mm < 0 || mm > mu0 * a || std::abs(c2) > t0 * mm) return false;
        if (std::abs(wf[0] * a - s0 * mm) > t0 * mm) return false;
        if (std::abs(wf[1] * a) > t0 * mm || std::abs(wf[2] * a) > t0 * mm) return false;
      }
    }
  }
  return true;
}
}  // namespace

// The lookahead and peel splits only cut axes at least this fraction of the
// widest half-width.
static constexpr double kMinAspect = 0.25;

void Stats::Add(const Stats &o) {
  nodes += o.nodes;
  ce += o.ce;
  mx += o.mx;
  tu += o.tu;
  pr += o.pr;
  pf += o.pf;
  df += o.df;
  exact_rejects += o.exact_rejects;
  max_pool_triples = std::max(max_pool_triples, o.max_pool_triples);
  worst_margin = std::min(worst_margin, o.worst_margin);
}

Node RootNode(const tubeatlas5d::TubeAtlas &atlas, const Job &job) {
  CHECK(job.chart >= 0 && job.chart <= solid::kMaxChart);
  return Node{.path = "", .tri = atlas.Triangle(job.t), .box = geom5d::RootBox(job.chart)};
}

std::vector<Node> Children(const Node &node, const Split &split) {
  Split s = split;
  s.path = node.path;
  const auto paths = rows5d::ChildPaths(s);
  std::vector<Node> out;
  for (int k = 0; k < (int)paths.size(); k++) {
    Node c{.path = paths[k], .tri = node.tri, .box = node.box};
    if (s.view) {
      c.tri = geom5d::SplitTriangle(node.tri, k);
    } else if (s.eighths == 4) {
      c.box = k == 0 ? geom5d::LowerHalf(node.box, s.axis) : geom5d::UpperHalf(node.box, s.axis);
    } else {
      c.box = k == 0 ? geom5d::LowerAt(node.box, s.axis, s.eighths)
                     : geom5d::UpperAt(node.box, s.axis, s.eighths);
    }
    out.push_back(std::move(c));
  }
  return out;
}

std::optional<rows5d::Leaf> Solver::TryPrune(const Node &node) const {
  const exact5d::Interval5 iv = geom5d::ToInterval(node.box);
  if (exact5d::OutsideCayleyBall(iv)) return rows5d::RadiusPruneLeaf{};
  // Fundamental prune (fivefold symmetry; Septopert Classic has none: its C3 cell
  // prune below replaces it).
  if (solid::kFivefold) {
    for (int dir : {1, -1}) {
      if (exact5d::FundamentalPruneValid(iv, job_.chart, dir)) return rows5d::FundamentalPruneLeaf{dir};
    }
  }
  // Icosahedral prune (Septopert Classic's C3 cell prune): a symmetry neighbor
  // (a rotation c_k of C3) that increases trace over the whole box.
  // The exact lower bound is at most the value at the center, so only try
  // neighbors whose advantage there (in double) is clearly positive.
  {
    const geom5d::BoxD b = geom5d::ToDouble(node.box);
    const geom5d::mat3 r = geom5d::RelativeRotation(job_.chart, b.center);
    const MatrixTable &T = solid::kSymmetryNeighbors;
    for (int n = 0; n < T.size; n++) {
      double adv = 0;
      for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
          const double g = (double)T.num[n][3 * j + i] / T.denom;
          adv += r[j][i] * (g - (i == j ? 1.0 : 0.0));  // yocto: r[col][row]
        }
      }
      if (adv > 1e-9 && exact5d::IcoPruneValid(iv, job_.chart, n)) return rows5d::IcoPruneLeaf{n};
    }
  }
  // Half-turn prune (Septopert Classic's mirror prune): some g (Q_g) with
  // trace(H_u R g) > trace(R) over the whole box and view triangle. Screen in double at the box center and
  // the triangle's centroid; try the best few exactly.
  if (opt_.half_turn_prune) {
    const geom5d::BoxD b = geom5d::ToDouble(node.box);
    const geom5d::mat3 r = geom5d::RelativeRotation(job_.chart, b.center);
    const geom5d::TriangleD td = geom5d::ToDouble(node.tri);
    const geom5d::vec3 u = yocto::normalize(td.corners[0] + td.corners[1] + td.corners[2]);
    double tr = 0;
    for (int i = 0; i < 3; i++) tr += r[i][i];
    std::vector<std::pair<double, int>> cand;
    const MatrixTable &G = solid::kHalfTurnGroup;
    for (int g = 0; g < G.size; g++) {
      // M = R G (yocto: r[col][row]); trace(H_u M) = 2 u.M u - trace M.
      double m[3][3];
      for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
          m[i][j] = 0;
          for (int k = 0; k < 3; k++) m[i][j] += r[k][i] * (double)G.num[g][3 * k + j] / G.denom;
        }
      }
      double umu = 0, trm = 0;
      for (int i = 0; i < 3; i++) {
        trm += m[i][i];
        for (int j = 0; j < 3; j++) umu += u[i] * m[i][j] * u[j];
      }
      const double adv = 2 * umu - trm - tr;
      if (adv > 1e-9) cand.push_back({adv, g});
    }
    std::sort(cand.rbegin(), cand.rend());
    for (size_t k = 0; k < cand.size() && k < 3; k++) {
      if (exact5d::HalfTurnPruneValid(iv, node.tri, job_.chart, cand[k].second))
        return rows5d::HalfTurnPruneLeaf{cand[k].second};
    }
  }
  // Cap leaves: the whole box is in a certified cap domain (chart 0).
  if (job_.chart == 0 && !opt_.caps.empty()) {
    const geom5d::TriangleD td = geom5d::ToDouble(node.tri);
    const geom5d::BoxD b = geom5d::ToDouble(node.box);
    double wmax2 = 0;
    for (int m = 0; m < 8; m++) {
      double n2 = 0;
      for (int a = 0; a < 3; a++) {
        const double c = b.center[a] + ((m >> a) & 1 ? b.radius[a] : -b.radius[a]);
        n2 += c * c;
      }
      wmax2 = std::max(wmax2, n2);
    }
    for (size_t ci = 0; ci < opt_.caps.size(); ci++) {
      const auto &cap = opt_.caps[ci];
      if (wmax2 > cap.wmax * cap.wmax * (1 - 1e-9)) continue;
      bool in = true;
      for (int k = 0; k < 3 && in; k++) {
        const auto &P = td.corners[k];
        const double px = P[0] * cap.x[0] + P[1] * cap.x[1] + P[2] * cap.x[2];
        const double p1 = P[0] * cap.e1[0] + P[1] * cap.e1[1] + P[2] * cap.e1[2];
        const double p2 = P[0] * cap.e2[0] + P[1] * cap.e2[1] + P[2] * cap.e2[2];
        in = px > 0 && std::abs(p1) <= cap.mu0 * px * (1 - 1e-9) && std::abs(p2) <= cap.mu0 * px * (1 - 1e-9);
      }
      if (in && exact5d::CapLeafValid(iv, node.tri, job_.chart, cap.exact)) return rows5d::CapLeaf{(int)ci};
    }
  }
  if (job_.chart == 0 && !opt_.trib_caps.empty()) {
    const geom5d::TriangleD td = geom5d::ToDouble(node.tri);
    const geom5d::BoxD b = geom5d::ToDouble(node.box);
    for (size_t ci = 0; ci < opt_.trib_caps.size(); ci++) {
      if (!TribCapScreen(opt_.trib_caps[ci], td, b)) continue;
      if (exact5d::TribCapLeafValid(iv, node.tri, job_.chart, opt_.trib_caps[ci]))
        return rows5d::CapLeaf{(int)(opt_.caps.size() + ci)};
    }
  }
  if (job_.chart == 0 && !opt_.piece_caps.empty()) {
    for (size_t ci = 0; ci < opt_.piece_caps.size(); ci++) {
      if (exact5d::PieceCapLeafValid(iv, node.tri, job_.chart, opt_.piece_caps[ci]))
        return rows5d::CapLeaf{(int)(opt_.caps.size() + opt_.trib_caps.size() + ci)};
    }
  }
  // Tie leaves: the box lies within the tie tube about H_u H_x (deltoidal
  // hexecontahedron). Screen trace(H_u R H_x) at the center first.
  if (opt_.ties != nullptr) {
    const geom5d::BoxD b = geom5d::ToDouble(node.box);
    const geom5d::mat3 r = geom5d::RelativeRotation(job_.chart, b.center);
    const geom5d::TriangleD td = geom5d::ToDouble(node.tri);
    const geom5d::vec3 u = yocto::normalize(td.corners[0] + td.corners[1] + td.corners[2]);
    const std::string vp = rows5d::ViewPath(node.path);
    const MatrixTable &H = solid::kTieHalfTurns;
    for (int n = 0; n < opt_.ties->NumNormals(); n++) {
      const BigRat rho = opt_.ties->Radius(n, job_.t, vp);
      if (!(rho > BigRat(0))) continue;
      const double rd = rho.ToDouble(), tau = (3 - rd * rd) / (1 + rd * rd);
      // trace(H_u M) = 2 u.M u - trace M, M = R H.
      double m[3][3];
      for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
          m[i][j] = 0;
          for (int k = 0; k < 3; k++) m[i][j] += r[k][i] * (double)H.num[n][3 * k + j] / H.denom;
        }
      double umu = 0, trm = 0;
      for (int i = 0; i < 3; i++) {
        trm += m[i][i];
        for (int j = 0; j < 3; j++) umu += u[i] * m[i][j] * u[j];
      }
      if (2 * umu - trm > tau && exact5d::TieLeafValid(iv, node.tri, job_.chart, n, rho))
        return rows5d::TieLeaf{n, rho};
    }
  }
  if (job_.chart == 0) {
    const auto reached = atlas_->Walk(job_.t, rows5d::ViewPath(node.path));
    if (exact5d::IdentityTubeValid(iv, reached.r_lower)) return rows5d::TubeLeaf{reached.r_lower};
  }
  return std::nullopt;
}

const contacts5d::ContactPool &Solver::Pool(const Node &node) {
  const std::string view = rows5d::ViewPath(node.path);
  for (size_t i = 0; i < pools_.size(); i++) {
    if (pools_[i].first == view) {
      // Move to the front (most recently used).
      std::rotate(pools_.begin(), pools_.begin() + i, pools_.begin() + i + 1);
      return *pools_.front().second;
    }
  }
  contacts5d::PoolParams params;
  params.cone_samples = opt_.cone_samples;
  auto pool = std::make_unique<contacts5d::ContactPool>(
      contacts5d::BuildContactPool(geom5d::ToDouble(node.tri), params));
  stats_.max_pool_triples = std::max<int64_t>(stats_.max_pool_triples, pool->triples.size());
  pools_.insert(pools_.begin(), {view, std::move(pool)});
  if (pools_.size() > kMaxCachedPools) pools_.pop_back();
  return *pools_.front().second;
}

std::optional<rows5d::Leaf> Solver::TryLeaf(const Node &node) {
  if (auto p = TryPrune(node)) return p;
  // A box containing the origin of chart 0 contains the identity, which no
  // certificate can rule out; only the tube (or splitting) can.
  const geom5d::BoxD bd = geom5d::ToDouble(node.box);
  if (job_.chart == 0 && geom5d::ContainsOrigin(bd)) return std::nullopt;
  const contacts5d::ContactPool &pool = Pool(node);
  if (pool.triples.empty()) return std::nullopt;
  const geom5d::TriangleD td = geom5d::ToDouble(node.tri);
  cert5d::Single s = cert5d::BestSingle(pool, td, bd, job_.chart, opt_.max_full);
  for (int full = opt_.max_full * 4; !(s.margin > 0) && full <= opt_.max_full_retry &&
                                     full / 4 < (int)pool.triples.size();
       full *= 4) {
    const cert5d::Single wider = cert5d::BestSingle(pool, td, bd, job_.chart, full);
    if (wider.margin > s.margin) s = wider;
  }
  last_failed_ = Failed{.path = node.path, .pool = &pool, .best = s};
  if (s.triple >= 0 && s.margin > 0) {
    bool ok = true;
    if (opt_.exact_check) {
      const auto gb = cert5d::ExactGlobalBox(pool, s, node.tri, node.box, job_.chart, atlas_->Root(job_.t));
      ok = exact5d::Valid(gb) && (!kStrictLeaves || exact5d::DisplacementSlack(gb) > BigRat(0));
      if (!ok) stats_.exact_rejects++;
    }
    if (ok) {
      stats_.worst_margin = std::min(stats_.worst_margin, s.margin);
      return rows5d::CertLeaf{.cone_samples = opt_.cone_samples, .triple = s.triple, .inner = s.inner};
    }
  }
  if (opt_.max_mix_components <= 1) return std::nullopt;
  const cert5d::Mixture m = cert5d::BestMixture(pool, td, bd, job_.chart, opt_.max_mix_components);
  if (m.triples.size() < 2 || !(m.margin > 0)) return std::nullopt;
  const std::vector<BigRat> weights = cert5d::RationalWeights(m.w);
  if (opt_.exact_check &&
      [&] {
        const auto mb = cert5d::ExactMixedBox(pool, m.triples, m.inner, weights, node.tri, node.box,
                                              job_.chart, atlas_->Root(job_.t));
        return !(exact5d::Valid(mb) && (!kStrictLeaves || exact5d::DisplacementSlack(mb) > BigRat(0)));
      }()) {
    stats_.exact_rejects++;
    return std::nullopt;
  }
  stats_.worst_margin = std::min(stats_.worst_margin, m.margin);
  rows5d::MixedLeaf leaf{.cone_samples = opt_.cone_samples};
  for (size_t k = 0; k < m.triples.size(); k++) {
    leaf.components.push_back({.triple = m.triples[k], .inner = m.inner[k], .weight = weights[k]});
  }
  return leaf;
}

int Solver::LookaheadAxis(const Node &node, const geom5d::BoxD &bd) const {
  if (last_failed_.path != node.path || last_failed_.pool == nullptr ||
      last_failed_.best.triple < 0) {
    return -1;
  }
  const contacts5d::ContactPool &pool = *last_failed_.pool;
  const contacts5d::Triple &triple = pool.triples[last_failed_.best.triple];
  const geom5d::TriangleD td = geom5d::ToDouble(node.tri);
  int best_axis = -1;
  double best_score = -1e300;
  // Only axes not much narrower than the widest, so that the box keeps a
  // bounded aspect ratio (halving a thin axis can look as good as any other
  // when the view or the defect, not the box, limits the margin); ties go to
  // the wider axis.
  const int widest = geom5d::WidestAxis(bd);
  for (int a = 0; a < 3; a++) {
    if (bd.radius[a] < kMinAspect * bd.radius[widest]) continue;
    double score = 1e300;
    for (double side : {-1.0, 1.0}) {
      geom5d::BoxD half = bd;
      half.radius[a] *= 0.5;
      half.center[a] += side * half.radius[a];
      score = std::min(score, cert5d::Margin(pool, triple, last_failed_.best.inner, td, half,
                                             job_.chart));
    }
    const double tol = 1e-12 * std::max(1.0, std::abs(best_score));
    if (score > best_score + tol ||
        (score >= best_score - tol && best_axis >= 0 && bd.radius[a] > bd.radius[best_axis])) {
      best_score = std::max(score, best_score);
      best_axis = a;
    }
  }
  return best_axis;
}

std::optional<Split> Solver::PeelCut(const Node &node, const geom5d::BoxD &bd) const {
  if (last_failed_.path != node.path || last_failed_.pool == nullptr ||
      last_failed_.best.triple < 0) {
    return std::nullopt;
  }
  const contacts5d::ContactPool &pool = *last_failed_.pool;
  const contacts5d::Triple &triple = pool.triples[last_failed_.best.triple];
  const geom5d::TriangleD td = geom5d::ToDouble(node.tri);
  // The largest certified part: (its eighths, axis, cut eighths).
  int best_size = std::max(5, opt_.min_peel_eighths) - 1;
  std::optional<Split> best;
  const int widest = geom5d::WidestAxis(bd);
  for (int a = 0; a < 3; a++) {
    if (bd.radius[a] < kMinAspect * bd.radius[widest]) continue;
    const double lo = bd.center[a] - bd.radius[a], width = 2 * bd.radius[a];
    // Lower part [lo, lo + j/8], upper part [lo + (8 - j)/8, hi], each j/8 wide.
    for (int j = 7; j > best_size; j--) {
      for (bool upper : {false, true}) {
        const double cut = lo + width * (upper ? 8 - j : j) / 8.0;
        geom5d::BoxD part = bd;
        const double plo = upper ? cut : lo, phi = upper ? lo + width : cut;
        part.center[a] = 0.5 * (plo + phi);
        part.radius[a] = 0.5 * (phi - plo);
        if (cert5d::Margin(pool, triple, last_failed_.best.inner, td, part, job_.chart) > 0) {
          best_size = j;
          best = Split{.view = false, .axis = a, .eighths = upper ? 8 - j : j};
          break;
        }
      }
    }
  }
  return best;
}

std::optional<bool> Solver::ViewBeatsBox(const Node &node, const geom5d::BoxD &bd,
                                         int axis) const {
  if (last_failed_.path != node.path || last_failed_.pool == nullptr ||
      last_failed_.best.triple < 0) {
    return std::nullopt;
  }
  const contacts5d::ContactPool &pool = *last_failed_.pool;
  const contacts5d::Triple &triple = pool.triples[last_failed_.best.triple];
  const auto &inner = last_failed_.best.inner;
  const geom5d::TriangleD td = geom5d::ToDouble(node.tri);
  double box_score = 1e300;
  for (double side : {-1.0, 1.0}) {
    geom5d::BoxD half = bd;
    half.radius[axis] *= 0.5;
    half.center[axis] += side * half.radius[axis];
    box_score = std::min(box_score, cert5d::Margin(pool, triple, inner, td, half, job_.chart));
  }
  // The pool's defect bounds hold on sub-triangles, so this is conservative.
  double view_score = 1e300;
  for (int k = 0; k < 4; k++) {
    view_score = std::min(view_score, cert5d::Margin(pool, triple, inner,
                                                     geom5d::SplitTriangle(td, k), bd, job_.chart));
  }
  return view_score > box_score;
}

Split Solver::ChooseSplit(const Node &node) const {
  const geom5d::BoxD bd = geom5d::ToDouble(node.box);
  int axis = geom5d::WidestAxis(bd);
  // A box in a piece cap's ball closes at the piece cap's leaves of the tube
  // tree (they are not refined by a smaller box): refine the view down to them.
  if (job_.chart == 0 && !opt_.piece_caps.empty()) {
    double wmax2 = 0;
    for (int a = 0; a < 3; a++) {
      const double c = std::abs(bd.center[a]) + bd.radius[a];
      wmax2 += c * c;
    }
    const auto reached = atlas_->Walk(job_.t, rows5d::ViewPath(node.path));
    for (size_t ci = 0; ci < opt_.piece_caps.size() && !reached.leaf; ci++) {
      const size_t index = opt_.caps.size() + opt_.trib_caps.size() + ci;
      if (wmax2 <= opt_.piece_caps[ci].wmax2_d * (1 - 1e-9) && index < 32 && (reached.caps >> index & 1))
        return Split{.view = true};
    }
  }
  if (job_.chart == 0 && geom5d::ContainsOrigin(bd)) {
    // Only the identity tube can close a box containing the identity. If the
    // box is too big for every radius certified below this view, shrink it;
    // otherwise refine the view while the tube table goes deeper (deeper
    // nodes can certify larger radii), and shrink the box past its leaves.
    const auto reached = atlas_->Walk(job_.t, rows5d::ViewPath(node.path));
    const BigRat mismatch = exact5d::IdentityMismatchRadius(geom5d::ToInterval(node.box));
    if (reached.leaf || reached.r_upper < mismatch) return Split{.view = false, .axis = axis};
    if (opt_.tube_view_depth >= 0 && reached.depth >= opt_.tube_view_depth && reached.r_lower > BigRat(0))
      return Split{.view = false, .axis = axis};
    return Split{.view = true};
  }
  double view = geom5d::AngularDiameter(geom5d::ToDouble(node.tri));
  if (job_.chart == 0 && opt_.view_scale > 0) {
    double scale = opt_.view_scale;
    if (opt_.rim_scale > 0) scale = std::max(scale, opt_.rim_scale / std::max(1e-12, RimChangeDistance(geom5d::Centroid(geom5d::ToDouble(node.tri)))));
    view *= std::min(1.0, scale * yocto::length(bd.center));
  }
  if (opt_.view_lookahead) {
    if (auto v = ViewBeatsBox(node, bd, axis)) {
      const double balance = opt_.split_kappa * view;
      const double band = opt_.lookahead_band;
      if (band > 0 && *v && bd.radius[axis] > band * balance) return Split{.view = false, .axis = axis};
      if (band > 0 && !*v && bd.radius[axis] * band < balance) return Split{.view = true};
      if (*v) return Split{.view = true};
      return Split{.view = false, .axis = axis};
    }
  }
  if (!(bd.radius[axis] > opt_.split_kappa * view)) return Split{.view = true};
  if (opt_.split_rule >= 2) {
    if (auto cut = PeelCut(node, bd)) return *cut;
  }
  if (opt_.split_rule >= 1) {
    const int a = LookaheadAxis(node, bd);
    if (a >= 0) axis = a;
  }
  return Split{.view = false, .axis = axis};
}

std::vector<rows5d::Record> Solver::SolveSubtree(const Node &root, int64_t max_nodes) {
  std::vector<rows5d::Record> out;
  std::vector<Node> stack = {root};
  int64_t visited = 0;
  while (!stack.empty()) {
    Node node = std::move(stack.back());
    stack.pop_back();
    stats_.nodes++;
    if (live_ != nullptr) live_->nodes++;
    visited++;
    if (visited > max_nodes || (int)node.path.size() > opt_.max_depth) {
      stats_.df++;
      if (live_ != nullptr) live_->df++;
      out.push_back({node.path, rows5d::DeferredLeaf{}});
      continue;
    }
    if (auto leaf = TryLeaf(node)) {
      std::visit(
          [&](const auto &l) {
            using T = std::decay_t<decltype(l)>;
            if constexpr (std::is_same_v<T, rows5d::CertLeaf>) stats_.ce++;
            if constexpr (std::is_same_v<T, rows5d::MixedLeaf>) stats_.mx++;
            if constexpr (std::is_same_v<T, rows5d::TubeLeaf>) stats_.tu++;
            if constexpr (std::is_same_v<T, rows5d::RadiusPruneLeaf>) stats_.pr++;
            if constexpr (std::is_same_v<T, rows5d::FundamentalPruneLeaf> ||
                          std::is_same_v<T, rows5d::IcoPruneLeaf> ||
                          std::is_same_v<T, rows5d::HalfTurnPruneLeaf> ||
                          std::is_same_v<T, rows5d::TieLeaf> ||
                          std::is_same_v<T, rows5d::CapLeaf>) stats_.pf++;
          },
          *leaf);
      if (live_ != nullptr) {
        live_->leaves++;
        if (std::holds_alternative<rows5d::TubeLeaf>(*leaf)) live_->tu++;
      }
      out.push_back({node.path, *leaf});
      continue;
    }
    auto children = Children(node, ChooseSplit(node));
    // Push in reverse so children are visited in order.
    for (auto it = children.rbegin(); it != children.rend(); ++it) stack.push_back(std::move(*it));
  }
  return out;
}

}  // namespace solve5d
