#include "passages.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <numeric>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <vector>

#include "arcfour.h"
#include "base/logging.h"

namespace passages {

using Int = __int128;

static constexpr int64_t DEN = int64_t{1} << 20;

// Rounded up, also for negative numbers.
static int HalfUp(int x) {
  return x >= 0 ? (x + 1) / 2 : -(-x / 2);
}

std::vector<std::vector<std::vector<Row>>> AllRows() {
  std::vector<std::vector<std::vector<Row>>> out;
  for (int a = -RANGE; a <= RANGE; a++) {
    std::vector<std::vector<Row>> for_a;
    // The first triangle is above the apex: a + 2b > 0.
    const int b_lo = std::max(a - RANGE, HalfUp(1 - a));
    const int b_hi = std::min(a, 0) + RANGE;
    for (int b = std::max(b_lo, -RANGE); b <= b_hi; b++) {
      std::vector<Row> for_b;
      const int ab_lo = std::min({a, b, 0});
      const int ab_hi = std::max({a, b, 0});
      for (int c = ab_hi - RANGE; c <= ab_lo + RANGE; c++) {
        const int lo = std::min(ab_lo, c);
        const int hi = std::max(ab_hi, c);
        // The second triangle is not below the first one. If they have the
        // same height, then a <= c.
        const int need = a + 2 * b + (c < a ? 1 : 0);
        const int d0 = std::max(hi - RANGE, HalfUp(need - c));
        for_b.push_back(Row{.a = a, .b = b, .c = c, .d0 = d0,
                            .num = std::max(lo + RANGE + 1 - d0, 0)});
      }
      for_a.push_back(std::move(for_b));
    }
    out.push_back(std::move(for_a));
  }
  return out;
}

// Vertex 0 of (a, b, c, d) is in the hull of the vertices 3 to 6. All of them
// have the distance 2(a - b), 2(c - d) or -(c - d) from the axis, measured in
// the plane of a mirror; h and k are the heights of the triangles.
static bool VertexInHull(int a, int b, int c, int d) {
  const int h = a + 2 * b, k = c + 2 * d;
  if (h > k || c == d) return false;
  const int sign = c > d ? 1 : -1;
  return sign * (h * (c - d) + 2 * k * (a - b)) >= 0 &&
    sign * (h * (c - d) - k * (a - b)) >= 0;
}

bool InHull(const Member &m) {
  const auto &[a, b, c, d] = m;
  return a == b || c == d || VertexInHull(a, b, c, d) ||
    VertexInHull(c, d, a, b);
}

Member Primitive(Member m) {
  int g = 0;
  for (int x : m) g = std::gcd(g, std::abs(x));
  CHECK(g > 0);
  for (int &x : m) x /= g;
  return m;
}

ViewsD ToDouble(const ViewsI &v) {
  ViewsD out;
  for (int i = 0; i < 4; i++) {
    out.outer[i] = (double)v.outer[i];
    out.inner[i] = (double)v.inner[i];
  }
  return out;
}

template <class T>
static T Norm(const std::array<T, 4> &q) {
  return q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3];
}

// The first two rows of the rotation, times the norm.
template <class T>
using TwoRows = std::array<std::array<T, 3>, 2>;

template <class T>
static TwoRows<T> Rows(const std::array<T, 4> &q) {
  const auto &[w, x, y, z] = q;
  return {{{w * w + x * x - y * y - z * z, 2 * (x * y - w * z),
            2 * (x * z + w * y)},
           {2 * (x * y + w * z), w * w - x * x + y * y - z * z,
            2 * (y * z - w * x)}}};
}

template <class T>
using Point = std::array<T, 2>;

template <class T>
static std::array<Point<T>, 7> Shadow(const TwoRows<T> &rows,
                                      const Member &m) {
  std::array<Point<T>, 7> out;
  for (int r = 0; r < 2; r++) {
    const auto &row = rows[r];
    const T sum = row[0] + row[1] + row[2];
    for (int t = 0; t < 2; t++) {
      const T tip = m[2 * t], other = m[2 * t + 1];
      for (int k = 0; k < 3; k++)
        out[3 * t + k][r] = row[k] * tip + (sum - row[k]) * other;
    }
    out[6][r] = 0;
  }
  return out;
}

static std::array<Point<double>, 7> UnitShadow(const std::array<double, 4> &q,
                                               const Member &m) {
  std::array<Point<double>, 7> out = Shadow(Rows(q), m);
  const double norm = Norm(q);
  for (auto &p : out) for (double &x : p) x /= norm;
  return out;
}

static std::vector<int> HullOf(const std::array<Point<double>, 7> &p) {
  std::array<int, 7> order;
  std::iota(order.begin(), order.end(), 0);
  std::sort(order.begin(), order.end(), [&](int i, int j) {
      return p[i] < p[j];
    });
  // Skips points that are almost on an edge.
  auto Left = [&](int i, int j, int k) {
      return (p[j][0] - p[i][0]) * (p[k][1] - p[i][1]) -
        (p[j][1] - p[i][1]) * (p[k][0] - p[i][0]) > 1e-9;
    };
  std::vector<int> hull;
  auto Add = [&](int k, size_t keep) {
      while (hull.size() >= keep + 2 &&
             !Left(hull[hull.size() - 2], hull.back(), k)) hull.pop_back();
      hull.push_back(k);
    };
  for (int k : order) Add(k, 0);
  const size_t lower = hull.size() - 1;
  for (int i = 5; i >= 0; i--) Add(order[i], lower);
  hull.pop_back();
  return hull;
}

std::vector<int> Outline(const ViewsD &views, const Member &m) {
  std::vector<int> hull = HullOf(UnitShadow(views.outer, m));
  std::rotate(hull.begin(), std::min_element(hull.begin(), hull.end()),
              hull.end());
  return hull;
}

// The translations t with x t[0] + y t[1] > r. Here (x, y) has length 1.
struct HalfPlane {
  double x = 0.0, y = 0.0, r = 0.0;
};

// The half planes in which the translation must be, one for each edge.
// Empty if an edge has no length.
static std::vector<HalfPlane> HalfPlanes(const ViewsD &views,
                                         const std::vector<int> &outline,
                                         const Member &m) {
  const auto outer = UnitShadow(views.outer, m);
  const auto inner = UnitShadow(views.inner, m);
  std::vector<HalfPlane> out;
  out.reserve(outline.size());
  for (size_t e = 0; e < outline.size(); e++) {
    const auto &p = outer[outline[e]];
    const auto &q = outer[outline[(e + 1) % outline.size()]];
    const double x = p[1] - q[1], y = q[0] - p[0];
    const double length = std::hypot(x, y);
    if (length < 1e-9) return {};
    double least = 1e30;
    for (const auto &v : inner) least = std::min(least, x * v[0] + y * v[1]);
    out.push_back(HalfPlane{.x = x / length, .y = y / length,
                            .r = (x * p[0] + y * p[1] - least) / length});
  }
  return out;
}

struct Center {
  Point<double> t = {0.0, 0.0};
  // The distance to the nearest edge.
  double room = -1e30;
};

static double Distance(const std::vector<HalfPlane> &h,
                       const Point<double> &t) {
  double least = 1e30;
  for (const HalfPlane &p : h)
    least = std::min(least, p.x * t[0] + p.y * t[1] - p.r);
  return least;
}

// The best translation. The largest distance is attained where three of the
// distances are equal.
static Center FindCenter(const std::vector<HalfPlane> &h) {
  Center best;
  const int n = (int)h.size();
  for (int i = 0; i < n; i++) {
    for (int j = i + 1; j < n; j++) {
      const double x1 = h[j].x - h[i].x, y1 = h[j].y - h[i].y;
      const double r1 = h[j].r - h[i].r;
      for (int k = j + 1; k < n; k++) {
        const double x2 = h[k].x - h[i].x, y2 = h[k].y - h[i].y;
        const double r2 = h[k].r - h[i].r;
        const double det = x1 * y2 - x2 * y1;
        if (std::abs(det) < 1e-12) continue;
        const Point<double> t = {(r1 * y2 - r2 * y1) / det,
                                 (x1 * r2 - x2 * r1) / det};
        const double room = Distance(h, t);
        if (room > best.room) best = Center{.t = t, .room = room};
      }
    }
  }
  return best;
}

double Room(const ViewsD &views, const Member &m) {
  const std::vector<int> outline = HullOf(UnitShadow(views.outer, m));
  if (outline.size() < 3) return -1e30;
  return FindCenter(HalfPlanes(views, outline, m)).room;
}

static double Gaussian(ArcFour *rc) {
  // Good enough here: the sum of uniform numbers.
  double sum = -3.0;
  for (int i = 0; i < 6; i++) sum += (double)rc->Byte() / 255.0;
  return sum;
}

static void Normalize(std::array<double, 4> *q) {
  const double scale = 1.0 / std::sqrt(Norm(*q));
  for (double &x : *q) x *= scale;
}

static std::array<double, 4> Nearby(ArcFour *rc, std::array<double, 4> q,
                                    double size) {
  for (double &x : q) x += size * Gaussian(rc);
  Normalize(&q);
  return q;
}

ViewsD Improve(ArcFour *rc, const Member &m, ViewsD views, int steps) {
  Normalize(&views.outer);
  Normalize(&views.inner);
  double room = Room(views, m);
  double size = 0.3;
  for (int i = 0; i < steps; i++) {
    ViewsD next = views;
    // The two views often have to move together.
    const int which = rc->Byte() % 3;
    if (which != 0) next.outer = Nearby(rc, next.outer, size);
    if (which != 1) next.inner = Nearby(rc, next.inner, size);
    const double next_room = Room(next, m);
    if (next_room > room) {
      views = next;
      room = next_room;
      size = std::min(size * 1.5, 0.5);
    } else {
      size = std::max(size * 0.97, 1e-7);
    }
  }
  return views;
}

static constexpr int64_t MAX_NORM = int64_t{1} << 24;

std::optional<ViewsI> Round(const ViewsD &views, const Member &m,
                            double fraction) {
  const double least = fraction * Room(views, m);
  if (least <= 0.0) return std::nullopt;
  auto RoundQ = [](const std::array<double, 4> &q, int scale) {
      double largest = 0.0;
      for (double x : q) largest = std::max(largest, std::abs(x));
      std::array<int64_t, 4> out;
      for (int i = 0; i < 4; i++)
        out[i] = std::llround(q[i] / largest * scale);
      return out;
    };
  for (int scale = 4; scale <= 4096; scale += 1 + scale / 8) {
    const ViewsI out = {.outer = RoundQ(views.outer, scale),
                        .inner = RoundQ(views.inner, scale)};
    if (Norm(out.outer) > MAX_NORM || Norm(out.inner) > MAX_NORM) break;
    if (Room(ToDouble(out), m) >= least) return out;
  }
  return std::nullopt;
}

bool IsSmall(const Rule &rule) {
  if (rule.outline.size() < 3 || rule.outline.size() > 6) return false;
  for (const auto &q : {rule.views.outer, rule.views.inner})
    if (Norm(q) <= 0 || Norm(q) > MAX_NORM) return false;
  for (const auto &t : {rule.tx, rule.ty})
    for (int64_t x : t)
      if (std::abs(x) > int64_t{1} << 30) return false;
  return true;
}

bool Works(const Rule &rule, const Member &m) {
  const auto outer = Shadow(Rows(rule.views.outer), m);
  auto inner = Shadow(Rows(rule.views.inner), m);
  const Int outer_norm = Norm(rule.views.outer);
  const Int inner_norm = Norm(rule.views.inner);
  Int tx = 0, ty = 0;
  for (int i = 0; i < 4; i++) {
    tx += Int(rule.tx[i]) * m[i];
    ty += Int(rule.ty[i]) * m[i];
  }
  const size_t num = rule.outline.size();
  for (size_t e = 0; e < num; e++) {
    const auto &p = outer[rule.outline[e]];
    const auto &q = outer[rule.outline[(e + 1) % num]];
    const Int cross = Int(p[0]) * q[1] - Int(q[0]) * p[1];
    for (const auto &v : inner) {
      // Times DEN * outer_norm * inner_norm.
      const Int x = outer_norm * (Int(DEN) * v[0] + inner_norm * tx);
      const Int y = outer_norm * (Int(DEN) * v[1] + inner_norm * ty);
      if ((p[1] - q[1]) * x + (q[0] - p[0]) * y +
          Int(DEN) * inner_norm * cross <= 0) return false;
    }
  }
  return true;
}

// Solves a x = b for two right-hand sides. The matrix is positive definite.
static std::array<std::array<double, 4>, 2> Solve(
    std::array<std::array<double, 6>, 4> a) {
  for (int c = 0; c < 4; c++) {
    int pivot = c;
    for (int r = c + 1; r < 4; r++)
      if (std::abs(a[r][c]) > std::abs(a[pivot][c])) pivot = r;
    std::swap(a[c], a[pivot]);
    for (int r = 0; r < 4; r++) {
      if (r == c) continue;
      const double f = a[r][c] / a[c][c];
      for (int k = 0; k < 6; k++) a[r][k] -= f * a[c][k];
    }
  }
  std::array<std::array<double, 4>, 2> out;
  for (int i = 0; i < 4; i++)
    for (int s = 0; s < 2; s++) out[s][i] = a[i][4 + s] / a[i][i];
  return out;
}

std::pair<int, Rule> BestRule(const ViewsI &views,
                              const std::vector<int> &outline,
                              std::span<const Member> members) {
  struct Item {
    Member m;
    std::vector<HalfPlane> half_planes;
    Center center;
    double weight = 1.0;
  };
  std::vector<Item> items;
  const ViewsD vd = ToDouble(views);
  for (const Member &m : members) {
    Item item{.m = m, .half_planes = HalfPlanes(vd, outline, m)};
    item.center = FindCenter(item.half_planes);
    if (item.center.room > 0.0) items.push_back(std::move(item));
  }

  std::pair<int, Rule> best = {0, Rule{}};
  if (items.empty()) return best;
  static constexpr int ROUNDS = 60;
  for (int round = 0; round < ROUNDS; round++) {
    // The linear translation that is closest to the best translations. Where
    // there is little room, it has to be closer.
    std::array<std::array<double, 6>, 4> a = {};
    for (const Item &item : items) {
      const double room = item.center.room;
      const double w = item.weight / (room * room + 1e-12);
      for (int r = 0; r < 4; r++) {
        for (int c = 0; c < 4; c++) a[r][c] += w * item.m[r] * item.m[c];
        a[r][4] += w * item.m[r] * item.center.t[0];
        a[r][5] += w * item.m[r] * item.center.t[1];
      }
    }
    const double trace = a[0][0] + a[1][1] + a[2][2] + a[3][3];
    for (int i = 0; i < 4; i++) a[i][i] += 1e-9 * trace;
    const auto [tx, ty] = Solve(a);

    Rule rule{.views = views, .outline = outline};
    for (int i = 0; i < 4; i++) {
      rule.tx[i] = std::llround(tx[i] * DEN);
      rule.ty[i] = std::llround(ty[i] * DEN);
    }
    if (!IsSmall(rule)) break;

    int num = 0;
    for (Item &item : items) {
      Point<double> t = {0.0, 0.0};
      for (int i = 0; i < 4; i++) {
        t[0] += tx[i] * item.m[i];
        t[1] += ty[i] * item.m[i];
      }
      if (Works(rule, item.m)) num++;
      // At first the members that fail become more important, and later less.
      if (Distance(item.half_planes, t) <= 0.0)
        item.weight *= round < ROUNDS / 2 ? 1.5 : 0.5;
      else
        item.weight = std::max(item.weight * 0.95, 0.1);
    }
    if (num > best.first) best = {num, rule};
    if (num == (int)items.size()) break;
  }
  return best;
}

template <class T>
static std::string Join(const T &numbers) {
  std::string out;
  for (const auto &x : numbers) {
    if (!out.empty()) out += ", ";
    out += std::format("{}", x);
  }
  return out;
}

// Ten binary digits for each code, the first one lowest.
static std::string Pack(std::span<const int> codes) {
  std::string hex;
  uint64_t bits = 0;
  int num_bits = 0;
  auto Digit = [&]() {
      hex += "0123456789abcdef"[bits & 15];
      bits >>= 4;
      num_bits -= 4;
    };
  for (int code : codes) {
    CHECK(code >= 0 && code < 1024);
    bits |= uint64_t(code) << num_bits;
    num_bits += 10;
    while (num_bits >= 4) Digit();
  }
  while (num_bits > 0) Digit();
  while (!hex.empty() && hex.back() == '0') hex.pop_back();
  if (hex.empty()) return "0";
  std::reverse(hex.begin(), hex.end());
  return "0x" + hex;
}

std::string LeanText(std::span<const Rule> rules) {
  CHECK((int)rules.size() <= MAX_RULES);
  std::string out =
    "module\n"
    "\n"
    "public import SeptopertFamily.Check\n"
    "\n"
    "@[expose] public section\n"
    "\n"
    "/-!\n"
    "# Passages for the members of height below 7\n"
    "\n"
    "Made by `search/septopert-family/make-rules.cc`. `Check.lean` describes "
    "the two lists.\n"
    "-/\n"
    "\n"
    "namespace SeptopertFamily\n"
    "\n"
    "set_option maxRecDepth 10000 in\n"
    "/-- The passages. -/\n"
    "def rules : List Rule := [";
  for (size_t i = 0; i < rules.size(); i++) {
    const Rule &r = rules[i];
    out += std::format("{}\n  ⟨⟨{}⟩, ⟨{}⟩, ⟨{}⟩, ⟨{}⟩, [{}]⟩", i ? "," : "",
                       Join(r.views.outer), Join(r.views.inner), Join(r.tx),
                       Join(r.ty), Join(r.outline));
  }
  out +=
    "]\n"
    "\n"
    "set_option maxRecDepth 10000 in\n"
    "/-- The code of each member: a list for each `a`, in it a list for each "
    "`b`, and in it a number for each `c`. -/\n"
    "def codes : List (List (List ℕ)) := [";
  bool first_a = true;
  for (const auto &for_a : AllRows()) {
    out += first_a ? "\n  [" : ",\n  [";
    first_a = false;
    bool first_b = true;
    for (const auto &for_b : for_a) {
      out += first_b ? "[" : ",\n   [";
      first_b = false;
      std::vector<std::string> numbers;
      for (const Row &row : for_b) {
        std::vector<int> codes;
        for (int i = 0; i < row.num; i++) {
          const Member m = {row.a, row.b, row.c, row.d0 + i};
          int code = CODE_HULL;
          if (!InHull(m)) {
            code = 0;
            while (code < (int)rules.size() && !Works(rules[code], m)) code++;
            CHECK(code < (int)rules.size()) << Join(m);
          }
          codes.push_back(code);
        }
        numbers.push_back(Pack(codes));
      }
      out += Join(numbers) + "]";
    }
    out += "]";
  }
  out +=
    "]\n"
    "\n"
    "end SeptopertFamily\n"
    "\n"
    "end\n";
  return out;
}

}  // namespace passages
