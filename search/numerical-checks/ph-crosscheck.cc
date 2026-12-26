// The pentagonal hexecontahedron in the theorem is the polar dual of
// Wikipedia's snub dodecahedron. cc-lib's PentagonalHexecontahedron()
// (geom/polyhedra.cc) has David McCooey's closed-form coordinates instead
// (https://dmccooey.com/polyhedra/LpentagonalHexecontahedron.txt). This
// computes both to about 90 digits, and looks for an orthogonal map (a
// rotation, or one with a reflection) that takes one to the other.
//
// This is a numerical check, not a part of the proof.

#include <algorithm>
#include <array>
#include <cstdlib>
#include <optional>
#include <string_view>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "real.h"

static constexpr int NUM_VERTICES = 92;

static bool Close(const Real &a, const Real &b) {
  static const Real TOLERANCE = PowerOf10(-75);
  return Abs(a - b) < TOLERANCE;
}

static bool Close(const RealVec &a, const RealVec &b) {
  return Close(a[0], b[0]) && Close(a[1], b[1]) && Close(a[2], b[2]);
}

static void AddIfNew(const RealVec &v, std::vector<RealVec> *points) {
  for (const RealVec &w : *points) {
    if (Close(v, w)) return;
  }
  points->push_back(v);
}

static Real Golden() { return (Real(1) + Sqrt(5)) / 2; }

// Wikipedia's coordinates: the images of a point under the rotations by 72
// degrees around (0, 1, phi) and by 120 degrees around (1, 1, 1).
static std::vector<RealVec> SnubDodecahedron() {
  const Real phi = Golden();
  const Real phi2 = phi * phi;

  // The root of x^3 + 2 x^2 = phi^2 near 0.943.
  Real x = 1;
  for (int i = 0; i < 12; i++) {
    x = x - (x * x * x + Real(2) * x * x - phi2) /
      (Real(3) * x * x + Real(4) * x);
  }

  const Real a = phi / 2, b = Real(1) / (Real(2) * phi), half = Real(1) / 2;
  const std::array<RealVec, 3> turn = {
    RealVec{b, -a, half}, RealVec{a, half, b}, RealVec{-half, b, a}};

  std::vector<RealVec> vertices = {
    RealVec{phi2 - phi2 * x,
            -phi2 * phi + phi * x + Real(2) * phi * x * x,
            x}};
  for (size_t i = 0; i < vertices.size(); i++) {
    const RealVec v = vertices[i];
    AddIfNew({Dot(turn[0], v), Dot(turn[1], v), Dot(turn[2], v)}, &vertices);
    AddIfNew({v[1], v[2], v[0]}, &vertices);
    CHECK(vertices.size() <= 60);
  }
  CHECK(vertices.size() == 60);
  return vertices;
}

// For each plane of a face, the vector y with y.v = 1 for the points v on it.
// The origin must be inside.
static std::vector<RealVec> PolarDual(const std::vector<RealVec> &vertices) {
  std::vector<RealVec> poles;
  for (size_t i = 0; i < vertices.size(); i++) {
    for (size_t j = i + 1; j < vertices.size(); j++) {
      for (size_t k = j + 1; k < vertices.size(); k++) {
        const RealVec normal =
          Cross(vertices[j] - vertices[i], vertices[k] - vertices[i]);
        const Real level = Dot(normal, vertices[i]);
        if (Close(level, 0)) continue;
        const RealVec pole = (Real(1) / level) * normal;

        bool is_face = true;
        for (const RealVec &v : vertices) {
          const Real value = Dot(pole, v);
          if (value > 1 && !Close(value, 1)) {
            is_face = false;
            break;
          }
        }
        if (is_face) AddIfNew(pole, &poles);
      }
    }
  }
  return poles;
}

// McCooey's constants, as in polyhedra.cc, and his values for them.
static std::array<Real, 20> Constants() {
  const Real phi = Golden(), one = 1, two = 2, three = 3;
  // The root of x^3 = 2 x + phi, with Cardano's formula.
  const Real term = Sqrt(phi - Real(5) / 27);
  const Real x = Cbrt((phi + term) / 2) + Cbrt((phi - term) / 2);
  const Real xx = x * x;
  const Real root = Sqrt(x * (x + phi) + one);
  const Real root2 = Sqrt((x - one - one / x) * phi);
  const std::array<Real, 20> constants = {
    phi * Sqrt(three - xx) / 2,
    phi * root2 / (two * x),
    phi * root2 / 2,
    xx * phi * Sqrt(three - xx) / 2,
    phi * Sqrt(one - x + (one + phi) / x) / 2,
    root / (two * x),
    Sqrt((x + two) * phi + two) / (two * x),
    Sqrt(-xx * (two + phi) + x * (one + three * phi) + 4) / 2,
    (one + phi) * Sqrt(one + one / x) / (two * x),
    Sqrt(two + three * phi - two * x + three / x) / 2,
    Sqrt(xx * (Real(392) + Real(225) * phi) +
         x * (Real(249) + Real(670) * phi) +
         (Real(470) + Real(157) * phi)) / 62,
    phi * root / (two * x),
    phi * Sqrt(xx + x + one + phi) / (two * x),
    phi * Sqrt(xx + two * x * phi + two) / (two * x),
    Sqrt(xx * (one + two * phi) - phi) / 2,
    phi * Sqrt(xx + x) / 2,
    phi * phi * phi * root / (two * xx),
    Sqrt(xx * (Real(617) + Real(842) * phi) +
         x * (Real(919) + Real(1589) * phi) +
         (Real(627) + Real(784) * phi)) / 62,
    phi * phi * root / (two * x),
    phi * root / 2};

  static constexpr std::array<std::string_view, 20> QUOTED = {
    "0.192893711352359022108262546061", "0.218483370127321224365534157111",
    "0.374821658114562295266609516608", "0.567715369466921317374872062669",
    "0.728335176957191477360671629838", "0.755467260516595579705585253517",
    "0.824957552676275846265811111988", "0.921228888309550499468934175898",
    "0.959987701391583803994339068107", "1.13706613386050418840961998424",
    "1.16712343647533397917215468549", "1.22237170490362309266282747264",
    "1.27209628257581214613814794036", "1.52770307085850512136921113078",
    "1.64691794069037444140475745697", "1.74618644098582634573474528789",
    "1.86540131081769566577029161408", "1.88844538928366915418351670356",
    "1.97783896542021867236841272616", "2.097053835252087992403959052348"};
  for (size_t i = 0; i < constants.size(); i++) {
    CHECK(Abs(constants[i] - Real::FromDecimal(QUOTED[i])) <
          PowerOf10(-28)) << "Constant " << i;
  }
  return constants;
}

static std::vector<RealVec> McCooey() {
  const std::array<Real, 20> constants = Constants();

  // The vertices are (+-A, +-B, +-C) and the cyclic shifts, for these triples
  // of constants. Only some of the signs are possible: those with this product,
  // or all of them if it is 0.
  static constexpr int ZERO = -1;
  struct Kind {
    std::array<int, 3> index;
    int product = 0;
  };
  static constexpr std::array<Kind, 8> KINDS = {
    Kind{{0, 1, 19}, -1}, Kind{{ZERO, 5, 18}, 0}, Kind{{10, ZERO, 17}, 0},
    Kind{{3, 6, 16}, 1}, Kind{{2, 9, 15}, -1}, Kind{{7, 8, 14}, -1},
    Kind{{4, 12, 13}, 1}, Kind{{11, 11, 11}, 0}};

  std::vector<RealVec> vertices;
  for (const Kind &kind : KINDS) {
    for (int signs = 0; signs < 8; signs++) {
      RealVec v;
      int product = 1;
      for (int i = 0; i < 3; i++) {
        const int sign = (signs >> i & 1) ? 1 : -1;
        product *= sign;
        if (kind.index[i] != ZERO) v[i] = Real(sign) * constants[kind.index[i]];
      }
      if (kind.product != 0 && product != kind.product) continue;

      for (int shift = 0; shift < 3; shift++) {
        AddIfNew(v, &vertices);
        v = {v[2], v[0], v[1]};
      }
    }
  }
  return vertices;
}

// With the largest distance from the origin equal to 1. The center must be 0.
static std::vector<RealVec> Normalize(std::vector<RealVec> points) {
  RealVec sum;
  Real radius = 0;
  for (const RealVec &p : points) {
    sum = sum + p;
    radius = std::max(radius, Norm(p));
  }
  CHECK(Close(sum, RealVec{}));
  for (RealVec &p : points) p = (Real(1) / radius) * p;
  return points;
}

struct Map {
  std::array<RealVec, 3> rows;
  Real mismatch = 0;
  Real orthogonality = 0;
  Real determinant = 0;
};

// The linear map with x_i -> y_i, if it takes the first list to the second one
// (each point to a different one).
static std::optional<Map> MapOf(const std::array<RealVec, 3> &x,
                                const std::array<RealVec, 3> &y,
                                const std::vector<RealVec> &from,
                                const std::vector<RealVec> &to) {
  Map map;
  // The dual basis of the x_i.
  const Real volume = Dot(x[0], Cross(x[1], x[2]));
  for (int i = 0; i < 3; i++) {
    const RealVec dual =
      (Real(1) / volume) * Cross(x[(i + 1) % 3], x[(i + 2) % 3]);
    for (int r = 0; r < 3; r++) map.rows[r] = map.rows[r] + y[i][r] * dual;
  }

  std::vector<bool> hit(to.size(), false);
  for (const RealVec &p : from) {
    const RealVec image = {Dot(map.rows[0], p), Dot(map.rows[1], p),
                           Dot(map.rows[2], p)};
    size_t nearest = 0;
    Real least = 0;
    for (size_t j = 0; j < to.size(); j++) {
      const RealVec d = image - to[j];
      const Real square = Dot(d, d);
      if (j == 0 || square < least) {
        least = square;
        nearest = j;
      }
    }
    if (hit[nearest]) return std::nullopt;
    hit[nearest] = true;
    // Not the norm, because the squares would be rounded to 0.
    const RealVec d = image - to[nearest];
    for (const Real &c : d) map.mismatch = std::max(map.mismatch, Abs(c));
  }

  for (int i = 0; i < 3; i++) {
    for (int j = 0; j < 3; j++) {
      const Real error = Dot(map.rows[i], map.rows[j]) - Real(i == j ? 1 : 0);
      map.orthogonality = std::max(map.orthogonality, Abs(error));
    }
  }
  map.determinant = Dot(map.rows[0], Cross(map.rows[1], map.rows[2]));
  return map;
}

static std::optional<Map> FindMap(const std::vector<RealVec> &from,
                                  const std::vector<RealVec> &to) {
  // The first vertex and its two nearest neighbors, and all triples of the
  // other solid with the same distances.
  std::vector<RealVec> sorted = from;
  std::sort(sorted.begin(), sorted.end(),
            [&](const RealVec &a, const RealVec &b) {
              return Norm(a - from[0]) < Norm(b - from[0]);
            });
  const std::array<RealVec, 3> x = {sorted[0], sorted[1], sorted[2]};

  std::optional<Map> best;
  for (const RealVec &a : to) {
    if (!Close(Norm(a), Norm(x[0]))) continue;
    for (const RealVec &b : to) {
      if (!Close(Norm(b), Norm(x[1])) ||
          !Close(Norm(a - b), Norm(x[0] - x[1]))) {
        continue;
      }
      for (const RealVec &c : to) {
        if (!Close(Norm(c), Norm(x[2])) ||
            !Close(Norm(a - c), Norm(x[0] - x[2])) ||
            !Close(Norm(b - c), Norm(x[1] - x[2]))) {
          continue;
        }
        const std::optional<Map> map = MapOf(x, {a, b, c}, from, to);
        if (map.has_value() && (!best.has_value() ||
                                map->mismatch < best->mismatch)) {
          best = map;
        }
      }
    }
  }
  return best;
}

int main(int argc, char **argv) {
  ANSI::Init();
  const std::vector<RealVec> ours = PolarDual(SnubDodecahedron());
  const std::vector<RealVec> mccooey = McCooey();
  CHECK(ours.size() == NUM_VERTICES) << ours.size();
  CHECK(mccooey.size() == NUM_VERTICES) << mccooey.size();

  const std::optional<Map> map = FindMap(Normalize(ours), Normalize(mccooey));
  if (!map.has_value()) {
    Print("FAILED: No orthogonal map takes the dual of Wikipedia's snub "
          "dodecahedron to McCooey's vertices.\n");
    return EXIT_FAILURE;
  }

  Print("The dual of Wikipedia's snub dodecahedron and McCooey's pentagonal "
        "hexecontahedron,\n"
        "both with circumradius 1: orthogonal map with determinant {:+.0f}, "
        "orthogonality error {:.1e},\n"
        "largest difference of a coordinate {:.1e}\n",
        map->determinant.ToDouble(), map->orthogonality.ToDouble(),
        map->mismatch.ToDouble());
  if (!Close(map->mismatch, 0) || !Close(map->orthogonality, 0)) {
    Print("FAILED: They are different.\n");
    return EXIT_FAILURE;
  }
  Print("OK: the same solid up to similarity{}\n",
        map->determinant < 0 ? " and a reflection" : "");
  return 0;
}
