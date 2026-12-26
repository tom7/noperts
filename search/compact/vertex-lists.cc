// Writes the files of solids with irrational vertices: lists of integer
// vertices, such that a multiple of the true list is a convex combination of
// them. (See "list" in solid.h for what they are good for.)
//
// The coordinates of the true vertices are in a number field. With a basis
// b_0, ..., b_{k-1} of the field, the true list is V = sum_i b_i C_i for lists
// C_i of integer vectors. For integers m_i and d let
//
//   W_j = sum_i m_i C_i + d C_j,        j = 0, ..., k - 1.
//
// If b_j (d + sum_i m_i) > m_j sum_i b_i for each j, then V is a combination
// of the W_j with positive weights. (With < instead if d + sum_i m_i < 0.) So m
// has to be nearly proportional to b.
// It isn't possible with fewer than k lists. The numbers b, m and d are
// constants below. The program computes the C_i, with exact arithmetic, and
// checks that they are integers. It doesn't check the inequalities; that is a
// part of the proof.
//
// Nopert #231 is another case; see FivefoldLists.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <initializer_list>
#include <string_view>
#include <utility>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "vec3.h"

namespace {

constexpr int DEGREE = 6;

// The field Q(s, x), where s = sqrt(5), and x is the real number with
// x^3 + 2 x^2 = phi^2 for the golden ratio phi = (1 + s) / 2; it is about
// 0.943. The basis is 1, s, x, s x, x^2, s x^2.
struct Number {
  std::array<BigRat, DEGREE> c;

  bool operator==(const Number &other) const {
    for (int i = 0; i < DEGREE; i++) {
      if (c[i] != other.c[i]) return false;
    }
    return true;
  }
};

using Point = std::array<Number, 3>;

Number operator+(const Number &a, const Number &b) {
  Number sum;
  for (int i = 0; i < DEGREE; i++) sum.c[i] = a.c[i] + b.c[i];
  return sum;
}

Number operator-(const Number &a, const Number &b) {
  Number difference;
  for (int i = 0; i < DEGREE; i++) difference.c[i] = a.c[i] - b.c[i];
  return difference;
}

Number operator*(const Number &a, const Number &b) {
  // The coefficients of s^i x^j.
  std::array<std::array<BigRat, 5>, 4> product;
  for (int i = 0; i < DEGREE; i++) {
    for (int j = 0; j < DEGREE; j++) {
      BigRat &entry = product[i % 2 + j % 2][i / 2 + j / 2];
      entry = entry + a.c[i] * b.c[j];
    }
  }

  // x^3 = (3 + s) / 2 - 2 x^2.
  for (int j = 4; j >= 3; j--) {
    for (int i = 0; i < 3; i++) {
      const BigRat top = product[i][j];
      product[i][j - 1] = product[i][j - 1] - BigRat(2) * top;
      product[i][j - 3] = product[i][j - 3] + BigRat(3, 2) * top;
      product[i + 1][j - 3] = product[i + 1][j - 3] + BigRat(1, 2) * top;
    }
  }

  // s^2 = 5.
  Number result;
  for (int j = 0; j < 3; j++) {
    for (int i = 3; i >= 2; i--) {
      product[i - 2][j] = product[i - 2][j] + BigRat(5) * product[i][j];
    }
    result.c[2 * j] = product[0][j];
    result.c[2 * j + 1] = product[1][j];
  }
  return result;
}

// The number a + b s, over a denominator.
Number Root5(int64_t a, int64_t b, int64_t denominator = 1) {
  Number result;
  result.c[0] = BigRat(a, denominator);
  result.c[1] = BigRat(b, denominator);
  return result;
}

// The numbers y with sum_i y_i basis_i = target.
std::array<BigRat, DEGREE> Coefficients(
    const std::array<Number, DEGREE> &basis, const Number &target) {
  // Gaussian elimination. The last column is the target.
  std::array<std::array<BigRat, DEGREE + 1>, DEGREE> rows;
  for (int r = 0; r < DEGREE; r++) {
    for (int i = 0; i < DEGREE; i++) rows[r][i] = basis[i].c[r];
    rows[r][DEGREE] = target.c[r];
  }

  const BigRat zero(0);
  for (int col = 0; col < DEGREE; col++) {
    int pivot = col;
    while (pivot < DEGREE && rows[pivot][col] == zero) pivot++;
    CHECK(pivot < DEGREE) << "This isn't a basis.";
    std::swap(rows[col], rows[pivot]);
    const BigRat divisor = rows[col][col];
    for (BigRat &x : rows[col]) x = x / divisor;
    for (int r = 0; r < DEGREE; r++) {
      if (r == col) continue;
      const BigRat factor = rows[r][col];
      for (int i = 0; i <= DEGREE; i++) {
        rows[r][i] = rows[r][i] - factor * rows[col][i];
      }
    }
  }

  std::array<BigRat, DEGREE> result;
  for (int i = 0; i < DEGREE; i++) result[i] = rows[i][DEGREE];
  return result;
}

Number Inverse(const Number &a) {
  std::array<Number, DEGREE> multiples;
  for (int i = 0; i < DEGREE; i++) {
    Number unit;
    unit.c[i] = BigRat(1);
    multiples[i] = a * unit;
  }
  return Number{Coefficients(multiples, Root5(1, 0))};
}

Number Dot(const Point &a, const Point &b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

Point Minus(const Point &a, const Point &b) {
  return {a[0] - b[0], a[1] - b[1], a[2] - b[2]};
}

Point Cross(const Point &a, const Point &b) {
  return {a[1] * b[2] - a[2] * b[1],
          a[2] * b[0] - a[0] * b[2],
          a[0] * b[1] - a[1] * b[0]};
}

// The images of a point under the 60 rotations of the icosahedron. The group is
// generated by a rotation by 72 degrees and the cyclic shift.
std::vector<Point> Orbit(const Point &start) {
  const Number half = Root5(1, 0, 2);
  // phi / 2 and 1 / (2 phi)
  const Number a = Root5(1, 1, 4), b = Root5(-1, 1, 4);
  const Number zero = Root5(0, 0);
  const std::array<Point, 3> turn = {
    Point{b, zero - a, half},
    Point{a, half, b},
    Point{zero - half, b, a}};

  std::vector<Point> orbit = {start};
  for (size_t i = 0; i < orbit.size(); i++) {
    const Point v = orbit[i];
    for (const Point &image : {Point{Dot(turn[0], v), Dot(turn[1], v),
                                     Dot(turn[2], v)},
                               Point{v[1], v[2], v[0]}}) {
      if (std::find(orbit.begin(), orbit.end(), image) == orbit.end()) {
        orbit.push_back(image);
      }
    }
  }
  return orbit;
}

std::vector<Point> SnubDodecahedron() {
  const Number phi = Root5(1, 1, 2);
  Number x;
  x.c[2] = BigRat(1);
  const Number two = Root5(2, 0), zero = Root5(0, 0);
  const std::vector<Point> vertices = Orbit(
      {phi * phi - phi * phi * x,
       zero - phi * phi * phi + phi * x + two * phi * x * x,
       x});
  CHECK(vertices.size() == 60);
  return vertices;
}

// The polar dual of the snub dodecahedron: for each face, the vector y with
// y.v = 1 on its plane.
std::vector<Point> PentagonalHexecontahedron() {
  const std::vector<Point> snub = SnubDodecahedron();
  std::vector<Point> vertices;
  // Three vertices of a pentagon, and those of a triangle of each kind.
  for (const auto &[i, j, k] : {std::array<int, 3>{0, 1, 3},
                                std::array<int, 3>{0, 1, 17},
                                std::array<int, 3>{0, 17, 20}}) {
    Point y = Cross(Minus(snub[j], snub[i]), Minus(snub[k], snub[i]));
    const Number scale = Inverse(Dot(y, snub[i]));
    for (Number &coordinate : y) coordinate = coordinate * scale;
    for (const Point &image : Orbit(y)) vertices.push_back(image);
  }
  CHECK(vertices.size() == 92);
  return vertices;
}

// The numbers for the lists, see above.
struct Combination {
  std::array<Number, DEGREE> b;
  std::array<int64_t, DEGREE> m;
  int64_t d = 0;
};

// The numbers over a common denominator, in the basis of the field.
Number Over(int64_t denominator, const std::array<int64_t, DEGREE> &c) {
  Number result;
  for (int i = 0; i < DEGREE; i++) result.c[i] = BigRat(c[i], denominator);
  return result;
}

// The lists W_j. The parts are the entries of the C_i, for each vertex and
// coordinate.
template<size_t N>
void PrintLists(const std::vector<std::array<std::array<int64_t, N>, 3>> &parts,
                const std::array<int64_t, N> &m, int64_t d) {
  for (size_t j = 0; j < N; j++) {
    if (j > 0) Print("list\n");
    for (const auto &part : parts) {
      Int3 w = {0, 0, 0};
      for (int axis = 0; axis < 3; axis++) {
        for (size_t i = 0; i < N; i++) w[axis] += m[i] * part[axis][i];
        w[axis] += d * part[axis][j];
      }
      Print("vertex {} {} {}\n", w[0], w[1], w[2]);
    }
  }
}

// The solids with the rotations of the icosahedron.
void WriteIcosahedral(std::string_view name, const std::vector<Point> &vertices,
                      const Combination &combination) {
  Print("# The {}, which has irrational vertices. These are six lists of\n"
        "# integer vertices; a multiple of the true list is a convex "
        "combination of\n"
        "# them. The walls and the domain follow from its 60 rotations.\n"
        "symmetry data\n"
        "supports list\n"
        "cell 0 55 89 34\n"
        "cell 0 55 -89 34\n"
        "cell 89 0 55 34\n"
        "cell -89 0 55 34\n"
        "cell 55 89 0 34\n"
        "cell 55 -89 0 34\n"
        "multiplier_unit 4400\n"
        "domain 0 1 0\n"
        "domain 0 0 1\n"
        "domain 34 -89 -55\n\n", name);

  std::vector<std::array<std::array<int64_t, DEGREE>, 3>> parts;
  for (const Point &v : vertices) {
    parts.emplace_back();
    for (int axis = 0; axis < 3; axis++) {
      const std::array<BigRat, DEGREE> c =
        Coefficients(combination.b, v[axis]);
      for (int i = 0; i < DEGREE; i++) {
        const auto &[numerator, denominator] = c[i].Parts();
        CHECK(denominator == 1) << "Not an integer.";
        parts.back()[axis][i] = numerator.ToInt().value();
      }
    }
  }

  PrintLists(parts, combination.m, combination.d);
}

// The vertices of the snub cube are the permutations of (+-1, +-1/t, +-t) for
// the root t of t^3 = t^2 + t + 1 near 1.839, with an odd number of minus signs
// for even permutations, and an even number for odd ones. We take the basis
// b = (1, 1/t, -t).
void WriteSnubCube() {
  Print("# The snub cube, which has irrational vertices. These are three lists "
        "of integer\n"
        "# vertices; a multiple of the true list is a convex combination of "
        "them. The\n"
        "# walls and the domain follow from its 24 rotations.\n"
        "symmetry data\n"
        "supports list\n"
        "cell 1 1 1 1\n"
        "cell -1 1 1 1\n"
        "cell 1 -1 1 1\n"
        "cell 1 1 -1 1\n"
        "cell 70 0 0 29\n"
        "cell 0 70 0 29\n"
        "cell 0 0 70 29\n"
        "multiplier_unit 5000\n"
        "domain 0 0 1\n"
        "domain 0 1 -1\n\n"
        "# Near the poses where two different shadows touch, and none of them "
        "has room:\n"
        "# these have charts (../charts/snub-cube.field).\n"
        "region charts\n"
        "view -1 4 0\n"
        "view 1 -2 0\n"
        "view 0 0 1\n"
        "view 5 0 -256\n"
        "rot 64 0 0 1\n"
        "rot 0 64 0 1\n"
        "row 73295 -230400 0 0 0 262144\n"
        "row -63055 230400 0 0 0 -262144\n\n");

  std::vector<std::array<std::array<int64_t, 3>, 3>> parts;
  // The number in each coordinate.
  std::array<int, 3> order = {0, 1, 2};
  do {
    int inversions = 0;
    for (int i = 0; i < 3; i++) {
      for (int j = i + 1; j < 3; j++) inversions += order[i] > order[j];
    }
    for (int s0 : {1, -1}) {
      for (int s1 : {1, -1}) {
        const int product = inversions % 2 == 0 ? -1 : 1;
        const std::array<int, 3> signs = {s0, s1, s0 * s1 * product};
        std::array<std::array<int64_t, 3>, 3> part = {};
        for (int axis = 0; axis < 3; axis++) {
          part[axis][order[axis]] = order[axis] == 2 ? -signs[axis] :
            signs[axis];
        }
        parts.push_back(part);
      }
    }
  } while (std::next_permutation(order.begin(), order.end()));
  CHECK(parts.size() == 24);

  PrintLists<3>(parts, {565435, 307420, -1040002}, 5);
}

// Nopert #231 has 20 vertices: four seeds, turned by multiples of 72 degrees
// around the z axis. This writes lists for all solids of this kind whose
// vertices are close to the given ones, whatever numbers the seeds are.
//
// The five images of a seed have the same z, and their sum has x = y = 0. So
// the vertices V are given by 36 of their coordinates: for each seed, x and y
// of four images, and z. Let b_i be the absolute values of these coordinates;
// then V = sum_i b_i C_i, where the entries of the lists C_i are 0, 1 and -1,
// as long as no coordinate changes its sign. The lists W_j are as above.
constexpr int NUM_SEEDS = 4;
constexpr int NUM_PARTS = 9 * NUM_SEEDS;

// The seeds, and the cosine and the sine of 72 degrees, over 10^18. (See
// seedVertex in proof/Nopert231/Vertices.lean.)
constexpr int64_t DECIMALS = 1'000'000'000'000'000'000;
constexpr std::array<Int3, NUM_SEEDS> SEEDS = {
  Int3{42458186590289326, 567100719501790307, 564825745458003459},
  Int3{-170282101451296722, 938646125467219429, 299912408997539112},
  Int3{-279581442950743275, 891515040028923345, -42130745709451967},
  Int3{57446211266240166, 601378495420755943, -762954469906766075}};
constexpr int64_t COSINE = 309016994374947424, SINE = 951056516295153572;

// Each coordinate of a vertex may differ from the computed one by 1 / this.
// The solids in the theorem are within 6 * 10^-16 of vertices that are within
// 4 * 10^-16 of the turned seeds. The numbers above add less than 10^-17.
constexpr int64_t INVERSE_TOLERANCE = 900'000'000'000'000;

// The coordinates of the lists have about this many binary digits. With 30
// digits the lists are too far from the solid for the certificate, and with 49
// they are too close to it to have all the solids between them.
constexpr int LIST_BITS = 40;
constexpr int64_t LIST_D = 36;

using List = std::array<Int3, 5 * NUM_SEEDS>;

std::vector<List> FivefoldLists() {
  // In the order of the lists: for each seed x for four images, y, and z.
  std::vector<BigRat> b;
  std::vector<List> parts;
  auto AddPart = [&](const BigRat &value, std::initializer_list<int> plus,
                     std::initializer_list<int> minus, int axis) {
    const int64_t sign = BigRat::Sign(value);
    CHECK(BigRat::Abs(value) > BigRat(1, INVERSE_TOLERANCE)) << "No sign.";
    List part = {};
    for (int v : plus) part[v][axis] = sign;
    for (int v : minus) part[v][axis] = -sign;
    b.push_back(BigRat::Abs(value));
    parts.push_back(part);
  };

  const BigRat cosine(COSINE, DECIMALS), sine(SINE, DECIMALS);
  for (int s = 0; s < NUM_SEEDS; s++) {
    // Vertex 4k + s is seed s, turned k times.
    std::array<std::array<BigRat, 4>, 2> images;
    BigRat x(SEEDS[s][0], DECIMALS), y(SEEDS[s][1], DECIMALS);
    for (int k = 0; k < 4; k++) {
      images[0][k] = x;
      images[1][k] = y;
      const BigRat turned = cosine * x - sine * y;
      y = sine * x + cosine * y;
      x = turned;
    }
    for (int axis = 0; axis < 2; axis++) {
      for (int k = 0; k < 4; k++) {
        AddPart(images[axis][k], {4 * k + s}, {16 + s}, axis);
      }
    }
    AddPart(BigRat(SEEDS[s][2], DECIMALS), {s, 4 + s, 8 + s, 12 + s, 16 + s},
            {}, 2);
  }
  CHECK(b.size() == NUM_PARTS);

  std::vector<int64_t> m;
  int64_t total = LIST_D;
  BigRat sum(0);
  for (const BigRat &x : b) {
    const BigInt rounded =
      BigRat::Floor(x * BigRat(int64_t{1} << LIST_BITS) + BigRat(1, 2));
    m.push_back(rounded.ToInt().value() - 1);
    total += m.back();
    sum = sum + x;
  }

  // The weight of W_j is positive for all the solids:
  // b_j (d + sum_i m_i) - m_j sum_i b_i is linear in the b_i.
  for (int j = 0; j < NUM_PARTS; j++) {
    const BigRat change = BigRat(std::abs(total - m[j])) +
      BigRat(NUM_PARTS - 1) * BigRat(std::abs(m[j]));
    CHECK(b[j] * BigRat(total) - BigRat(m[j]) * sum >
          change * BigRat(1, INVERSE_TOLERANCE))
      << "A solid isn't between the lists.";
  }

  std::vector<List> lists;
  for (int j = 0; j < NUM_PARTS; j++) {
    List w = {};
    for (size_t v = 0; v < w.size(); v++) {
      for (int axis = 0; axis < 3; axis++) {
        for (int i = 0; i < NUM_PARTS; i++) {
          w[v][axis] += m[i] * parts[i][v][axis];
        }
        w[v][axis] += LIST_D * parts[j][v][axis];
      }
    }
    lists.push_back(w);
  }
  return lists;
}

void WriteNopert231() {
  Print("# Nopert #231. A multiple of each solid with exact fivefold symmetry "
        "whose\n"
        "# vertices are within 6 * 10^-16 of the published ones is a convex "
        "combination\n"
        "# of these {} lists of integer vertices.\n"
        "symmetry data-all-charts\n"
        "supports list\n"
        "cell 0 0 40 13\n"
        "multiplier_unit 4404222306\n"
        "domain 0 0 1\n"
        "domain 8 -11 0\n"
        "domain 8 11 0\n\n", NUM_PARTS);
  bool first = true;
  for (const List &list : FivefoldLists()) {
    if (!first) Print("list\n");
    first = false;
    for (const Int3 &v : list) Print("vertex {} {} {}\n", v[0], v[1], v[2]);
  }
}

}  // namespace

int main(int argc, char **argv) {
  ANSI::Init();
  CHECK(argc == 2) << "Usage: ./vertex-lists.exe NAME > solids/NAME.txt";
  const std::string_view name = argv[1];
  if (name == "snub-dodecahedron") {
    // x^2 / phi, phi x^2, phi x, -x / phi, phi and -1 / phi.
    WriteIcosahedral("snub dodecahedron", SnubDodecahedron(), {
        .b = {Over(2, {0, 0, 0, 0, -1, 1}),
              Over(2, {0, 0, 0, 0, 1, 1}),
              Over(2, {0, 0, 1, 1, 0, 0}),
              Over(2, {0, 0, 1, -1, 0, 0}),
              Over(2, {1, 1, 0, 0, 0, 0}),
              Over(2, {1, -1, 0, 0, 0, 0})},
        .m = {606215, 1587092, 1682755, -642756, 1784183, -681498},
        .d = 3});

  } else if (name == "pentagonal-hexecontahedron") {
    // A reduced basis of the lattice that the coordinates generate.
    WriteIcosahedral("pentagonal hexecontahedron", PentagonalHexecontahedron(), {
        .b = {Over(62, {-12, -2, 14, -8, -11, -7}),
              Over(62, {-13, 3, 10, 12, 1, -5}),
              Over(62, {23, 9, -1, 5, 3, -15}),
              Over(62, {-11, -7, -13, 3, -23, -9}),
              Over(62, {26, -6, 11, 7, -2, 10}),
              Over(62, {8, 22, 1, -5, -3, 15})},
        .m = {-693701, 306782, 404357, -1122432, 883302, 1182734},
        .d = 5});

  } else if (name == "snub-cube") {
    WriteSnubCube();

  } else if (name == "nopert231") {
    WriteNopert231();

  } else {
    LOG(FATAL) << "Unknown solid: " << name;
  }
  return 0;
}
