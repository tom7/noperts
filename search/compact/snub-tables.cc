// THIS FILE ONLY: Uses APACHE 2.0 license. See search/APACHE20.txt.
// (Ported from two scripts that were derived from the Noperthedron
// formalization project, which is Apache-2.0.)
//
// Writes the tables for the statements about the snub dodecahedron and its
// dual, the pentagonal hexecontahedron:
//
//   proof/SnubDodecahedron/WikipediaSnubData.lean
//   proof/PentagonalHexecontahedron/PHStatementData.lean
//
// They have the 60 rotations of the icosahedron, as words in the two rotations
// that Wikipedia uses, and what shows which planes through three vertices of
// the snub dodecahedron are its faces. Everything is computed exactly. Lean
// checks all of it.
//
// Usage: ./snub-tables.exe PROOF_DIRECTORY

#include <algorithm>
#include <array>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "snub-field.h"
#include "util.h"

namespace {

constexpr int NUM_ROTATIONS = 60;

// The number (a + b sqrt(5)) / 4. All entries of the rotations are of this
// form.
struct Quarter {
  int a = 0, b = 0;
  bool operator==(const Quarter &other) const = default;
};

using Rotation = std::array<std::array<Quarter, 3>, 3>;

Rotation Times(const Rotation &x, const Rotation &y) {
  Rotation product;
  for (int i = 0; i < 3; i++) {
    for (int j = 0; j < 3; j++) {
      int a = 0, b = 0;
      for (int k = 0; k < 3; k++) {
        const Quarter &u = x[i][k], &v = y[k][j];
        a += u.a * v.a + 5 * u.b * v.b;
        b += u.a * v.b + u.b * v.a;
      }
      CHECK(a % 4 == 0 && b % 4 == 0);
      product[i][j] = {a / 4, b / 4};
    }
  }
  return product;
}

// The rotations, numbered in breadth-first order.
struct Group {
  std::vector<Rotation> rotations;
  // Rotation i > 0 is the generator with this number times the rotation with
  // the number parents[i] < i.
  std::vector<int> parents, generators;

  int Index(const Rotation &r) const {
    for (int i = 0; i < (int)rotations.size(); i++) {
      if (rotations[i] == r) return i;
    }
    return -1;
  }

  int Product(int i, int j) const {
    return Index(Times(rotations[i], rotations[j]));
  }

  int Inverse(int i) const {
    for (int j = 0; j < (int)rotations.size(); j++) {
      if (Product(i, j) == 0) return j;
    }
    LOG(FATAL) << "No inverse.";
  }
};

// The rotation by 72 degrees around (0, 1, phi), and the cyclic shift.
constexpr std::array<Rotation, 2> GENERATORS = {{
  {{{{{-1, 1}, {-1, -1}, {2, 0}}},
    {{{1, 1}, {2, 0}, {-1, 1}}},
    {{{-2, 0}, {-1, 1}, {1, 1}}}}},
  {{{{{0, 0}, {0, 0}, {4, 0}}},
    {{{4, 0}, {0, 0}, {0, 0}}},
    {{{0, 0}, {4, 0}, {0, 0}}}}}}};

Group MakeGroup() {
  Group group;
  Rotation identity;
  for (int i = 0; i < 3; i++) identity[i][i] = {4, 0};
  group.rotations = {identity};
  group.parents = {0};
  group.generators = {0};
  for (int i = 0; i < (int)group.rotations.size(); i++) {
    for (int g = 0; g < (int)GENERATORS.size(); g++) {
      const Rotation image = Times(GENERATORS[g], group.rotations[i]);
      if (group.Index(image) >= 0) continue;
      group.rotations.push_back(image);
      group.parents.push_back(i);
      group.generators.push_back(g);
    }
  }
  CHECK(group.rotations.size() == NUM_ROTATIONS);
  return group;
}

// Values of the numbers in the field.
class Values {
 public:
  Values() {
    const BigRat epsilon(BigInt(1), INVERSE_EPSILON);
    root5 = BigRat::Sqrt(BigRat(5), INVERSE_EPSILON);
    const BigRat phi_squared = (BigRat(3) + root5) * BigRat(1, 2);
    BigRat low(0), high(1);
    while (high - low > epsilon) {
      const BigRat middle = (low + high) * BigRat(1, 2);
      const BigRat square = middle * middle;
      if (square * middle + BigRat(2) * square < phi_squared) {
        low = middle;
      } else {
        high = middle;
      }
    }
    x = low;
  }

  // With an error much smaller than 2^-200, for the numbers here.
  BigRat Approximation(const Number &a) const {
    const BigRat c0 = a.c[0] + a.c[1] * root5;
    const BigRat c1 = a.c[2] + a.c[3] * root5;
    const BigRat c2 = a.c[4] + a.c[5] * root5;
    return c0 + x * (c1 + x * c2);
  }

  int Sign(const Number &a) const {
    if (a == Number()) return 0;
    const BigRat value = Approximation(a);
    CHECK(BigRat::Abs(value) > BigRat(BigInt(1), BigInt::LeftShift(
        BigInt(1), 200))) << "Too close to zero.";
    return BigRat::Sign(value);
  }

  BigRat root5, x;

 private:
  const BigInt INVERSE_EPSILON = BigInt::LeftShift(BigInt(1), 300);
};

// The snub dodecahedron. Vertex i is the image of vertex 0 under rotation i.
std::vector<Point> Vertices(const Group &group) {
  const Point start = SnubPoint();
  std::vector<Point> vertices;
  for (const Rotation &r : group.rotations) {
    Point image;
    for (int i = 0; i < 3; i++) {
      Point row;
      for (int j = 0; j < 3; j++) row[j] = Root5(r[i][j].a, r[i][j].b, 4);
      image[i] = Dot(row, start);
    }
    vertices.push_back(image);
  }
  return vertices;
}

using Face = std::vector<int>;

// Why the plane through vertex 0 and two others is that of a known face, or of
// none.
struct Pair {
  // The vertices that are the furthest from the plane, on both sides.
  int above = 0, below = 0;
  // If this isn't empty, the plane is that of a face. These are its vertices.
  Face face;
};

Pair MakePair(const Values &values, const std::vector<Point> &vertices,
              int j, int k) {
  const Point normal = Cross(Minus(vertices[j], vertices[0]),
                             Minus(vertices[k], vertices[0]));
  std::vector<Number> distances;
  for (const Point &v : vertices) {
    distances.push_back(Dot(normal, Minus(v, vertices[0])));
  }

  Pair pair;
  for (int i = 1; i < (int)vertices.size(); i++) {
    if (values.Sign(distances[i] - distances[pair.above]) > 0) pair.above = i;
    if (values.Sign(distances[i] - distances[pair.below]) < 0) pair.below = i;
  }

  if (values.Sign(distances[pair.above]) == 0 ||
      values.Sign(distances[pair.below]) == 0) {
    for (int i = 0; i < (int)vertices.size(); i++) {
      if (values.Sign(distances[i]) == 0) pair.face.push_back(i);
    }
  }
  return pair;
}

// The numbers of the vertices in the image of a face.
Face Image(const Group &group, int rotation, const Face &face) {
  Face image;
  for (int vertex : face) image.push_back(group.Product(rotation, vertex));
  return image;
}

std::vector<int> Stabilizer(const Group &group, const Face &face) {
  std::vector<int> stabilizer;
  for (int r = 0; r < NUM_ROTATIONS; r++) {
    Face image = Image(group, r, face);
    std::sort(image.begin(), image.end());
    if (image == face) stabilizer.push_back(r);
  }
  return stabilizer;
}

std::string List(const std::vector<int> &numbers) {
  std::string out = "[";
  for (int n : numbers) {
    std::format_to(std::back_inserter(out), "{}{}",
                   out.size() == 1 ? "" : ", ", n);
  }
  return out + "]";
}

std::string Lists(const std::vector<std::vector<int>> &lists) {
  std::string out;
  for (const std::vector<int> &list : lists) {
    if (!out.empty()) out += ", ";
    out += List(list);
  }
  return "[" + out + "]";
}

// The definition of a table with one line for each entry.
std::string Lines(std::string_view name, std::string_view type,
                  const std::vector<std::string> &lines) {
  std::string out = std::format("def {} : List (List {}) := [\n", name, type);
  for (int i = 0; i < (int)lines.size(); i++) {
    std::format_to(std::back_inserter(out), "  {}{}\n", lines[i],
                   i + 1 < (int)lines.size() ? "," : "]");
  }
  return out;
}

// The rotations as a tree of conditions, times 20.
std::string RotationTree(const Group &group, int begin, int end, int indent) {
  if (end - begin == 1) {
    std::string out;
    for (const auto &row : group.rotations[begin]) {
      for (const Quarter &q : row) {
        std::format_to(std::back_inserter(out), "{}⟨{}, {}, 0, 0⟩",
                       out.empty() ? "" : ", ", 5 * q.a, 5 * q.b);
      }
    }
    return "⟨" + out + "⟩";
  }

  const int middle = (begin + end) / 2;
  const std::string pad(indent, ' ');
  return std::format("if n < {} then\n{}  {}\n{}else\n{}  {}", middle,
                     pad, RotationTree(group, begin, middle, indent + 2), pad,
                     pad, RotationTree(group, middle, end, indent + 2));
}

std::string WikipediaTables(const Group &group, const Values &values) {
  std::vector<std::vector<int>> products;
  for (const Rotation &g : GENERATORS) {
    products.emplace_back();
    for (const Rotation &r : group.rotations) {
      products.back().push_back(group.Index(Times(g, r)));
    }
  }

  // The interval must be wider than what the bounds of sqrt(5) in Lean allow.
  const BigInt x = BigRat::Floor(
      values.x * BigRat(BigInt::Pow(BigInt(10), 24))) - BigInt(1);

  return std::format(
      "module\n\npublic import SnubDodecahedron.IcoField\n\n@[expose] public section"
      "\n\n/-!\n# The rotations of Wikipedia's snub dodecahedron (generated)\n"
      "\nGenerated by `search/compact/snub-tables.cc`; do not edit. "
      "`SnubDodecahedron.WikipediaSnub`\nchecks all of it. Entries are in units of "
      "1/20.\n-/\n\nnamespace Noperts\n\n"
      "/-- The rotation group generated by Wikipedia's M₁ and M₂, times 20; "
      "element\n0 is the identity, and element h > 0 is `wikiGen[wikiBfsGen[h]]"
      " * element\nwikiBfsParent[h]` (left multiplication, so each is a word "
      "applied to p). -/\ndef wikiEntry (n : Nat) : M3 :=\n  {}\n\n"
      "def wikiBfsParent : List Nat := {}\n\n"
      "def wikiBfsGen : List Nat := {}\n\n"
      "/-- `wikiLeftMul[k][g]`: the index of generator k (M₁, M₂) times "
      "element g. -/\ndef wikiLeftMul : List (List Nat) := {}\n\n"
      "/-- ξ (Wikipedia's, the real root of x³ + 2x² − φ²) lies in\n"
      "[xiWLoNum, xiWLoNum + 3] / 10²⁴. -/\ndef xiWLoNum : Nat := {}\n\n"
      "end Noperts\n",
      RotationTree(group, 0, NUM_ROTATIONS, 2), List(group.parents),
      List(group.generators), Lists(products), x.ToString());
}

// The multiples of 2^-64 that enclose the coordinates, as numerators.
std::string Box(const Values &values, const Point &v, int sign) {
  const BigRat unit(BigInt::LeftShift(BigInt(1), 64));
  std::string out;
  for (const Number &coordinate : v) {
    // Rounded toward zero, and then by one more unit outward.
    const BigRat bound =
      values.Approximation(coordinate) * unit + BigRat(16 * sign);
    const BigInt rounded = BigRat::Sign(bound) < 0 ? BigRat::Ceil(bound) :
      BigRat::Floor(bound);
    std::format_to(std::back_inserter(out), "{}{}", out.empty() ? "" : ", ",
                   (rounded + BigInt(sign)).ToString());
  }
  return "[" + out + "]";
}

std::string DualTables(const Group &group, const Values &values) {
  const std::vector<Point> vertices = Vertices(group);

  std::vector<std::string> low, high;
  for (const Point &v : vertices) {
    low.push_back(Box(values, v, -1));
    high.push_back(Box(values, v, 1));
  }

  std::vector<int> inverses;
  for (int i = 0; i < NUM_ROTATIONS; i++) inverses.push_back(group.Inverse(i));

  std::vector<std::vector<Pair>> pairs(NUM_ROTATIONS,
                                       std::vector<Pair>(NUM_ROTATIONS));
  std::vector<Face> faces;
  for (int j = 1; j < NUM_ROTATIONS; j++) {
    for (int k = j + 1; k < NUM_ROTATIONS; k++) {
      pairs[j][k] = MakePair(values, vertices, j, k);
      const Face &face = pairs[j][k].face;
      if (!face.empty() &&
          std::find(faces.begin(), faces.end(), face) == faces.end()) {
        faces.push_back(face);
      }
    }
  }
  CHECK(faces.size() == 5);

  // One face of each kind: the pentagon, a triangle without symmetries, and a
  // triangle on an axis.
  std::vector<Face> base_faces, stabilizers;
  for (int order : {5, 1, 3}) {
    for (const Face &face : faces) {
      const std::vector<int> stabilizer = Stabilizer(group, face);
      if ((int)stabilizer.size() == order) {
        base_faces.push_back(face);
        stabilizers.push_back(stabilizer);
        break;
      }
    }
  }
  CHECK(base_faces.size() == 3);

  // For a face: its kind, the rotation, and which vertices the three are.
  auto FaceEntry = [&](int j, int k) -> std::vector<int> {
    for (int kind = 0; kind < 3; kind++) {
      for (int r = 0; r < NUM_ROTATIONS; r++) {
        const Face image = Image(group, r, base_faces[kind]);
        std::vector<int> entry = {2, kind, r};
        for (int vertex : {0, j, k}) {
          for (int i = 0; i < (int)image.size(); i++) {
            if (image[i] == vertex) entry.push_back(base_faces[kind][i]);
          }
        }
        if (entry.size() == 6) return entry;
      }
    }
    LOG(FATAL) << "Not a face.";
  };

  std::vector<std::string> pair_lines;
  for (int j = 0; j < NUM_ROTATIONS; j++) {
    std::string line;
    for (int k = 0; k < NUM_ROTATIONS; k++) {
      std::vector<int> entry = {0};
      if (0 < j && j < k) {
        const Pair &pair = pairs[j][k];
        entry = pair.face.empty() ?
          std::vector<int>{1, pair.above, pair.below} : FaceEntry(j, k);
      }
      if (k > 0) line += ", ";
      line += List(entry);
    }
    pair_lines.push_back(line);
  }

  return std::format(
      "module\n\npublic import SnubDodecahedron.WikipediaSnubData\n\n@[expose] public "
      "section\n\n/-!\n# Certificate data for the pentagonal hexecontahedron's "
      "statement (generated)\n\nGenerated by `search/compact/snub-tables.cc`; "
      "do not edit. Poles.lean checks\nall of it.\n-/\n\n"
      "namespace PentagonalHexecontahedron\n\n"
      "/-- Boxes around the vertices of the snub dodecahedron: the lower "
      "bounds, times 2^64. -/\n{}\n"
      "/-- The upper bounds, times 2^64. -/\n{}\n"
      "/-- The inverses in the group of `wikiEntry`. -/\n"
      "def wikiInvIndex : List Nat := {}\n\n"
      "/-- For each pair (j, k) of vertices, why the plane through vertices "
      "0, j and k\nis that of a known face, or of none:\n"
      "* [0]: j = 0 or j ≥ k. (The pair (k, j) has another entry.)\n"
      "* [1, a, b]: vertices a and b are on different sides of the plane.\n"
      "* [2, o, h, m₀, m₁, m₂]: 0, j and k are the images of vertices m₀, m₁ "
      "and m₂ of\nthe face `baseFace[o]` under rotation h. -/\n{}\n"
      "/-- The vertices of one face of each kind: the pentagon, a triangle "
      "that isn't on\nan axis, and one on an axis of order 3. -/\n"
      "def baseFace : List (List Nat) := {}\n\n"
      "/-- The rotations of these faces to themselves. -/\n"
      "def baseStab : List (List Nat) := {}\n\n"
      "end PentagonalHexecontahedron\n",
      Lines("snubBoxLoZ", "Int", low), Lines("snubBoxHiZ", "Int", high),
      List(inverses), Lines("pairCert", "Nat", pair_lines),
      Lists(base_faces), Lists(stabilizers));
}

void Write(std::string_view directory, std::string_view name,
           const std::string &text) {
  const std::string path = Util::DirPlus(directory, name);
  CHECK(Util::WriteFile(path, text)) << "Can't write " << path;
  Print("Wrote {}\n", path);
}

}  // namespace

int main(int argc, char **argv) {
  ANSI::Init();
  CHECK(argc == 2) << "Usage: ./snub-tables.exe PROOF_DIRECTORY";
  const Group group = MakeGroup();
  const Values values;
  Write(argv[1], "SnubDodecahedron/WikipediaSnubData.lean",
        WikipediaTables(group, values));
  Write(argv[1], "PentagonalHexecontahedron/PHStatementData.lean",
        DualTables(group, values));
  return 0;
}
