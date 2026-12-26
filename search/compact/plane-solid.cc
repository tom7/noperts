// Writes the files of the solids with eight and nine faces: the vertices of the
// polytope { v : n.v <= 1000 for all normals n } for a few integer normals.
//
// Three planes meet in each vertex. The vertices are rational; the file has the
// numerators for their common denominator. Their order is that of the triples
// of planes, as in the Lean files with the same normals.

#include <array>
#include <cstdint>
#include <optional>
#include <string_view>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "vec3.h"

namespace {

constexpr int64_t OFFSET = 1000;

struct PlaneSolid {
  std::string_view name;
  // The normals, and their name in proof/MinimalityExtra.lean.
  std::string_view lean_name;
  std::vector<Int3> normals;
  // The regions near the identity are the cube |w_i| <= 1 / cube, and three
  // cuboids with |w_i| <= 1 / side for one i, and 1 / other for the others.
  // They are in the ball |w| <= 1 / ball.
  int ball = 0;
  int cube = 0;
  int side = 0;
  int other = 0;
};

using RationalPoint = std::array<BigRat, 3>;

// a . (b x c)
BigInt Determinant(const Int3 &a, const Int3 &b, const Int3 &c) {
  auto Product = [](int64_t x, int64_t y, int64_t z) {
    return BigInt(x) * BigInt(y) * BigInt(z);
  };
  BigInt sum(0);
  for (int i = 0; i < 3; i++) {
    const int j = (i + 1) % 3, k = (i + 2) % 3;
    sum = sum + Product(a[i], b[j], c[k]) - Product(a[i], b[k], c[j]);
  }
  return sum;
}

// The point in three planes, by Cramer's rule, if there is exactly one.
std::optional<RationalPoint> Intersection(const std::array<Int3, 3> &normals) {
  const auto &[a, b, c] = normals;
  const BigInt determinant = Determinant(a, b, c);
  if (determinant == BigInt(0)) return std::nullopt;

  RationalPoint point;
  for (int axis = 0; axis < 3; axis++) {
    // The columns are the coordinates of the normals; replace one of them.
    std::array<Int3, 3> replaced = normals;
    for (Int3 &normal : replaced) normal[axis] = OFFSET;
    point[axis] = BigRat(Determinant(replaced[0], replaced[1], replaced[2]),
                         determinant);
  }
  return point;
}

bool Inside(const std::vector<Int3> &normals, const RationalPoint &point) {
  for (const Int3 &n : normals) {
    const BigRat product = BigRat(n[0]) * point[0] + BigRat(n[1]) * point[1] +
      BigRat(n[2]) * point[2];
    if (product > BigRat(OFFSET)) return false;
  }
  return true;
}

std::vector<RationalPoint> Vertices(const std::vector<Int3> &normals) {
  const int num = (int)normals.size();
  std::vector<RationalPoint> vertices;
  for (int i = 0; i < num; i++) {
    for (int j = i + 1; j < num; j++) {
      for (int k = j + 1; k < num; k++) {
        const std::optional<RationalPoint> point =
          Intersection({normals[i], normals[j], normals[k]});
        if (point.has_value() && Inside(normals, *point)) {
          vertices.push_back(*point);
        }
      }
    }
  }
  // Otherwise a vertex is in more than three planes, and is here twice.
  CHECK(vertices.size() == 2 * normals.size() - 4);
  return vertices;
}

void WriteCuboid(std::string_view name, int a, int b, int c) {
  Print("region {}\n"
        "rot {} 0 0 1\n"
        "rot 0 {} 0 1\n"
        "rot 0 0 {} 1\n", name, a, b, c);
}

void Write(const PlaneSolid &solid) {
  const std::vector<RationalPoint> vertices = Vertices(solid.normals);
  BigInt denominator(1);
  for (const RationalPoint &v : vertices) {
    for (const BigRat &x : v) {
      denominator = BigInt::LCM(denominator, x.Parts().second);
    }
  }

  Print("# The solid with {} faces, {} vertices and no symmetry. Its planes "
        "are given by\n"
        "# {} in proof/MinimalityExtra.lean. The vertices are\n"
        "# rational; these are the numerators for the common denominator, "
        "which has {}\n"
        "# binary digits.\n"
        "symmetry none\n\n",
        solid.name, vertices.size(), solid.lean_name,
        BigInt::NumBits(denominator));
  for (const RationalPoint &v : vertices) {
    Print("vertex");
    for (const BigRat &x : v) {
      const auto &[numerator, own_denominator] = x.Parts();
      Print(" {}", (numerator * BigInt::DivExact(denominator, own_denominator))
            .ToString());
    }
    Print("\n");
  }

  Print("\n# Four boxes in the ball |w| <= 1/{}.\n", solid.ball);
  WriteCuboid("near", solid.cube, solid.cube, solid.cube);
  WriteCuboid("near-x", solid.side, solid.other, solid.other);
  WriteCuboid("near-y", solid.other, solid.side, solid.other);
  WriteCuboid("near-z", solid.other, solid.other, solid.side);
}

}  // namespace

int main(int argc, char **argv) {
  ANSI::Init();
  CHECK(argc == 2) << "Usage: ./plane-solid.exe NAME > solids/NAME.txt";
  const std::string_view name = argv[1];
  if (name == "eight-faces") {
    Write({.name = "eight",
           .lean_name = "eightFaceNopertNormals",
           .normals = {{1059, 1200, 795}, {-1234, 1826, -1082},
                       {-1323, -555, -1746}, {409, -1547, -585},
                       {-1675, -298, 610}, {1425, -528, 542},
                       {-534, -262, 1606}, {1047, 1438, -931}},
           .ball = 768, .cube = 1331, .side = 1021, .other = 1649});

  } else if (name == "nine-faces") {
    Write({.name = "nine",
           .lean_name = "nineFaceNormals",
           .normals = {{124, 2009, 908}, {1943, 106, -6}, {-844, 879, 2019},
                       {1022, 1015, -1591}, {-704, 1031, -1119},
                       {1575, -1412, 109}, {-1479, -273, -1440},
                       {-15, -1543, 1175}, {-1397, -1431, 275}},
           .ball = 256, .cube = 444, .side = 340, .other = 551});

  } else {
    LOG(FATAL) << "Unknown solid: " << name;
  }
  return 0;
}
