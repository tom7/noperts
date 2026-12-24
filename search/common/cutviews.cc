// Cuts the triangles of views of a codebdd.json along planes through the origin, and writes the parts as a new codebdd.json.
//
// For the views u in the plane n.u = 0 of a face with the normal n, this face is seen edge-on, and the outline of the shadow
// changes there. A certificate for a triangle of views with such a view inside is rarely good on both sides, so a search that
// starts from triangles without such views needs fewer leaves. The cuts are exact. pack5d --per_octant finds them again from the
// triangles alone (viewcut.h).
//
//   cutviews.exe PLANES IN.json OUT.json
// PLANES has one integer normal on each line ("a b c").

#include <cstdio>
#include <fstream>
#include <string>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "bignum/big.h"
#include "bignum/big-overloads.h"
#include "exact5d.h"
#include "tubeatlas5d.h"

using Triangle = exact5d::TriangleQ;
using Point = exact5d::VecQ;
using Polygon = std::vector<Point>;

static BigRat Dot(const Point &a, const Point &b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }

static BigRat AbsDet(const Triangle &t) {
  const Point &a = t[0], &b = t[1], &c = t[2];
  const BigRat det = a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]);
  return BigRat::Sign(det) < 0 ? BigRat(0) - det : det;
}

// The parts of a convex polygon on the two sides of the plane; one part if the plane does not meet the interior.
static void CutPolygon(const Polygon &p, const Point &normal, std::vector<Polygon> *out) {
  Polygon part[2];
  bool inside[2] = {false, false};
  for (size_t i = 0; i < p.size(); i++) {
    const Point &x = p[i], &y = p[(i + 1) % p.size()];
    const BigRat a = Dot(normal, x), b = Dot(normal, y);
    const int sa = BigRat::Sign(a), sb = BigRat::Sign(b);
    if (sa >= 0) part[0].push_back(x);
    if (sa <= 0) part[1].push_back(x);
    if (sa > 0) inside[0] = true;
    if (sa < 0) inside[1] = true;
    if (sa * sb < 0) {
      const BigRat s = a / (a - b);
      Point z = x;
      for (int k = 0; k < 3; k++) z[k] = x[k] + s * (y[k] - x[k]);
      part[0].push_back(z);
      part[1].push_back(z);
    }
  }
  for (int k = 0; k < 2; k++)
    if (inside[k]) out->push_back(std::move(part[k]));
}

static std::vector<Triangle> CutTriangle(const Triangle &t, const std::vector<Point> &normals) {
  std::vector<Polygon> polygons = {{t[0], t[1], t[2]}};
  for (const Point &normal : normals) {
    std::vector<Polygon> next;
    for (const Polygon &p : polygons) CutPolygon(p, normal, &next);
    polygons = std::move(next);
  }
  std::vector<Triangle> out;
  for (const Polygon &p : polygons)
    for (size_t i = 1; i + 1 < p.size(); i++) {
      Triangle part = t;
      part[0] = p[0];
      part[1] = p[i];
      part[2] = p[i + 1];
      out.push_back(part);
    }
  // All triangles lie in the plane of t, so the determinants measure the areas.
  BigRat sum(0);
  for (const Triangle &part : out) {
    CHECK(BigRat::Sign(AbsDet(part)) > 0);
    sum = sum + AbsDet(part);
  }
  CHECK(sum == AbsDet(t)) << "the parts do not fill the triangle";
  return out;
}

int main(int argc, char **argv) {
  CHECK(argc == 4) << "usage: cutviews.exe PLANES IN.json OUT.json";
  std::vector<Point> normals;
  std::ifstream planes(argv[1]);
  long long a, b, c;
  while (planes >> a >> b >> c) normals.push_back(Point{BigRat(a), BigRat(b), BigRat(c)});
  CHECK(planes.eof() && !normals.empty()) << argv[1] << ": three integers on each line";

  const auto atlas = tubeatlas5d::TubeAtlas::Load("none", argv[2]);
  CHECK(atlas.NumTriangles() == 4) << argv[2] << " should have one triangle for each octant";
  FILE *f = fopen(argv[3], "w");
  CHECK(f != nullptr) << argv[3];
  fprintf(f, "{\n \"codes\": [");
  int total = 0;
  for (int root = 0; root < 4; root++) {
    fprintf(f, "%s\n  {\"root\": %d, \"triangles\": [", root ? "," : "", root);
    int count = 0;
    for (const Triangle &t : CutTriangle(atlas.Triangle(root), normals)) {
      fprintf(f, "%s\n   [", count++ ? "," : "");
      for (int i = 0; i < 3; i++)
        fprintf(f, "%s{\"x\": \"%s\", \"y\": \"%s\", \"z\": \"%s\"}", i ? ", " : "", t[i][0].ToString().c_str(),
                t[i][1].ToString().c_str(), t[i][2].ToString().c_str());
      fprintf(f, "]");
    }
    fprintf(f, "]}");
    printf("octant %d: %d triangles\n", root, count);
    total += count;
  }
  fprintf(f, "\n ]\n}\n");
  CHECK(fclose(f) == 0) << argv[3];
  printf("%d triangles\n", total);
  return 0;
}
