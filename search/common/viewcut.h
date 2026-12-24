// Cuts of a triangle of views that lead to a given set of triangles (the tiles, e.g. the view triangles of a search that were cut
// along the planes of the faces). The tables have a row for a cut from a corner to a rational point of the opposite side (Lean
// FarTree.Row.viewCut). CutTree finds such cuts from the tiles alone, so the search does not have to record how it made them.
//
// Any tiles will do that cover the triangle; they may be fans of polygons, and they need not come from cuts. A leaf of the tree lies
// in one tile. It is often equal to it, but a tile can also be divided among several leaves.

#ifndef _NOPERT_VIEWCUT_H
#define _NOPERT_VIEWCUT_H

#include <algorithm>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "bignum/big.h"
#include "bignum/big-overloads.h"
#include "exact5d.h"

namespace viewcut {

using Triangle = exact5d::TriangleQ;
using Point = exact5d::VecQ;

struct Node {
  Triangle tri;
  // A leaf: the tile that contains tri, and whether tri is this tile, with the same order of the corners.
  int tile = -1;
  bool same = false;
  // Otherwise tri is cut at P = (1 - s) tri[side] + s tri[side + 1]. In the child `lower`, P replaces the corner side + 1, and in
  // `upper` the corner side.
  int side = 0;
  BigRat s{0};
  int lower = -1, upper = -1;
};

inline int DetSign(const Point &a, const Point &b, const Point &c) {
  return BigRat::Sign(a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) +
                      a[2] * (b[0] * c[1] - b[1] * c[0]));
}

// The line through a and b, as a linear form.
inline Point Line(const Point &a, const Point &b) {
  return Point{a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]};
}
inline BigRat Value(const Point &line, const Point &p) {
  return line[0] * p[0] + line[1] * p[1] + line[2] * p[2];
}
// Whether the line meets the interior of the triangle.
inline bool Crosses(const Point &line, const Triangle &t) {
  int lo = 0, hi = 0;
  for (int i = 0; i < 3; i++) {
    const int s = BigRat::Sign(Value(line, t[i]));
    lo = std::min(lo, s);
    hi = std::max(hi, s);
  }
  return lo < 0 && hi > 0;
}

inline bool Contains(const Triangle &outer, const Triangle &inner) {
  const int o = DetSign(outer[0], outer[1], outer[2]);
  for (int i = 0; i < 3; i++)
    for (int k = 0; k < 3; k++)
      if (DetSign(outer[i], outer[(i + 1) % 3], inner[k]) * o < 0) return false;
  return true;
}

// Whether the interiors meet. (Otherwise a side of one of the triangles separates them.)
inline bool Overlap(const Triangle &a, const Triangle &b) {
  auto separated = [](const Triangle &p, const Triangle &q) {
    const int o = DetSign(p[0], p[1], p[2]);
    for (int i = 0; i < 3; i++) {
      bool out = true;
      for (int k = 0; k < 3; k++) out = out && DetSign(p[i], p[(i + 1) % 3], q[k]) * o <= 0;
      if (out) return true;
    }
    return false;
  };
  return !separated(a, b) && !separated(b, a);
}

// All corners must lie in one plane that does not contain the origin, as those of the views of an octant do.
class CutTree {
 public:
  // Nodes in breadth-first order; node 0 is the triangle `root`. Fails (CHECK) if the tiles do not cover it.
  static std::vector<Node> Make(const Triangle &root, const std::vector<Triangle> &tiles) {
    for (const Triangle &t : tiles) CHECK(DetSign(t[0], t[1], t[2]) != 0) << "a view triangle has no interior";
    std::vector<Node> nodes = {Node{.tri = root}};
    std::vector<Todo> todo(1);
    for (size_t q = 0; q < nodes.size(); q++) {
      Todo next;
      if (!Step(tiles, todo[q], &nodes[q], &next)) continue;
      const Node &n = nodes[q];
      const int j = (n.side + 1) % 3;
      Point p;
      for (int c = 0; c < 3; c++) p[c] = (BigRat(1) - n.s) * n.tri[n.side][c] + n.s * n.tri[j][c];
      Node lower{.tri = n.tri}, upper{.tri = n.tri};
      lower.tri[j] = p;
      upper.tri[n.side] = p;
      nodes[q].lower = nodes.size();
      nodes[q].upper = nodes.size() + 1;
      nodes.push_back(lower);
      nodes.push_back(upper);
      todo.push_back(next);
      todo.push_back(next);
    }
    return nodes;
  }

 private:
  // A line that must be cut next, if it still crosses the triangle.
  struct Todo {
    bool forced = false;
    Point line;
  };

  // Sets the cut from the corner k along the line, which passes through this corner.
  static void CutFrom(int k, const Point &line, Node *n) {
    n->side = (k + 1) % 3;
    const BigRat a = Value(line, n->tri[n->side]), b = Value(line, n->tri[(k + 2) % 3]);
    n->s = a / (a - b);
  }

  // Makes the node a leaf (false), or sets its cut (true).
  static bool Step(const std::vector<Triangle> &tiles, const Todo &todo, Node *n, Todo *next) {
    std::vector<int> over;
    for (int i = 0; i < (int)tiles.size(); i++) {
      if (!Overlap(tiles[i], n->tri)) continue;
      if (Contains(tiles[i], n->tri)) {
        n->tile = i;
        n->same = true;
        for (int k = 0; k < 3; k++)
          for (int c = 0; c < 3; c++) n->same = n->same && tiles[i][k][c] == n->tri[k][c];
        return false;
      }
      over.push_back(i);
    }
    auto num_crossed = [&](const Point &line) {
      int r = 0;
      for (int i : over) r += Crosses(line, tiles[i]) ? 1 : 0;
      return r;
    };
    // The cuts for a line. If it passes through no corner, then it needs two: first from a corner to one of its two points on the
    // sides, and then (in one child) from this point along the line.
    auto cuts_for = [&](const Point &line, Node *best_node, bool *second) {
      int sign[3];
      for (int k = 0; k < 3; k++) sign[k] = BigRat::Sign(Value(line, n->tri[k]));
      for (int k = 0; k < 3; k++) {
        if (sign[k] == 0) {
          CutFrom(k, line, best_node);
          *second = false;
          return 0;
        }
      }
      *second = true;
      int k = 0;  // the corner that is alone on its side
      while (sign[k] == sign[(k + 1) % 3] || sign[k] == sign[(k + 2) % 3]) k++;
      int best = -1;
      for (int other = 1; other <= 2; other++) {
        // From the corner k + other to the point of the line on the side of k and the third corner.
        const int from = (k + other) % 3, third = (k + 3 - other) % 3;
        const BigRat a = Value(line, n->tri[k]), b = Value(line, n->tri[third]);
        const BigRat s = a / (a - b);
        Point p;
        for (int c = 0; c < 3; c++) p[c] = (BigRat(1) - s) * n->tri[k][c] + s * n->tri[third][c];
        const Point diagonal = Line(n->tri[from], p);
        const int crossed = num_crossed(diagonal);
        if (best < 0 || crossed < best) {
          best = crossed;
          CutFrom(from, diagonal, best_node);
        }
      }
      return best;
    };

    bool second = false;
    if (todo.forced && Crosses(todo.line, n->tri)) {
      cuts_for(todo.line, n, &second);
      if (second) *next = todo;
      return true;
    }
    // The line of a side of a tile that divides the fewest tiles.
    int best = -1;
    for (int i : over) {
      for (int k = 0; k < 3; k++) {
        const Point line = Line(tiles[i][k], tiles[i][(k + 1) % 3]);
        if (!Crosses(line, n->tri)) continue;
        Node cut = *n;
        bool two = false;
        const int extra = cuts_for(line, &cut, &two);
        const int score = 4 * (num_crossed(line) + extra) + (two ? 1 : 0);
        if (best >= 0 && score >= best) continue;
        best = score;
        n->side = cut.side;
        n->s = cut.s;
        next->forced = two;
        next->line = line;
      }
    }
    CHECK(best >= 0) << "the view triangles do not cover their octant";
    return true;
  }
};

}  // namespace viewcut

#endif
