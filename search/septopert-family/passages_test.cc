#include "passages.h"

#include <format>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "ansi.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "util.h"

using namespace passages;

// All members in the rows.
static std::vector<Member> AllMembers() {
  std::vector<Member> out;
  for (const auto &for_a : AllRows())
    for (const auto &for_b : for_a)
      for (const Row &row : for_b)
        for (int i = 0; i < row.num; i++)
          out.push_back({row.a, row.b, row.c, row.d0 + i});
  return out;
}

// The rows have the same members as four plain loops, in the same order.
static void TestAllRows() {
  std::vector<Member> expected;
  for (int a = -RANGE; a <= RANGE; a++)
    for (int b = -RANGE; b <= RANGE; b++)
      for (int c = -RANGE; c <= RANGE; c++)
        for (int d = -RANGE; d <= RANGE; d++) {
          const int h = a + 2 * b, k = c + 2 * d;
          const Member m = {a, b, c, d};
          bool ok = h > 0 && (h < k || (h == k && a <= c));
          for (int x : m) for (int y : m) ok = ok && x - y <= RANGE;
          if (ok) expected.push_back(m);
        }
  const std::vector<Member> members = AllMembers();
  CHECK(members == expected);
  CHECK(members.size() == 22493) << members.size();
  int hull = 0;
  for (const Member &m : members) if (InHull(m)) hull++;
  CHECK(hull == 6524) << hull;
}

static void TestInHull() {
  CHECK(InHull({1, 1, 2, 5}));
  CHECK(InHull({1, 2, 5, 5}));
  // A small triangle between a large one and the apex.
  CHECK(InHull({2, 1, 12, 0}));
  // A turned triangle that is a little too large, and one that just fits.
  CHECK(!InHull({-1, 5, 11, 0}));
  CHECK(InHull({0, 4, 12, 0}));
}

static void TestPrimitive() {
  CHECK(Primitive({-2, 4, 0, 6}) == (Member{-1, 2, 0, 3}));
  CHECK(Primitive({3, 5, 9, 12}) == (Member{3, 5, 9, 12}));
}

// Finds a rule for one member, and tests it.
static void TestSearch() {
  const Member m = {-1, 5, 11, 0};
  ArcFour rc("test");
  ViewsD best;
  double room = 0.0;
  for (int i = 0; i < 20; i++) {
    ViewsD start;
    for (double &x : start.outer) x = (double)rc.Byte() - 127.5;
    for (double &x : start.inner) x = (double)rc.Byte() - 127.5;
    const ViewsD views = Improve(&rc, m, start, 1000);
    CHECK(Room(views, m) >= Room(start, m));
    if (Room(views, m) > room) {
      best = views;
      room = Room(views, m);
    }
  }
  CHECK(room > 0.0);

  const std::optional<ViewsI> views = Round(best, m, 0.5);
  CHECK(views.has_value());
  CHECK(Room(ToDouble(views.value()), m) >= 0.5 * room);

  const std::vector<int> outline = Outline(ToDouble(views.value()), m);
  const std::vector<Member> members = {m};
  const auto [num, rule] = BestRule(views.value(), outline, members);
  CHECK(num == 1);
  CHECK(IsSmall(rule));
  CHECK(Works(rule, m));
  // The test doesn't depend on the scale.
  CHECK(Works(rule, {-2, 10, 22, 0}));

  // The other orientation.
  Rule reversed = rule;
  reversed.outline = std::vector<int>(outline.rbegin(), outline.rend());
  CHECK(!Works(reversed, m));
  // Far away.
  Rule moved = rule;
  moved.tx[2] += 1 << 20;
  CHECK(!Works(moved, m));
  // The same views for both shadows.
  Rule same = rule;
  same.views.inner = same.views.outer;
  same.tx = same.ty = {0, 0, 0, 0};
  CHECK(!Works(same, m));
}

int main(int argc, char **argv) {
  ANSI::Init();
  TestAllRows();
  TestInHull();
  TestPrimitive();
  TestSearch();
  Print("OK\n");
  return 0;
}
