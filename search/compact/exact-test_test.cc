#include "exact-test.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <string>
#include <vector>

#include "ansi.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "box.h"
#include "certificate.h"
#include "randutil.h"
#include "solid.h"
#include "vec3.h"

static Solid Septopert() { return ReadSolid("solids/septopert.txt"); }

// How far the inner solid reaches beyond the outer one, for the directions
// n x c_s together, divided by the size of the pose; from the definition.
static double Excess(const Solid &solid, const Witness &witness,
                     const Vec3 &n, const std::array<double, 4> &quat) {
  const auto &[t, x, y, z] = quat;
  const Vec3 u = {x, y, z};
  std::vector<Contact> contacts = witness.contacts;
  contacts.push_back({witness.balance, witness.BalanceVector()});
  double excess = 0.0;
  for (const Contact &contact : contacts) {
    const Vec3 d = Cross(n, ToDouble(contact.c));
    const Vec3 v = ToDouble(solid.vertices[contact.vertex]);
    const Vec3 image =
      Add(Add(Scale(v, t * t - Dot(u, u)), Scale(u, 2.0 * Dot(u, v))),
          Scale(Cross(u, v), 2.0 * t));
    double support = -1.0e300;
    for (const Int3 &w : solid.vertices) {
      support = std::max(support, Dot(d, ToDouble(w)));
    }
    excess += Dot(d, image) - (t * t + Dot(u, u)) * support;
  }
  return excess;
}

static double RandIn(ArcFour *rc, const Interval &side) {
  return (side.lo + RandDouble(rc) * side.Width()) / UNIT;
}

// All leaves of the certificate pass the test, and poses in their boxes are
// excluded by the definition.
static void TestCertificate() {
  ArcFour rc("exact");
  const Solid solid = Septopert();
  int num_wrong_accepted = 0, num = 0;
  for (const RootTree &root : ReadCertificate("test-certificate.txt")) {
    BitReader reader(root.tree);
    ReadTree(solid, RootBox(solid, root.rotation_chart), &reader,
             [&](const CertificateLeaf &leaf) {
      if (leaf.type != CertificateLeaf::WITNESS) return;
      CHECK(Excludes(solid, leaf.box, leaf.witness));

      // A wrong witness, which could still be correct by accident.
      if (!leaf.witness.contacts.empty()) {
        Witness wrong = leaf.witness;
        wrong.contacts[0].c = Scale<int64_t>(wrong.contacts[0].c, -1);
        if (Excludes(solid, leaf.box, wrong)) num_wrong_accepted++;
        num++;
      }

      // With multipliers the pose would have to be in the cell.
      if (!leaf.witness.multipliers.empty()) return;
      for (int i = 0; i < 10; i++) {
        const double p = RandIn(&rc, leaf.box.side[0]);
        const double q = RandIn(&rc, leaf.box.side[1]);
        if (q > p) continue;
        std::array<double, 4> quat = {1.0, RandIn(&rc, leaf.box.side[2]),
                                      RandIn(&rc, leaf.box.side[3]),
                                      RandIn(&rc, leaf.box.side[4])};
        std::swap(quat[0], quat[leaf.box.chart]);
        CHECK(Excess(solid, leaf.witness, {1.0, p, q}, quat) > 0.0);
      }
    });
  }
  CHECK(num > 1000);
  CHECK(num_wrong_accepted < num / 100);
}

// The largest numbers that are allowed. A solid that is scaled by a power of
// two must give the same result, if there is no overflow; and the test must
// agree with floating point.
static void TestLargeNumbers() {
  ArcFour rc("large");
  for (int i = 0; i < 2000; i++) {
    Solid small, large;
    for (int s = 0; s < MAX_VERTICES; s++) {
      Int3 v;
      for (int64_t &x : v) x = (int64_t)RandTo(&rc, 3) - 1;
      small.vertices.push_back(v);
      large.vertices.push_back(Scale(v, MAX_COORDINATE));
    }
    Witness witness{.balance = 0};
    // Mostly the same vector, so that the sums are large.
    for (int s = 1; s <= MAX_STORED_CONTACTS; s++) {
      const int64_t sign = RandTo(&rc, 8) == 0 ? -1 : 1;
      witness.contacts.push_back(
          {s, {sign * 32767, -sign * 32767, sign * 32767}});
    }

    Box box{.chart = (int)RandTo(&rc, 4)};
    for (Interval &side : box.side) {
      side.lo = RandTo(&rc, 2) == 0 ? -UNIT : UNIT - 2;
      side.hi = side.lo + 2;
    }
    const bool result = Excludes(large, box, witness);
    CHECK(result == Excludes(small, box, witness));
    if (result) {
      const Vec3 n = {1.0, box.side[0].lo / (double)UNIT,
                      box.side[1].lo / (double)UNIT};
      std::array<double, 4> quat;
      for (int j = 0; j < 4; j++) {
        quat[j] = RotationCorner(box, 0)[j] / (double)UNIT;
      }
      CHECK(Excess(large, witness, n, quat) > 0.0);
    }
  }
}

// The leaves of the certificate with the largest numbers: more vertices, and
// larger coordinates and witnesses. They are still correct.
static void TestLargeLeaves() {
  Solid solid = Septopert();
  static constexpr int64_t FACTOR = 1 << 17;
  for (Int3 &v : solid.vertices) v = Scale(v, FACTOR);
  solid.multiplier_unit = FACTOR;
  solid.vertices.resize(MAX_VERTICES, Int3{0, 0, 0});
  for (const RootTree &root : ReadCertificate("test-certificate.txt")) {
    const Solid small = Septopert();
    BitReader reader(root.tree);
    ReadTree(small, RootBox(small, root.rotation_chart), &reader,
             [&](const CertificateLeaf &leaf) {
      if (leaf.type != CertificateLeaf::WITNESS) return;
      Witness large = leaf.witness;
      while (FitsFormat(large)) {
        for (Contact &contact : large.contacts) {
          contact.c = Scale<int64_t>(contact.c, 2);
        }
        for (int64_t &x : large.multipliers) x *= 2;
      }
      for (Contact &contact : large.contacts) {
        for (int64_t &x : contact.c) x /= 2;
      }
      for (int64_t &x : large.multipliers) x /= 2;
      CHECK(Excludes(solid, leaf.box, large));
    });
  }
}

// The test with big integers and the one with rounded vertices, for a much
// larger copy of the solid, and for random witnesses too. (The copy only passes
// more easily, because of |u|^2.) There is a second list of vertices, which
// changes the result for some witnesses.
static void TestExactLists() {
  Solid solid = Septopert();
  for (Int3 &v : solid.vertices) v = Scale<int64_t>(v, 1000);
  solid.multiplier_unit = 1000;
  std::vector<Int3> other = solid.vertices;
  other[0][0] += 30;
  other[3][1] -= 30;
  solid.other_lists = {other};
  // The vertices are the nearest integers for a copy of this size.
  Solid large = solid;
  const BigInt factor = BigInt::Pow(BigInt(10), 100);
  for (const std::vector<Int3> &list : {solid.vertices, other}) {
    large.exact_lists.emplace_back();
    for (const Int3 &v : list) {
      large.exact_lists.back().push_back(
          {factor * v[0], factor * v[1], factor * v[2]});
    }
  }
  large.exact_multiplier_unit = factor * solid.multiplier_unit;
  Solid first = large;
  first.other_lists.clear();
  first.exact_lists.resize(1);
  int accepted = 0, rejected = 0, differences = 0, by_other = 0;
  ArcFour rc("exact lists");
  for (const RootTree &root : ReadCertificate("test-certificate.txt")) {
    BitReader reader(root.tree);
    ReadTree(Septopert(), RootBox(solid, root.rotation_chart), &reader,
             [&](const CertificateLeaf &leaf) {
      if (leaf.type != CertificateLeaf::WITNESS) return;
      Witness witness = leaf.witness;
      // Some leaves only have multipliers.
      if (witness.contacts.empty()) return;
      for (int i = 0; i < 4; i++) {
        const bool small_result = Excludes(solid, leaf.box, witness);
        const bool large_result = Excludes(large, leaf.box, witness);
        CHECK(large_result || !small_result);
        const bool first_result = Excludes(first, leaf.box, witness);
        CHECK(first_result || !large_result);
        if (first_result != large_result) by_other++;
        if (large_result) accepted++; else rejected++;
        if (large_result != small_result) differences++;
        Contact &contact = witness.contacts[RandTo(&rc,
                                                   witness.contacts.size())];
        contact.c[RandTo(&rc, 3)] += (int)RandTo(&rc, 3) - 1;
      }
    });
  }
  Print("Large copy: {} accepted, {} rejected, {} differences\n",
        accepted, rejected, differences);
  CHECK(accepted > 1000 && rejected > 1000 && by_other > 10);
  CHECK(differences < accepted / 100);
}

// At the identity every solid fits.
static void TestIdentity() {
  const Solid solid = Septopert();
  Box box;
  box.side = {Interval{0, UNIT}, Interval{-UNIT, 0}, Interval{-2, 2},
              Interval{-2, 2}, Interval{-2, 2}};
  ArcFour rc("identity");
  for (int i = 0; i < 1000; i++) {
    Witness witness{.balance = 6};
    for (int s = 0; s < 3; s++) {
      Contact contact{.vertex = (int)RandTo(&rc, 6)};
      for (int64_t &x : contact.c) x = (int64_t)RandTo(&rc, 21) - 10;
      witness.contacts.push_back(contact);
    }
    CHECK(!Excludes(solid, box, witness));
  }
}

int main(int argc, char **argv) {
  ANSI::Init();
  TestCertificate();
  TestLargeNumbers();
  TestLargeLeaves();
  TestExactLists();
  TestIdentity();
  Print("OK\n");
  return 0;
}
