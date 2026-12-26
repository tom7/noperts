#include "leaf-search.h"

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "box.h"
#include "certificate.h"
#include "exact-test.h"
#include "solid.h"

// For the boxes of a certificate there are witnesses.
static void TestSeptopert() {
  const Solid solid = ReadSolid("solids/septopert.txt");
  LeafSearch search(solid);
  int leaves = 0, closed = 0;
  int64_t known = 0, first = 0, improved = 0;
  for (const RootTree &root : ReadCertificate("test-certificate.txt")) {
    BitReader reader(root.tree);
    ReadTree(solid, RootBox(solid, root.rotation_chart), &reader,
             [&](const CertificateLeaf &leaf) {
      if (leaf.type != CertificateLeaf::WITNESS) return;
      leaves++;
      // Some of them.
      if (leaves % 20 != 0) return;
      const LeafSearch::Result fast = search.Close(leaf.box, true);
      const LeafSearch::Result result = search.Close(leaf.box, false);
      CHECK(result.margin > 0.0);
      CHECK(fast.margin == result.margin);
      CHECK(fast.witness.has_value() == result.witness.has_value());
      if (!result.witness.has_value()) return;
      closed++;
      const Witness &witness = result.witness.value();
      CHECK(Excludes(solid, leaf.box, witness));
      const Witness smaller = search.Improve(leaf.box, witness);
      CHECK(Excludes(solid, leaf.box, smaller));
      CHECK(LeafSize(solid, smaller) <= LeafSize(solid, witness));
      known += leaf.size;
      first += LeafSize(solid, witness);
      improved += LeafSize(solid, smaller);
    });
  }
  Print("{} of {} closed; {} bits in the certificate, {} at first, {} at "
        "last\n", closed, leaves / 20, known, first, improved);
  CHECK(closed > leaves / 20 * 9 / 10);
  CHECK(improved < known * 1.05);
}

// The identity is a fit, so this can't be closed.
static void TestIdentity() {
  for (const char *file : {"solids/septopert.txt", "solids/small14.txt"}) {
    const Solid solid = ReadSolid(file);
    LeafSearch search(solid);
    Box box;
    box.side = {Interval{0, 1024}, Interval{-1024, 0}, Interval{-256, 256},
                Interval{-256, 256}, Interval{-256, 256}};
    CHECK(!search.Close(box, false).witness.has_value());
    CHECK(search.Close(box, false).margin <= 1.0e-6);
  }
}

int main(int argc, char **argv) {
  ANSI::Init();
  TestSeptopert();
  TestIdentity();
  Print("OK\n");
  return 0;
}
