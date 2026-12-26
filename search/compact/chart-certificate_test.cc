#include "chart-certificate.h"

#include <string>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"

static void TestRoundTrip() {
  const std::string text =
    "chart M 1 0 3\n"
    "split 2\n"
    "outside\n"
    "split 0\n"
    "leaf 0 0\n"
    "contact 0 0 0  1 -2 3\n"
    "contact 1 2 1  0 0 -1\n"
    "leaf 5 7\n"
    "chart M 2 1 0\n"
    "leaf 1 0\n";
  const std::vector<ChartCertificate> certificates =
    ParseChartCertificates(text);
  CHECK(certificates.size() == 2);
  CHECK(certificates[0].family == "M");
  CHECK(certificates[0].face == (ChartFace{1, 0, 3}));
  CHECK(certificates[1].face == (ChartFace{2, 1, 0}));

  const ChartTree &tree = certificates[0].tree;
  CHECK(tree.kind == ChartTree::Kind::SPLIT && tree.axis == 2);
  CHECK(tree.Count(ChartTree::Kind::LEAF) == 2);
  CHECK(tree.Count(ChartTree::Kind::SPLIT) == 2);
  CHECK(tree.Count(ChartTree::Kind::OUTSIDE) == 1);
  CHECK(tree.Count(ChartTree::Kind::OPEN) == 0);
  const ChartWitness &witness = tree.halves[1].halves[0].witness;
  CHECK(witness.contacts.size() == 2);
  CHECK(witness.contacts[0].c == (Int3{1, -2, 3}));
  CHECK(witness.contacts[1].pair == (ForcePair{1, 2, 1}));
  CHECK(tree.halves[1].halves[1].witness.multipliers[1] == 7);

  CHECK(ChartCertificatesToString(certificates) == text);
}

static void TestFile() {
  const std::vector<ChartCertificate> certificates =
    ReadChartCertificates("charts/tetoct.cert");
  int leaves = 0;
  for (const ChartCertificate &certificate : certificates) {
    leaves += certificate.tree.Count(ChartTree::Kind::LEAF);
    CHECK(certificate.tree.Count(ChartTree::Kind::OPEN) == 0);
  }
  CHECK(leaves > 0);
  const std::string text = ChartCertificatesToString(certificates);
  CHECK(ChartCertificatesToString(ParseChartCertificates(text)) == text);
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestRoundTrip();
  TestFile();

  Print("OK\n");
  return 0;
}
