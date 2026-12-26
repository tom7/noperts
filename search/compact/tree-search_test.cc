#include "tree-search.h"

#include <string>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "certificate.h"
#include "exact-test.h"
#include "solid.h"
#include "util.h"

static SearchOptions Options() {
  return SearchOptions{.rollout = {.level = 0, .max_depth = 30},
                       .task_depth = 6,
                       .threads = 4,
                       .only_rotation_chart = 1};
}

// A part of the certificate of the Septopert, far from the identity.
static void TestSearch() {
  const Solid solid = ReadSolid("solids/septopert.txt");
  const SearchResult result = Search(solid, Options());
  CHECK(result.stats.open == 0);
  CHECK(result.stats.witnesses > 100 && result.stats.witnesses < 1000);
  CHECK(result.roots.size() == 1);
  CHECK(result.roots[0].tree.Size() == result.stats.digits);

  // All leaves are correct, and nothing changes in a file.
  const std::string filename = "tree-search_test.tmp";
  WriteCertificate(filename, result.roots);
  int64_t leaves = 0;
  for (const RootTree &root : ReadCertificate(filename)) {
    CHECK(root.rotation_chart == 1);
    BitReader reader(root.tree);
    ReadTree(solid, RootBox(solid, 1), &reader,
             [&](const CertificateLeaf &leaf) {
      if (leaf.type == CertificateLeaf::WITNESS) {
        leaves++;
        CHECK(Excludes(solid, leaf.box, leaf.witness));
      }
    });
  }
  CHECK(leaves == result.stats.witnesses + result.stats.outside_cell);
  CHECK(Util::RemoveFile(filename));
}

// A search that was stopped gives the same result.
static void TestJournal() {
  const Solid solid = ReadSolid("solids/septopert.txt");
  const std::string filename = "tree-search_test.journal";
  (void)Util::RemoveFile(filename);
  const SearchResult complete = Search(solid, Options());

  SearchOptions options = Options();
  options.journal = filename;
  options.sample = 10;
  CHECK(Search(solid, options).num_done == 10);
  // As if it was stopped while it wrote a line.
  std::string contents = Util::ReadFile(filename);
  CHECK(!contents.empty());
  contents.resize(contents.size() - 20);
  CHECK(Util::WriteFile(filename, contents));

  options.sample = 0;
  options.threads = 2;
  const SearchResult continued = Search(solid, options);
  CHECK(continued.roots[0].tree.Hex() == complete.roots[0].tree.Hex());
  CHECK(Util::RemoveFile(filename));
}

// Boxes that can't be closed are reported.
static void TestOpen() {
  Solid solid = ReadSolid("solids/septopert.txt");
  solid.handled.clear();
  SearchOptions options = Options();
  options.only_rotation_chart = 0;
  options.rollout.max_boxes = 100;
  options.rollout.max_depth = 9;
  const SearchResult result = Search(solid, options);
  CHECK(result.stats.open > 0);
  CHECK(!result.stats.open_boxes.empty());
}

int main(int argc, char **argv) {
  ANSI::Init();
  TestSearch();
  TestJournal();
  TestOpen();
  Print("OK\n");
  return 0;
}
