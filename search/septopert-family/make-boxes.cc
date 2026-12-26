// Makes the Lean modules proof/SeptopertFamilyWithin/Box<i>.lean: for every
// solid in the 49 cubes near the Septopert Classic, all mirror-odd
// displacements up to a certain size open the solid. See README.md.

#include <array>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

#include "base/logging.h"
#include "base/print.h"
#include "decompose.h"
#include "family.h"
#include "lean-module.h"
#include "threadutil.h"
#include "timer.h"
#include "util.h"

using namespace family;

static constexpr const char *USAGE =
  R"(Usage: ./make-boxes.exe DIR [THREADS]

  DIR      where to write the modules. Files that exist are kept.
  THREADS  default 6
)";

// Each of the 49 cubes is in one of these boxes.
static const std::vector<Box> BOXES = {
  {{0, 0, -32}, {32, 32, 32}},
  {{32, -32, 32}, {32, 32, 32}},
  {{-64, 0, -32}, {32, 32, 32}},
  {{32, -32, 80}, {32, 32, 16}},
  {{-32, 64, -32}, {32, 32, 32}},
  {{32, 16, 32}, {32, 16, 32}},
  {{-32, 0, 32}, {32, 32, 32}},
  {{0, 48, 0}, {32, 16, 32}},
  {{-16, 0, -80}, {16, 32, 16}},
  {{80, -48, 80}, {16, 16, 16}},
};

static bool Contains(const Box &box, const Center &cube) {
  for (int k = 0; k < 3; k++)
    if (std::abs(cube[k] - box.center[k]) + 16 > box.radius[k]) return false;
  return true;
}

int main(int argc, char **argv) {
  if (argc < 2 || argc > 3) {
    Print("{}", USAGE);
    return -1;
  }
  const std::string dir = argv[1];
  const int threads = argc > 2 ? atoi(argv[2]) : 6;

  for (const Center &cube : Centers()) {
    bool found = false;
    for (const Box &box : BOXES) found = found || Contains(box, cube);
    CHECK(found);
  }

  ParallelComp(BOXES.size(), [&dir](int i) {
    const std::string file = Util::DirPlus(dir, std::format("Box{}.lean", i));
    if (Util::ExistsFile(file)) return;
    Timer timer;
    const Certificate certificate = Decompose(BOXES[i]);
    CHECK(Util::WriteFile(file, LeanModule(certificate, i))) << file;
    int leaves = 0;
    for (const TreePtr &tree : certificate.trees) leaves += NumLeaves(tree);
    Print("{}: {} leaves, {} rules for the whole box, {:.0f} seconds\n", file,
          leaves, certificate.rules.size(), timer.Seconds());
    fflush(stdout);
  }, threads);
  return 0;
}
