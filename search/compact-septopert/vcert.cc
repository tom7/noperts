// Checks the exact local charts of a solid with code that is separate from
// the search (see exact-check.h). Exits with status 0 if all are correct. Not
// part of the proof.

#include <algorithm>
#include <optional>
#include <string>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "exact-check.h"
#include "solid.h"
#include "util.h"

int main(int argc, char **argv) {
  ANSI::Init();
  CHECK(argc > 2) << "Usage: ./vcert.exe SOLID.txt CHARTS.txt ...";

  const Solid solid = ReadSolid(argv[1]);
  SolidVertices vertices;
  CHECK(solid.vertices.size() == vertices.size());
  std::copy(solid.vertices.begin(), solid.vertices.end(), vertices.begin());

  int charts = 0, leaves = 0, outside = 0, errors = 0;
  for (int i = 2; i < argc; i++) {
    std::optional<std::string> contents = Util::ReadFileOpt(argv[i]);
    CHECK(contents.has_value()) << "Can't read " << argv[i];
    const CheckResult result = CheckLocalCharts(vertices, contents.value());
    for (const std::string &error : result.errors) {
      Print(ARED("BAD") " {}: {}\n", argv[i], error);
    }
    charts += result.charts;
    leaves += result.leaves;
    outside += result.outside;
    errors += (int)result.errors.size();
  }

  Print("{} charts, {} leaves, {} boxes outside, {} errors\n",
        charts, leaves, outside, errors);
  if (errors > 0) return 1;
  Print(AGREEN("OK") "\n");
  return 0;
}
