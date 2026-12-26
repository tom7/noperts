// Checks the exact local charts, cert/*.txt, with code that is separate from
// the search (see exact-check.h). Exits with status 0 if all are correct. Not
// part of the proof.

#include <optional>
#include <string>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "exact-check.h"
#include "util.h"

#ifndef SOLID
#define SOLID "solid-septopert.h"
#endif
#include SOLID

int main(int argc, char **argv) {
  ANSI::Init();
  CHECK(argc > 1) << "Usage: ./vcert.exe cert/*.txt";

  SolidVertices vertices;
  for (int v = 0; v < 7; v++) {
    for (int i = 0; i < 3; i++) vertices[v][i] = VX[v][i];
  }

  int charts = 0, leaves = 0, outside = 0, errors = 0;
  for (int i = 1; i < argc; i++) {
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
