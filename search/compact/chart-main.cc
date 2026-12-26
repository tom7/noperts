// Finds the local charts of a solid. See README.md.

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "chart-certificate.h"
#include "chart-search.h"
#include "chart-spec.h"
#include "solid.h"
#include "util.h"

static constexpr const char *USAGE =
  R"(Usage: ./charts.exe [options] solids/NAME.txt charts/NAME.txt

  -o FILE         write the certificate
  -chart NAME     only this chart of the file
  -level L        policy for the axes, 0 to 3 (2)
  -depth D        boxes at this depth stay open; the file can have a smaller
                  depth for each chart (40)
  -strict 1       the leaves also have to exclude fits with contact
  -threads N      (8)
)";

int main(int argc, char **argv) {
  ANSI::Init();

  ChartSearchOptions options = {.max_depth = 40};
  int threads = 8;
  std::string output, only;
  std::vector<std::string> files;
  for (int i = 1; i < argc; i++) {
    const std::string_view arg = argv[i];
    if (!arg.starts_with("-")) {
      files.emplace_back(arg);
      continue;
    }

    CHECK(i + 1 < argc) << USAGE;
    const std::string value = argv[++i];
    const int number = (int)Util::ParseInt64(value, -1);
    if (arg == "-o") {
      output = value;
    } else if (arg == "-chart") {
      only = value;
    } else if (arg == "-level") {
      options.level = number;
    } else if (arg == "-depth") {
      options.max_depth = number;
    } else if (arg == "-strict") {
      options.strict = number != 0;
    } else if (arg == "-threads") {
      threads = number;
    } else {
      LOG(FATAL) << "Unknown option " << arg << "\n" << USAGE;
    }
  }
  CHECK(files.size() == 2) << USAGE;

  const Solid solid = ReadSolid(files[0]);
  std::vector<ChartFamily> families = ReadChartFamilies(files[1]);
  if (!only.empty()) families = {GetChartFamily(families, only)};

  const std::vector<ChartCertificate> certificates =
    SearchCharts(solid, families, options, threads);
  int num_open = 0;
  for (const ChartCertificate &certificate : certificates) {
    num_open += certificate.tree.Count(ChartTree::Kind::OPEN);
  }
  if (!output.empty()) {
    Util::WriteFile(output, ChartCertificatesToString(certificates));
  }
  if (num_open > 0) {
    Print(ARED("Not finished: {} open boxes") "\n", num_open);
    return 1;
  }
  return 0;
}
