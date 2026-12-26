// Finds the trees of charts over a number field. See README.md.

#include <string>
#include <string_view>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "field-certificate.h"
#include "field-chart.h"
#include "field-search.h"
#include "field-spec.h"
#include "util.h"

static constexpr const char *USAGE =
  R"(Usage: ./field-charts.exe [options] charts/NAME.field

  -o FILE         write the certificate
  -chart NAME     only the charts whose name begins like this
  -depth D        boxes at this depth stay open (18)
  -start FILE     begin with the trees of this certificate, which has charts
                  with the same names and the same boxes, and keep the leaves
                  that are correct here too
  -threads N      (8)
)";

int main(int argc, char **argv) {
  ANSI::Init();

  int threads = 8, max_depth = 18;
  std::string input, output, only, start;
  for (int i = 1; i < argc; i++) {
    const std::string_view arg = argv[i];
    if (!arg.starts_with("-")) {
      CHECK(input.empty()) << USAGE;
      input = arg;
      continue;
    }

    CHECK(i + 1 < argc) << USAGE;
    const std::string value = argv[++i];
    if (arg == "-o") {
      output = value;
    } else if (arg == "-chart") {
      only = value;
    } else if (arg == "-start") {
      start = value;
    } else if (arg == "-depth") {
      max_depth = (int)Util::ParseInt64(value, -1);
    } else if (arg == "-threads") {
      threads = (int)Util::ParseInt64(value, -1);
    } else {
      LOG(FATAL) << "Unknown option " << arg << "\n" << USAGE;
    }
  }
  CHECK(!input.empty() && threads > 0) << USAGE;

  FieldCharts charts = ReadFieldSpec(input);
  if (!only.empty()) {
    std::vector<FieldChart> chosen;
    for (const FieldChart &chart : charts.charts) {
      if (chart.name.starts_with(only)) chosen.push_back(chart);
    }
    charts.charts = chosen;
  }

  if (!start.empty()) {
    for (const FieldChart &from : ReadFieldCertificate(start).charts) {
      for (FieldChart &chart : charts.charts) {
        if (chart.name != from.name) continue;
        CHECK(chart.root.lo == from.root.lo && chart.root.hi == from.root.hi) <<
          chart.name << " has another box in " << start;
        chart.tree = from.tree;
      }
    }
  }

  const int num_open = SearchFieldCharts(&charts, max_depth, threads);
  if (!output.empty()) {
    Util::WriteFile(output, FieldCertificateToString(charts));
  }
  if (num_open > 0) {
    Print(ARED("Not finished: {} open boxes") "\n", num_open);
    return 1;
  }
  return 0;
}
