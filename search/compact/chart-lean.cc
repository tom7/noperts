// Writes the certificate of local charts for Lean, on standard output.

#include <string>
#include <vector>

#include "base/logging.h"
#include "base/print.h"
#include "chart-certificate.h"
#include "chart-pack.h"
#include "chart-spec.h"
#include "solid.h"

int main(int argc, char **argv) {
  CHECK(argc == 4) <<
    "Usage: ./chart-lean.exe solids/NAME.txt charts/NAME.txt CERTIFICATE";
  const Solid solid = ReadSolid(argv[1]);
  const std::vector<ChartFamily> families = ReadChartFamilies(argv[2]);
  Print("{}", ChartsForLean(solid, families, ReadChartCertificates(argv[3])));
  return 0;
}
