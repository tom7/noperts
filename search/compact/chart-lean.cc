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
  CHECK(argc == 6) <<
    "Usage: ./chart-lean.exe MODULE SOLID solids/NAME.txt charts/NAME.txt "
    "CERTIFICATE\n"
    "For example, MODULE is CompactSeptopert.Septopert and SOLID septopert.";
  const Solid solid = ReadSolid(argv[3]);
  const std::vector<ChartFamily> families =
    FamiliesOfSolid(ReadChartFamilies(argv[4]), solid);
  Print("{}", ChartsForLean(argv[1], argv[2], solid, families,
                            ReadChartCertificates(argv[5])));
  return 0;
}
