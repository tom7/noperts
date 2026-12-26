// Writes the certificate of charts over a number field for Lean, on standard
// output.

#include "base/logging.h"
#include "base/print.h"
#include "field-certificate.h"
#include "field-pack.h"

int main(int argc, char **argv) {
  CHECK(argc == 4) <<
    "Usage: ./field-lean.exe MODULE FUNCTION CERTIFICATE\n"
    "For example, MODULE is CompactSnubCube.Tie and FUNCTION is chart.";
  Print("{}", FieldChartsForLean(argv[1], argv[2],
                                 ReadFieldCertificate(argv[3])));
  return 0;
}
