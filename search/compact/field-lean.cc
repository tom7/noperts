// Writes the certificate of charts over a number field for Lean, on standard
// output.

#include "base/logging.h"
#include "base/print.h"
#include "field-certificate.h"
#include "field-pack.h"

int main(int argc, char **argv) {
  CHECK(argc == 3) <<
    "Usage: ./field-lean.exe MODULE CERTIFICATE\n"
    "For example, MODULE is CompactSnubCube.Tie.";
  Print("{}", FieldChartsForLean(argv[1], ReadFieldCertificate(argv[2])));
  return 0;
}
