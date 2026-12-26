// Counts the leaves of a certificate, by kind and by size of the rotation.

#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "box.h"
#include "certificate.h"
#include "solid.h"
#include "stats.h"

int main(int argc, char **argv) {
  ANSI::Init();
  CHECK(argc == 3) << "Usage: ./stats.exe solids/NAME.txt CERTIFICATE";
  const Solid solid = ReadSolid(argv[1]);
  CertificateStats stats;
  for (const RootTree &root : ReadCertificate(argv[2])) {
    stats.AddTree(ViewChart(solid, root.view_chart), root.view_chart,
                  RootBox(solid, root.rotation_chart), root.tree);
  }
  Print("{}", stats.Report());
  return 0;
}
