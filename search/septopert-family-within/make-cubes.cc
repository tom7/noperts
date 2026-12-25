// Makes the certificates for the 49 cubes of solids near the Septopert
// Classic: DIR/<x>_<y>_<z>.cube. Files that exist are kept, so that the
// program can be stopped and started again.
//
// Usage: ./make-cubes.exe DIR THREADS

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <string>
#include <vector>

#include "base/logging.h"
#include "base/stringprintf.h"
#include "decompose.h"
#include "family.h"
#include "threadutil.h"
#include "timer.h"
#include "util.h"

using namespace family;

// The size of the displacements; the same number as in
// proof/checkSeptopertFamilyWithin.lean.
constexpr double MOVE = 800.0;

int main(int argc, char **argv) {
  CHECK(argc == 3) << "Usage: ./make-cubes.exe DIR THREADS";
  const std::string dir = argv[1];
  const int threads = std::atoi(argv[2]);
  CHECK(threads > 0);

  std::mutex mu;
  int64_t total_leaves = 0, total_bytes = 0;
  ParallelApp(Centers(), [&](const Center &c) {
      const std::string file =
          StringPrintf("%s/%d_%d_%d.cube", dir.c_str(), c[0], c[1], c[2]);
      if (Util::ExistsFile(file)) return;
      Timer timer;
      const Certificate certificate = Decompose(c, MOVE);
      const std::vector<uint8_t> bytes = Encode(certificate);
      // Never leave half a file under the final name.
      const std::string temp = file + ".new";
      CHECK(Util::WriteFileBytes(temp, bytes)) << temp;
      CHECK(std::rename(temp.c_str(), file.c_str()) == 0) << file;
      std::unique_lock<std::mutex> ml(mu);
      total_leaves += certificate.tree->leaves;
      total_bytes += bytes.size();
      printf("%s: %d views, %zu bytes, %.0f s\n", file.c_str(),
             certificate.tree->leaves, bytes.size(), timer.Seconds());
      fflush(stdout);
    }, threads);
  printf("%lld views, %lld bytes\n", (long long)total_leaves,
         (long long)total_bytes);
  return 0;
}
