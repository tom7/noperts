// Finds the certificate for a solid. See README.md.

#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <string_view>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "certificate.h"
#include "solid.h"
#include "stats.h"
#include "tree-search.h"
#include "util.h"

static constexpr const char *USAGE =
  R"(Usage: ./search.exe [options] solids/NAME.txt

  -o FILE         write the certificate
  -level L        policy for the axes, 0 to 3 (1)
  -depth D        boxes at this depth stay open (40)
  -budget N       at most this many boxes for each task (no limit)
  -tasks D        the depth of the boxes that are done in parallel (6)
  -threads N      (8)
  -journal FILE   keep the finished tasks here, and continue with them
  -sample N       do only N random tasks, and estimate the rest
  -seed N         for the sample (1)
  -views C        only this chart of the views
  -rotations C    only this chart of the quaternion
  -cube A/B       don't do the rotations with all |w_i| <= A/B
  -open N         print at most N open boxes (20)
)";

// The sample is a random set of tasks, so the total is estimated by scaling.
static void PrintEstimate(const SearchResult &result) {
  const double num = (double)result.num_done;
  const double factor = result.num_tasks / num;
  double mean = 0.0;
  for (int64_t digits : result.task_digits) mean += digits / num;
  double variance = 0.0;
  for (int64_t digits : result.task_digits) {
    variance += (digits - mean) * (digits - mean) / (num - 1.0);
  }
  Print("Estimate from {} of {} tasks: {:.0f} leaves, {:.0f} open, "
        "{:.0f} bits (standard error {:.0f})\n",
        result.num_done, result.num_tasks,
        factor * result.stats.witnesses, factor * result.stats.open,
        factor * result.stats.digits,
        result.num_tasks * std::sqrt(variance / num));
}

int main(int argc, char **argv) {
  ANSI::Init();

  SearchOptions options;
  std::string solid_file, output, cube;
  int print_open = 20;
  for (int i = 1; i < argc; i++) {
    const std::string_view arg = argv[i];
    if (!arg.starts_with("-")) {
      solid_file = arg;
      continue;
    }

    CHECK(i + 1 < argc) << USAGE;
    const std::string value = argv[++i];
    const int64_t number = Util::ParseInt64(value, -1);
    if (arg == "-o") {
      output = value;
    } else if (arg == "-level") {
      options.rollout.level = (int)number;
    } else if (arg == "-depth") {
      options.rollout.max_depth = (int)number;
    } else if (arg == "-budget") {
      options.rollout.max_boxes = number;
    } else if (arg == "-tasks") {
      options.task_depth = (int)number;
    } else if (arg == "-threads") {
      options.threads = (int)number;
    } else if (arg == "-journal") {
      options.journal = value;
    } else if (arg == "-sample") {
      options.sample = (int)number;
    } else if (arg == "-seed") {
      options.seed = (uint64_t)number;
    } else if (arg == "-views") {
      options.only_view_chart = (int)number;
    } else if (arg == "-rotations") {
      options.only_rotation_chart = (int)number;
    } else if (arg == "-cube") {
      cube = value;
    } else if (arg == "-open") {
      print_open = (int)number;
    } else {
      LOG(FATAL) << "Unknown option " << arg << "\n" << USAGE;
    }
  }
  CHECK(!solid_file.empty()) << USAGE;

  Solid solid = ReadSolid(solid_file);
  if (!cube.empty()) {
    const std::vector<std::string> parts = Util::Split(cube, '/');
    CHECK(parts.size() == 2) << USAGE;
    solid.handled.push_back(CubeRegion(Util::ParseInt64(parts[0], 0),
                                       Util::ParseInt64(parts[1], 0)));
  }

  const SearchResult result = Search(solid, options);
  Print("{}", result.stats.Report());
  if (result.out_of_budget > 0) {
    Print("{} tasks are out of budget\n", result.out_of_budget);
  }
  if (options.sample > 0) PrintEstimate(result);
  if (result.stats.open > 0) {
    Print("Open: {} have no witness, for {} none was found with small enough "
          "numbers, and for {} the linear program failed\n",
          result.open.no_witness, result.open.not_rounded,
          result.open.solver_failed);
  }

  for (int i = 0; i < (int)result.stats.open_boxes.size() && i < print_open;
       i++) {
    const auto &[view_chart, box] = result.stats.open_boxes[i];
    Print(ARED("OPEN") " views {}, {}\n", view_chart, BoxString(box));
  }

  if (!output.empty()) {
    CHECK(options.sample == 0) << "A sample isn't a certificate.";
    WriteCertificate(output, result.roots);
  }
  return 0;
}
