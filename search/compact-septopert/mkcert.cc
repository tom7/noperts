// Writes the certificate of the main cover, far.txt (from far.cc), as
// proof/CompactSeptopert/Cert.lean, on standard output.
//
// Each line of the input is a chart of the quaternion, 0 to 3 in this order,
// and ends with the tree of the chart as a hexadecimal number.

#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "base/logging.h"
#include "base/print.h"
#include "util.h"

static constexpr std::string_view HEADER = R"(module

public import CompactSeptopert.Septopert
public import Compact.Main

@[expose] public section

/-!
# The certificate

Four trees of boxes, one for each chart of the quaternion (made by `search/compact-septopert/far.cc` and `mkcert.cc`). `isNopert_of_regions`: the Septopert is a nopert
if no pose of the regions is a passage.
-/

namespace CompactSeptopert

open Compact

set_option maxRecDepth 100000

)";

static constexpr std::string_view THEOREM =
  R"(/-- **The Septopert is a nopert, if the regions are correct.** -/
theorem isNopert_of_regions (h : ∀ R ∈ regions, RegionOK septopert.vert R) : IsNopert septopert.verts :=
  isNopert_of_covered septopert symmetric_septopert h fun c hc => by
    interval_cases c
    exacts [check_sound check_0, check_sound check_1, check_sound check_2, check_sound check_3]

end CompactSeptopert

end
)";

int main(int argc, char **argv) {
  CHECK(argc == 2) << "Usage: ./mkcert.exe far.txt > Cert.lean";
  std::vector<std::string> lines =
    Util::NormalizeLines(Util::ReadFileToLines(argv[1]));
  CHECK(lines.size() == 4) << argv[1] << " must have a line for each of the "
    "four charts, but has " << lines.size();

  Print("{}", HEADER);

  for (int chart = 0; chart < (int)lines.size(); chart++) {
    std::vector<std::string> fields = Util::Tokenize(lines[chart], ' ');
    CHECK(fields.size() >= 2 && fields[0] == std::format("{}", chart)) <<
      "Line " << chart << " isn't for chart " << chart;

    std::string_view tree = fields.back();
    std::string_view digits = tree;
    CHECK(Util::TryStripPrefix("0x", &digits) && !digits.empty() &&
          digits.find_first_not_of("0123456789abcdef") ==
          std::string_view::npos) << "Chart " << chart << " has no hex number";

    Print("/-- Chart {}. -/\n"
          "theorem check_{} : check septopert true regions {} root 48\n"
          "    {} = true := by\n"
          "  decide +kernel\n\n", chart, chart, chart, tree);
  }

  Print("{}", THEOREM);
  return 0;
}
