// Writes the certificates of the 49 cubes as Lean modules. See make-tables.sh.

#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <format>
#include <string>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "kernel-modules.h"
#include "util.h"

static constexpr const char *USAGE =
  R"(Usage: ./make-modules.exe DATA OUT LIMIT CHECK

  DATA   the directory with a file X_Y_Z.txt for each cube, from
         write-kernel-data
  OUT    the directory SeptopertFamilyKernel, for Cubes/*.lean and
         Theorem.lean
  LIMIT  a cube with more characters of data is cut into parts
  CHECK  MinimalityExtra/FamilyCubeCheck.lean, for the order of the cubes
)";

static std::string ReadOrDie(const std::string &filename) {
  CHECK(Util::ExistsFile(filename)) << filename;
  return Util::ReadFile(filename);
}

static void WriteOrDie(const std::string &filename, const std::string &text) {
  CHECK(Util::WriteFile(filename, text)) << filename;
}

int main(int argc, char **argv) {
  ANSI::Init();
  if (argc != 5) {
    Print(stderr, "{}", USAGE);
    return 1;
  }
  const std::string data_dir = argv[1];
  const std::string out_dir = argv[2];
  const int64_t limit = Util::ParseInt64(argv[3], 0);
  CHECK(limit > 0) << argv[3];

  const std::vector<CubeCentre> centres = ParseCentres(ReadOrDie(argv[4]));
  CHECK(centres.size() == NUM_CUBES) << centres.size();

  const std::string cubes_dir = Util::DirPlus(out_dir, "Cubes");
  std::filesystem::create_directories(cubes_dir);

  std::vector<CubeModules> cubes;
  for (const CubeCentre &centre : centres) {
    const std::string filename =
      std::format("{}_{}_{}.txt", centre[0], centre[1], centre[2]);
    const CubeData data =
      ParseCubeData(ReadOrDie(Util::DirPlus(data_dir, filename)));
    const int number = (int)cubes.size() + 1;
    cubes.push_back(MakeCubeModules(number, centre, data, limit));
    for (const LeanModule &part : cubes.back().parts) {
      WriteOrDie(Util::DirPlus(cubes_dir, part.name + ".lean"), part.text);
    }
  }

  WriteOrDie(Util::DirPlus(out_dir, "Theorem.lean"), TheoremText(cubes));
  return 0;
}
