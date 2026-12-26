#include "solid.h"

#include <cstdlib>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "base/logging.h"
#include "util.h"

static void SetSymmetry(std::string_view name, Solid *solid) {
  if (name == "none") return;

  solid->num_view_charts = 1;
  solid->ordered_views = true;
  if (name == "S3") {
    solid->cell_axes = {{1, 1, 1}};
    solid->cell_reflections = {{0, 0, 1, -1}, {0, -1, 0, 1}, {0, 1, -1, 0}};

  } else if (name == "tetrahedral") {
    // The half-turns give |u_i| <= |t|, so one chart of the quaternion
    // suffices. (The other inequalities imply it.)
    solid->view_min = 0;
    solid->num_rotation_charts = 1;
    solid->cell_axes = {{1, 1, 1}, {-1, 1, 1}, {1, -1, 1}, {1, 1, -1}};
    // Six mirrors, and six rotations by a quarter turn with a reflection.
    solid->cell_reflections = {
      {0, 0, 1, -1}, {0, -1, 0, 1}, {0, 1, -1, 0},
      {0, 0, 1, 1}, {0, 1, 0, 1}, {0, 1, 1, 0},
      {1, 1, 0, 0}, {1, 0, 1, 0}, {1, 0, 0, 1},
      {1, -1, 0, 0}, {1, 0, -1, 0}, {1, 0, 0, -1}};

  } else {
    LOG(FATAL) << "Unknown symmetry: " << name;
  }
}

static std::vector<int64_t> ParseIntegers(
    const std::vector<std::string> &fields, size_t num) {
  CHECK(fields.size() == num + 1) << fields[0] << " needs " << num
                                  << " integers.";
  std::vector<int64_t> values;
  for (size_t i = 1; i < fields.size(); i++) {
    std::optional<int64_t> value = Util::ParseInt64Opt(fields[i]);
    CHECK(value.has_value()) << "Not an integer: " << fields[i];
    CHECK(std::abs(value.value()) <= MAX_COORDINATE)
      << "Too large: " << fields[i];
    values.push_back(value.value());
  }
  return values;
}

Solid ParseSolid(std::string_view contents) {
  Solid solid;
  for (std::string line : Util::SplitToLines(contents)) {
    line = line.substr(0, line.find('#'));
    const std::vector<std::string> fields =
      Util::Tokenize(Util::NormalizeWhitespace(line), ' ');
    if (fields.empty() || fields[0].empty()) continue;
    const std::string &keyword = fields[0];

    if (keyword == "symmetry") {
      CHECK(fields.size() == 2) << line;
      SetSymmetry(fields[1], &solid);

    } else if (keyword == "inflate") {
      solid.inflate = ParseIntegers(fields, 1)[0];
      CHECK(solid.inflate >= 0);

    } else if (keyword == "multiplier_unit") {
      solid.multiplier_unit = ParseIntegers(fields, 1)[0];
      CHECK(solid.multiplier_unit > 0);

    } else if (keyword == "vertex") {
      const std::vector<int64_t> v = ParseIntegers(fields, 3);
      solid.vertices.push_back({v[0], v[1], v[2]});

    } else if (keyword == "region") {
      CHECK(fields.size() == 2) << line;
      solid.handled.push_back(Region{.name = fields[1]});

    } else if (keyword == "view") {
      CHECK(!solid.handled.empty()) << "view outside of a region";
      const std::vector<int64_t> v = ParseIntegers(fields, 3);
      solid.handled.back().view.push_back({v[0], v[1], v[2]});

    } else if (keyword == "rot") {
      CHECK(!solid.handled.empty()) << "rot outside of a region";
      const std::vector<int64_t> v = ParseIntegers(fields, 4);
      solid.handled.back().rot.push_back({v[0], v[1], v[2], v[3]});

    } else {
      LOG(FATAL) << "Unknown keyword: " << line;
    }
  }

  CHECK(solid.NumVertices() >= 4 && solid.NumVertices() <= MAX_VERTICES)
    << "There are " << solid.NumVertices() << " vertices.";
  return solid;
}

Solid ReadSolid(const std::string &filename) {
  std::optional<std::string> contents = Util::ReadFileOpt(filename);
  CHECK(contents.has_value()) << "Can't read " << filename;
  return ParseSolid(contents.value());
}

Solid ViewChart(const Solid &solid, int c) {
  CHECK(c >= 0 && c < solid.num_view_charts);
  if (c == 0) return solid;

  Solid shifted = solid;
  for (Int3 &v : shifted.vertices) {
    v = {v[c], v[(c + 1) % 3], v[(c + 2) % 3]};
  }
  for (Region &region : shifted.handled) {
    CHECK(region.view.empty()) << "With several view charts, a region can't "
      "have inequalities for the view.";
    for (std::array<int64_t, 4> &a : region.rot) {
      a = {a[c], a[(c + 1) % 3], a[(c + 2) % 3], a[3]};
    }
  }
  return shifted;
}

Region CubeRegion(int64_t num, int64_t den) {
  return Region{
    .name = std::format("cube-{}/{}", num, den),
    .rot = {{den, 0, 0, num}, {0, den, 0, num}, {0, 0, den, num}},
  };
}
