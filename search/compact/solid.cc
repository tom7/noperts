#include "solid.h"

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "util.h"
#include "vec3.h"

static void SetSymmetry(std::string_view name, Solid *solid) {
  if (name == "none" || name == "data-all-charts") return;

  solid->num_view_charts = 1;
  solid->ordered_views = true;
  if (name == "data") {
    solid->ordered_views = false;
    solid->view_min = 0;
    solid->num_rotation_charts = 1;

  } else if (name == "S3") {
    solid->cell_axes = {{1, 1, 1}};
    solid->cell_bounds = {1};
    solid->cell_reflections = {{0, 0, 1, -1}, {0, -1, 0, 1}, {0, 1, -1, 0}};

  } else if (name == "tetrahedral") {
    // The half-turns give |u_i| <= |t|, so one chart of the quaternion
    // suffices. (The other inequalities imply it.)
    solid->view_min = 0;
    solid->num_rotation_charts = 1;
    solid->cell_axes = {{1, 1, 1}, {-1, 1, 1}, {1, -1, 1}, {1, 1, -1}};
    solid->cell_bounds = {1, 1, 1, 1};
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

static BigInt LargestCoordinate(
    const std::vector<std::vector<BigInt3>> &lists) {
  BigInt largest(0);
  for (const std::vector<BigInt3> &list : lists) {
    for (const BigInt3 &v : list) {
      for (const BigInt &x : v) {
        if (BigInt::Abs(x) > largest) largest = BigInt::Abs(x);
      }
    }
  }
  return largest;
}

std::vector<std::vector<Vec3>> ScaledLists(const Solid &solid, double size) {
  std::vector<std::vector<Vec3>> scaled;
  if (solid.exact_lists.empty()) {
    int64_t largest = 1;
    for (const Int3 &v : solid.vertices) {
      for (int64_t x : v) largest = std::max(largest, std::abs(x));
    }
    const double scale = largest / size;
    auto AddList = [&](const std::vector<Int3> &list) {
      scaled.emplace_back();
      for (const Int3 &v : list) {
        scaled.back().push_back(Scale(ToDouble(v), 1.0 / scale));
      }
    };
    AddList(solid.vertices);
    for (const std::vector<Int3> &list : solid.other_lists) AddList(list);
    return scaled;
  }

  static constexpr int64_t DENOMINATOR = int64_t{1} << 60;
  const BigInt largest = LargestCoordinate(solid.exact_lists);
  for (const std::vector<BigInt3> &list : solid.exact_lists) {
    scaled.emplace_back();
    for (const BigInt3 &v : list) {
      Vec3 w;
      for (int i = 0; i < 3; i++) {
        const std::optional<int64_t> numerator =
          BigInt::DivFloor(v[i] * DENOMINATOR, largest).ToInt();
        CHECK(numerator.has_value());
        w[i] = size * ((double)numerator.value() / (double)DENOMINATOR);
      }
      scaled.back().push_back(w);
    }
  }
  return scaled;
}

// If the vertices are small, they are used as they are.
static void SetVertices(std::vector<std::vector<BigInt3>> lists,
                        const BigInt &multiplier_unit, Solid *solid) {
  const BigInt largest = LargestCoordinate(lists);
  const BigInt limit(MAX_COORDINATE);
  const bool small = largest <= limit;
  auto Rounded = [&](const BigInt &x) {
    const BigInt nearest = small ? x :
      BigInt::DivFloor(BigInt(2) * x * limit + largest, BigInt(2) * largest);
    const std::optional<int64_t> value = nearest.ToInt();
    CHECK(value.has_value());
    return value.value();
  };

  std::vector<std::vector<Int3>> rounded;
  for (const std::vector<BigInt3> &list : lists) {
    CHECK(list.size() == lists[0].size()) << "The lists have different sizes.";
    rounded.emplace_back();
    for (const auto &[x, y, z] : list) {
      rounded.back().push_back({Rounded(x), Rounded(y), Rounded(z)});
    }
  }
  solid->vertices = std::move(rounded[0]);
  rounded.erase(rounded.begin());
  solid->other_lists = std::move(rounded);

  // Without multipliers, the unit doesn't matter.
  solid->multiplier_unit = small || solid->NumMultipliers() > 0 ?
    Rounded(multiplier_unit) : 1;
  CHECK(solid->multiplier_unit > 0 &&
        solid->multiplier_unit <= MAX_COORDINATE) << "Bad multiplier_unit.";
  if (!small) {
    solid->exact_lists = std::move(lists);
    solid->exact_multiplier_unit = multiplier_unit;
  }
}

// Integers a or fractions a/b, b > 0.
static std::vector<BigRat> ParseFractions(
    const std::vector<std::string> &fields, size_t num) {
  CHECK(fields.size() == num + 1) << fields[0] << " needs " << num
                                  << " numbers.";
  std::vector<BigRat> values;
  for (size_t i = 1; i < fields.size(); i++) {
    const std::vector<std::string> parts = Util::Split(fields[i], '/');
    CHECK(parts.size() == 1 || parts.size() == 2) << fields[i];
    const std::optional<int64_t> top = Util::ParseInt64Opt(parts[0]);
    const std::optional<int64_t> bottom =
      parts.size() == 2 ? Util::ParseInt64Opt(parts[1]) : 1;
    CHECK(top.has_value() && bottom.has_value() && *bottom > 0)
      << "Not a fraction: " << fields[i];
    values.push_back(BigRat(*top, *bottom));
  }
  return values;
}

static void ParseGoldenRegion(const std::vector<std::string> &fields,
                              Solid *solid) {
  const std::string &keyword = fields[0];
  CHECK(!solid->handled.empty()) << keyword << " outside of a region";
  CHECK(solid->num_view_charts == 1) << keyword << " with several view charts";
  std::optional<GoldenRegion> &golden = solid->handled.back().golden;
  if (keyword == "golden_frame") {
    CHECK(!golden.has_value()) << "Two frames.";
    golden.emplace().SetFrame(ParseIntegers(fields, 30));
    return;
  }

  CHECK(golden.has_value() && golden->size == BigRat(0))
    << keyword << " needs its own golden_frame.";
  golden->kind = keyword == "cap" ? GoldenRegion::CAP : GoldenRegion::TUBE;
  std::vector<BigRat> numbers =
    ParseFractions(fields, keyword == "cap" ? 3 : 4);
  for (const BigRat &x : numbers) CHECK(BigRat::Sign(x) > 0) << fields[0];
  golden->size = numbers[0];
  if (keyword == "tube") golden->slope = numbers[1];
  golden->linear = numbers[numbers.size() - 2];
  golden->quadratic = numbers.back();
}

static BigInt ParseBig(std::string_view text) {
  std::string_view digits = text;
  if (digits.starts_with("-")) digits.remove_prefix(1);
  CHECK(!digits.empty() &&
        digits.find_first_not_of("0123456789") == std::string_view::npos)
    << "Not an integer: " << text;
  return BigInt(text);
}

static BigInt3 ParseVertex(const std::vector<std::string> &fields) {
  CHECK(fields.size() == 4) << "A vertex needs 3 integers.";
  BigInt3 v;
  for (int i = 0; i < 3; i++) v[i] = ParseBig(fields[i + 1]);
  return v;
}

Solid ParseSolid(std::string_view contents) {
  Solid solid;
  std::string symmetry;
  std::vector<std::vector<BigInt3>> lists(1);
  BigInt multiplier_unit(1);
  for (std::string line : Util::SplitToLines(contents)) {
    line = line.substr(0, line.find('#'));
    const std::vector<std::string> fields =
      Util::Tokenize(Util::NormalizeWhitespace(line), ' ');
    if (fields.empty() || fields[0].empty()) continue;
    const std::string &keyword = fields[0];

    if (keyword == "symmetry") {
      CHECK(fields.size() == 2) << line;
      symmetry = fields[1];
      SetSymmetry(symmetry, &solid);

    } else if (keyword == "supports") {
      CHECK(fields.size() == 2 && (fields[1] == "list" || fields[1] == "mask"))
        << line;
      solid.support_as_list = fields[1] == "list";

    } else if (keyword == "multiplier_unit") {
      CHECK(fields.size() == 2) << line;
      multiplier_unit = ParseBig(fields[1]);

    } else if (keyword == "cell") {
      const std::vector<int64_t> v = ParseIntegers(fields, 4);
      CHECK(v[3] > 0) << line;
      solid.cell_axes.push_back({v[0], v[1], v[2]});
      solid.cell_bounds.push_back(v[3]);

    } else if (keyword == "flip_root") {
      CHECK(solid.cell_reflections.empty()) << "flip_root after a flip";
      solid.flip_root = (int)ParseIntegers(fields, 1)[0];
      CHECK(solid.flip_root == 1 || solid.flip_root == 2) << line;

    } else if (keyword == "flip") {
      CHECK(symmetry == "data") << "flip without symmetry data";
      const std::vector<int64_t> v = ParseIntegers(fields, 5);
      for (int64_t x : v) CHECK(std::abs(x) <= MAX_FLIP) << line;
      // A smaller bound would exclude poses that have to be tested.
      CHECK(v[4] > 0 && v[0] * v[0] + v[1] * v[1] + v[2] * v[2] +
            v[3] * v[3] <= v[4] * v[4] * solid.flip_root) << line;
      solid.cell_reflections.push_back({v[0], v[1], v[2], v[3]});
      solid.reflection_bounds.push_back(v[4]);

    } else if (keyword == "domain") {
      const std::vector<int64_t> v = ParseIntegers(fields, 3);
      solid.view_domain.push_back({v[0], v[1], v[2]});

    } else if (keyword == "vertex") {
      lists.back().push_back(ParseVertex(fields));

    } else if (keyword == "list") {
      CHECK(!lists.back().empty()) << "An empty list.";
      lists.emplace_back();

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

    } else if (keyword == "row") {
      CHECK(!solid.handled.empty()) << "row outside of a region";
      const std::vector<int64_t> v = ParseIntegers(fields, 6);
      solid.handled.back().rows.push_back({v[0], v[1], v[2], v[3], v[4], v[5]});

    } else if (keyword == "golden_frame" || keyword == "cap" ||
               keyword == "tube") {
      ParseGoldenRegion(fields, &solid);

    } else {
      LOG(FATAL) << "Unknown keyword: " << line;
    }
  }

  for (const Region &region : solid.handled) {
    if (!region.golden.has_value()) continue;
    CHECK(region.golden->size != BigRat(0)) << region.name
                                            << " has only a frame.";
    CHECK(region.view.empty() && region.rot.empty() && region.rows.empty())
      << region.name << " is a cap or tube, with other inequalities.";
  }

  SetVertices(std::move(lists), multiplier_unit, &solid);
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
  for (std::vector<Int3> &list : shifted.other_lists) {
    for (Int3 &v : list) v = {v[c], v[(c + 1) % 3], v[(c + 2) % 3]};
  }
  for (Int3 &a : shifted.view_domain) {
    a = {a[c], a[(c + 1) % 3], a[(c + 2) % 3]};
  }
  for (Int3 &a : shifted.cell_axes) {
    a = {a[c], a[(c + 1) % 3], a[(c + 2) % 3]};
  }
  CHECK(shifted.cell_reflections.empty());
  for (std::vector<BigInt3> &list : shifted.exact_lists) {
    for (BigInt3 &v : list) v = {v[c], v[(c + 1) % 3], v[(c + 2) % 3]};
  }
  for (Region &region : shifted.handled) {
    CHECK(region.view.empty() && region.rows.empty()) << "With several view "
      "charts, a region can't have inequalities for the view.";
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
