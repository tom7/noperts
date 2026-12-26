#include "chart-spec.h"

#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "util.h"

std::vector<ChartFace> ChartFamily::Faces() const {
  // Some view in the interior of a view face is in the chamber. In region 2 of
  // a point chart, the face is an interval, and the inequalities are affine.
  auto MeetsChamber = [this](int view_face) {
    if (curve) return true;
    const int64_t sign = view_face % 2 == 0 ? 1 : -1;
    for (const auto &[a, b] : chamber) {
      const int64_t fixed = view_face < 2 ? a : b;
      const int64_t moving = view_face < 2 ? b : a;
      const int64_t high = std::max(moving, wedge ? 0 : -moving);
      if (sign * fixed + high <= 0) return false;
    }
    return true;
  };

  std::vector<ChartFace> faces;
  auto AddRotations = [&](int region, int view_face) {
    for (int f = 0; f < 6; f++) {
      const ChartFace face = {region, view_face, f};
      if (std::find(skipped.begin(), skipped.end(), face) == skipped.end()) {
        faces.push_back(face);
      }
    }
  };
  AddRotations(1, 0);
  for (int view_face = 0; view_face < (curve ? 2 : 4); view_face++) {
    if (wedge && view_face % 2 == 1) continue;
    if (MeetsChamber(view_face)) AddRotations(2, view_face);
  }
  return faces;
}

namespace {
// One line of the file.
struct Fields {
  explicit Fields(const std::vector<std::string> &words) : words(words) {}

  std::string_view Keyword() const { return words[0]; }

  void CheckCount(size_t count) const {
    CHECK(words.size() == count + 1) << words[0] << " needs " << count
                                     << " values.";
  }

  int64_t Int(size_t i) const {
    CHECK(i + 1 < words.size()) << words[0];
    const std::optional<int64_t> value = Util::ParseInt64Opt(words[i + 1]);
    CHECK(value.has_value()) << "Not an integer: " << words[i + 1];
    return value.value();
  }

  Int3 Vector() const {
    CheckCount(3);
    return {Int(0), Int(1), Int(2)};
  }

  BigRat Rational(size_t i) const {
    CHECK(i + 1 < words.size()) << words[0];
    return BigRat(words[i + 1]);
  }

  std::vector<std::string> words;
};
}  // namespace

static void SetField(const Fields &fields, ChartFamily *family) {
  const std::string_view key = fields.Keyword();
  if (key == "region") {
    fields.CheckCount(1);
    family->region = fields.words[1];

  } else if (key == "kind") {
    fields.CheckCount(1);
    const std::string &kind = fields.words[1];
    CHECK(kind == "point" || kind == "curve") << kind;
    family->curve = kind == "curve";

  } else if (key == "e") {
    family->e = fields.Vector();

  } else if (key == "b1") {
    family->b1 = fields.Vector();

  } else if (key == "b2") {
    family->b2 = fields.Vector();

  } else if (key == "w0" || key == "w1" || key == "w2") {
    family->w[key[1] - '0'] = fields.Vector();

  } else if (key == "size") {
    fields.CheckCount(1);
    family->size = fields.Rational(0);

  } else if (key == "wedge") {
    fields.CheckCount(0);
    family->wedge = true;

  } else if (key == "curve_range") {
    fields.CheckCount(2);
    family->curve_low = fields.Rational(0);
    family->curve_high = fields.Rational(1);

  } else if (key == "curve_denominator") {
    fields.CheckCount(1);
    family->curve_denominator = fields.Int(0);

  } else if (key == "view_scale") {
    fields.CheckCount(1);
    family->view_scale = fields.Int(0);
    CHECK(family->view_scale > 0);

  } else if (key == "spin_power") {
    fields.CheckCount(1);
    family->spin_power = (int)fields.Int(0);
    CHECK(family->spin_power >= 0 && family->spin_power <= 2);

  } else if (key == "spin_factor") {
    fields.CheckCount(1);
    family->spin_factor = fields.Int(0);
    CHECK(family->spin_factor > 0);

  } else if (key == "scalar") {
    fields.CheckCount(1);
    family->scalar = fields.Int(0);
    CHECK(family->scalar > 0);

  } else if (key == "chamber") {
    fields.CheckCount(2);
    family->chamber.push_back({fields.Int(0), fields.Int(1)});

  } else if (key == "mirror") {
    fields.CheckCount(4);
    family->mirror = {fields.Int(0), fields.Int(1), fields.Int(2),
                      fields.Int(3)};

  } else if (key == "skip") {
    fields.CheckCount(3);
    family->skipped.push_back(ChartFace{
        (int)fields.Int(0), (int)fields.Int(1), (int)fields.Int(2)});

  } else if (key == "only_rotation_face") {
    fields.CheckCount(1);
    for (int f = 0; f < 6; f++) {
      if (f == fields.Int(0)) continue;
      family->skipped.push_back(ChartFace{1, 0, f});
      for (int view_face = 0; view_face < 4; view_face++) {
        family->skipped.push_back(ChartFace{2, view_face, f});
      }
    }

  } else if (key == "loose") {
    fields.CheckCount(2);
    family->loose.emplace_back((int)fields.Int(0), (int)fields.Int(1));
    CHECK(family->loose.back().first != family->loose.back().second);

  } else if (key == "unused") {
    for (size_t i = 0; i + 1 < fields.words.size(); i++) {
      family->unused.push_back((int)fields.Int(i));
    }

  } else if (key == "depth") {
    fields.CheckCount(1);
    family->max_depth = (int)fields.Int(0);

  } else if (key == "lean") {
    fields.CheckCount(3);
    family->lean_name = fields.words[1];
    family->lean_type = fields.words[2];
    family->lean_prefix = fields.words[3];

  } else {
    LOG(FATAL) << "Unknown keyword: " << key;
  }
}

std::vector<ChartFamily> ParseChartFamilies(std::string_view contents) {
  std::vector<ChartFamily> families;
  for (std::string line : Util::SplitToLines(contents)) {
    line = line.substr(0, line.find('#'));
    const Fields fields(Util::Tokenize(Util::NormalizeWhitespace(line), ' '));
    if (fields.words.empty() || fields.words[0].empty()) continue;

    if (fields.Keyword() == "chart") {
      fields.CheckCount(1);
      families.push_back(ChartFamily{.name = fields.words[1]});
    } else {
      CHECK(!families.empty()) << line << " before the first chart";
      SetField(fields, &families.back());
    }
  }

  for (const ChartFamily &family : families) {
    CHECK(Dot(family.e, Cross(family.b1, family.b2)) != 0) <<
      family.name << ": the view offsets don't have two dimensions.";
    CHECK(Dot(family.w[0], Cross(family.w[1], family.w[2])) != 0) <<
      family.name << ": the axes of the rotation aren't a basis.";
    CHECK(BigRat::Sign(family.size) > 0) << family.name << " has no size.";
    CHECK(!family.curve || family.curve_low < family.curve_high) <<
      family.name << " has no curve_range.";
    CHECK(!(family.curve && family.wedge)) << family.name;
    CHECK(family.view_scale == 1 || !family.mirror.has_value()) <<
      family.name << ": the multipliers would have another scale.";
    for (const BigRat &t : {family.curve_low, family.curve_high}) {
      CHECK((t * family.curve_denominator).Denominator() == 1) <<
        family.name << ": curve_denominator doesn't fit the range.";
    }
  }
  return families;
}

std::vector<ChartFamily> ReadChartFamilies(const std::string &filename) {
  std::optional<std::string> contents = Util::ReadFileOpt(filename);
  CHECK(contents.has_value()) << "Can't read " << filename;
  return ParseChartFamilies(contents.value());
}

std::vector<ChartFamily> FamiliesOfSolid(
    const std::vector<ChartFamily> &families, const Solid &solid) {
  std::vector<ChartFamily> kept;
  for (const ChartFamily &family : families) {
    for (const Region &region : solid.handled) {
      if (region.name == family.region) {
        kept.push_back(family);
        break;
      }
    }
  }
  return kept;
}

const ChartFamily &GetChartFamily(const std::vector<ChartFamily> &families,
                                  std::string_view name) {
  for (const ChartFamily &family : families) {
    if (family.name == name) return family;
  }
  LOG(FATAL) << "There is no chart " << name;
}
