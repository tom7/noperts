#include "golden-region.h"

#include <array>
#include <cstddef>
#include <cstdint>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "vec3.h"

using GoldenVec = Vec<Golden>;

Golden operator+(const Golden &x, const Golden &y) {
  return Golden(x.a + y.a, x.b + y.b);
}

Golden operator-(const Golden &x, const Golden &y) {
  return Golden(x.a - y.a, x.b - y.b);
}

Golden operator*(const Golden &x, const Golden &y) {
  const BigRat high = x.b * y.b;
  return Golden(x.a * y.a + high, x.a * y.b + x.b * y.a + high);
}

bool operator==(const Golden &x, const Golden &y) {
  return x.a == y.a && x.b == y.b;
}

static Golden Inverse(const Golden &x) {
  const BigRat norm = x.a * x.a + x.a * x.b - x.b * x.b;
  CHECK(!BigRat::IsZero(norm));
  return Golden((x.a + x.b) / norm, (BigRat(0) - x.b) / norm);
}

// The smaller of the signs at two rational numbers around phi.
static int LeastSign(const Golden &x) {
  static const BigRat LOWER(987, 610), UPPER(1597, 987);
  const int low = BigRat::Sign(x.a + LOWER * x.b);
  const int high = BigRat::Sign(x.a + UPPER * x.b);
  return low < high ? low : high;
}

bool NonNegative(const Golden &x) { return LeastSign(x) >= 0; }
bool Positive(const Golden &x) { return LeastSign(x) > 0; }

// |x| <= bound
static bool Within(const Golden &x, const Golden &bound) {
  return NonNegative(bound - x) && NonNegative(bound + x);
}

void GoldenRegion::SetFrame(const std::vector<int64_t> &numbers) {
  CHECK(numbers.size() == 30);
  frame.assign(5, GoldenVec{});
  dual.clear();
  size_t index = 0;
  for (GoldenVec &v : frame) {
    for (Golden &x : v) {
      x = Golden(BigRat(numbers[index], 2), BigRat(numbers[index + 1], 2));
      index += 2;
    }
    dual.push_back(Scale(v, Inverse(Dot(v, v))));
  }
}

static std::vector<GoldenVec> ToGolden(const std::vector<Vec<BigRat>> &points) {
  std::vector<GoldenVec> result;
  for (const auto &[x, y, z] : points) {
    result.push_back({Golden(x), Golden(y), Golden(z)});
  }
  return result;
}

bool GoldenRegion::Contains(const std::vector<Vec<BigRat>> &views,
                            const std::vector<Vec<BigRat>> &rotations) const {
  return kind == CAP ? CapContains(ToGolden(views), ToGolden(rotations)) :
    TubeContains(ToGolden(views), ToGolden(rotations));
}

bool GoldenRegion::CapContains(const std::vector<GoldenVec> &views,
                               const std::vector<GoldenVec> &rotations) const {
  const Golden s(size);
  for (const GoldenVec &n : views) {
    const Golden along = Dot(n, dual[0]);
    if (!Positive(along) || !Within(Dot(n, dual[1]), s * along) ||
        !Within(Dot(n, dual[2]), s * along)) {
      return false;
    }
  }
  for (const GoldenVec &w : rotations) {
    if (!Within(Dot(w, dual[0]), Golden(quadratic * size * size)) ||
        !Within(Dot(w, dual[3]), Golden(linear * size)) ||
        !Within(Dot(w, dual[4]), Golden(linear * size))) {
      return false;
    }
  }
  return true;
}

bool GoldenRegion::TubeContains(const std::vector<GoldenVec> &views,
                                const std::vector<GoldenVec> &rotations) const {
  // N and W1, and T.
  std::vector<Golden> along, offset;
  std::vector<GoldenVec> ties;
  for (const GoldenVec &n : views) {
    const Golden n1 = Dot(n, dual[0]), w1 = Dot(n, dual[1]);
    const Golden w2 = Dot(n, dual[2]);
    if (!Positive(n1) || !Positive(w1) ||
        !NonNegative(Golden(size) * n1 - w1) ||
        !Within(w2, Golden(slope) * w1)) {
      return false;
    }
    along.push_back(n1);
    offset.push_back(w1);
    ties.push_back(Add(Scale(frame[4], w1), Scale(frame[3], w2)));
  }

  for (const GoldenVec &w : rotations) {
    for (size_t k = 0; k < views.size(); k++) {
      const GoldenVec &tie = ties[k];
      // (1, w) (N, -T)
      const Golden real = along[k] + Dot(w, tie);
      if (!Positive(real)) return false;
      const GoldenVec cross = Cross(w, tie);
      GoldenVec rest;
      for (int i = 0; i < 3; i++) {
        rest[i] = along[k] * w[i] - tie[i] - cross[i];
      }

      const Golden d1 = Dot(rest, dual[0]);
      const Golden d2 = Dot(rest, dual[3]), d3 = Dot(rest, dual[4]);
      for (const Golden &w1 : offset) {
        const Golden small = Golden(linear) * w1 * real;
        const Golden tiny = Golden(quadratic) * w1 * w1 * real;
        for (const Golden &n1 : along) {
          if (!Within(n1 * n1 * d1, tiny) || !Within(n1 * d2, small) ||
              !Within(n1 * d3, small)) {
            return false;
          }
        }
      }
    }
  }
  return true;
}
