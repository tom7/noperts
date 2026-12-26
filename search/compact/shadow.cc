#include "shadow.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <span>
#include <utility>
#include <vector>

#include "vec3.h"

// Andrew's monotone chain. Product is a type for products of coordinates.
template<class Product, class T>
static std::vector<int> HullCorners(std::vector<std::array<T, 2>> image) {
  std::vector<int> order(image.size());
  for (int i = 0; i < (int)order.size(); i++) order[i] = i;
  std::sort(order.begin(), order.end(), [&](int a, int b) {
    return image[a] != image[b] ? image[a] < image[b] : a < b;
  });

  // The turn from a over b to c is to the left.
  auto TurnsLeft = [&](int a, int b, int c) {
    const auto &[ax, ay] = image[a];
    const auto &[bx, by] = image[b];
    const auto &[cx, cy] = image[c];
    return (Product)(bx - ax) * (cy - ay) - (Product)(by - ay) * (cx - ax) > 0;
  };

  std::vector<int> corners;
  // The lower side from left to right, then the upper side.
  for (int side = 0; side < 2; side++) {
    const size_t start = corners.size();
    for (int i : order) {
      while (corners.size() >= start + 2 &&
             !TurnsLeft(corners[corners.size() - 2], corners.back(), i)) {
        corners.pop_back();
      }
      if (corners.size() == start || image[corners.back()] != image[i]) {
        corners.push_back(i);
      }
    }
    // The last corner is the first one of the other side.
    if (corners.size() > start + 1) corners.pop_back();
    std::reverse(order.begin(), order.end());
  }
  std::sort(corners.begin(), corners.end());
  corners.erase(std::unique(corners.begin(), corners.end()), corners.end());
  return corners;
}

std::vector<int> ShadowCorners(std::span<const Int3> points, const Int3 &n) {
  std::vector<std::array<int64_t, 2>> image;
  for (const Int3 &v : points) {
    image.push_back({n[0] * v[1] - n[1] * v[0], n[0] * v[2] - n[2] * v[0]});
  }
  return HullCorners<__int128>(std::move(image));
}

std::vector<int> ShadowCorners(std::span<const Vec3> points, const Vec3 &n) {
  // Two directions that are perpendicular to n and to each other.
  const Vec3 axis = std::abs(n[0]) < std::abs(n[1]) ?
    Vec3{1.0, 0.0, 0.0} : Vec3{0.0, 1.0, 0.0};
  const Vec3 e = Cross(n, axis);
  const Vec3 f = Cross(n, e);
  std::vector<std::array<double, 2>> image;
  for (const Vec3 &v : points) image.push_back({Dot(e, v), Dot(f, v)});
  return HullCorners<double>(std::move(image));
}
