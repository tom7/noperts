// Vectors in space, with integer or floating-point coordinates.

#ifndef _COMPACT_VEC3_H
#define _COMPACT_VEC3_H

#include <array>
#include <cstdint>

template<class T>
using Vec = std::array<T, 3>;

using Vec3 = Vec<double>;
using Int3 = Vec<int64_t>;

template<class T>
inline T Dot(const Vec<T> &a, const Vec<T> &b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

template<class T>
inline Vec<T> Cross(const Vec<T> &a, const Vec<T> &b) {
  return {a[1] * b[2] - a[2] * b[1],
          a[2] * b[0] - a[0] * b[2],
          a[0] * b[1] - a[1] * b[0]};
}

template<class T>
inline Vec<T> Scale(const Vec<T> &a, T f) {
  return {a[0] * f, a[1] * f, a[2] * f};
}

template<class T>
inline Vec<T> Add(const Vec<T> &a, const Vec<T> &b) {
  return {a[0] + b[0], a[1] + b[1], a[2] + b[2]};
}

inline Vec3 ToDouble(const Int3 &a) {
  return {(double)a[0], (double)a[1], (double)a[2]};
}

#endif
