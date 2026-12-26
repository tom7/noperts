// The certificate: a tree of boxes for each root box, as binary digits.
//
// A node starts with three digits, lowest first: 0 to 4 split the box in the
// middle of that axis (p, q, x, y, z), and the two halves follow; 5 is a leaf
// with a witness; 6 is a leaf with a witness and multipliers; 7 is a box with
// nothing to prove. The witnesses are described in Witness.

#ifndef _COMPACT_CERTIFICATE_H
#define _COMPACT_CERTIFICATE_H

#include <cstdint>
#include <functional>
#include <string>
#include <string_view>
#include <vector>

#include "box.h"
#include "solid.h"
#include "vec3.h"

// A sequence of binary digits.
class Bits {
 public:
  void Put(uint64_t value, int num) {
    for (int i = 0; i < num; i++) digits.push_back(value >> i & 1);
  }
  void Append(const Bits &other) {
    digits.insert(digits.end(), other.digits.begin(), other.digits.end());
  }
  int64_t Size() const { return (int64_t)digits.size(); }
  bool operator[](int64_t i) const { return digits[i]; }

  // As a number, whose lowest digit is the first one: 0x...
  std::string Hex() const;
  static Bits FromHex(std::string_view hex);

 private:
  std::vector<bool> digits;
};

// Reads binary digits. After the end there are only zeros (Hex drops them).
class BitReader {
 public:
  explicit BitReader(const Bits &bits) : bits(bits) {}
  uint64_t Get(int num) {
    uint64_t value = 0;
    for (int i = 0; i < num; i++, pos++) {
      if (pos < bits.Size() && bits[pos]) value |= uint64_t{1} << i;
    }
    return value;
  }
  int64_t Position() const { return pos; }

 private:
  const Bits &bits;
  int64_t pos = 0;
};

// An inner vertex and its integer vector.
struct Contact {
  int vertex = 0;
  Int3 c = {0, 0, 0};
};

// Shows that no pose of a box is a passage (see exact-test.h).
struct Witness {
  // Without the vertex `balance`, whose vector is minus the sum of the others.
  // Increasing vertices; no vector is zero.
  std::vector<Contact> contacts;
  int balance = 0;

  // One for each inequality of the cell (first the axes, then the reflections),
  // with a sign; or empty.
  std::vector<int64_t> multipliers;
  // The slope of the line that replaces a square root, 0 to 15.
  int slope = 0;

  Int3 BalanceVector() const;
};

// Digits of the format.
inline constexpr int KIND_DIGITS = 3;
inline constexpr int WIDTH_DIGITS = 4;
inline constexpr int SLOPE_DIGITS = 4;
inline constexpr int REGION_DIGITS = 12;
inline constexpr int COUNT_DIGITS = 3;
inline constexpr int MAX_WIDTH = 1 << WIDTH_DIGITS;

enum NodeKind : int {
  // 0 to 4 are the axes.
  LEAF = 5,
  LEAF_WITH_MULTIPLIERS = 6,
  NOTHING_TO_PROVE = 7,
};

// This region number marks a box that the search couldn't close.
inline constexpr int OPEN_BOX = (1 << REGION_DIGITS) - 1;

// The least number of digits (at least 1) for the integer in two's complement.
int SignedWidth(int64_t value);

// With the vertex `balance` there can be one more.
inline constexpr int MAX_STORED_CONTACTS = 7;

// The numbers have at most MAX_WIDTH digits, and there are at most
// MAX_STORED_CONTACTS contacts.
bool FitsFormat(const Witness &witness);

// The size of a leaf in a certificate.
int LeafSize(const Solid &solid, const Witness &witness);
void PutLeaf(const Solid &solid, const Witness &witness, Bits *out);
void PutOutsideViews(Bits *out);
// The box is in this region (an index of Solid::handled), or OPEN_BOX.
void PutHandled(int region, Bits *out);

// The sizes of the last two.
inline constexpr int OUTSIDE_SIZE = KIND_DIGITS + 1;
inline constexpr int HANDLED_SIZE = KIND_DIGITS + 1 + REGION_DIGITS;

// A box at the end of a branch of the tree.
struct CertificateLeaf {
  enum Type { WITNESS, OUTSIDE, HANDLED, OPEN };
  Type type = OPEN;
  Box box;
  Witness witness;
  int region = 0;
  int depth = 0;
  // Digits of the certificate, with the kind.
  int size = 0;
};

// Reads the tree of the box, and calls f for each leaf.
void ReadTree(const Solid &solid, const Box &root, BitReader *reader,
              const std::function<void(const CertificateLeaf &)> &f);

// A certificate file has a line for each root box: the view chart, the chart
// of the quaternion, and the tree.
struct RootTree {
  int view_chart = 0;
  int rotation_chart = 0;
  Bits tree;
};

void WriteCertificate(const std::string &filename,
                      const std::vector<RootTree> &roots);
std::vector<RootTree> ReadCertificate(const std::string &filename);

#endif
