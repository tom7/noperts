#include "certificate.h"

#include <algorithm>
#include <bit>
#include <cstdint>
#include <format>
#include <functional>
#include <string>
#include <string_view>
#include <vector>

#include "base/logging.h"
#include "box.h"
#include "solid.h"
#include "util.h"
#include "vec3.h"

std::string Bits::Hex() const {
  static constexpr char DIGITS[] = "0123456789abcdef";
  std::string reversed;
  for (int64_t i = 0; i < Size(); i += 4) {
    int digit = 0;
    for (int j = 0; j < 4 && i + j < Size(); j++) {
      if (digits[i + j]) digit |= 1 << j;
    }
    reversed.push_back(DIGITS[digit]);
  }
  while (reversed.size() > 1 && reversed.back() == '0') reversed.pop_back();
  if (reversed.empty()) reversed = "0";
  return "0x" + std::string(reversed.rbegin(), reversed.rend());
}

Bits Bits::FromHex(std::string_view hex) {
  CHECK(Util::TryStripPrefix("0x", &hex)) << "Not a hexadecimal number.";
  Bits bits;
  for (int64_t i = (int64_t)hex.size() - 1; i >= 0; i--) {
    const char c = hex[i];
    if (c >= '0' && c <= '9') {
      bits.Put(c - '0', 4);
    } else {
      CHECK(c >= 'a' && c <= 'f') << "Not a hexadecimal number.";
      bits.Put(c - 'a' + 10, 4);
    }
  }
  return bits;
}

Int3 Witness::BalanceVector() const {
  Int3 sum = {0, 0, 0};
  for (const Contact &contact : contacts) sum = Add(sum, contact.c);
  return Scale<int64_t>(sum, -1);
}

int SignedWidth(int64_t value) {
  int width = 1;
  while (value >= (int64_t{1} << (width - 1)) ||
         value < -(int64_t{1} << (width - 1))) {
    width++;
  }
  return width;
}

static int ContactWidth(const Witness &witness) {
  int width = 1;
  for (const Contact &contact : witness.contacts) {
    for (int64_t x : contact.c) width = std::max(width, SignedWidth(x));
  }
  return width;
}

static int MultiplierWidth(const Witness &witness) {
  int width = 1;
  for (int64_t x : witness.multipliers) {
    width = std::max(width, SignedWidth(x));
  }
  return width;
}

// For the index of a vertex.
static int IndexDigits(int num_vertices) {
  return std::bit_width((unsigned)num_vertices - 1);
}

bool FitsFormat(const Witness &witness) {
  return (int)witness.contacts.size() <= MAX_STORED_CONTACTS &&
    ContactWidth(witness) <= MAX_WIDTH &&
    MultiplierWidth(witness) <= MAX_WIDTH;
}

static int NumNonzero(const std::vector<int64_t> &values) {
  int num = 0;
  for (int64_t x : values) num += x != 0 ? 1 : 0;
  return num;
}

int LeafSize(const Solid &solid, const Witness &witness) {
  const int num_vertices = solid.NumVertices();
  const int num_contacts = (int)witness.contacts.size();
  const int support_size = solid.support_as_list ?
    COUNT_DIGITS + num_contacts * IndexDigits(num_vertices) : num_vertices;
  int size = KIND_DIGITS + support_size + IndexDigits(num_vertices) +
    WIDTH_DIGITS + 3 * ContactWidth(witness) * num_contacts;
  if (!witness.multipliers.empty()) {
    const int num = (int)witness.multipliers.size();
    size += WIDTH_DIGITS + SLOPE_DIGITS;
    size += solid.SparseMultipliers() ?
      num + MultiplierWidth(witness) * NumNonzero(witness.multipliers) :
      MultiplierWidth(witness) * num;
  }
  return size;
}

// The numbers are stored with 2^(width - 1) added.
static void PutSigned(int64_t value, int width, Bits *out) {
  out->Put(value + (int64_t{1} << (width - 1)), width);
}

static int64_t GetSigned(int width, BitReader *reader) {
  return (int64_t)reader->Get(width) - (int64_t{1} << (width - 1));
}

void PutLeaf(const Solid &solid, const Witness &witness, Bits *out) {
  const int num_vertices = solid.NumVertices();
  const bool with_multipliers = !witness.multipliers.empty();
  out->Put(with_multipliers ? LEAF_WITH_MULTIPLIERS : LEAF, KIND_DIGITS);
  if (with_multipliers) {
    const int width = MultiplierWidth(witness);
    out->Put(width - 1, WIDTH_DIGITS);
    if (solid.SparseMultipliers()) {
      for (int64_t x : witness.multipliers) out->Put(x != 0 ? 1 : 0, 1);
    }
    for (int64_t x : witness.multipliers) {
      if (x != 0 || !solid.SparseMultipliers()) PutSigned(x, width, out);
    }
    out->Put(witness.slope, SLOPE_DIGITS);
  }

  VertexSet mask = 0;
  for (const Contact &contact : witness.contacts) {
    mask |= SingleVertex(contact.vertex);
  }
  const int width = ContactWidth(witness);
  if (solid.support_as_list) {
    CHECK((int)witness.contacts.size() <= MAX_STORED_CONTACTS);
    out->Put(witness.contacts.size(), COUNT_DIGITS);
    for (const Contact &contact : witness.contacts) {
      out->Put(contact.vertex, IndexDigits(num_vertices));
    }
  } else {
    for (int s = 0; s < num_vertices; s++) {
      out->Put(HasVertex(mask, s) ? 1 : 0, 1);
    }
  }
  out->Put(witness.balance, IndexDigits(num_vertices));
  out->Put(width - 1, WIDTH_DIGITS);
  for (const Contact &contact : witness.contacts) {
    for (int64_t x : contact.c) PutSigned(x, width, out);
  }
}

void PutOutsideViews(Bits *out) {
  out->Put(NOTHING_TO_PROVE, KIND_DIGITS);
  out->Put(0, 1);
}

void PutHandled(int region, Bits *out) {
  out->Put(NOTHING_TO_PROVE, KIND_DIGITS);
  out->Put(1, 1);
  out->Put(region, REGION_DIGITS);
}

// The node's kind was read before.
static Witness GetWitness(const Solid &solid, bool with_multipliers,
                          BitReader *reader) {
  Witness witness;
  if (with_multipliers) {
    const int width = (int)reader->Get(WIDTH_DIGITS) + 1;
    const int num = solid.NumMultipliers();
    const uint64_t used = solid.SparseMultipliers() ?
      reader->Get(num) : (uint64_t{1} << num) - 1;
    for (int i = 0; i < num; i++) {
      witness.multipliers.push_back(
          (used >> i & 1) ? GetSigned(width, reader) : 0);
    }
    witness.slope = (int)reader->Get(SLOPE_DIGITS);
  }

  VertexSet mask = 0;
  if (solid.support_as_list) {
    const int num = (int)reader->Get(COUNT_DIGITS);
    int last = -1;
    for (int k = 0; k < num; k++) {
      const int s = (int)reader->Get(IndexDigits(solid.NumVertices()));
      CHECK(s > last && s < solid.NumVertices()) << "Bad vertex.";
      mask |= SingleVertex(s);
      last = s;
    }
  } else {
    for (int s = 0; s < solid.NumVertices(); s++) {
      if (reader->Get(1) == 1) mask |= SingleVertex(s);
    }
  }
  witness.balance = (int)reader->Get(IndexDigits(solid.NumVertices()));
  const int width = (int)reader->Get(WIDTH_DIGITS) + 1;
  for (int s = 0; s < solid.NumVertices(); s++) {
    if (mask >> s & 1) {
      Contact contact{.vertex = s};
      for (int64_t &x : contact.c) x = GetSigned(width, reader);
      witness.contacts.push_back(contact);
    }
  }
  return witness;
}

static void ReadNode(const Solid &solid, const Box &box, int depth,
                     BitReader *reader,
                     const std::function<void(const CertificateLeaf &)> &f) {
  CHECK(depth <= NUM_AXES * std::bit_width((unsigned)UNIT))
    << "The tree is too deep.";
  const int64_t start = reader->Position();
  const int kind = (int)reader->Get(KIND_DIGITS);
  if (kind < NUM_AXES) {
    const auto &[low, high] = box.Halves(kind);
    ReadNode(solid, low, depth + 1, reader, f);
    ReadNode(solid, high, depth + 1, reader, f);
    return;
  }

  CertificateLeaf leaf{.box = box, .depth = depth};
  if (kind != NOTHING_TO_PROVE) {
    leaf.type = CertificateLeaf::WITNESS;
    leaf.witness = GetWitness(solid, kind == LEAF_WITH_MULTIPLIERS, reader);

  } else if (reader->Get(1) == 0) {
    leaf.type = CertificateLeaf::OUTSIDE;

  } else {
    leaf.region = (int)reader->Get(REGION_DIGITS);
    leaf.type = leaf.region == OPEN_BOX ?
      CertificateLeaf::OPEN : CertificateLeaf::HANDLED;
  }
  leaf.size = (int)(reader->Position() - start);
  f(leaf);
}

void ReadTree(const Solid &solid, const Box &root, BitReader *reader,
              const std::function<void(const CertificateLeaf &)> &f) {
  ReadNode(solid, root, 0, reader, f);
}

void WriteCertificate(const std::string &filename,
                      const std::vector<RootTree> &roots) {
  std::string contents;
  for (const RootTree &root : roots) {
    contents += std::format("{} {} {}\n", root.view_chart,
                            root.rotation_chart, root.tree.Hex());
  }
  CHECK(Util::WriteFile(filename, contents)) << "Can't write " << filename;
}

std::vector<RootTree> ReadCertificate(const std::string &filename) {
  std::vector<RootTree> roots;
  for (const std::string &line :
         Util::NormalizeLines(Util::ReadFileToLines(filename))) {
    const std::vector<std::string> fields = Util::Tokenize(line, ' ');
    CHECK(fields.size() == 3) << filename << " isn't a certificate.";
    roots.push_back(RootTree{
      .view_chart = (int)Util::ParseInt64(fields[0], -1),
      .rotation_chart = (int)Util::ParseInt64(fields[1], -1),
      .tree = Bits::FromHex(fields[2])});
  }
  CHECK(!roots.empty()) << "Can't read " << filename;
  return roots;
}
