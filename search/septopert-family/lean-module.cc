#include "lean-module.h"

#include <cstdint>
#include <format>
#include <map>
#include <string>
#include <vector>

#include "base/logging.h"
#include "decompose.h"
#include "family.h"
#include "rule.h"

namespace family {

namespace {

constexpr int MAX_WIDTH = 150;

// The kernel keeps all numbers of a theorem in memory, so the trees of a
// theorem should not have more leaves than this.
constexpr int MAX_LEAVES = 150;

std::string Triple(const std::array<int, 3> &x) {
  return std::format("⟨{}, {}, {}⟩", x[0], x[1], x[2]);
}

std::string BoxText(const Box &box) {
  return std::format("⟨{}, {}⟩", Triple(box.center), Triple(box.radius));
}

// Writes one theorem.
class Writer {
 public:
  // The rules that the leaves of the trees refer to.
  explicit Writer(const std::vector<Rule> &r) : all_rules(r) {}

  // The theorem says that lists H, R, T pass the test `claim`.
  std::string Theorem(const std::string &name, const std::string &claim,
                      const std::vector<TreePtr> &tree_list) {
    std::string trees;
    for (const TreePtr &tree : tree_list) {
      if (!trees.empty()) trees += ",\n    ";
      trees += TreeText(tree, 4, false, true);
    }
    // This numbers the outlines, so it comes before them.
    const std::string rules = RuleList(used);
    return std::format(
        "theorem {} : ∃ H R T, {} H R T = true :=\n"
        "  ⟨{},\n   {},\n   [{}],\n   by decide +kernel⟩\n\n",
        name, claim, Outlines(), rules, trees);
  }

  // The number that `decodeForm` in the Lean file Check.lean decodes.
  static std::string CutNumber(const Form &cut) {
    unsigned __int128 n = 0;
    for (int k = 5; k >= 0; k--) {
      const int64_t digit = cut[k] + 32768;
      CHECK(digit >= 0 && digit < 65536);
      n = n << 16 | digit;
    }
    std::string hex;
    for (; n != 0; n >>= 4) hex = std::format("{:x}", (int)(n & 15)) + hex;
    return "0x" + hex;
  }

 private:
  // The number of a rule in this theorem.
  int RuleNumber(int rule) {
    const auto [it, is_new] = rule_index.try_emplace(rule, used.size());
    if (is_new) used.push_back(all_rules[rule]);
    return it->second;
  }

  std::string RuleList(const std::vector<Rule> &rules) {
    std::string out = "[";
    for (const Rule &rule : rules) {
      if (out.size() > 1) out += ",\n    ";
      const auto [it, is_new] =
        outline_index.try_emplace(rule.outline, outlines.size());
      if (is_new) outlines.push_back(rule.outline);
      out += LeanNumber(rule, it->second);
    }
    return out + "]";
  }

  std::string Outlines() const {
    std::string out = "[";
    for (const Outline &outline : outlines) {
      if (out.size() > 1) out += ",\n    ";
      std::string holds;
      for (const Hold &h : outline) {
        if (!holds.empty()) holds += ", ";
        holds += h.c < 0 ? std::format("corner {} {}", h.a, h.b) :
          std::format("inner {} {} {}", h.a, h.b, h.c);
      }
      out += "[" + holds + "]";
    }
    return out + "]";
  }

  // If `whole`, the leaves refer to `all_rules`.
  std::string TreeText(const TreePtr &tree, int indent, bool parentheses,
                       bool whole) {
    std::string out;
    switch (tree->kind) {
    case Tree::Kind::OUTSIDE: return "outside";
    case Tree::Kind::LEAF:
      out = std::format("leaf {}",
                        whole ? RuleNumber(tree->rule) : tree->rule);
      break;
    case Tree::Kind::CUT:
      out = Join("cut " + CutNumber(tree->cut),
                 TreeText(tree->below, indent + 1, true, whole),
                 TreeText(tree->above, indent + 1, true, whole), indent);
      break;
    case Tree::Kind::HALVES: {
      const std::string below_rules = RuleList(*tree->below_rules);
      const std::string below =
        TreeText(tree->below, indent + 1, true, false);
      const std::string above_rules = RuleList(*tree->above_rules);
      const std::string above =
        TreeText(tree->above, indent + 1, true, false);
      const std::string line = "\n" + std::string(indent + 1, ' ');
      out = std::format("halve {}{}{}{}{}{}{}{}{}", tree->axis,
                        line, below_rules, line, below,
                        line, above_rules, line, above);
      break;
    }
    }
    return parentheses ? "(" + out + ")" : out;
  }

  // On one line if it is short.
  static std::string Join(const std::string &head, const std::string &below,
                          const std::string &above, int indent) {
    if (below.find('\n') == std::string::npos &&
        above.find('\n') == std::string::npos &&
        indent + head.size() + below.size() + above.size() + 2 < MAX_WIDTH)
      return head + " " + below + " " + above;
    const std::string line = "\n" + std::string(indent + 1, ' ');
    return head + (below.find('\n') == std::string::npos ? " " : line) +
      below + line + above;
  }

  const std::vector<Rule> &all_rules;
  std::vector<Rule> used;
  std::map<int, int> rule_index;
  std::vector<Outline> outlines;
  std::map<Outline, int> outline_index;
};

// The largest subtree that halves the box, if there is one.
TreePtr FindHalves(const TreePtr &tree) {
  if (tree->kind == Tree::Kind::HALVES) return tree;
  if (tree->kind != Tree::Kind::CUT) return nullptr;
  TreePtr a = FindHalves(tree->below), b = FindHalves(tree->above);
  if (a == nullptr || b == nullptr) return a == nullptr ? b : a;
  return NumLeaves(a) >= NumLeaves(b) ? a : b;
}

}  // namespace

std::string LeanModule(const Certificate &certificate, int index) {
  std::string out =
    "module\n\n"
    "public import SeptopertFamilyWithin.Check\n\n"
    "/-! Made by `search/septopert-family/make-boxes.cc`. -/\n\n"
    "public section\n\n"
    "namespace NearSept.Within\n"
    "open NearSept.Cube HoldCode ConeTree\n"
    "-- One theorem after the other, to save memory.\n"
    "set_option Elab.async false\n\n";
  std::string all = ".none";
  int num_theorems = 0;
  // Writes a theorem and returns its name.
  auto Theorem = [&](const std::string &claim, const std::vector<Rule> &rules,
                     const std::vector<TreePtr> &trees) {
    const std::string name = std::format("box{}_{}", index, num_theorems);
    num_theorems++;
    out += Writer(rules).Theorem(name, claim, trees);
    return name;
  };

  const std::string box = BoxText(certificate.box);
  const int num_trees = certificate.trees.size();
  for (int first = 0; first < num_trees;) {
    if (first > 0) all = "(" + all + ")";
    const int orthant = 2 * first + 1;
    std::vector<TreePtr> trees = {certificate.trees[first]};
    int leaves = NumLeaves(trees[0]);
    first++;

    if (leaves > MAX_LEAVES) {
      // Three theorems: one for each half of the box, and one for the rest.
      const TreePtr halves = FindHalves(trees[0]);
      CHECK(halves != nullptr) << "This theorem needs much memory.";
      std::string path;
      std::vector<TreePtr> rest;
      for (TreePtr tree = trees[0]; tree != halves;) {
        const bool above = FindHalves(tree->above) == halves;
        if (!path.empty()) path += ", ";
        path += std::format("({}, {})", Writer::CutNumber(tree->cut), above);
        rest.push_back(above ? tree->below : tree->above);
        tree = above ? tree->above : tree->below;
      }
      const std::string outer =
        Theorem(std::format("besidePathPasses {} {}\n    [{}]",
                            box, orthant, path),
                certificate.rules, rest);
      auto Inner = [&](bool upper, const std::vector<Rule> &rules,
                       const TreePtr &tree) {
        return Theorem(
            std::format("pathEndPasses (({} : Box).half {} {}) {}\n    [{}]",
                        box, halves->axis, upper, orthant, path),
            rules, {tree});
      };
      const std::string below =
        Inner(false, *halves->below_rules, halves->below);
      const std::string above =
        Inner(true, *halves->above_rules, halves->above);
      all = std::format(".split {} {} {} {}", all, outer, below, above);
      continue;
    }

    while (first < num_trees &&
           leaves + NumLeaves(certificate.trees[first]) <= MAX_LEAVES) {
      leaves += NumLeaves(certificate.trees[first]);
      trees.push_back(certificate.trees[first]);
      first++;
    }
    all = std::format(
        ".more {} {}", all,
        Theorem(std::format("orthantsPass {} {} {}",
                            box, orthant, trees.size()),
                certificate.rules, trees));
  }
  out += std::format("theorem box{}_ok : Tested {} {} :=\n  {}\n\n"
                     "end NearSept.Within\n",
                     index, box, 2 * num_trees + 1, all);
  return out;
}

}  // namespace family
