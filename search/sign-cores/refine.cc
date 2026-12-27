// Makes a core from a pool of relations and leaves, or from another core. A SAT
// solver (cadical) gets them as clauses, with one variable for "atom a has the
// sign s". Its proof has a lemma of the core for every clause that it learns.
// Then it tries again without some of them and with others from the pool, and
// keeps what makes the core smaller.
//
// Usage: refine.exe pool core seed rounds cadical
//
// The last argument is the path of cadical. The same arguments and the same
// version of cadical give the same core. The files for cadical have the name of
// the core and another extension.

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <format>
#include <fstream>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#include "algebra.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "line.h"
#include "randutil.h"
#include "signs.h"
#include "solid-type.h"
#include "timer.h"
#include "util.h"

// A relation or leaf, as a line of the core file, and its clauses.
struct Source {
  std::string line;
  std::vector<std::vector<int>> clauses;
};

struct Lemma {
  std::vector<int> literals;
  // Sources, or lemmas counted from the number of the sources.
  std::vector<int> antecedents;
};

struct Proof {
  std::vector<int> sources;
  std::vector<Lemma> lemmas;
  int64_t cost = 0;
  int64_t num_literals = 0, num_hints = 0;
  // What cadical learned, also what the proof doesn't need.
  int num_learned = 0;
};

static int Variable(int atom, int s) { return 3 * atom + s + 1; }

struct Refiner {
  explicit Refiner(const std::string &filename) : type(Read(filename)),
                                                  algebra(type) {
    std::ifstream file(filename);
    std::getline(file, header);
    for (const std::string &text : ReadLines(filename)) {
      const Line line = ParseLine(text);
      Source source{.line = text};
      switch (line.kind) {
      case Line::LEMMA:
        // It finds its own.
        continue;
      case Line::RELATION:
        if (line.relation.schema == Relation::PARALLEL) {
          const auto p = algebra.Parallel(line.relation);
          CHECK(p.has_value()) << text;
          source.clauses = {{Variable(p->first, 0), Variable(p->first, 2),
                             Variable(p->second, 1)}};
          break;
        }
        source.clauses = RelationClauses(algebra.Terms(line.relation));
        break;
      case Line::EXCEPTION:
        CheckException(line.clause, &algebra);
        [[fallthrough]];
      case Line::LEAF: {
        std::vector<int> clause;
        for (const auto &[key, signs] : line.clause) {
          const int a = algebra.AtomIndex(key);
          for (int s = 0; s < 3; s++)
            if ((signs >> s) & 1) clause.push_back(Variable(a, s));
        }
        source.clauses = {clause};
        break;
      }
      case Line::VIEW:
      case Line::SPLIT:
      case Line::PARALLEL:
      case Line::DETERMINANTS:
        LOG(FATAL) << "Not a line of a pool: " << text;
      }
      sources.push_back(source);
    }
  }

  static SolidType Read(const std::string &filename) {
    std::ifstream file(filename);
    std::string word;
    int number, flip;
    CHECK(file >> word >> number >> flip && word == "type") << filename;
    return GetSolidType(number, flip);
  }

  // The minimal sets of facts for which all terms exclude one sign and some
  // term excludes zero. The fact "a doesn't have the sign s" is false if the
  // variable is true.
  static std::vector<std::vector<int>> RelationClauses(
      const std::vector<Term> &terms) {
    std::set<std::vector<int>> clauses;
    for (int direction : {-1, 1}) {
      // All terms are at least zero, if direction is 1.
      std::vector<std::vector<std::vector<int>>> weak, strong;
      for (const Term &t : terms) {
        const int sign = t.sign * direction;
        const auto &[a, b] = t.atoms;
        // The variables of the signs that aren't there.
        auto Neg = [](int x) { return Variable(x, 0); };
        auto Zero = [](int x) { return Variable(x, 1); };
        auto Pos = [](int x) { return Variable(x, 2); };
        std::vector<std::vector<int>> w, s;
        if (a < 0) {
          if (sign > 0) { w = {{}}; s = {{}}; }
        } else if (b < 0) {
          const int out = sign > 0 ? Neg(a) : Pos(a);
          w = {{out}};
          s = {{out, Zero(a)}};
        } else {
          const int bn = sign > 0 ? Neg(b) : Pos(b);
          const int bp = sign > 0 ? Pos(b) : Neg(b);
          w = {{Neg(a), Pos(a)}, {bn, bp}, {Neg(a), bn}, {Pos(a), bp}};
          s = {{Neg(a), Zero(a), bn, Zero(b)}, {Pos(a), Zero(a), bp, Zero(b)}};
        }
        weak.push_back(w);
        strong.push_back(s);
      }
      for (int j = 0; j < (int)terms.size(); j++) {
        std::vector<std::vector<int>> all = {{}};
        for (int i = 0; i < (int)terms.size(); i++) {
          std::vector<std::vector<int>> next;
          for (const std::vector<int> &c : all) {
            for (const std::vector<int> &more : i == j ? strong[i] : weak[i]) {
              std::vector<int> d = c;
              d.insert(d.end(), more.begin(), more.end());
              std::sort(d.begin(), d.end());
              d.erase(std::unique(d.begin(), d.end()), d.end());
              if (!Tautology(d)) next.push_back(d);
            }
          }
          all = next;
        }
        clauses.insert(all.begin(), all.end());
      }
    }
    return {clauses.begin(), clauses.end()};
  }

  // Whether the clause has all three signs of an atom.
  static bool Tautology(const std::vector<int> &sorted) {
    for (int i = 0; i + 2 < (int)sorted.size(); i++)
      if (sorted[i] % 3 == 1 && sorted[i + 2] == sorted[i] + 2) return true;
    return false;
  }

  // Gives up after some conflicts, if there is a limit.
  std::optional<Proof> Solve(const std::vector<int> &use, ArcFour *rc,
                             const std::string &cadical,
                             const std::string &name,
                             std::optional<int> max_conflicts) const {
    struct Clause {
      std::vector<int> literals;
      // -1 if it only says that an atom has one sign.
      int source = -1;
    };
    std::vector<Clause> clauses;
    std::set<int> atoms;
    for (int i : use) {
      for (const std::vector<int> &c : sources[i].clauses) {
        clauses.push_back({c, i});
        for (int v : c) atoms.insert((v - 1) / 3);
      }
    }
    for (int a : atoms) {
      const int n = Variable(a, 0);
      clauses.push_back({{n, n + 1, n + 2}});
      clauses.push_back({{-n, -n - 1}});
      clauses.push_back({{-n, -n - 2}});
      clauses.push_back({{-n - 1, -n - 2}});
      // The checker knows that a square isn't negative.
      const AtomKey &k = algebra.atoms[a];
      if (k.kind == AtomKey::WEDGE && k.v[0] == k.v[2] && k.v[1] == k.v[3])
        clauses.push_back({{-n}});
    }
    Shuffle(rc, &clauses);
    std::vector<int> order(atoms.begin(), atoms.end());
    Shuffle(rc, &order);
    std::map<int, int> number;
    for (int i = 0; i < (int)order.size(); i++) number[order[i]] = i;
    auto Rename = [&](int v) {
        const int a = (std::abs(v) - 1) / 3, s = (std::abs(v) - 1) % 3;
        const int w = Variable(number[a], s);
        return v < 0 ? -w : w;
      };
    std::string cnf = std::format("p cnf {} {}\n", 3 * order.size(),
                                  clauses.size());
    for (const Clause &c : clauses) {
      for (int v : c.literals) cnf += std::to_string(Rename(v)) + " ";
      cnf += "0\n";
    }
    Util::WriteFile(name + ".cnf", cnf);
    const std::string command = std::format(
        "{} -q -n --lrat --no-binary {} {} --seed={} {}.cnf {}.lrat "
        "> /dev/null", cadical, (rc->Byte() & 1) ? "--unsat" : "",
        max_conflicts.has_value() ? std::format("-c {}", *max_conflicts) : "",
        rc->Byte(), name, name);
    const int status = system(command.c_str());
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 20) return std::nullopt;

    // Read the proof.
    struct Step {
      std::vector<int> literals;
      std::vector<int> hints;
    };
    std::vector<Step> steps;
    std::map<int64_t, int> step_number;
    std::ifstream file(name + ".lrat");
    std::string line;
    int empty = -1;
    while (std::getline(file, line)) {
      const char *p = line.c_str();
      auto Next = [&]() {
          char *end;
          const int64_t x = strtoll(p, &end, 10);
          p = end;
          return x;
        };
      const int64_t id = Next();
      while (*p == ' ') p++;
      if (*p == 'd') continue;
      Step step;
      for (int64_t x = Next(); x != 0; x = Next()) step.literals.push_back(x);
      for (int64_t x = Next(); x != 0; x = Next()) {
        // Clauses of the input have negative numbers here.
        step.hints.push_back(x <= (int64_t)clauses.size() ? -(int)x :
                             step_number.at(x));
      }
      step_number[id] = steps.size();
      steps.push_back(step);
      if (step.literals.empty()) { empty = steps.size() - 1; break; }
    }
    CHECK(empty >= 0);
    std::vector<uint8_t> needed(steps.size(), 0);
    needed[empty] = 1;
    for (int i = empty; i >= 0; i--)
      if (needed[i])
        for (int h : steps[i].hints)
          if (h >= 0) needed[h] = 1;

    Proof proof;
    std::map<int, int> source_index;
    std::vector<int> lemma_index(steps.size(), -1);
    std::vector<Lemma> lemmas;
    for (int i = 0; i <= empty; i++) {
      if (!needed[i]) continue;
      Lemma lemma;
      std::set<int> literals;
      for (int v : steps[i].literals) {
        const int a = order[(std::abs(v) - 1) / 3], s = (std::abs(v) - 1) % 3;
        for (int r = 0; r < 3; r++)
          if ((v > 0) == (r == s)) literals.insert(Variable(a, r));
      }
      lemma.literals.assign(literals.begin(), literals.end());
      std::set<int> antecedents;
      for (int h : steps[i].hints) {
        if (h >= 0) {
          if (lemma_index[h] >= 0)
            antecedents.insert((int)sources.size() + lemma_index[h]);
        } else if (clauses[-h - 1].source >= 0) {
          antecedents.insert(clauses[-h - 1].source);
        }
      }
      // What follows from the signs alone isn't a lemma.
      if (antecedents.empty()) continue;
      lemma.antecedents.assign(antecedents.begin(), antecedents.end());
      lemma_index[i] = lemmas.size();
      lemmas.push_back(lemma);
    }
    proof.lemmas = lemmas;
    proof.num_learned = steps.size();
    std::set<int> used;
    for (const Lemma &l : proof.lemmas) {
      std::set<int> atoms;
      for (int v : l.literals) atoms.insert((v - 1) / 3);
      proof.num_literals += atoms.size();
      proof.num_hints += l.antecedents.size();
      for (int a : l.antecedents)
        if (a < (int)sources.size()) used.insert(a);
    }
    proof.sources.assign(used.begin(), used.end());
    proof.cost = proof.num_literals + proof.num_hints;
    // The checker needs about as much time for a relation as for 5 steps of a
    // lemma, and for a leaf as for 25.
    for (int i : proof.sources)
      proof.cost += sources[i].line[0] == 'r' ? 5 : 25;
    return proof;
  }

  std::string Text(const Proof &proof) const {
    std::string out = header + "\n";
    std::map<int, int> index;
    for (int i : proof.sources) {
      index.emplace(i, (int)index.size());
      out += sources[i].line + "\n";
    }
    for (int i = 0; i < (int)proof.lemmas.size(); i++) {
      const Lemma &lemma = proof.lemmas[i];
      index.emplace((int)sources.size() + i, (int)index.size());
      std::map<int, int> clause;
      for (int v : lemma.literals) clause[(v - 1) / 3] |= 1 << ((v - 1) % 3);
      KeyClause keys;
      for (const auto &[a, signs] : clause)
        keys.emplace_back(algebra.atoms[a], signs);
      out += "x " + ClauseText(keys);
      out += std::format("  {}", lemma.antecedents.size());
      for (int a : lemma.antecedents) out += std::format(" {}", index.at(a));
      out += "\n";
    }
    return out;
  }

  const SolidType type;
  Algebra algebra;
  std::string header;
  std::vector<Source> sources;
};

int main(int argc, char **argv) {
  CHECK(argc == 6 || argc == 7) <<
    "./refine.exe pool core seed rounds cadical [limit]";
  // If cadical has to learn many more clauses than for the best proof, then its
  // proof usually isn't shorter. This is the most that it may learn, in percent
  // of those for the best proof. Large cores need it.
  std::optional<int> limit;
  if (argc == 7) limit = atoi(argv[6]);
  const std::string filename = argv[2];
  const std::string name = filename.substr(0, filename.rfind('.'));
  Refiner refiner(argv[1]);
  ArcFour rc(argv[3]);
  std::vector<int> pool;
  for (int i = 0; i < (int)refiner.sources.size(); i++) pool.push_back(i);
  Print("{} relations and leaves\n", pool.size());
  Print("The version of cadical is ");
  fflush(stdout);
  CHECK(system(std::format("{} --version", argv[5]).c_str()) == 0) << argv[5];
  Timer timer;
  Timer print_timer;
  // The proof from which the next one starts, and the best.
  std::optional<Proof> current;
  std::optional<Proof> best;
  auto Status = [&](int round) {
      int relations = 0;
      for (int s : best->sources)
        relations += refiner.sources[s].line[0] == 'r';
      Print("{:.0f} s, round {}: {} relations, {} leaves and exceptions, {} "
            "lemmas with {} literals and {} hints. Cost {}\n", timer.Seconds(),
            round, relations, best->sources.size() - relations,
            best->lemmas.size(), best->num_literals, best->num_hints,
            best->cost);
      fflush(stdout);
      Util::WriteFile(filename, refiner.Text(*best));
    };
  const int rounds = atoi(argv[4]);
  for (int i = 0; i < rounds; i++) {
    std::vector<int> some = pool;
    if (current.has_value()) {
      some = current->sources;
      // Leave out some, preferably those that the proof seldom uses.
      const double drop = RandTo(&rc, 4) == 0 ? 0.0 : 0.1 * RandDouble(&rc);
      std::map<int, int> uses;
      for (const Lemma &l : current->lemmas)
        for (int x : l.antecedents) uses[x]++;
      std::erase_if(some, [&](int x) {
          return RandDouble(&rc) * uses[x] < drop;
        });
      const uint64_t add = 1 << RandTo(&rc, 8);
      for (int s : pool)
        if (RandTo(&rc, 1000) < add) some.push_back(s);
      std::sort(some.begin(), some.end());
      some.erase(std::unique(some.begin(), some.end()), some.end());
    }
    std::optional<int> max_conflicts;
    if (best.has_value() && limit.has_value())
      max_conflicts = best->num_learned * *limit / 100;
    std::optional<Proof> proof =
      refiner.Solve(some, &rc, argv[5], name, max_conflicts);
    CHECK(proof.has_value() || current.has_value()) << "There is no proof";
    if (!proof.has_value()) continue;
    if (!best.has_value() || proof->cost < best->cost) {
      best = proof;
      if (i == 0 || print_timer.Seconds() > 10.0) {
        Status(i);
        print_timer.Reset();
      }
    }
    // Slightly worse is good enough to go on from there, but less and less so.
    const double slack = 0.02 * (1.0 - (double)i / rounds);
    if (!current.has_value() || proof->cost <= current->cost ||
        (proof->cost < best->cost * (1.0 + slack) && RandTo(&rc, 4) == 0))
      current = std::move(proof);
  }
  CHECK(best.has_value());
  Status(rounds);
  // The theorem gets stronger without an exception, but its proof by hand
  // changes, too.
  for (int i : pool)
    if (refiner.sources[i].line[0] == 'c' &&
        !std::ranges::count(best->sources, i))
      Print("Not needed: {}\n", refiner.sources[i].line);
  return 0;
}
