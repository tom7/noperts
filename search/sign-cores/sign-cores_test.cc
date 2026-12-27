#include <algorithm>
#include <cmath>
#include <cstdio>
#include <string>
#include <utility>
#include <vector>

#include "algebra.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "line.h"
#include "menu.h"
#include "random-solid.h"
#include "signs.h"
#include "solid-type.h"
#include "solver.h"

static double SignOf(double x) { return x < 0.0 ? -1.0 : x > 0.0 ? 1.0 : 0.0; }

// The atoms that the quantities stand for have the right signs.
static void TestQuantities(int number, ArcFour *rc) {
  const SolidType type = GetSolidType(number, false);
  Algebra algebra(type);
  std::vector<int> basis;
  for (int e = 0; e < NUM_EDGES; e++) basis.push_back(e);
  for (int t = 0; t < type.NumFaces(); t++) basis.push_back(NORMAL + t);

  auto Check = [&](const Solid &solid, const AtomKey &key, const Quantity &q) {
      const double value = solid.Value(key);
      if (q.sign == 0) {
        CHECK(std::abs(value) < 1e-11) << value;
        return;
      }
      const double atom =
        q.atom < 0 ? 1.0 : solid.Value(algebra.atoms[q.atom]);
      if (std::abs(value) < 1e-11) return;
      CHECK(SignOf(value) == q.sign * SignOf(atom)) << number << " " <<
        value << " " << atom << " " << key.v[0] << " " << key.v[1] << " " <<
        key.v[2] << " " << key.v[3];
    };

  for (int round = 0; round < 3; round++) {
    const Solid solid = RandomSolid(type, rc);
    for (int a : basis) {
      for (int b : basis) {
        Check(solid, {.kind = AtomKey::DOT, .v = {a, b}}, algebra.Dot(a, b));
        for (int c : basis) {
          Check(solid, {.kind = AtomKey::DET, .v = {a, b, c}},
                algebra.Det(a, b, c));
          for (int d : basis)
            if (a != b && c != d)
              Check(solid, {.kind = AtomKey::WEDGE, .v = {a, b, c, d}},
                    algebra.Wedge(a, b, c, d));
        }
      }
    }
  }
  Print("Type {}: {} atoms OK\n", number, algebra.atoms.size());
}

// The terms of a relation can cancel.
static void TestRelations(int number, ArcFour *rc) {
  const SolidType type = GetSolidType(number, false);
  Algebra algebra(type);
  const std::vector<Relation> relations =
    AllRelations(type, AllViews(type));
  std::vector<std::vector<Term>> terms;
  for (const Relation &r : relations) terms.push_back(algebra.Terms(r));
  for (int round = 0; round < 10; round++) {
    const Solid solid = RandomSolid(type, rc);
    std::vector<double> values;
    for (const AtomKey &k : algebra.atoms) values.push_back(solid.Value(k));
    for (int i = 0; i < (int)relations.size(); i++) {
      bool positive = false;
      bool negative = false;
      bool unclear = false;
      for (const Term &t : terms[i]) {
        double v = t.sign;
        for (int a : t.atoms)
          if (a >= 0) v *= values[a];
        if (std::abs(v) < 1e-11) unclear = true;
        else if (v > 0) positive = true;
        else negative = true;
      }
      CHECK(unclear || positive == negative) << number << " " <<
        RelationString(relations[i]);
    }
  }
  Print("Type {}: {} relations, {} atoms OK\n", number, relations.size(),
        algebra.atoms.size());
}

// Whether a sum of three atoms can be zero, if exceptions with one literal say
// that some of its terms are positive.
static void TestExceptions() {
  const SolidType type = GetSolidType(20, false);
  // A sum around a triangle, where the type forces no sign.
  auto Free = [&](const Relation &r) {
      Algebra algebra(type);
      const std::vector<Term> terms = algebra.Terms(r);
      for (const Term &t : terms)
        if (t.atoms[0] < 0 || t.atoms[1] >= 0 ||
            algebra.impossible[t.atoms[0]] != 0) return false;
      return r.schema == Relation::TRIANGLE && terms.size() == 3;
    };
  const std::vector<Relation> menu = AllRelations(type, AllViews(type));
  const auto it = std::ranges::find_if(menu, Free);
  CHECK(it != menu.end());

  for (int num_positive : {0, 1, 2, 3}) {
    Solver solver(type, {}, 1);
    solver.AddRelations({*it});
    solver.UseRelation(0);
    const std::vector<Term> terms = solver.algebra.Terms(*it);
    for (int i = 0; i < num_positive; i++) {
      const KeyClause clause = {{solver.algebra.atoms[terms[i].atoms[0]],
                                 terms[i].sign > 0 ? POS : NEG}};
      const Line line = ParseLine("c " + ClauseText(clause));
      CHECK(line.kind == Line::EXCEPTION && line.clause == clause);
      std::vector<Literal> literals;
      for (const auto &[key, signs] : line.clause)
        literals.push_back({solver.algebra.AtomIndex(key), signs});
      solver.AddClause(literals);
    }
    const Solver::Result expected =
      num_positive == 3 ? Solver::Result::UNSAT : Solver::Result::SAT;
    CHECK(solver.Solve(1000) == expected) << num_positive;
  }
  Print("Exceptions OK\n");
}

int main(int argc, char **argv) {
  ArcFour rc("sign-cores");
  for (int number : {2, 8, 9, 16, 18, 20, 21, 24, 29}) {
    TestQuantities(number, &rc);
    TestRelations(number, &rc);
  }
  TestExceptions();
  Print("OK\n");
  return 0;
}
