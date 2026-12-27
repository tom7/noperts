// The lines of the files with hints, pools and cores:
//
//   r schema kind f0 f1 v0 v1 v2 v3        a relation
//   l a b face turn tilt edge corner C     a leaf
//   c C                                    an exception
//   x C n i1 .. in                         a lemma, and the lines that show it
//   view a b, split a b                    a direction to look along
//   parallel a b                           vectors that may be parallel
//   determinants                           relations between the determinants
//                                          of three edges
//
// C is a clause: the number of its literals, and for each one the kind of the
// atom, its four vectors, and the set of signs. An exception can have any
// number of literals. That a square isn't negative has no line, since the
// algebra knows it.

#ifndef _SIGN_CORES_LINE_H
#define _SIGN_CORES_LINE_H

#include <string>
#include <utility>
#include <vector>

#include "algebra.h"
#include "menu.h"
#include "solver.h"

using KeyClause = std::vector<std::pair<AtomKey, int>>;

struct Line {
  enum Kind { RELATION, LEAF, EXCEPTION, LEMMA, VIEW, SPLIT, PARALLEL,
              DETERMINANTS };
  Kind kind = RELATION;
  Relation relation;
  Leaf leaf;
  // For a leaf, an exception and a lemma.
  KeyClause clause;
  // For a lemma: numbers of earlier lines.
  std::vector<int> antecedents;
  // For VIEW, SPLIT and PARALLEL.
  int a = 0, b = 0;
};

// Aborts if there is anything in the line that it doesn't understand.
Line ParseLine(const std::string &line);
// All lines of a file that aren't empty, without the first one if it says the
// type.
std::vector<std::string> ReadLines(const std::string &filename);

std::string ClauseText(const KeyClause &clause);

// Aborts if the type alone forces one of the signs, for example if the clause
// says that a square isn't negative. Then there is no such exception.
void CheckException(const KeyClause &clause, Algebra *algebra);

#endif
