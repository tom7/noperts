// Finds a witness for a box of a chart (see chart.h), with small integers.
//
// A linear program finds the witness with the largest margin. Many of the
// Bernstein coefficients of low order are 0 for every witness that is correct,
// so rounding alone would break them. The dual solution shows which ones they
// are; these equations are solved exactly over the rationals, and only the free
// part of the solution is rounded. Whether the result is correct is decided
// with rationals; the linear program only makes proposals.

#ifndef _COMPACT_CHART_LEAF_H
#define _COMPACT_CHART_LEAF_H

#include <cstdint>
#include <optional>
#include <vector>

#include "chart-certificate.h"
#include "chart-poly.h"
#include "chart.h"
#include "max-margin.h"

// The number of characters that the contacts and multipliers would take in a
// term of Lean; the measure for the size of a witness. Only the multipliers
// that the chart has are counted.
int WitnessCost(const Chart &chart, const ChartWitness &witness);

class ChartLeafSearch {
 public:
  // The chart must outlive the object. With `strict`, the witnesses also
  // exclude fits with contact.
  ChartLeafSearch(const Chart &chart, bool strict);

  struct Result {
    // The margin of the linear program. If it isn't positive, there is no
    // witness. Useful to compare boxes.
    double margin = 0.0;
    std::optional<ChartWitness> witness;
  };

  // Tries to close the box.
  Result Close(const ChartBox &box);

  // A smaller witness for the same box: starts with some sets of contacts, and
  // drops contacts as long as the witness gets smaller.
  ChartWitness Shorten(const ChartBox &box, const ChartWitness &witness);

  int64_t NumPrograms() const { return num_programs; }

 private:
  // Some of the forces of the chart, as indices.
  using Subset = std::vector<int>;

  // The multipliers of the chart, and that of |u|^2 if it is strict.
  int NumMultipliers() const { return (int)subtracted.size(); }

  std::vector<double> Norm(const ChartBox &box, const Subset &subset) const;
  // The vectors of all forces of the subset, then the multipliers.
  bool SolveFloat(const ChartBox &box, const Subset &subset,
                  MarginSolution *solution);
  // Leaves out the parts of the solution that are 0, unless keep_all is true.
  std::optional<ChartWitness> Round(const ChartBox &box, const Subset &subset,
                                    const MarginSolution &solution,
                                    bool keep_all);
  Result CloseWith(const ChartBox &box, const Subset &subset);

  const Chart &chart;
  const bool strict = false;
  // The polynomials -g, and -|u|^2.
  std::vector<Poly> subtracted;
  MaxMargin solver;
  int64_t num_programs = 0;
};

// The exact test of a leaf, from the definition of the chart. (It is separate
// from the search, which does the same test with its own tables.)
bool TestChartLeaf(const Chart &chart, const ChartBox &box,
                   const ChartWitness &witness, bool strict);

#endif
