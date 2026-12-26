// The search for the whole certificate, in parallel, with a journal.
//
// The upper part of each tree is split along the widest axis. The boxes at its
// end are the tasks. A task needs only one thread, and memory for its own
// boxes. The results are written to the journal, so that a search can be
// stopped and continued.

#ifndef _COMPACT_TREE_SEARCH_H
#define _COMPACT_TREE_SEARCH_H

#include <cstdint>
#include <string>
#include <vector>

#include "certificate.h"
#include "rollout.h"
#include "solid.h"
#include "stats.h"

struct SearchOptions {
  RolloutOptions rollout;
  // The depth of the tasks.
  int task_depth = 6;
  int threads = 8;
  // If this isn't empty, tasks in this file aren't done again, and new ones
  // are added. The other options must be the same.
  std::string journal;
  // If positive, do only so many random tasks, to estimate the rest. There is
  // no certificate then.
  int sample = 0;
  uint64_t seed = 1;
  // If this isn't -1, only this chart.
  int only_view_chart = -1;
  int only_rotation_chart = -1;
};

struct SearchResult {
  // For each root box. Empty for a sample.
  std::vector<RootTree> roots;
  CertificateStats stats;
  int64_t num_tasks = 0;
  int64_t num_done = 0;
  // Tasks that used up their budget (of those that weren't in the journal).
  int64_t out_of_budget = 0;
  // The reasons for the open boxes of the same tasks.
  OpenBoxes open;
  // The digits for each task that was done, for the error of an estimate.
  std::vector<int64_t> task_digits;
};

SearchResult Search(const Solid &solid, const SearchOptions &options);

#endif
