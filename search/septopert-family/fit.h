// Finds the linear map of a rule.

#ifndef _NOPERT_FIT_H
#define _NOPERT_FIT_H

#include <optional>
#include <vector>

#include "family.h"
#include "motion-lp.h"
#include "rule.h"

namespace family {

struct FittedRule {
  Rule rule;
  RuleTest test;
};

// A rule for this view that serves all rays, with as few digits as possible.
std::optional<FittedRule> FitRule(const Solids &solids, const View &view,
                                  const Contacts &contacts,
                                  const std::vector<Ray> &rays);

}  // namespace family

#endif
