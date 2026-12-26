// Writes a certificate as a Lean module.

#ifndef _NOPERT_LEAN_MODULE_H
#define _NOPERT_LEAN_MODULE_H

#include <string>

#include "decompose.h"

namespace family {

// The file SeptopertFamilyWithin/Box<index>.lean: a theorem for every group of
// orthants, and the theorem box<index>_ok for all of them.
std::string LeanModule(const Certificate &certificate, int index);

}  // namespace family

#endif
