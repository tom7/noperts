module

import Duopyramid.DuopyramidStatic
import Duopyramid.cover.Cover00

open TriangularDuopyramid.Packed

set_option maxRecDepth 4096

-- A real code from the head (1,1,1) and a legal tree witness.
private def sample := box 37945114624
private def cone := change (path .xyz) sample
private def w : Tree := .witness 0x80808180818182

example : w.test cone = true := by decide +kernel
example : (Tree.branch .ab 0 1 w w).test cone = false := by decide +kernel
example : (Tree.branch .ab 1 1 w w).test cone = true := by decide +kernel
example : (Tree.branch .ab 1 1 w (.witness 0)).test cone = false := by decide +kernel
example : Static.test 28147187712 0x80808080 = false := by decide +kernel

-- Losing one tree from a batch cannot preserve the exact list check.
example : (Enum.suffixes 0 4161 == Cover00.codes.tail) = false := by
  rw [eq_of_beq Cover00.complete]
  decide +kernel
