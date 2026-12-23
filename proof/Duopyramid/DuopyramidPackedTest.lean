module

import Duopyramid.DuopyramidChunk

open TriangularDuopyramid.Packed

set_option maxRecDepth 4096

-- With radix 16, a negative low coefficient borrowed from the next lane.
example : check 3 ⟨16-1,2⟩ = false := by decide +kernel
example : check 3 ⟨16+1,2⟩ = true := by decide +kernel
example : check 3 ⟨-1,1⟩ = false := by decide +kernel
-- Guard the top lane, and reject a bound that could allow a carry.
example : check 3 ⟨16^168-16^167,2⟩ = false := by decide +kernel
example : check 3 ⟨7*16^168,7⟩ = true := by decide +kernel
example : check 3 ⟨16,16⟩ = false := by decide +kernel
example : chunk 95 0 1 = false := by decide +kernel
example : chunk 95 1 0 = false := by decide +kernel

-- A constant view along e₁, t = 1, with a single transverse contrast.
private def one : Linear := ⟨1,0,0,0⟩
private def zero : Linear := ⟨0,0,0,0⟩
private def emptyAxis : Axis := ⟨zero,zero,zero,zero⟩
private def sample (k : ℤ) : Input :=
  ⟨one,⟨one,zero,zero,zero⟩,
    ⟨⟨zero,⟨k,0,0,0⟩,zero,zero⟩,emptyAxis,emptyAxis,emptyAxis⟩⟩
private def witness : Witness := ⟨2,1,1,⟨0,1,0,0⟩⟩

example : verify 63 (sample 2) witness = true := by decide +kernel
example : verify 63 (sample 3) witness = false := by decide +kernel
example : verify 63 (sample 2) {witness with z := ⟨0,0,0,0⟩} = false := by decide +kernel
