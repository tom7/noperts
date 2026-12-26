module

public import Compact.LocalSpec
public import CompactSeptopert.Septopert

@[expose] public section

/-!
# The charts of the Septopert

The charts for the five neighbourhoods of `Nbhd.lean`; the forms of a chart are in `LocalSpec.lean`.
-/

namespace CompactSeptopert.Local

open Compact Compact.Local

def specM : Spec where
  P := septopert
  e := ⟨1, 0, -1⟩
  B1 := ⟨0, 1, 0⟩
  B2 := ⟨0, 0, 1⟩
  W0 := ⟨0, 1, 0⟩
  W1 := ⟨1, 0, 1⟩
  W2 := ⟨1, 0, -1⟩
  k := 1
  l := 4
  q := 2
  E := 1
  cham := [(0, 1)]
  den := ⟨4, 16, 16, 16, 16⟩
  mir := true

/-- The first wedge at the axis: `p` and `q` with `E₁ = (1, 1, -2)`, `E₂ = (2, 0, -2)`. -/
def specA1 : Spec where
  P := septopert
  e := ⟨1, 1, 1⟩
  B1 := ⟨1, 1, -2⟩
  B2 := ⟨2, 0, -2⟩
  W0 := ⟨1, -1, 0⟩
  W1 := ⟨1, 1, -2⟩
  W2 := ⟨1, 1, 1⟩
  k := 0
  l := 1
  q := 1
  E := 1
  cham := []
  den := ⟨16, 16, 16, 16, 16⟩
  mir := false

/-- The second wedge: `E₁ = (2, 0, -2)`, `E₂ = (3/2, -3/4, -3/4)`. The view is multiplied by 4. -/
def specA2 : Spec where
  P := septopert
  e := ⟨4, 4, 4⟩
  B1 := ⟨8, 0, -8⟩
  B2 := ⟨6, -3, -3⟩
  W0 := ⟨1, -1, 0⟩
  W1 := ⟨1, 1, -2⟩
  W2 := ⟨1, 1, 1⟩
  k := 0
  l := 1
  q := 1
  E := 1
  cham := []
  den := ⟨16, 16, 16, 16, 16⟩
  mir := false

def specU : Spec where
  P := septopert
  e := ⟨1, 0, 0⟩
  B1 := ⟨0, 1, 0⟩
  B2 := ⟨0, 0, 1⟩
  W0 := ⟨0, 1, 0⟩
  W1 := ⟨0, 0, 1⟩
  W2 := ⟨1, 0, 0⟩
  k := 1
  l := 8
  q := 2
  E := 1
  cham := [(1, -1)]
  den := ⟨8, 16, 16, 16, 16⟩
  mir := false

/-- The arc from `(1, 0, 0)` to `(1, 0, -3/8)`. -/
def specR : Spec where
  P := septopert
  e := ⟨1, 0, 0⟩
  B1 := ⟨0, 1, 0⟩
  B2 := ⟨0, 0, -1⟩
  W0 := ⟨1, 0, 0⟩
  W1 := ⟨0, 1, 0⟩
  W2 := ⟨0, 0, 1⟩
  k := 0
  l := 1
  q := 2
  E := 1
  cham := [(1, 1)]
  den := ⟨8, 8, 16, 16, 16⟩
  mir := false

def specP : Spec where
  P := septopert
  e := ⟨2, 1, 0⟩
  B1 := ⟨1, -2, 1⟩
  B2 := ⟨-1, 2, 5⟩
  W0 := ⟨1, 0, 0⟩
  W1 := ⟨0, 1, 0⟩
  W2 := ⟨0, 0, 1⟩
  k := 0
  l := 1
  q := 1
  E := 1
  cham := []
  den := ⟨64, 256, 16, 16, 16⟩
  mir := false

def specG : Spec where
  P := septopert
  e := ⟨11, 4, -3⟩
  B1 := ⟨0, 11, 0⟩
  B2 := ⟨0, 0, 11⟩
  W0 := ⟨1, 0, 0⟩
  W1 := ⟨0, 1, 0⟩
  W2 := ⟨0, 0, 1⟩
  k := 0
  l := 1
  q := 2
  E := 1
  cham := []
  den := ⟨16, 16, 16, 16, 16⟩
  mir := false

end CompactSeptopert.Local

end
