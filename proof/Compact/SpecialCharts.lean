module

public import Compact.LocalPack
public import Compact.LocalSpec
public import Compact.Region

@[expose] public section

/-!
# The charts for special views

For each special view there is a neighbourhood (a `Region`), the data of its charts (a `Spec`), and the list of the tests that its proof needs. `SpecialViews.lean` proves that
the region is correct if the tests succeed. All this is for any solid with the permutations of the coordinates as symmetries; which of the regions a solid needs, depends on the solid.

* M: the view `(1, 0, -1)`, normal to a mirror.
* A: the view `(1, 1, 1)`, the axis.
* U: the view `(1, 0, 0)`, and the arc from it to `(1, 0, -3/8)`.
* P: a strip next to the curve through `(2, 1, 0)` and `(1, 3, 5)`.
* Any other view with rational coordinates (`pointRegion`), if the solid has only finitely many contacts there that matter.
-/

namespace Compact.Local

/-- `|w i| ≤ 1 / k`, as in `Region.rot`. -/
def spin (k : ℕ) : List (ℤ × ℤ × ℤ × ℤ) := [(k, 0, 0, 1), (0, k, 0, 1), (0, 0, k, 1)]

/-! ### M -/

/-- `|p| ≤ 1/4`, `|q + 1| ≤ 1/4`; `|w₁|`, `|w₀ + w₂|/2`, `|w₀ - w₂|/2 ≤ 1/8`. -/
def regionM : Region := ⟨[(1, 4, 0), (1, -4, 0), (5, 0, 4), (-3, 0, -4)], [(0, 8, 0, 1), (4, 0, 4, 1), (4, 0, -4, 1)]⟩

def specM (P : Solid) : Spec where
  P := P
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
  mir := some (-1, 0, 1)

/-- The tests for M. -/
structure TestsM (P : Solid) : Prop where
  c1 : Oks (specM P).pt1 ⟨0, -16, -16, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c20 : Oks ((specM P).pt2 0) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c21 : Oks ((specM P).pt2 1) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c22 : Oks ((specM P).pt2 2) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces

/-! ### A -/

/-- With `α = (1 + p + q)/3`: `|(1 - p)/2| ≤ α/16`, `|(1 + p - 2 q)/6| ≤ α/16`; `|w₀ - w₁|/2`, `|w₀ + w₁ - 2 w₂|/6`, `|w₀ + w₁ + w₂|/3 ≤ 1/16`. -/
def regionA : Region := ⟨[(-23, 25, 1), (25, -23, 1), (-7, -7, 17), (9, 9, -15)], [(8, -8, 0, 1), (8, 8, -16, 3), (16, 16, 16, 3)]⟩

/-- The first wedge at the axis: `p` and `q` with `E₁ = (1, 1, -2)`, `E₂ = (2, 0, -2)`. -/
def specA1 (P : Solid) : Spec where
  P := P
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
  mir := none

/-- The second wedge: `E₁ = (2, 0, -2)`, `E₂ = (3/2, -3/4, -3/4)`. The view is multiplied by 4. -/
def specA2 (P : Solid) : Spec where
  P := P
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
  mir := none

/-- The tests for A. -/
structure TestsA (P : Solid) : Prop where
  c1 : Oks (specA1 P).pt1 ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c1_20 : Oks ((specA1 P).pt2 0) ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c1_22 : Oks ((specA1 P).pt2 2) ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c2 : Oks (specA2 P).pt1 ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c2_20 : Oks ((specA2 P).pt2 0) ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c2_22 : Oks ((specA2 P).pt2 2) ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces

/-! ### U and the arc -/

/-- `|p| ≤ 1/8`, `-3/8 ≤ q ≤ 1/8`, `|w i| ≤ 1/16`. -/
def regionU : Region := ⟨[(1, 8, 0), (1, -8, 0), (3, 0, 8), (1, 0, -8)], spin 16⟩

def specU (P : Solid) : Spec where
  P := P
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
  mir := none

/-- The arc from `(1, 0, 0)` to `(1, 0, -3/8)`. -/
def specR (P : Solid) : Spec where
  P := P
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
  mir := none

/-- The tests for U and the arc. Near `(1, 0, 0)`, the charts of the arc are needed only for one face of the rotations. -/
structure TestsU (P : Solid) : Prop where
  arc1 : Oks (specR P).cv1 ⟨0, 1, -16, -16, -16⟩ ⟨1, 3, 16, 16, 16⟩ faces
  arc20 : Oks ((specR P).cv2 0) ⟨0, 1, 0, -16, -16⟩ ⟨1, 3, 16, 16, 16⟩ faces
  arc21 : Oks ((specR P).cv2 1) ⟨0, 1, 0, -16, -16⟩ ⟨1, 3, 16, 16, 16⟩ faces
  corner1 : Oks (specR P).cv1 ⟨0, 0, -16, -16, -16⟩ ⟨1, 1, 16, 16, 16⟩ [5]
  corner20 : Oks ((specR P).cv2 0) ⟨0, 0, 0, -16, -16⟩ ⟨1, 1, 16, 16, 16⟩ [5]
  corner21 : Oks ((specR P).cv2 1) ⟨0, 0, 0, -16, -16⟩ ⟨1, 1, 16, 16, 16⟩ [5]
  c1 : Oks (specU P).pt1 ⟨0, -16, -16, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c20 : Oks ((specU P).pt2 0) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c23 : Oks ((specU P).pt2 3) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ [0, 1, 2, 4, 5]

/-! ### P -/

/-- With `α = (2 + p)/5`: `-1/32 ≤ (-1 + 2 p + 5 q)/(30 α) ≤ 1/8`, `|(1 - 2 p + q)/(6 α)| ≤ 1/16`; `|w i| ≤ 1/16`. -/
def regionP : Region := ⟨[(-10, 35, 80), (10, -5, -20), (-34, 83, -40), (46, -77, 40)], spin 16⟩

def specP (P : Solid) : Spec where
  P := P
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
  mir := none

/-- The tests for P. -/
structure TestsP (P : Solid) : Prop where
  c1 : Oks (specP P).cv1 ⟨0, -8, -16, -16, -16⟩ ⟨4, 32, 16, 16, 16⟩ faces
  c20 : Oks ((specP P).cv2 0) ⟨0, -8, 0, -16, -16⟩ ⟨4, 32, 16, 16, 16⟩ faces
  c21 : Oks ((specP P).cv2 1) ⟨0, -8, 0, -16, -16⟩ ⟨4, 32, 16, 16, 16⟩ faces

/-! ### Other views -/

/-- `|p - e₁/e₀| ≤ 1/k`, `|q - e₂/e₀| ≤ 1/k`, `|w i| ≤ 1/(2 k)`. -/
def pointRegion (e₀ e₁ e₂ : ℤ) (k : ℕ) : Region :=
  ⟨[(e₀ + k * e₁, -(k * e₀), 0), (e₀ - k * e₁, k * e₀, 0), (e₀ - k * e₂, 0, k * e₀), (e₀ + k * e₂, 0, -(k * e₀))], spin (2 * k)⟩

/-- The view `(e₀, e₁, e₂)`. -/
def pointSpec (P : Solid) (e₀ e₁ e₂ : ℤ) (k : ℕ) : Spec where
  P := P
  e := ⟨e₀, e₁, e₂⟩
  B1 := ⟨0, e₀, 0⟩
  B2 := ⟨0, 0, e₀⟩
  W0 := ⟨1, 0, 0⟩
  W1 := ⟨0, 1, 0⟩
  W2 := ⟨0, 0, 1⟩
  k := 0
  l := 1
  q := 2
  E := 1
  cham := []
  den := ⟨k, 16, 16, 16, 16⟩
  mir := none

/-- The tests for a point chart without a chamber. -/
structure TestsPoint (S : Spec) : Prop where
  c1 : Oks S.pt1 ⟨0, -16, -16, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c20 : Oks (S.pt2 0) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c21 : Oks (S.pt2 1) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c22 : Oks (S.pt2 2) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c23 : Oks (S.pt2 3) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces

end Compact.Local

end
