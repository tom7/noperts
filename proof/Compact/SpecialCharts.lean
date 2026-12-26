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
* Any other view (`Point`) or line of views (`Curve`), if the solid has only finitely many contacts there that matter.
-/

namespace Compact.Local

/-- `|w i| ≤ 1 / k`, as in `Region.rot`. -/
def spin (k : ℕ) : List (ℤ × ℤ × ℤ × ℤ) := [(k, 0, 0, 1), (0, k, 0, 1), (0, 0, k, 1)]

/-! ### M -/

/-- `|p| ≤ 1/4`, `|q + 1| ≤ 1/4`; `|w₁|`, `|w₀ + w₂|/2`, `|w₀ - w₂|/2 ≤ 1/8`. -/
def regionM : Region := ⟨[(1, 4, 0), (1, -4, 0), (5, 0, 4), (-3, 0, -4)], [(0, 8, 0, 1), (4, 0, 4, 1), (4, 0, -4, 1)], []⟩

/-- The data of the charts for M. -/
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
def regionA : Region := ⟨[(-23, 25, 1), (25, -23, 1), (-7, -7, 17), (9, 9, -15)], [(8, -8, 0, 1), (8, 8, -16, 3), (16, 16, 16, 3)], []⟩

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
  a1 : Oks (specA1 P).pt1 ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  a20 : Oks ((specA1 P).pt2 0) ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  a22 : Oks ((specA1 P).pt2 2) ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  b1 : Oks (specA2 P).pt1 ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  b20 : Oks ((specA2 P).pt2 0) ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  b22 : Oks ((specA2 P).pt2 2) ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces

/-! ### U and the arc -/

/-- `|p| ≤ 1/8`, `-3/8 ≤ q ≤ 1/8`, `|w i| ≤ 1/16`. -/
def regionU : Region := ⟨[(1, 8, 0), (1, -8, 0), (3, 0, 8), (1, 0, -8)], spin 16, []⟩

/-- The part of it with `|q| ≤ 1/8`. A solid without the arc needs only this. -/
def regionCorner : Region := ⟨[(1, 8, 0), (1, -8, 0), (1, 0, 8), (1, 0, -8)], spin 16, []⟩

/-- The data of the charts for the corner. -/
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

/-- The tests for the corner. The charts of the arc are needed only for one face of the rotations. -/
structure TestsCorner (P : Solid) : Prop where
  corner1 : Oks (specR P).cv1 ⟨0, 0, -16, -16, -16⟩ ⟨1, 1, 16, 16, 16⟩ [5]
  corner20 : Oks ((specR P).cv2 0) ⟨0, 0, 0, -16, -16⟩ ⟨1, 1, 16, 16, 16⟩ [5]
  corner21 : Oks ((specR P).cv2 1) ⟨0, 0, 0, -16, -16⟩ ⟨1, 1, 16, 16, 16⟩ [5]
  c1 : Oks (specU P).pt1 ⟨0, -16, -16, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c20 : Oks ((specU P).pt2 0) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c23 : Oks ((specU P).pt2 3) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ [0, 1, 2, 4, 5]

/-- The tests for U: the corner and the arc. -/
structure TestsU (P : Solid) : Prop extends TestsCorner P where
  arc1 : Oks (specR P).cv1 ⟨0, 1, -16, -16, -16⟩ ⟨1, 3, 16, 16, 16⟩ faces
  arc20 : Oks ((specR P).cv2 0) ⟨0, 1, 0, -16, -16⟩ ⟨1, 3, 16, 16, 16⟩ faces
  arc21 : Oks ((specR P).cv2 1) ⟨0, 1, 0, -16, -16⟩ ⟨1, 3, 16, 16, 16⟩ faces

/-! ### Other views

Here the rotation has the usual coordinates, and the region is computed from the chart. The view `n = e + y₁ B₁ + y₂ B₂`, or a positive multiple of it,
has the coordinates `y₁ = n·a₁ / n·a₀` and `y₂ = n·a₂ / n·a₀` with `a₀ = B₂ × B₁`, `a₁ = e × B₂`, `a₂ = B₁ × e` (Cramer's rule), if `e·a₀ > 0`. -/

/-- The cross product. -/
def IV.cross (v w : IV) : IV :=
  ⟨v.a1 * w.a2 - v.a2 * w.a1, v.a2 * w.a0 - v.a0 * w.a2, v.a0 * w.a1 - v.a1 * w.a0⟩

/-- `c v + d w` as an inequality for the view. -/
def IV.row (v : IV) (c d : ℤ) (w : IV) : ℤ × ℤ × ℤ := (c * v.a0 + d * w.a0, c * v.a1 + d * w.a1, c * v.a2 + d * w.a2)

/-- Three vectors, for the coordinates `y₁`, `y₂` of the views. -/
structure Frame where
  (e B1 B2 : IV)

namespace Frame
variable (F : Frame)

/-- The cofactors: the dual basis of the frame, times its determinant. -/
def a0 : IV := F.B2.cross F.B1
def a1 : IV := F.e.cross F.B2
def a2 : IV := F.B1.cross F.e

/-- The frame has the right orientation. -/
def Pos : Prop := 0 < F.e.a0 * F.a0.a0 + F.e.a1 * F.a0.a1 + F.e.a2 * F.a0.a2

instance : Decidable F.Pos := by unfold Pos; infer_instance

/-- The charts with the parameters `q` and `den` of `Spec`. -/
def spec (P : Solid) (q : ℕ) (den : V5 ℕ) : Spec :=
  { P, e := F.e, B1 := F.B1, B2 := F.B2, W0 := ⟨1, 0, 0⟩, W1 := ⟨0, 1, 0⟩, W2 := ⟨0, 0, 1⟩, k := 0, l := 1, q, E := 1, cham := [], den, mir := none }

end Frame

/-- A special view `e`, with the neighbourhood `|y₁|, |y₂| ≤ 1/k` and `|w i| ≤ 1/(2 k)`. -/
structure Point extends Frame where
  k : ℕ

/-- The neighbourhood of a special view. -/
def Point.region (V : Point) : Region :=
  ⟨[V.a0.row 1 (-V.k) V.a1, V.a0.row 1 V.k V.a1, V.a0.row 1 (-V.k) V.a2, V.a0.row 1 V.k V.a2], spin (2 * V.k), []⟩

/-- The charts at a special view. -/
def Point.charts (V : Point) (P : Solid) : Spec := V.spec P 2 ⟨V.k, 16, 16, 16, 16⟩

/-- The tests for a special view. -/
structure Point.Tests (V : Point) (P : Solid) : Prop where
  c1 : Oks (V.charts P).pt1 ⟨0, -16, -16, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c20 : Oks ((V.charts P).pt2 0) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c21 : Oks ((V.charts P).pt2 1) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c22 : Oks ((V.charts P).pt2 2) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c23 : Oks ((V.charts P).pt2 3) ⟨0, -16, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces

/-- A curve `e + y₂ B₂` of special views with `t₀/d ≤ y₂ ≤ t₁/d`, and its neighbourhood `|y₁| ≤ 1/k`, `|w i| ≤ 1/(q k)`. -/
structure Curve extends Frame where
  (t0 t1 : ℤ)
  (d k q : ℕ)

/-- The neighbourhood of a curve. -/
def Curve.region (V : Curve) : Region :=
  ⟨[V.a2.row V.d (-V.t0) V.a0, V.a2.row (-V.d) V.t1 V.a0, V.a0.row 1 (-V.k) V.a1, V.a0.row 1 V.k V.a1], spin (V.q * V.k), []⟩

/-- The charts along a curve. -/
def Curve.charts (V : Curve) (P : Solid) : Spec := V.spec P V.q ⟨V.k, V.d, 16, 16, 16⟩

/-- The tests for a curve. -/
structure Curve.Tests (V : Curve) (P : Solid) : Prop where
  c1 : Oks (V.charts P).cv1 ⟨0, V.t0, -16, -16, -16⟩ ⟨1, V.t1, 16, 16, 16⟩ faces
  c20 : Oks ((V.charts P).cv2 0) ⟨0, V.t0, 0, -16, -16⟩ ⟨1, V.t1, 16, 16, 16⟩ faces
  c21 : Oks ((V.charts P).cv2 1) ⟨0, V.t0, 0, -16, -16⟩ ⟨1, V.t1, 16, 16, 16⟩ faces

/-! ### P -/

/-- A strip next to the curve through `(2, 1, 0)` and `(1, 3, 5)`. -/
def curveP : Curve := { e := ⟨2, 1, 0⟩, B1 := ⟨1, -2, 1⟩, B2 := ⟨-1, 2, 5⟩, t0 := -8, t1 := 32, d := 256, k := 16, q := 1 }

end Compact.Local

end
