module

public import Minimality.B17Bridge
public import Minimality.WallU36

@[expose] public section

set_option autoImplicit false

/-!
# edge35: the edge 3-5 view `u = x3 - x5`, tilt `x6 - x1`
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.H24K.SAT
  Minimality.T24.Kenobi Minimality.Split

namespace Minimality.Edge35

variable {x : Fin 7 → ℝ³}

theorem nu_eq (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, x 3 - x 5⟫ = F.f t (x 3) - F.f t (x 5) := (F.hN t _ _).symm

/-! ## (1) facet signs at `u = x3 - x5` -/

theorem n2_neg (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 3 - x 5⟫ < 0 := by
  rw [nu_eq, F.zero 2 5 (by decide)]; linarith [F.neg 2 3 (by decide)]

theorem n3_zero (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 3 - x 5⟫ = 0 := by
  rw [nu_eq, F.zero 3 3 (by decide), F.zero 3 5 (by decide)]; ring

theorem n6_zero (F : S0xFac 9 s0x_S24 x) : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
  rw [nu_eq, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring

/-- facet values on the frame: `f_t(x_v) = oblX_k * f_t(x_k')` for the coordinate facets. -/
theorem f0_rep (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    F.f 0 (x v) = oblX6 x v * F.f 0 (x 6) := by
  have e := C2E36.f_rep F 0 v
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e
  linear_combination e

theorem f1_rep (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    F.f 1 (x v) = oblX2 x v * F.f 1 (x 2) := by
  have e := C2E36.f_rep F 1 v
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e
  linear_combination e

private theorem f5_rep (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    F.f 5 (x v) = oblX0 x v * F.f 5 (x 0) := by
  have e := C2E36.f_rep F 5 v
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  linear_combination e

/-- `n0 . u = (f - r) |f0(x6)|`: DOWN iff `f < r` (`f = oblX6 x 5`, `r = oblX6 x 3`).  NOT unconditional. -/
theorem n0_neg (F : S0xFac 9 s0x_S24 x) (hfr : oblX6 x 5 < oblX6 x 3) : ⟪F.N 0, x 3 - x 5⟫ < 0 := by
  rw [nu_eq, f0_rep F 3, f0_rep F 5]
  have := F.neg 0 6 (by decide)
  nlinarith

theorem n1_expr (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 1, x 3 - x 5⟫ = (oblX2 x 3 - oblX2 x 5) * F.f 1 (x 2) := by
  rw [nu_eq, f1_rep F 3, f1_rep F 5]; ring

theorem n5_expr (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 3 - x 5⟫ = (oblX0 x 3 - oblX0 x 5) * F.f 5 (x 0) := by
  rw [nu_eq, f5_rep F 3, f5_rep F 5]; ring

/-- `n1 . u > 0 iff q < e`-style: `n1.u = (e - q) * (-f1(x2))`. -/
theorem n1_pos_iff (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 1, x 3 - x 5⟫ ↔ oblX2 x 3 < oblX2 x 5 := by
  rw [n1_expr]
  have := F.neg 1 2 (by decide)
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

theorem n5_pos_iff (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 5, x 3 - x 5⟫ ↔ oblX0 x 3 < oblX0 x 5 := by
  rw [n5_expr]
  have := F.neg 5 0 (by decide)
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

end Minimality.Edge35
