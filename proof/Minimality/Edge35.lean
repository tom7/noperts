module

public import Minimality.Edge02

@[expose] public section

set_option autoImplicit false

/-!
# edge35: Carbon A630 edge 3-5 view `u = x3 - x5`, tilt `x6 - x1`
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.H24K.SAT
  Minimality.T24.Kenobi Minimality.Split

namespace Minimality.Edge35

variable {x : Fin 7 → ℝ³}

theorem nu_eq (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, x 3 - x 5⟫ = F.f t (x 3) - F.f t (x 5) := (F.hN t _ _).symm

/-! ## (1) facet signs at `u = x3 - x5` -/

theorem n7_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, x 3 - x 5⟫ := by
  rw [nu_eq, F.zero 7 3 (by decide)]; linarith [F.neg 7 5 (by decide)]

theorem n8_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 3 - x 5⟫ := by
  rw [nu_eq, F.zero 8 3 (by decide)]; linarith [F.neg 8 5 (by decide)]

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

theorem f5_rep (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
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

/-- `n4 . u = -f4(x1) [ (r - f) + ω4 (e - q) - (d - p) ]`, `ω4 = omega4 x`. -/
theorem n4_expr (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 4, x 3 - x 5⟫ = -F.f 4 (x 1) *
      ((oblX6 x 3 - oblX6 x 5) + omega4 x * (oblX2 x 5 - oblX2 x 3) - (oblX0 x 5 - oblX0 x 3)) := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e3 := C2E36.f_rep F 4 3
  have e5 := C2E36.f_rep F 4 5
  have e4 := C2E36.f_rep F 4 4
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e3 e5 e4
  rw [F.zero 4 4 (by decide)] at e4
  have hw : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; field_simp
  have key : (F.f 4 (x 2) - F.f 4 (x 1)) = omega4 x * F.f 4 (x 1) := by
    have : oblX2 x 4 * ((F.f 4 (x 2) - F.f 4 (x 1)) - omega4 x * F.f 4 (x 1)) = 0 := by
      linear_combination (-1 : ℝ) * e4 - F.f 4 (x 1) * hw
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hb.ne'
    · linarith
  rw [nu_eq]
  have e3' : F.f 4 (x 3) = F.f 4 (x 1) + oblX0 x 3 * (0 - F.f 4 (x 1)) + oblX2 x 3 * (F.f 4 (x 2) - F.f 4 (x 1))
      + oblX6 x 3 * (0 - F.f 4 (x 1)) := by linarith
  have e5' : F.f 4 (x 5) = F.f 4 (x 1) + oblX0 x 5 * (0 - F.f 4 (x 1)) + oblX2 x 5 * (F.f 4 (x 2) - F.f 4 (x 1))
      + oblX6 x 5 * (0 - F.f 4 (x 1)) := by linarith
  rw [e3', e5', key]; ring

/-! ## tilt `w = x6 - x1`, second tilt `v2 = (x1 - x0) + (x1 - x2)` -/

noncomputable def v2 (x : Fin 7 → ℝ³) : ℝ³ := (x 1 - x 0) + (x 1 - x 2)

/-! ## lex helpers -/

/-! ## rims -/

def c0125 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
def c0625 : ZMod 4 → Fin 7 := ![0, 6, 2, 5]
def c01625 : ZMod 5 → Fin 7 := ![0, 1, 6, 2, 5]
def c06125 : ZMod 5 → Fin 7 := ![0, 6, 1, 2, 5]

theorem c0125_inj : Function.Injective c0125 := by decide
theorem c0625_inj : Function.Injective c0625 := by decide
theorem c01625_inj : Function.Injective c01625 := by decide
theorem c06125_inj : Function.Injective c06125 := by decide

theorem c0125_cyc : S0xCycUD s0x_S24 c0125 {1, 3, 5, 6} {0, 2} := by decide +kernel
theorem c0625_cyc : S0xCycUD s0x_S24 c0625 {3, 4, 6, 7} {0, 1, 2, 5} := by decide +kernel
theorem c01625_cyc : S0xCycUD s0x_S24 c01625 {1, 3, 6, 7} {0, 2, 5} := by decide +kernel
theorem c06125_cyc : S0xCycUD s0x_S24 c06125 {3, 4, 5, 6} {0, 1, 2} := by decide +kernel

theorem cases4' (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

/-! ## (2) the closers -/

section closers
variable (F : S0xFac 9 s0x_S24 x)

end closers

/-! ## (3) identity -/

/-! ## (4) reduction -/

end Minimality.Edge35
