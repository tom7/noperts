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

theorem n1_w (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, x 6 - x 1⟫ = 0 := by
  rw [← F.hN, F.zero 1 6 (by decide), F.zero 1 1 (by decide)]; ring

theorem n5_w (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, x 6 - x 1⟫ = 0 := by
  rw [← F.hN, F.zero 5 6 (by decide), F.zero 5 1 (by decide)]; ring

theorem n1_v2 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 1, v2 x⟫ := by
  unfold v2
  rw [inner_add_right, ← F.hN, ← F.hN, F.zero 1 1 (by decide), F.zero 1 0 (by decide)]
  linarith [F.neg 1 2 (by decide)]

theorem n5_v2 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 5, v2 x⟫ := by
  unfold v2
  rw [inner_add_right, ← F.hN, ← F.hN, F.zero 5 1 (by decide), F.zero 5 2 (by decide)]
  linarith [F.neg 5 0 (by decide)]

/-! ## lex helpers -/

theorem lexU_pos {a b c : ℝ} (h : 0 < a) : LexPos3 a b c := Or.inl h
theorem lexU_tilt {a b c : ℝ} (ha : a = 0) (hb : 0 < b) : LexPos3 a b c := Or.inr ⟨ha, Or.inl hb⟩
theorem lexU_tilt2 {a b c : ℝ} (ha : 0 ≤ a) (hb : b = 0) (hc : 0 < c) : LexPos3 a b c := by
  rcases ha.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, Or.inr ⟨hb, hc⟩⟩
theorem lexD {a b c : ℝ} (h : a < 0) : LexPos3 (-a) (-b) (-c) := Or.inl (neg_pos.2 h)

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

theorem rob_c0125 (u : ℝ³) (H : ⟪x 0, u⟫ < ⟪x 5, u⟫ ∧ (⟪x 1, u⟫ < ⟪x 2, u⟫ ∨ ⟪x 5, u⟫ < ⟪x 2, u⟫)) :
    RobUni (fun i => ⟪x (c0125 i), u⟫) := by
  have e : (fun i => ⟪x (c0125 i), u⟫) = fun i : ZMod 4 => ![⟪x 0, u⟫, ⟪x 1, u⟫, ⟪x 2, u⟫, ⟪x 5, u⟫] i := by
    funext i; rcases cases4' i with rfl | rfl | rfl | rfl <;> simp [c0125]
  rw [e]
  obtain ⟨h05, h2⟩ := H
  apply B17S9.ru4_of
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨e1, e2, e3, e4⟩ <;> rcases h2 with h2 | h2 <;> linarith

theorem rob_c0625 (u : ℝ³) (h05 : ⟪x 0, u⟫ < ⟪x 5, u⟫) (h52 : ⟪x 5, u⟫ < ⟪x 2, u⟫) :
    RobUni (fun i => ⟪x (c0625 i), u⟫) := by
  have e : (fun i => ⟪x (c0625 i), u⟫) = fun i : ZMod 4 => ![⟪x 0, u⟫, ⟪x 6, u⟫, ⟪x 2, u⟫, ⟪x 5, u⟫] i := by
    funext i; rcases cases4' i with rfl | rfl | rfl | rfl <;> simp [c0625]
  rw [e]
  apply B17S9.ru4_of
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨e1, e2, e3, e4⟩ <;> linarith

theorem rob_c01625 (u : ℝ³) (h05 : ⟪x 0, u⟫ < ⟪x 5, u⟫) (h16 : ⟪x 1, u⟫ < ⟪x 6, u⟫)
    (h62 : ⟪x 6, u⟫ < ⟪x 2, u⟫) : RobUni (fun i => ⟪x (c01625 i), u⟫) :=
  Minimality.C2Up025.robUni5_path (z := fun i => ⟪x (c01625 i), u⟫) (by simpa [c01625] using h16)
    (by simpa [c01625] using h62) (by simpa [c01625] using h05)

theorem rob_c06125 (u : ℝ³) (h05 : ⟪x 0, u⟫ < ⟪x 5, u⟫) (h61 : ⟪x 6, u⟫ < ⟪x 1, u⟫)
    (h12 : ⟪x 1, u⟫ < ⟪x 2, u⟫) : RobUni (fun i => ⟪x (c06125 i), u⟫) :=
  Minimality.C2Up025.robUni5_path (z := fun i => ⟪x (c06125 i), u⟫) (by simpa [c06125] using h61)
    (by simpa [c06125] using h12) (by simpa [c06125] using h05)

/-! ## (2) the closers -/

section closers
variable (F : S0xFac 9 s0x_S24 x)

/-- **Case I** (`q <= e`, `p <= d`): rim `0-1-2-5`; `n4` is not needed.  Tilt `x6 - x1` (NOT `-C`) with
`n3.C, n6.C > 0`. -/
theorem e35_caseI (hfr : oblX6 x 5 < oblX6 x 3)
    (h3 : 0 < ⟪F.N 3, x 6 - x 1⟫) (h6 : 0 < ⟪F.N 6, x 6 - x 1⟫)
    (h1 : 0 ≤ ⟪F.N 1, x 3 - x 5⟫) (h5 : 0 ≤ ⟪F.N 5, x 3 - x 5⟫)
    (h05 : ⟪x 0, x 3 - x 5⟫ < ⟪x 5, x 3 - x 5⟫)
    (h2 : ⟪x 1, x 3 - x 5⟫ < ⟪x 2, x 3 - x 5⟫ ∨ ⟪x 5, x 3 - x 5⟫ < ⟪x 2, x 3 - x 5⟫) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num : 4 ≤ 4) c0125_inj c0125_cyc (x 3 - x 5) (x 6 - x 1) (v2 x)
    ?_ ?_ (rob_c0125 _ ⟨h05, h2⟩)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lexU_tilt2 h1 (n1_w F) (n1_v2 F)
    · exact lexU_tilt (n3_zero F) h3
    · exact lexU_tilt2 h5 (n5_w F) (n5_v2 F)
    · exact lexU_tilt (n6_zero F) h6
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact lexD (n0_neg F hfr)
    · exact lexD (n2_neg F)

/-- **Case II** (`e < q`, `d < p`, `n4.u > 0`): rim `0-6-2-5`. -/
theorem e35_caseII (hfr : oblX6 x 5 < oblX6 x 3)
    (h3 : 0 < ⟪F.N 3, x 6 - x 1⟫) (h6 : 0 < ⟪F.N 6, x 6 - x 1⟫)
    (h1 : ⟪F.N 1, x 3 - x 5⟫ < 0) (h5 : ⟪F.N 5, x 3 - x 5⟫ < 0) (h4 : 0 < ⟪F.N 4, x 3 - x 5⟫)
    (h05 : ⟪x 0, x 3 - x 5⟫ < ⟪x 5, x 3 - x 5⟫) (h52 : ⟪x 5, x 3 - x 5⟫ < ⟪x 2, x 3 - x 5⟫) :
    Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num : 4 ≤ 4) c0625_inj c0625_cyc (x 3 - x 5) (x 6 - x 1) (v2 x)
    ?_ ?_ (rob_c0625 _ h05 h52)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lexU_tilt (n3_zero F) h3
    · exact lexU_pos h4
    · exact lexU_tilt (n6_zero F) h6
    · exact lexU_pos (n7_pos F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lexD (n0_neg F hfr)
    · exact lexD h1
    · exact lexD (n2_neg F)
    · exact lexD h5

/-- **Mixed B** (`q <= e`, `d < p`): rim `0-1-6-2-5`; no `n4` needed. -/
theorem e35_mixB (hfr : oblX6 x 5 < oblX6 x 3)
    (h3 : 0 < ⟪F.N 3, x 6 - x 1⟫) (h6 : 0 < ⟪F.N 6, x 6 - x 1⟫)
    (h1 : 0 ≤ ⟪F.N 1, x 3 - x 5⟫) (h5 : ⟪F.N 5, x 3 - x 5⟫ < 0)
    (h05 : ⟪x 0, x 3 - x 5⟫ < ⟪x 5, x 3 - x 5⟫) (h16 : ⟪x 1, x 3 - x 5⟫ < ⟪x 6, x 3 - x 5⟫)
    (h62 : ⟪x 6, x 3 - x 5⟫ < ⟪x 2, x 3 - x 5⟫) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num : 4 ≤ 5) c01625_inj c01625_cyc (x 3 - x 5) (x 6 - x 1) (v2 x)
    ?_ ?_ (rob_c01625 _ h05 h16 h62)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lexU_tilt2 h1 (n1_w F) (n1_v2 F)
    · exact lexU_tilt (n3_zero F) h3
    · exact lexU_tilt (n6_zero F) h6
    · exact lexU_pos (n7_pos F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lexD (n0_neg F hfr)
    · exact lexD (n2_neg F)
    · exact lexD h5

/-- **Mixed C** (`e < q`, `p <= d`, `n4.u > 0`): rim `0-6-1-2-5`. -/
theorem e35_mixC (hfr : oblX6 x 5 < oblX6 x 3)
    (h3 : 0 < ⟪F.N 3, x 6 - x 1⟫) (h6 : 0 < ⟪F.N 6, x 6 - x 1⟫)
    (h1 : ⟪F.N 1, x 3 - x 5⟫ < 0) (h5 : 0 ≤ ⟪F.N 5, x 3 - x 5⟫) (h4 : 0 < ⟪F.N 4, x 3 - x 5⟫)
    (h05 : ⟪x 0, x 3 - x 5⟫ < ⟪x 5, x 3 - x 5⟫) (h61 : ⟪x 6, x 3 - x 5⟫ < ⟪x 1, x 3 - x 5⟫)
    (h12 : ⟪x 1, x 3 - x 5⟫ < ⟪x 2, x 3 - x 5⟫) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num : 4 ≤ 5) c06125_inj c06125_cyc (x 3 - x 5) (x 6 - x 1) (v2 x)
    ?_ ?_ (rob_c06125 _ h05 h61 h12)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lexU_tilt (n3_zero F) h3
    · exact lexU_pos h4
    · exact lexU_tilt2 h5 (n5_w F) (n5_v2 F)
    · exact lexU_tilt (n6_zero F) h6
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lexD (n0_neg F hfr)
    · exact lexD h1
    · exact lexD (n2_neg F)

end closers

/-! ## (3) identity -/

theorem z2_sub_z5 (x : Fin 7 → ℝ³) :
    ⟪x 2, x 3 - x 5⟫ - ⟪x 5, x 3 - x 5⟫ = ⟪x 3 - x 5, x 3 - x 5⟫ - ⟪x 3 - x 5, x 3 - x 2⟫ := by
  have e : x 2 - x 5 = (x 3 - x 5) - (x 3 - x 2) := by abel
  rw [← inner_sub_left, e, inner_sub_left, real_inner_comm (x 3 - x 5) (x 3 - x 2)]

theorem z5_sub_z0 (x : Fin 7 → ℝ³) :
    ⟪x 5, x 3 - x 5⟫ - ⟪x 0, x 3 - x 5⟫ = ⟪x 3 - x 5, x 5 - x 0⟫ := by
  rw [← inner_sub_left]; exact real_inner_comm _ _

/-! ## (4) reduction -/

theorem inner_u_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 3 - x 5, x 3 - x 5⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  exact real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))

/-- **What is left after the e23 gate and the edge-35 closers** (`u = x3 - x5`, tilt `x6 - x1`).
Either the setup facts fail (`f < r`, `n3.C > 0`, `n6.C > 0`: not derived), or `b3 = b5` (tie), or one of the
four sign cases survives; in every case the e23 gate failed (`NE`: `b3 <= b2` or `(x3-x5).(x3-x2) <= 0`). -/
theorem open38_reduce35 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hB : B17Asm.B17Facts x F s t)
    (hO : B17S9.Open38 x) (hnl : ¬ Gen.LexAny F) :
    ¬ (oblX6 x 5 < oblX6 x 3 ∧ 0 < ⟪F.N 3, x 6 - x 1⟫ ∧ 0 < ⟪F.N 6, x 6 - x 1⟫) ∨
    ⟪x 3 - x 5, x 5 - x 0⟫ = 0 ∨
    -- case I: q <= e, p <= d
    (0 ≤ ⟪F.N 1, x 3 - x 5⟫ ∧ 0 ≤ ⟪F.N 5, x 3 - x 5⟫ ∧
      ⟪x 5 - x 0, x 3 - x 0⟫ ≤ ⟪x 5 - x 0, x 2 - x 0⟫ ∧ 0 < ⟪x 3 - x 5, x 3 - x 2⟫ ∧
      ⟪x 2, x 3 - x 5⟫ ≤ ⟪x 5, x 3 - x 5⟫ ∧ ⟪x 2, x 3 - x 5⟫ ≤ ⟪x 1, x 3 - x 5⟫) ∨
    -- mixed B: q <= e, d < p
    (0 ≤ ⟪F.N 1, x 3 - x 5⟫ ∧ ⟪F.N 5, x 3 - x 5⟫ < 0 ∧
      ¬ (⟪x 1, x 3 - x 5⟫ < ⟪x 6, x 3 - x 5⟫ ∧ ⟪x 6, x 3 - x 5⟫ < ⟪x 2, x 3 - x 5⟫) ∧
      (⟪x 5 - x 0, x 3 - x 0⟫ ≤ ⟪x 5 - x 0, x 2 - x 0⟫ ∨ ⟪x 3 - x 5, x 3 - x 2⟫ ≤ 0)) ∨
    -- mixed C: e < q, p <= d
    (⟪F.N 1, x 3 - x 5⟫ < 0 ∧ 0 ≤ ⟪F.N 5, x 3 - x 5⟫ ∧
      (⟪F.N 4, x 3 - x 5⟫ ≤ 0 ∨ ¬ (⟪x 6, x 3 - x 5⟫ < ⟪x 1, x 3 - x 5⟫ ∧ ⟪x 1, x 3 - x 5⟫ < ⟪x 2, x 3 - x 5⟫)) ∧
      (⟪x 5 - x 0, x 3 - x 0⟫ ≤ ⟪x 5 - x 0, x 2 - x 0⟫ ∨ ⟪x 3 - x 5, x 3 - x 2⟫ ≤ 0)) ∨
    -- case II: e < q, d < p
    (⟪F.N 1, x 3 - x 5⟫ < 0 ∧ ⟪F.N 5, x 3 - x 5⟫ < 0 ∧
      ((⟪F.N 4, x 3 - x 5⟫ ≤ 0 ∧
        (⟪x 5 - x 0, x 3 - x 0⟫ ≤ ⟪x 5 - x 0, x 2 - x 0⟫ ∨ ⟪x 3 - x 5, x 3 - x 2⟫ ≤ 0)) ∨
       (⟪x 5 - x 0, x 3 - x 0⟫ ≤ ⟪x 5 - x 0, x 2 - x 0⟫ ∧ 0 < ⟪x 3 - x 5, x 3 - x 2⟫ ∧
        ⟪x 2, x 3 - x 5⟫ ≤ ⟪x 5, x 3 - x 5⟫))) := by
  by_cases hA : (oblX6 x 5 < oblX6 x 3 ∧ 0 < ⟪F.N 3, x 6 - x 1⟫ ∧ 0 < ⟪F.N 6, x 6 - x 1⟫)
  swap
  · exact Or.inl hA
  obtain ⟨hfr, h3, h6⟩ := hA
  right
  by_cases hT : ⟪x 3 - x 5, x 5 - x 0⟫ = 0
  · exact Or.inl hT
  right
  have hpos : 0 < ⟪x 3 - x 5, x 5 - x 0⟫ := lt_of_le_of_ne hO.2 (Ne.symm hT)
  have h05 : ⟪x 0, x 3 - x 5⟫ < ⟪x 5, x 3 - x 5⟫ := by have := z5_sub_z0 x; linarith
  have hid := z2_sub_z5 x
  have hu := inner_u_pos F
  have hnE : ¬ (⟪x 5 - x 0, x 2 - x 0⟫ < ⟪x 5 - x 0, x 3 - x 0⟫ ∧ 0 < ⟪x 3 - x 5, x 3 - x 2⟫) :=
    fun h => hnl (Minimality.Edge02.open38_e23 F hB h.1 h.2)
  have NE : ⟪x 5 - x 0, x 3 - x 0⟫ ≤ ⟪x 5 - x 0, x 2 - x 0⟫ ∨ ⟪x 3 - x 5, x 3 - x 2⟫ ≤ 0 := by
    by_contra hc; push Not at hc; exact hnE ⟨hc.1, hc.2⟩
  have h52 : ⟪x 3 - x 5, x 3 - x 2⟫ ≤ 0 → ⟪x 5, x 3 - x 5⟫ < ⟪x 2, x 3 - x 5⟫ := by intro h; linarith
  by_cases h1 : 0 ≤ ⟪F.N 1, x 3 - x 5⟫
  · by_cases h5 : 0 ≤ ⟪F.N 5, x 3 - x 5⟫
    · -- case I
      refine Or.inl ⟨h1, h5, ?_⟩
      have hz : ¬ (⟪x 1, x 3 - x 5⟫ < ⟪x 2, x 3 - x 5⟫ ∨ ⟪x 5, x 3 - x 5⟫ < ⟪x 2, x 3 - x 5⟫) :=
        fun h => hnl (e35_caseI F hfr h3 h6 h1 h5 h05 h)
      push Not at hz
      have h53 : 0 < ⟪x 3 - x 5, x 3 - x 2⟫ := by
        by_contra hc; push Not at hc
        exact hnl (e35_caseI F hfr h3 h6 h1 h5 h05 (Or.inr (h52 hc)))
      have hb32 : ⟪x 5 - x 0, x 3 - x 0⟫ ≤ ⟪x 5 - x 0, x 2 - x 0⟫ := by
        by_contra hc; push Not at hc; exact hnE ⟨hc, h53⟩
      exact ⟨hb32, h53, hz.2, hz.1⟩
    · -- mixed B
      push Not at h5
      refine Or.inr (Or.inl ⟨h1, h5, ?_, NE⟩)
      exact fun h => hnl (e35_mixB F hfr h3 h6 h1 h5 h05 h.1 h.2)
  · push Not at h1
    by_cases h5 : 0 ≤ ⟪F.N 5, x 3 - x 5⟫
    · -- mixed C
      refine Or.inr (Or.inr (Or.inl ⟨h1, h5, ?_, NE⟩))
      by_cases h4 : 0 < ⟪F.N 4, x 3 - x 5⟫
      · exact Or.inr fun h => hnl (e35_mixC F hfr h3 h6 h1 h5 h4 h05 h.1 h.2)
      · exact Or.inl (not_lt.1 h4)
    · -- case II
      push Not at h5
      refine Or.inr (Or.inr (Or.inr ⟨h1, h5, ?_⟩))
      by_cases h4 : 0 < ⟪F.N 4, x 3 - x 5⟫
      · refine Or.inr ?_
        have hz : ¬ (⟪x 5, x 3 - x 5⟫ < ⟪x 2, x 3 - x 5⟫) :=
          fun h => hnl (e35_caseII F hfr h3 h6 h1 h5 h4 h05 h)
        have h53 : 0 < ⟪x 3 - x 5, x 3 - x 2⟫ := by
          by_contra hc; push Not at hc; exact hz (h52 hc)
        have hb32 : ⟪x 5 - x 0, x 3 - x 0⟫ ≤ ⟪x 5 - x 0, x 2 - x 0⟫ := by
          by_contra hc; push Not at hc; exact hnE ⟨hc, h53⟩
        exact ⟨hb32, h53, not_lt.1 hz⟩
      · exact Or.inl ⟨not_lt.1 h4, NE⟩

end Minimality.Edge35
