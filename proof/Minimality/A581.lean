module
public import Minimality.R16Lex
public import Minimality.Type24OffOB1J64
public import Minimality.R16Gap


/-!
# A581: fixed lex views at `x2 - x6` (R13, conditional) and `x0 - x6` (R16 tie, `σ6 > 0`)

Referee of Carbon A581 (w727/a581t).  Proved here:
* `n3_up_of_r13`: `R13`'s `n3 < 0`, `n4 > 0` + `a ≤ 1` + `ω4 > 0` ⇒ facet `0345` up at `x2 - x6` (metric-free).
* `lexAny_x26_A` / `lexAny_x26_B`: the two tilts `±(x0 - x1)` at `u = x2 - x6` (rims `0-1-2-3-4`, `0-1-6-3-4`),
  closing when `z0 < z1 < z2 ∧ (z4 < z0 ∨ z4 < z3 < z2)` resp. `z6 < z1 < z0 ∧ (z0 < z4 ∨ z6 < z3 < z4)`.
  `r13_lexAny_A`: the `h01 > h02` consumer form.  CONDITIONAL on the `z4` comparison: the census
  (w727/a581t) has exact R13 points where it fails.
* `lexAny_x06_sig6`: view `x0 - x6`, tilt `x2 - x1` (rim `0-1-2-3-4`) closes every point with `235` up at `x0 - x6`,
  `h12 < h01`, `r ≤ 1`, `q < 1`, `p + q ≥ 1` and the hole rows (no `R16` / tie bit used).  On the R16 tie residue it
  closes the `σ6 > 0` points only; the two `¬ Res635` points have `σ6 < 0`.
-/

@[expose] public section

namespace Minimality.A581

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT Minimality.FootView126
open Minimality.LexCell Minimality.LC126Red Minimality.R16Lex Minimality.TailK2Close Minimality.CoverOB1

variable {x : Fin 7 → ℝ³}

/-! ### Step A: facet `0345` up at `x2 - x6` on `R13` -/

/-- **Pure core.**  `b vy + (a + c - 1) vz = (1 - a)(k - vz)` (facet `0345` through `x4`), `k > vz`, `a ≤ 1`,
`A > 0`, `b B > (a + c - 1) A` (`n4 > 0`), `a + c > 1`, `A vy + B vz < 0` (`n3 < 0`) ⇒ `vz < 0 < vy`. -/
theorem n3_core {vy vz k a b c A B : ℝ} (hb : 0 < b) (hac : 0 < a + c - 1) (ha : a ≤ 1) (hk : vz < k)
    (hA : 0 < A) (e3 : b * vy + (a + c - 1) * vz = (1 - a) * (k - vz)) (h4 : (a + c - 1) * A < b * B)
    (h3 : A * vy + B * vz < 0) : vz < 0 ∧ 0 < vy := by
  have h0 : 0 ≤ b * vy + (a + c - 1) * vz := by rw [e3]; exact mul_nonneg (by linarith) (by linarith)
  have hz : vz < 0 := by
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hA.le h0, mul_nonneg hn (by linarith : (0 : ℝ) ≤ b * B - (a + c - 1) * A)]
  refine ⟨hz, ?_⟩
  nlinarith [mul_pos hac (neg_pos.mpr hz)]

/-- **Step A.**  `⟪N3, V126⟫ < 0`, `⟪N4, V126⟫ > 0`, `a = X0(4) ≤ 1`, `ω4 > 0`, `A126 > 0` ⇒ `0345` up at `x2 - x6`. -/
theorem n3_up_of_r13 (F : S0xFac 9 s0x_S24 x) (hA : 0 < A126 x) (h4 : 0 < omega4 x)
    (ha : oblX0 x 4 ≤ 1) (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫) :
    0 < ⟪F.N 3, x 2 - x 6⟫ := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hac : 0 < oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4 at h4; exact (div_pos_iff_of_pos_right hb).mp h4
  have hk3 : 0 < -F.f 3 (x 1) := neg_pos.mpr (F.neg 3 1 (by decide))
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have h36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  -- facet 0345 through x4
  have e3 := fac_rep F 3 4
  rw [F.inner_sub 3 4 1, F.inner_sub 3 0 1, F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e3
  -- facet 046 through x4
  have e4 := fac_rep F 4 4
  rw [F.inner_sub 4 4 1, F.inner_sub 4 0 1, F.inner_sub 4 6 1, F.zero 4 4 (by decide),
    F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
  have eV3 := inner_V126 F 3
  have eV4 := inner_V126 F 4
  rw [F.inner_sub 4 6 1, F.zero 4 6 (by decide)] at eV4
  rw [eV3] at hn3
  rw [eV4] at hn4
  have hv6 : ⟪F.N 3, x 6 - x 1⟫ = F.f 3 (x 6) - F.f 3 (x 1) := F.inner_sub 3 6 1
  -- n4 > 0 in the form b B > (a + c - 1) A
  have h4' : (oblX0 x 4 + oblX6 x 4 - 1) * A126 x < oblX2 x 4 * B126 x := by
    have : 0 < oblX2 x 4 * (A126 x * ⟪F.N 4, x 2 - x 1⟫ + B126 x * (0 - F.f 4 (x 1))) :=
      mul_pos hb hn4
    nlinarith [mul_pos hk4 hA]
  obtain ⟨hz, hy⟩ := n3_core (vy := ⟪F.N 3, x 2 - x 1⟫) (vz := ⟪F.N 3, x 6 - x 1⟫) (k := -F.f 3 (x 1))
    hb hac ha (by rw [hv6]; linarith) hA (by linear_combination -e3) h4' hn3
  have e : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  rw [e, inner_sub_right]; linarith

/-! ### Facet signs at `u = x2 - x6` and the tilts `±(x0 - x1)` -/

/-- Facet `236` at `x0 - x1`: down iff `q + r > 1` (`ω3 > 0`). -/
theorem n7_tilt (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) : ⟪F.N 7, x 0 - x 1⟫ < 0 := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hqr : 0 < oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3 at h3; exact (div_pos_iff_of_pos_right hp).mp h3
  have hk : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have e3 := fac_rep F 7 3
  rw [F.inner_sub 7 3 1, F.inner_sub 7 2 1, F.inner_sub 7 6 1, F.zero 7 3 (by decide),
    F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hp.le hn, mul_pos hqr hk]

/-- Facet `126` at `x0 - x1`: down. -/
theorem n5_tilt (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, x 0 - x 1⟫ < 0 := by
  have := up_of_mem F (t := 5) (i := 1) (j := 0) (by decide) (by decide)
  have e : x 0 - x 1 = -(x 1 - x 0) := by abel
  rw [e, inner_neg_right]; linarith

/-- Down at `x i - x j` when `j ∈ t`, `i ∉ t`. -/
theorem dn_of_mem (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {i j : Fin 7} (hj : j ∈ s0x_S24 t)
    (hi : i ∉ s0x_S24 t) : ⟪F.N t, x i - x j⟫ < 0 := by
  have := up_of_mem F hj hi
  have e : x i - x j = -(x j - x i) := by abel
  rw [e, inner_neg_right]; linarith

/-- Tilt-B rim `0-1-6-3-4`. -/
def rimX26B : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 4]

theorem rimX26B_inj : Function.Injective rimX26B := by
  intro a b h; revert a b h; decide

theorem rimX26B_cyc : S0xCycUD s0x_S24 rimX26B {0, 2, 3, 5, 6, 7} {1, 4, 8} := by decide

/-- Two strictly monotone corners `0`, `1` of a 5-rim. -/
theorem robUni5_c01 {z : ZMod 5 → ℝ} (h40 : z 4 < z 0) (h01 : z 0 < z 1) (h12 : z 1 < z 2) :
    RobUni z := by
  refine GenPlus.robUni_of_monoCorners (k := 5) (by norm_num) {0, 1} (by decide) ?_
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · have e0 : (0 : ZMod 5) - 1 = 4 := by decide
    have e1 : (0 : ZMod 5) + 1 = 1 := by decide
    rw [e0, e1]; nlinarith
  · have e0 : (1 : ZMod 5) - 1 = 0 := by decide
    have e2 : (1 : ZMod 5) + 1 = 2 := by decide
    rw [e0, e2]; nlinarith

/-- Two strictly monotone corners `1`, `3` of a 5-rim (`z0 < z1 < z2`, `z2 > z3 > z4`). -/
theorem robUni5_c13 {z : ZMod 5 → ℝ} (h01 : z 0 < z 1) (h12 : z 1 < z 2) (h32 : z 3 < z 2)
    (h43 : z 4 < z 3) : RobUni z := by
  refine GenPlus.robUni_of_monoCorners (k := 5) (by norm_num) {1, 3} (by decide) ?_
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · have e0 : (1 : ZMod 5) - 1 = 0 := by decide
    have e2 : (1 : ZMod 5) + 1 = 2 := by decide
    rw [e0, e2]; nlinarith
  · have e2 : (3 : ZMod 5) - 1 = 2 := by decide
    have e4 : (3 : ZMod 5) + 1 = 4 := by decide
    rw [e2, e4]; nlinarith

/-- Corners `0`, `1` reversed (`z4 > z0 > z1 > z2`). -/
theorem robUni5_c01' {z : ZMod 5 → ℝ} (h40 : z 0 < z 4) (h01 : z 1 < z 0) (h12 : z 2 < z 1) :
    RobUni z := by
  refine GenPlus.robUni_of_monoCorners (k := 5) (by norm_num) {0, 1} (by decide) ?_
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · have e0 : (0 : ZMod 5) - 1 = 4 := by decide
    have e1 : (0 : ZMod 5) + 1 = 1 := by decide
    rw [e0, e1]; nlinarith
  · have e0 : (1 : ZMod 5) - 1 = 0 := by decide
    have e2 : (1 : ZMod 5) + 1 = 2 := by decide
    rw [e0, e2]; nlinarith

/-- Corners `1`, `3` reversed (`z0 > z1 > z2`, `z2 < z3 < z4`). -/
theorem robUni5_c13' {z : ZMod 5 → ℝ} (h01 : z 1 < z 0) (h12 : z 2 < z 1) (h32 : z 2 < z 3)
    (h43 : z 3 < z 4) : RobUni z := by
  refine GenPlus.robUni_of_monoCorners (k := 5) (by norm_num) {1, 3} (by decide) ?_
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · have e0 : (1 : ZMod 5) - 1 = 0 := by decide
    have e2 : (1 : ZMod 5) + 1 = 2 := by decide
    rw [e0, e2]; nlinarith
  · have e2 : (3 : ZMod 5) - 1 = 2 := by decide
    have e4 : (3 : ZMod 5) + 1 = 4 := by decide
    rw [e2, e4]; nlinarith

/-- **Tilt A** (`u = x2 - x6`, tilt `x0 - x1`, rim `0-1-2-3-4`): `0345` up at `u`, `ω3 > 0`, depths
`z0 < z1 < z2` and `z4 < z0 ∨ (z3 < z2 ∧ z4 < z3)` ⇒ `LexAny`. -/
theorem lexAny_x26_A (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) (hN3 : 0 < ⟪F.N 3, x 2 - x 6⟫)
    (hz01 : ⟪x 0, x 2 - x 6⟫ < ⟪x 1, x 2 - x 6⟫) (hz12 : ⟪x 1, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫)
    (hz4 : ⟪x 4, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫ ∨
      (⟪x 3, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ ∧ ⟪x 4, x 2 - x 6⟫ < ⟪x 3, x 2 - x 6⟫)) :
    Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (k := 5) (by norm_num) R16Lex.rimA295m_inj R16Lex.rimA295m_cyc
    (x 2 - x 6) (x 0 - x 1) (x 0 - x 1) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (up_of_mem F (by decide) (by decide))
    · exact Or.inl (up_of_mem F (by decide) (by decide))
    · exact Or.inl hN3
    · exact Or.inl (up_of_mem F (by decide) (by decide))
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.mpr (dn_of_mem F (by decide) (by decide)))
    · exact Or.inl (neg_pos.mpr (dn_of_mem F (by decide) (by decide)))
    · exact Or.inr ⟨by rw [zero_of_mem F (by decide) (by decide), neg_zero],
        Or.inl (neg_pos.mpr (n5_tilt F))⟩
    · exact Or.inr ⟨by rw [zero_of_mem F (by decide) (by decide), neg_zero],
        Or.inl (neg_pos.mpr (n7_tilt F h3))⟩
    · exact Or.inl (neg_pos.mpr (dn_of_mem F (by decide) (by decide)))
  · rcases hz4 with h | ⟨h32, h43⟩
    · exact robUni5_c01 (z := fun i => ⟪x (R16Lex.rimA295m i), x 2 - x 6⟫) h hz01 hz12
    · exact robUni5_c13 (z := fun i => ⟪x (R16Lex.rimA295m i), x 2 - x 6⟫) hz01 hz12 h32 h43

/-- **Tilt B** (`u = x2 - x6`, tilt `x1 - x0`, rim `0-1-6-3-4`): `0345` up at `u`, `ω3 > 0`, depths
`z6 < z1 < z0` and `z0 < z4 ∨ (z6 < z3 ∧ z3 < z4)` ⇒ `LexAny`. -/
theorem lexAny_x26_B (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) (hN3 : 0 < ⟪F.N 3, x 2 - x 6⟫)
    (hz10 : ⟪x 1, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫) (hz61 : ⟪x 6, x 2 - x 6⟫ < ⟪x 1, x 2 - x 6⟫)
    (hz4 : ⟪x 0, x 2 - x 6⟫ < ⟪x 4, x 2 - x 6⟫ ∨
      (⟪x 6, x 2 - x 6⟫ < ⟪x 3, x 2 - x 6⟫ ∧ ⟪x 3, x 2 - x 6⟫ < ⟪x 4, x 2 - x 6⟫)) :
    Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (k := 5) (by norm_num) rimX26B_inj rimX26B_cyc
    (x 2 - x 6) (x 1 - x 0) (x 1 - x 0) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (up_of_mem F (by decide) (by decide))
    · exact Or.inl (up_of_mem F (by decide) (by decide))
    · exact Or.inl hN3
    · refine Or.inr ⟨zero_of_mem F (by decide) (by decide), Or.inl ?_⟩
      have := n5_tilt F
      have e : x 1 - x 0 = -(x 0 - x 1) := by abel
      rw [e, inner_neg_right]; linarith
    · exact Or.inl (up_of_mem F (by decide) (by decide))
    · refine Or.inr ⟨zero_of_mem F (by decide) (by decide), Or.inl ?_⟩
      have := n7_tilt F h3
      have e : x 1 - x 0 = -(x 0 - x 1) := by abel
      rw [e, inner_neg_right]; linarith
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (neg_pos.mpr (dn_of_mem F (by decide) (by decide)))
    · exact Or.inl (neg_pos.mpr (dn_of_mem F (by decide) (by decide)))
    · exact Or.inl (neg_pos.mpr (dn_of_mem F (by decide) (by decide)))
  · rcases hz4 with h | ⟨h63, h34⟩
    · exact robUni5_c01' (z := fun i => ⟪x (rimX26B i), x 2 - x 6⟫) h hz10 hz61
    · exact robUni5_c13' (z := fun i => ⟪x (rimX26B i), x 2 - x 6⟫) hz10 hz61 h63 h34

/-! ### Consumer form on `R13` (conditional on the `z4` comparison) -/

/-- Oblique representation of a depth. -/
theorem z_rep (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (u : ℝ³) :
    ⟪x v - x 1, u⟫ = oblX0 x v * ⟪x 0 - x 1, u⟫ + oblX2 x v * ⟪x 2 - x 1, u⟫ +
      oblX6 x v * ⟪x 6 - x 1, u⟫ := by
  have T := T24.M4.type24OfFac F
  have hrep : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
      oblX6 x v • (x 6 - x 1) := by
    rw [T.rep v]; abel
  rw [hrep, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]

/-- **R13, `h01 > h02` side.**  `OB1` + `CbarIn` + `a ≤ 1` + `q ≤ 1` + `R13`'s `n3 < 0`, `n4 > 0` + `h02 < h01` (inner form) +
`z4 < z0 ∨ z4 < z3` at `x2 - x6` ⇒ `LexAny` (tilt A). -/
theorem r13_lexAny_A (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : T24.CbarIn x)
    (ha : oblX0 x 4 ≤ 1) (hq : oblX2 x 3 ≤ 1)
    (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫)
    (hh : ⟪x 0 - x 1, x 2 - x 1⟫ < ⟪x 0 - x 1, x 6 - x 1⟫)
    (hz4 : ⟪x 4, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫ ∨ ⟪x 4, x 2 - x 6⟫ < ⟪x 3, x 2 - x 6⟫) :
    Gen.LexAny F := by
  have T := T24.M4.type24OfFac F
  obtain ⟨hA, -, -, -⟩ := v126_pos_of_ob1 F hO
  have hN3 := n3_up_of_r13 F hA hC.2.1 ha hn3 hn4
  have hx := Minimality.H24.SAT.inj_of_fac F
  have p21 := real_inner_self_pos.mpr (sub_ne_zero.mpr (hx.ne (show (2 : Fin 7) ≠ 1 by decide)))
  have p61 := real_inner_self_pos.mpr (sub_ne_zero.mpr (hx.ne (show (6 : Fin 7) ≠ 1 by decide)))
  have e0 : ⟪x 0 - x 1, x 2 - x 6⟫ < 0 := by
    have e : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [e, inner_sub_right]; linarith
  have e2 : 0 < ⟪x 2 - x 1, x 2 - x 6⟫ := by
    have e : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [e, inner_sub_right]; linarith [hO.2.2]
  have e6 : ⟪x 6 - x 1, x 2 - x 6⟫ < 0 := by
    have e : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [e, inner_sub_right, real_inner_comm (x 2 - x 1) (x 6 - x 1)]; linarith [hO.2.2]
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hr : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have e3 := z_rep F 3 (x 2 - x 6)
  have h32 : ⟪x 3 - x 1, x 2 - x 6⟫ < ⟪x 2 - x 1, x 2 - x 6⟫ := by
    rw [e3]; nlinarith [mul_pos hp (neg_pos.mpr e0), mul_pos hr (neg_pos.mpr e6),
      mul_nonneg (sub_nonneg.mpr hq) e2.le]
  simp only [inner_sub_left] at e0 e2 h32
  refine lexAny_x26_A F hC.1 hN3 (by linarith) (by linarith) ?_
  rcases hz4 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨by linarith, h⟩

/-- **R13, `h02 > h01` side.**  `OB1` + `CbarIn` + `a ≤ 1` + `r ≤ 1` + `R13`'s `n3 < 0`, `n4 > 0` + `h01 < h02`
(inner form) + `z0 < z4 ∨ z3 < z4` at `x2 - x6` ⇒ `LexAny` (tilt B). -/
theorem r13_lexAny_B (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : T24.CbarIn x)
    (ha : oblX0 x 4 ≤ 1) (hr : oblX6 x 3 ≤ 1)
    (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫)
    (hh : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hz4 : ⟪x 0, x 2 - x 6⟫ < ⟪x 4, x 2 - x 6⟫ ∨ ⟪x 3, x 2 - x 6⟫ < ⟪x 4, x 2 - x 6⟫) :
    Gen.LexAny F := by
  have T := T24.M4.type24OfFac F
  obtain ⟨hA, -, -, -⟩ := v126_pos_of_ob1 F hO
  have hN3 := n3_up_of_r13 F hA hC.2.1 ha hn3 hn4
  have hx := Minimality.H24.SAT.inj_of_fac F
  have p21 := real_inner_self_pos.mpr (sub_ne_zero.mpr (hx.ne (show (2 : Fin 7) ≠ 1 by decide)))
  have p61 := real_inner_self_pos.mpr (sub_ne_zero.mpr (hx.ne (show (6 : Fin 7) ≠ 1 by decide)))
  have e0 : 0 < ⟪x 0 - x 1, x 2 - x 6⟫ := by
    have e : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [e, inner_sub_right]; linarith
  have e2 : 0 < ⟪x 2 - x 1, x 2 - x 6⟫ := by
    have e : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [e, inner_sub_right]; linarith [hO.2.2]
  have e6 : ⟪x 6 - x 1, x 2 - x 6⟫ < 0 := by
    have e : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [e, inner_sub_right, real_inner_comm (x 2 - x 1) (x 6 - x 1)]; linarith [hO.2.2]
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have e3 := z_rep F 3 (x 2 - x 6)
  have h63 : ⟪x 6 - x 1, x 2 - x 6⟫ < ⟪x 3 - x 1, x 2 - x 6⟫ := by
    rw [e3]; nlinarith [mul_pos hp e0, mul_pos hq e2,
      mul_nonneg (sub_nonneg.mpr hr) (neg_pos.mpr e6).le]
  simp only [inner_sub_left] at e0 e6 h63
  refine lexAny_x26_B F hC.1 hN3 (by linarith) (by linarith) ?_
  rcases hz4 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨by linarith, h⟩

/-- `A126 = -⟪x6 - x1, x2 - x6⟫` (`= G22 + h12`). -/
theorem A126_eq : A126 x = -⟪x 6 - x 1, x 2 - x 6⟫ := by
  have e : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  rw [e, inner_sub_right, real_inner_comm (x 2 - x 1) (x 6 - x 1)]
  simp [A126, Gm, frameGram]

/-- `B126 = ⟪x2 - x1, x2 - x6⟫` (`= G11 + h12`). -/
theorem B126_eq : B126 x = ⟪x 2 - x 1, x 2 - x 6⟫ := by
  have e : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  rw [e, inner_sub_right]
  simp [B126, Gm, frameGram]

/-- **`z0 < z4` at `x2 - x6` on `R13`.**  `n3 < 0`, `n4 > 0`, `a ≤ 1`, `ω4 > 0`, `A126 > 0` and
`K = A126 ⟪N3, x0 - x1⟫ + ⟪N3, x6 - x1⟫ (h02 - h01) ≥ 0` ⇒ `z0 < z4`.  Identity:
`(-vz)(z4 - z0) = (1 - a) K - b n3` (`vz = ⟪N3, x6 - x1⟫ < 0`). -/
theorem z40_pos (F : S0xFac 9 s0x_S24 x) (hA : 0 < A126 x) (h4 : 0 < omega4 x)
    (ha : oblX0 x 4 ≤ 1) (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫)
    (hK : 0 ≤ A126 x * ⟪F.N 3, x 0 - x 1⟫ + ⟪F.N 3, x 6 - x 1⟫ * ⟪x 0 - x 1, x 2 - x 6⟫) :
    ⟪x 0, x 2 - x 6⟫ < ⟪x 4, x 2 - x 6⟫ := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hac : 0 < oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4 at h4; exact (div_pos_iff_of_pos_right hb).mp h4
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have h36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have e3 := fac_rep F 3 4
  rw [F.inner_sub 3 4 1, F.inner_sub 3 0 1, F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e3
  have e3' := fac_rep F 3 4
  have e4 := fac_rep F 4 4
  rw [F.inner_sub 4 4 1, F.inner_sub 4 0 1, F.inner_sub 4 6 1, F.zero 4 4 (by decide),
    F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
  have eV3 := inner_V126 F 3
  have eV4 := inner_V126 F 4
  rw [F.inner_sub 4 6 1, F.zero 4 6 (by decide)] at eV4
  rw [eV3] at hn3
  rw [eV4] at hn4
  have hv6 : ⟪F.N 3, x 6 - x 1⟫ = F.f 3 (x 6) - F.f 3 (x 1) := F.inner_sub 3 6 1
  have hv0 : ⟪F.N 3, x 0 - x 1⟫ = F.f 3 (x 0) - F.f 3 (x 1) := F.inner_sub 3 0 1
  rw [F.zero 3 0 (by decide)] at hv0
  have h4' : (oblX0 x 4 + oblX6 x 4 - 1) * A126 x < oblX2 x 4 * B126 x := by
    have : 0 < oblX2 x 4 * (A126 x * ⟪F.N 4, x 2 - x 1⟫ + B126 x * (0 - F.f 4 (x 1))) :=
      mul_pos hb hn4
    nlinarith [mul_pos hk4 hA]
  obtain ⟨hz, -⟩ := n3_core (vy := ⟪F.N 3, x 2 - x 1⟫) (vz := ⟪F.N 3, x 6 - x 1⟫) (k := -F.f 3 (x 1))
    hb hac ha (by rw [hv6]; linarith) hA (by linear_combination -e3) h4' hn3
  have z4 := z_rep F 4 (x 2 - x 6)
  rw [← B126_eq, show ⟪x 6 - x 1, x 2 - x 6⟫ = -A126 x by rw [A126_eq]; ring] at z4
  have key : -⟪F.N 3, x 6 - x 1⟫ * (⟪x 4 - x 1, x 2 - x 6⟫ - ⟪x 0 - x 1, x 2 - x 6⟫) =
      (1 - oblX0 x 4) * (A126 x * ⟪F.N 3, x 0 - x 1⟫ + ⟪F.N 3, x 6 - x 1⟫ * ⟪x 0 - x 1, x 2 - x 6⟫) -
      oblX2 x 4 * (A126 x * ⟪F.N 3, x 2 - x 1⟫ + B126 x * ⟪F.N 3, x 6 - x 1⟫) := by
    rw [z4, hv0]; linear_combination (-(A126 x)) * e3
  have hpos : 0 < -⟪F.N 3, x 6 - x 1⟫ * (⟪x 4 - x 1, x 2 - x 6⟫ - ⟪x 0 - x 1, x 2 - x 6⟫) := by
    rw [key]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - oblX0 x 4) hK, mul_pos hb (neg_pos.mpr hn3)]
  have hd : 0 < ⟪x 4 - x 1, x 2 - x 6⟫ - ⟪x 0 - x 1, x 2 - x 6⟫ := by
    by_contra hn; push Not at hn; nlinarith [mul_nonneg (neg_pos.mpr hz).le (by linarith : (0 : ℝ) ≤ -(⟪x 4 - x 1, x 2 - x 6⟫ - ⟪x 0 - x 1, x 2 - x 6⟫))]
  simp only [inner_sub_left] at hd; linarith

/-- **R13, `h02 > h01` side, with `K ≥ 0`.**  `r13_lexAny_B` with the `z4` disjunct supplied by `z40_pos`. -/
theorem r13_lexAny_B_K (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : T24.CbarIn x)
    (ha : oblX0 x 4 ≤ 1) (hr : oblX6 x 3 ≤ 1)
    (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫)
    (hh : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hK : 0 ≤ A126 x * ⟪F.N 3, x 0 - x 1⟫ + ⟪F.N 3, x 6 - x 1⟫ * ⟪x 0 - x 1, x 2 - x 6⟫) :
    Gen.LexAny F := by
  obtain ⟨hA, -, -, -⟩ := v126_pos_of_ob1 F hO
  exact r13_lexAny_B F hO hC ha hr hn3 hn4 hh (Or.inl (z40_pos F hA hC.2.1 ha hn3 hn4 hK))

/-- **R13 assembled (off the tie `h01 = h02`).**  `OB1` + `CbarIn` + `a ≤ 1` + `q, r ≤ 1` + `R13`'s `n3 < 0`, `n4 > 0`
+ `h01 ≠ h02` + the two residual depth facts (`K ≥ 0` on the `h02 > h01` side, `z4 < z3` at `x2 - x6` on the
`h01 > h02` side; both SAMPLED-true, not derived) ⇒ `LexAny` at `u = x2 - x6` (tilt `±(x0 - x1)`). -/
theorem r13_lexAny (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : T24.CbarIn x)
    (ha : oblX0 x 4 ≤ 1) (hq : oblX2 x 3 ≤ 1) (hr : oblX6 x 3 ≤ 1)
    (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫)
    (hne : ⟪x 0 - x 1, x 2 - x 1⟫ ≠ ⟪x 0 - x 1, x 6 - x 1⟫)
    (hK : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫ →
      0 ≤ A126 x * ⟪F.N 3, x 0 - x 1⟫ + ⟪F.N 3, x 6 - x 1⟫ * ⟪x 0 - x 1, x 2 - x 6⟫)
    (h43 : ⟪x 0 - x 1, x 2 - x 1⟫ < ⟪x 0 - x 1, x 6 - x 1⟫ →
      ⟪x 4, x 2 - x 6⟫ < ⟪x 3, x 2 - x 6⟫) : Gen.LexAny F := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact r13_lexAny_A F hO hC ha hq hn3 hn4 h (Or.inr (h43 h))
  · exact r13_lexAny_B_K F hO hC ha hr hn3 hn4 h (hK h)

/-! ### The R16 tie residue: view `x0 - x6`, tilt `x2 - x1`, `σ6 > 0` -/

/-- **General form.**  View `x0 - x6`, tilt `x2 - x1`, rim `0-1-2-3-4`: `235` up at `x0 - x6`, `ω4 > 0`,
`z0 > z1 > z2 > z3` ⇒ `LexAny` (`lexAny_a295m_gen` without its `R15` bit). -/
theorem lexAny_x06_gen (F : S0xFac 9 s0x_S24 x) (h4 : 0 < omega4 x) (h6 : 0 < ⟪F.N 6, x 0 - x 6⟫)
    (hz01 : 0 < ⟪x 0 - x 1, x 0 - x 6⟫) (hz12 : ⟪x 2 - x 1, x 0 - x 6⟫ < 0)
    (hz23 : 0 < ⟪x 3 - x 2, x 6 - x 0⟫) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (k := 5) (by norm_num) R16Lex.rimA295m_inj R16Lex.rimA295m_cyc
    (x 0 - x 6) (x 2 - x 1) (x 2 - x 1) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (up_of_mem F (by decide) (by decide))
    · exact Or.inl (up_of_mem F (by decide) (by decide))
    · exact Or.inl (up_of_mem F (by decide) (by decide))
    · exact Or.inl h6
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine Or.inr ⟨by rw [zero_of_mem F (by decide) (by decide), neg_zero], Or.inl ?_⟩
      exact neg_pos.mpr (dn_of_mem F (by decide) (by decide))
    · refine Or.inr ⟨by rw [zero_of_mem F (by decide) (by decide), neg_zero], Or.inl ?_⟩
      linarith [n4_tilt F h4]
    · exact Or.inl (neg_pos.mpr (dn_of_mem F (by decide) (by decide)))
    · exact Or.inl (neg_pos.mpr (dn_of_mem F (by decide) (by decide)))
    · exact Or.inl (neg_pos.mpr (dn_of_mem F (by decide) (by decide)))
  · apply robUni5_mono12
    · show ⟪x 1, x 0 - x 6⟫ < ⟪x 0, x 0 - x 6⟫
      rw [← sub_pos, ← inner_sub_left]; exact hz01
    · show ⟪x 2, x 0 - x 6⟫ < ⟪x 1, x 0 - x 6⟫
      rw [← sub_neg, ← inner_sub_left]; exact hz12
    · show ⟪x 3, x 0 - x 6⟫ < ⟪x 2, x 0 - x 6⟫
      rw [← sub_neg, ← inner_sub_left]
      have e : x 0 - x 6 = -(x 6 - x 0) := by abel
      rw [e, inner_neg_right]; linarith

/-- **Consumer form.**  `OB1` + `CbarIn` + hole rows + `r ≤ 1`, `q < 1`, `p + q ≥ 1` + `h12 < h01` (inner form) +
`235` up at `x0 - x6` (`σ6 > 0`) ⇒ `LexAny`.  No `R16`, tie or `Res635` bit. -/
theorem lexAny_x06_sig6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : HoleRows x) (hr : Yf x 3 2 ≤ 1) (hq : Yf x 3 1 < 1) (hpq : 1 ≤ Yf x 3 0 + Yf x 3 1)
    (h12 : ⟪x 0 - x 1, x 2 - x 1⟫ < ⟪x 2 - x 1, x 6 - x 1⟫) (h6 : 0 < ⟪F.N 6, x 0 - x 6⟫) :
    Gen.LexAny F := by
  refine lexAny_x06_gen F hC.2.1 h6 (z01_pos_m F hO) ?_
    (R16Gap.l3a2_pos F hs ht hx3 hO hC hR hr hq hpq)
  have e : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
  rw [e, inner_sub_right, real_inner_comm (x 0 - x 1)]
  linarith

end Minimality.A581
