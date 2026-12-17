module

public import Minimality.LC126Red
public import Minimality.Type24VVFree
public import Minimality.MonoCorner

/-!
# R16Lex: the `LC126Red` residues `R16` / `R15` on Cell 1 are closed by the lex view `a295a` (mirror)

`R16` (facet `346` down at `V126`) + `r ≤ 1` forces `f8(x2) < f8(x1) < f8(x0)` (Step A: metric-free once
`⟪N8, V126⟫ < 0` is given; `sigma8 = (1 - c)(p + q) - (a + b)(1 - r) > 0` is its shape form).  At the view
`b = x0 - x2` with tilt `x6 - x1` the facet word is `D U D U U D D D U` (facets `0 .. 8`; `012`, `025` edge-on,
decided by the tilt; `025` needs `ω5 > 0`), the rim is `0-1-6-3-5`, and its depths are `RobUni` from the two
strictly monotone corners `1`, `6` (`z0 > z1 > z6 > z3`: OB1, `h12 < h02`, first disjunct of `L3aDisj`).

Mirror (`R15`): view `x0 - x6`, tilt `x2 - x1`, rim `0-1-2-3-4`, `h12 < h01`, second disjunct of `L3aDisj`.
-/

@[expose] public section

namespace Minimality.R16Lex

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24.SAT Minimality.FootView126
open Minimality.LexCell Minimality.LC126Red

variable {x : Fin 7 → ℝ³}

/-! ### Step A (pure core) -/

/-- From `p n0 + q n1 = (1 - r) k` with `p, q > 0`, `(1 - r) k ≥ 0` and `n1 < 0`: `n0 > 0`. -/
theorem n0_pos_core {n0 n1 k p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hrk : 0 ≤ (1 - r) * k)
    (h3 : p * n0 + q * n1 = (1 - r) * k) (hn1 : n1 < 0) : 0 < n0 := by
  by_contra hn
  push Not at hn
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le hn, mul_neg_of_pos_of_neg hq hn1]

/-- `A n1 + B k < 0` with `A > 0`, `B k ≥ 0` gives `n1 < 0`. -/
theorem n1_neg_core {n1 k A B : ℝ} (hA : 0 < A) (hBk : 0 ≤ B * k) (h : A * n1 + B * k < 0) :
    n1 < 0 := by
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hA.le hn]

/-! ### Step A (geometric) -/

/-- Linearity of a facet functional along the oblique frame at `1`. -/
theorem fac_rep (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    ⟪F.N t, x v - x 1⟫ = oblX0 x v * ⟪F.N t, x 0 - x 1⟫ + oblX2 x v * ⟪F.N t, x 2 - x 1⟫ +
      oblX6 x v * ⟪F.N t, x 6 - x 1⟫ := by
  have T := T24.M4.type24OfFac F
  have hrep : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
      oblX6 x v • (x 6 - x 1) := by
    rw [T.rep v]; abel
  rw [hrep, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right]

theorem inner_V126 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, V126 x⟫ = A126 x * ⟪F.N t, x 2 - x 1⟫ + B126 x * ⟪F.N t, x 6 - x 1⟫ := by
  unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- **Step A.**  Facet `346` down at `V126` and `r = X6(3) ≤ 1`: `f8(x2) < f8(x1) < f8(x0)`; in particular
`346` is up at `x0 - x2` (`sigma8 > 0`). -/
theorem n8_up (F : S0xFac 9 s0x_S24 x) (hA : 0 < A126 x) (hB : 0 ≤ B126 x)
    (hr : oblX6 x 3 ≤ 1) (h8 : ⟪F.N 8, V126 x⟫ < 0) :
    ⟪F.N 8, x 2 - x 1⟫ < 0 ∧ 0 < ⟪F.N 8, x 0 - x 1⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hk : 0 < -F.f 8 (x 1) := neg_pos.mpr (F.neg 8 1 (by decide))
  have e3 := fac_rep F 8 3
  rw [F.inner_sub 8 3 1, F.inner_sub 8 6 1, F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  have eV := inner_V126 F 8
  rw [F.inner_sub 8 6 1, F.zero 8 6 (by decide)] at eV
  have hn1 : ⟪F.N 8, x 2 - x 1⟫ < 0 :=
    n1_neg_core (k := -F.f 8 (x 1)) hA (mul_nonneg hB hk.le) (by rw [eV] at h8; linarith)
  exact ⟨hn1, n0_pos_core (n0 := ⟪F.N 8, x 0 - x 1⟫) (n1 := ⟪F.N 8, x 2 - x 1⟫) (k := -F.f 8 (x 1))
    (r := oblX6 x 3) hp hq
    (mul_nonneg (by linarith) hk.le) (by linear_combination -e3) hn1⟩

/-- **Step A, mirror.**  Facet `235` down at `V126` and `q = X2(3) ≤ 1`: `f6(x6) < f6(x1) < f6(x0)`. -/
theorem n6_up (F : S0xFac 9 s0x_S24 x) (hA : 0 ≤ A126 x) (hB : 0 < B126 x)
    (hq1 : oblX2 x 3 ≤ 1) (h6 : ⟪F.N 6, V126 x⟫ < 0) :
    ⟪F.N 6, x 6 - x 1⟫ < 0 ∧ 0 < ⟪F.N 6, x 0 - x 1⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hr : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hk : 0 < -F.f 6 (x 1) := neg_pos.mpr (F.neg 6 1 (by decide))
  have e3 := fac_rep F 6 3
  rw [F.inner_sub 6 3 1, F.inner_sub 6 2 1, F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e3
  have eV := inner_V126 F 6
  rw [F.inner_sub 6 2 1, F.zero 6 2 (by decide)] at eV
  have hn1 : ⟪F.N 6, x 6 - x 1⟫ < 0 :=
    n1_neg_core (k := -F.f 6 (x 1)) hB (mul_nonneg hA hk.le) (by rw [eV] at h6; linarith)
  exact ⟨hn1, n0_pos_core (n0 := ⟪F.N 6, x 0 - x 1⟫) (n1 := ⟪F.N 6, x 6 - x 1⟫) (k := -F.f 6 (x 1))
    (r := oblX2 x 3) hp hr
    (mul_nonneg (by linarith) hk.le) (by linear_combination -e3) hn1⟩

/-! ### Step B: metric-free facet signs -/

/-- Facet `t` contains `i`, not `j`: `⟪N t, x i - x j⟫ > 0`. -/
theorem up_of_mem (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {i j : Fin 7} (hi : i ∈ s0x_S24 t)
    (hj : j ∉ s0x_S24 t) : 0 < ⟪F.N t, x i - x j⟫ := by
  rw [F.inner_sub, F.zero t i hi]; linarith [F.neg t j hj]

/-- Facet `t` contains `i` and `j`: `⟪N t, x i - x j⟫ = 0`. -/
theorem zero_of_mem (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {i j : Fin 7} (hi : i ∈ s0x_S24 t)
    (hj : j ∈ s0x_S24 t) : ⟪F.N t, x i - x j⟫ = 0 := by
  rw [F.inner_sub, F.zero t i hi, F.zero t j hj, sub_zero]

/-- Facet `025` at the tilt `x6 - x1`: down iff `d + e > 1` (`ω5 > 0`). -/
theorem n2_tilt (F : S0xFac 9 s0x_S24 x) (h5 : 0 < omega5 x) : ⟪F.N 2, x 6 - x 1⟫ < 0 := by
  have T := T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hde : 0 < oblX0 x 5 + oblX2 x 5 - 1 := by
    unfold omega5 at h5; exact (div_pos_iff_of_pos_right hf).mp h5
  have hk : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have e5 := fac_rep F 2 5
  rw [F.inner_sub 2 5 1, F.inner_sub 2 0 1, F.inner_sub 2 2 1, F.zero 2 5 (by decide),
    F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e5
  -- f * N2.(x6 - x1) = (1 - d - e) k
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hf.le hn, mul_pos hde hk]

/-- Facet `046` at the tilt `x2 - x1`: down iff `a + c > 1` (`ω4 > 0`). -/
theorem n4_tilt (F : S0xFac 9 s0x_S24 x) (h4 : 0 < omega4 x) : ⟪F.N 4, x 2 - x 1⟫ < 0 := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hac : 0 < oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4 at h4; exact (div_pos_iff_of_pos_right hb).mp h4
  have hk : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have e4 := fac_rep F 4 4
  rw [F.inner_sub 4 4 1, F.inner_sub 4 0 1, F.inner_sub 4 6 1, F.zero 4 4 (by decide),
    F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hb.le hn, mul_pos hac hk]

/-! ### Step C: the lex view -/

/-- The `a295a` rim `0-1-6-3-5`. -/
def rimA295 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
/-- The mirror rim `0-1-2-3-4`. -/
def rimA295m : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

theorem rimA295_inj : Function.Injective rimA295 := by
  intro a b h; revert a b h; decide
theorem rimA295m_inj : Function.Injective rimA295m := by
  intro a b h; revert a b h; decide

theorem rimA295_cyc : S0xCycUD s0x_S24 rimA295 {1, 3, 4, 8} {0, 2, 5, 6, 7} := by decide
theorem rimA295m_cyc : S0xCycUD s0x_S24 rimA295m {0, 2, 3, 6} {1, 4, 5, 7, 8} := by decide

/-- Two strictly monotone corners (`1`, `2`) of a 5-rim give `RobUni`. -/
theorem robUni5_mono12 {z : ZMod 5 → ℝ} (h01 : z 1 < z 0) (h12 : z 2 < z 1) (h23 : z 3 < z 2) :
    RobUni z := by
  refine GenPlus.robUni_of_monoCorners (k := 5) (by norm_num) {1, 2} (by decide) ?_
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · have e0 : (1 : ZMod 5) - 1 = 0 := by decide
    have e2 : (1 : ZMod 5) + 1 = 2 := by decide
    rw [e0, e2]; nlinarith
  · have e1 : (2 : ZMod 5) - 1 = 1 := by decide
    have e3 : (2 : ZMod 5) + 1 = 3 := by decide
    rw [e1, e3]; nlinarith

/-- **General form of the `a295a` leaf.**  Type 24 + `A126 > 0`, `B126 ≥ 0` + `346` down at `V126` +
`r ≤ 1` + `ω5 > 0` + the three depth steps `z0 > z1 > z6 > z3` at `x0 - x2` ⇒ `LexAny`. -/
theorem lexAny_a295a_gen (F : S0xFac 9 s0x_S24 x) (hA : 0 < A126 x) (hB : 0 ≤ B126 x)
    (h5 : 0 < omega5 x) (hr : oblX6 x 3 ≤ 1) (h8 : ⟪F.N 8, V126 x⟫ < 0)
    (hz01 : 0 < ⟪x 0 - x 1, x 0 - x 2⟫) (hz16 : ⟪x 6 - x 1, x 0 - x 2⟫ < 0)
    (hz63 : 0 < ⟪x 3 - x 6, x 2 - x 0⟫) : Gen.LexAny F := by
  have h8' := n8_up F hA hB hr h8
  refine VVFree.lexAny_of_lexView F (k := 5) (by norm_num) rimA295_inj rimA295_cyc (x 0 - x 2) (x 6 - x 1)
    (x 6 - x 1) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (up_of_mem F (by decide) (by decide))
    · exact Or.inl (up_of_mem F (by decide) (by decide))
    · exact Or.inl (up_of_mem F (by decide) (by decide))
    · left
      have : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
      rw [this, inner_sub_right]; linarith [h8'.1, h8'.2]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine Or.inr ⟨by rw [zero_of_mem F (by decide) (by decide), neg_zero], Or.inl ?_⟩
      have := up_of_mem F (t := 0) (i := 1) (j := 6) (by decide) (by decide)
      have e : x 6 - x 1 = -(x 1 - x 6) := by abel
      rw [e, inner_neg_right, neg_neg]; exact this
    · refine Or.inr ⟨by rw [zero_of_mem F (by decide) (by decide), neg_zero], Or.inl ?_⟩
      linarith [n2_tilt F h5]
    · left
      have := up_of_mem F (t := 5) (i := 2) (j := 0) (by decide) (by decide)
      have e : x 0 - x 2 = -(x 2 - x 0) := by abel
      rw [e, inner_neg_right, neg_neg]; exact this
    · left
      have := up_of_mem F (t := 6) (i := 2) (j := 0) (by decide) (by decide)
      have e : x 0 - x 2 = -(x 2 - x 0) := by abel
      rw [e, inner_neg_right, neg_neg]; exact this
    · left
      have := up_of_mem F (t := 7) (i := 2) (j := 0) (by decide) (by decide)
      have e : x 0 - x 2 = -(x 2 - x 0) := by abel
      rw [e, inner_neg_right, neg_neg]; exact this
  · apply robUni5_mono12
    · show ⟪x 1, x 0 - x 2⟫ < ⟪x 0, x 0 - x 2⟫
      rw [← sub_pos, ← inner_sub_left]; exact hz01
    · show ⟪x 6, x 0 - x 2⟫ < ⟪x 1, x 0 - x 2⟫
      rw [← sub_neg, ← inner_sub_left]; exact hz16
    · show ⟪x 3, x 0 - x 2⟫ < ⟪x 6, x 0 - x 2⟫
      rw [← sub_neg, ← inner_sub_left]
      have e : x 0 - x 2 = -(x 2 - x 0) := by abel
      rw [e, inner_neg_right]; linarith

/-- **General form of the mirror leaf** (view `x0 - x6`, tilt `x2 - x1`, rim `0-1-2-3-4`). -/
theorem lexAny_a295m_gen (F : S0xFac 9 s0x_S24 x) (hA : 0 ≤ A126 x) (hB : 0 < B126 x)
    (h4 : 0 < omega4 x) (hq : oblX2 x 3 ≤ 1) (h6 : ⟪F.N 6, V126 x⟫ < 0)
    (hz01 : 0 < ⟪x 0 - x 1, x 0 - x 6⟫) (hz12 : ⟪x 2 - x 1, x 0 - x 6⟫ < 0)
    (hz23 : 0 < ⟪x 3 - x 2, x 6 - x 0⟫) : Gen.LexAny F := by
  have h6' := n6_up F hA hB hq h6
  refine VVFree.lexAny_of_lexView F (k := 5) (by norm_num) rimA295m_inj rimA295m_cyc (x 0 - x 6) (x 2 - x 1)
    (x 2 - x 1) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (up_of_mem F (by decide) (by decide))
    · exact Or.inl (up_of_mem F (by decide) (by decide))
    · exact Or.inl (up_of_mem F (by decide) (by decide))
    · left
      have : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
      rw [this, inner_sub_right]; linarith [h6'.1, h6'.2]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine Or.inr ⟨by rw [zero_of_mem F (by decide) (by decide), neg_zero], Or.inl ?_⟩
      have := up_of_mem F (t := 1) (i := 1) (j := 2) (by decide) (by decide)
      have e : x 2 - x 1 = -(x 1 - x 2) := by abel
      rw [e, inner_neg_right, neg_neg]; exact this
    · refine Or.inr ⟨by rw [zero_of_mem F (by decide) (by decide), neg_zero], Or.inl ?_⟩
      linarith [n4_tilt F h4]
    · left
      have := up_of_mem F (t := 5) (i := 6) (j := 0) (by decide) (by decide)
      have e : x 0 - x 6 = -(x 6 - x 0) := by abel
      rw [e, inner_neg_right, neg_neg]; exact this
    · left
      have := up_of_mem F (t := 7) (i := 6) (j := 0) (by decide) (by decide)
      have e : x 0 - x 6 = -(x 6 - x 0) := by abel
      rw [e, inner_neg_right, neg_neg]; exact this
    · left
      have := up_of_mem F (t := 8) (i := 6) (j := 0) (by decide) (by decide)
      have e : x 0 - x 6 = -(x 6 - x 0) := by abel
      rw [e, inner_neg_right, neg_neg]; exact this
  · apply robUni5_mono12
    · show ⟪x 1, x 0 - x 6⟫ < ⟪x 0, x 0 - x 6⟫
      rw [← sub_pos, ← inner_sub_left]; exact hz01
    · show ⟪x 2, x 0 - x 6⟫ < ⟪x 1, x 0 - x 6⟫
      rw [← sub_neg, ← inner_sub_left]; exact hz12
    · show ⟪x 3, x 0 - x 6⟫ < ⟪x 2, x 0 - x 6⟫
      rw [← sub_neg, ← inner_sub_left]
      have e : x 0 - x 6 = -(x 6 - x 0) := by abel
      rw [e, inner_neg_right]; linarith

/-! ### Consumer forms on the `LC126Red` residues -/

/-- `z0 > z1` at `x0 - x2` from OB1 (`G00 + h01 > 0`). -/
theorem z01_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : 0 < ⟪x 0 - x 1, x 0 - x 2⟫ := by
  have T := T24.M4.type24OfFac F
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (T.inj.ne (by decide))
  have hp := real_inner_self_pos.mpr h01
  have e : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  rw [e, inner_sub_right]; linarith [hO.1]

theorem z01_pos_m (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : 0 < ⟪x 0 - x 1, x 0 - x 6⟫ := by
  have T := T24.M4.type24OfFac F
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (T.inj.ne (by decide))
  have hp := real_inner_self_pos.mpr h01
  have e : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
  rw [e, inner_sub_right]; linarith [hO.2.1]

/-- **R16 on Cell 1 is closed by `a295a`.**  `OB1` + `CbarIn` + `r < 1` + `h12 < h02` (inner form; `Cell1Wire` is not a module) + first disjunct of
`L3aDisj` + `R16` ⇒ `LexAny`. -/
theorem r16_lexAny (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : T24.CbarIn x)
    (hr : oblX6 x 3 < 1) (h12 : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 2 - x 1, x 6 - x 1⟫)
    (hL : 0 < ⟪x 3 - x 6, x 2 - x 0⟫)
    (hR : R16 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 5)) : Gen.LexAny F := by
  obtain ⟨hA, hB, -, -⟩ := v126_pos_of_ob1 F hO
  refine lexAny_a295a_gen F hA hB.le hC.2.2.1 hr.le hR.2.2.2.2.1 (z01_pos F hO) ?_ hL
  have e : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  rw [e, inner_sub_right, real_inner_comm (x 0 - x 1), real_inner_comm (x 2 - x 1)]
  linarith

/-- **R15 on Cell 1 is closed by the mirror `a295a.m`.**  `OB1` + `CbarIn` + `q < 1` + `h12 < h01` (inner form) + second
disjunct of `L3aDisj` + `R15` ⇒ `LexAny`. -/
theorem r15_lexAny (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : T24.CbarIn x)
    (hq : oblX2 x 3 < 1) (h12 : ⟪x 0 - x 1, x 2 - x 1⟫ < ⟪x 2 - x 1, x 6 - x 1⟫)
    (hL : 0 < ⟪x 3 - x 2, x 6 - x 0⟫)
    (hR : R15 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 4)) : Gen.LexAny F := by
  obtain ⟨hA, hB, -, -⟩ := v126_pos_of_ob1 F hO
  refine lexAny_a295m_gen F hA.le hB hC.2.1 hq.le hR.2.2.2.1 (z01_pos_m F hO) ?_ hL
  have e : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
  rw [e, inner_sub_right, real_inner_comm (x 0 - x 1)]
  linarith

end Minimality.R16Lex
