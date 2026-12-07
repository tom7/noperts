module

public import Minimality.Type24TailF2

/-!
# Type24TailCollar (`A173-SPEC.txt`)

Formalizes the two tail edge leaves for the collar `g6 < 0` (`F.f 8 (x 5) < F.f 8 (x 2)`):

1. **`d346_x2_sub_x0`**: identity
   `F.f 8 (x 0) - F.f 8 (x 2) = (F.f 8 (x 5) - F.f 8 (x 2)) + ((s - 1) / (s + t - 1)) * (-F.f 8 (x 5))`
   under the Lemma-M decomposition `x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)` with `0 < s + t - 1`.
2. **`edgeLeaf_V1`** (`V1 = 12536/25/3-@02-6-`):
   `S0xFac 9 s0x_S24 x`, `CbarIn x`, `F.f 2 (x 3) < F.f 2 (x 6)` (`g5 > 0`),
   `F.f 8 (x 0) < F.f 8 (x 2)` (`d346(x2) > d346(x0)`), and the 4 lex depth rows → `IsRupert (univ.image x)`.
3. **`edgeLeaf_V2`** (`V2 = 12346/46/3+@06-2-`):
   `S0xFac 9 s0x_S24 x`, `CbarIn x`, Lemma-M `hs, ht, hx3`, `F.f 4 (x 3) < F.f 4 (x 2)` (`g1 > 0`),
   `F.f 6 (x 6) ≤ F.f 6 (x 4)` (`g3 ≥ 0`), and the 4 lex depth rows → `IsRupert (univ.image x)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset Minimality Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2

namespace Minimality.T24.TailCollar

/-! ### 1. Local determinant & inner-product helpers -/

private theorem inner_flip (x : Fin 7 → ℝ³) (a b : Fin 7) (v : ℝ³) :
    ⟪x a - x b, v⟫ = -⟪x b - x a, v⟫ := by
  rw [← neg_sub (x b) (x a), inner_neg_left]

private theorem inner_det3_cramer (n v1 v2 w u : ℝ³)
    (h1 : ⟪n, v1⟫ = 0) (h2 : ⟪n, v2⟫ = 0) :
    ⟪n, u⟫ * det3 v1 v2 w = ⟪n, w⟫ * det3 v1 v2 u := by
  have hid : ⟪n, u⟫ * det3 v1 v2 w - ⟪n, w⟫ * det3 v1 v2 u =
      ⟪n, v1⟫ * det3 v2 w u - ⟪n, v2⟫ * det3 v1 w u := by
    simp only [det3_expand, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    ring
  rw [h1, h2, zero_mul, zero_mul, sub_self] at hid
  linarith

private theorem s0x_det3_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (t : Fin 9) (j1 j2 j3 w a b : Fin 7)
    (hj1 : j1 ∈ s0x_S24 t) (hj2 : j2 ∈ s0x_S24 t) (hj3 : j3 ∈ s0x_S24 t) :
    ⟪F.N t, x a - x b⟫ * det3 (x j2 - x j1) (x j3 - x j1) (x w - x j1) =
      F.f t (x w) * det3 (x j2 - x j1) (x j3 - x j1) (x a - x b) := by
  have h1 : ⟪F.N t, x j2 - x j1⟫ = 0 := by rw [F.inner_sub, F.zero t j2 hj2, F.zero t j1 hj1, sub_self]
  have h2 : ⟪F.N t, x j3 - x j1⟫ = 0 := by rw [F.inner_sub, F.zero t j3 hj3, F.zero t j1 hj1, sub_self]
  have hcr := inner_det3_cramer (F.N t) (x j2 - x j1) (x j3 - x j1) (x w - x j1) (x a - x b) h1 h2
  rw [F.inner_sub t w j1, F.zero t j1 hj1, sub_zero] at hcr
  exact hcr

private theorem vol3_eq_det3 (a b c : ℝ³) : vol3 a b c = det3 a b c := by
  simp only [vol3, det3_expand]; ring

private theorem frameE_det_eq_det24 (x : Fin 7 → ℝ³) :
    (frameE x 1 0 2 6).det = det24 x := by
  rw [det24, vol3_eq_det3]
  simp only [frameE, det3_expand, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
  ring

private theorem b4_c5_lt_c4_b5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    oblX2 x 4 * oblX6 x 5 < oblX6 x 4 * oblX2 x 5 := by
  have T := type24OfFac F
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hω4 : 0 < omega4 x := hC.2.1
  have hω5 : 0 < omega5 x := hC.2.2.1
  have eq4 : oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by have := T.eq4; linarith
  have eq5 : oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 := by have := T.eq5; linarith
  have lt2_4 : oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 < 1 := by
    have := T.lt025 (v := 4) (by decide); linarith
  have lt4_5 : oblX0 x 5 + oblX6 x 5 - omega4 x * oblX2 x 5 < 1 := by
    have := T.lt046 (v := 5) (by decide); linarith
  have h1 : (1 + omega4 x) * oblX2 x 4 < (1 + omega5 x) * oblX6 x 4 := by linarith
  have h2 : (1 + omega5 x) * oblX6 x 5 < (1 + omega4 x) * oblX2 x 5 := by linarith
  have hp1 : 0 < 1 + omega4 x := by linarith
  have hp2 : 0 < 1 + omega5 x := by linarith
  have hprod : ((1 + omega4 x) * oblX2 x 4) * ((1 + omega5 x) * oblX6 x 5) <
      ((1 + omega5 x) * oblX6 x 4) * ((1 + omega4 x) * oblX2 x 5) :=
    mul_lt_mul h1 h2.le (mul_pos hp2 hc5) (mul_pos hp2 hc4).le
  have hfact : (1 + omega4 x) * (1 + omega5 x) * (oblX2 x 4 * oblX6 x 5) <
      (1 + omega4 x) * (1 + omega5 x) * (oblX6 x 4 * oblX2 x 5) := by linarith
  exact lt_of_mul_lt_mul_left hfact (mul_pos hp1 hp2).le

private theorem det3_AB_x1x0_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 1 - x 0) := by
  let T := type24OfFac F
  have h4 : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1) := by
    have := T.rep 4
    calc x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
      _ = _ := by rw [this]; module
  have h5 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := by
    have := T.rep 5
    calc x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
      _ = _ := by rw [this]; module
  have h10 : x 1 - x 0 = -(x 0 - x 1) := by abel
  have hdet : det3 (x 4 - x 0) (x 5 - x 0) (x 1 - x 0) =
      (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) * det24 x := by
    rw [h4, h5, h10, det24, vol3_eq_det3]
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    ring
  rw [hdet]
  have hlt := b4_c5_lt_c4_b5 F hC
  have hd2 : 0 < det24 x * det24 x := mul_self_pos.mpr T.det_ne
  nlinarith

private theorem det3_AB_x0x2_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2) < 0 := by
  have h10 := det3_AB_x1x0_pos F hC
  have hcr := s0x_det3_eq F 3 0 4 5 1 0 2 (by decide) (by decide) (by decide)
  have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hf02 : 0 < ⟪F.N 3, x 0 - x 2⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide), zero_sub, neg_pos]
    exact F.neg 3 2 (by decide)
  have hmul : (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2)) * (-F.f 3 (x 1)) =
      -(⟪F.N 3, x 0 - x 2⟫ * (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 1 - x 0))) := by
    linear_combination det24 x * hcr
  have hrhs : -(⟪F.N 3, x 0 - x 2⟫ * (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 1 - x 0))) < 0 := by
    linarith [mul_pos hf02 h10]
  rw [← hmul] at hrhs
  exact neg_of_mul_neg_left hrhs (by linarith)

private theorem det3_235_x0x2_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < det24 x * det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2) := by
  have h52 : x 5 - x 2 = (x 5 - x 0) + (x 0 - x 2) := by abel
  have h32 : x 3 - x 2 = s • (x 4 - x 0) + t • (x 5 - x 0) + (x 0 - x 2) := by
    calc x 3 - x 2 = (x 3 - x 0) + (x 0 - x 2) := by abel
      _ = _ := by rw [hx3]
  have hdet : det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2) =
      -(s * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2)) := by
    rw [h52, h32]
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdet]
  have : det24 x * (-(s * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2))) =
      s * (-(det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2))) := by ring
  rw [this]
  exact mul_pos hs (neg_pos.mpr (det3_AB_x0x2_neg F hC))

private theorem det3_AB_x6x4_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 4) := by
  have hneg := det3_AB_x0x2_neg F hC
  have hcr := s0x_det3_eq F 3 0 4 5 2 6 4 (by decide) (by decide) (by decide)
  have hf2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have hf64 : ⟪F.N 3, x 6 - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), sub_zero]
    exact F.neg 3 6 (by decide)
  have h20 : det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 0) =
      -det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  rw [h20] at hcr
  have hmul : (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 4)) * (-F.f 3 (x 2)) =
      (-⟪F.N 3, x 6 - x 4⟫) * (-(det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2))) := by
    linear_combination det24 x * hcr
  have hrhs : 0 < (-⟪F.N 3, x 6 - x 4⟫) * (-(det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 2))) :=
    mul_pos (neg_pos.mpr hf64) (neg_pos.mpr hneg)
  rw [← hmul] at hrhs
  exact pos_of_mul_pos_left hrhs (by linarith)

private theorem det3_346_x0x3_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    det24 x * det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) < 0 := by
  have hx3' : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
    calc x 3 = (x 3 - x 0) + x 0 := by abel
      _ = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by rw [hx3]; abel
  have hdet : det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) =
      -t * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 4) := by
    rw [hx3']
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdet]
  have hpos := det3_AB_x6x4_pos F hC
  have : det24 x * (-t * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 4)) =
      -(t * (det24 x * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 4))) := by ring
  rw [this]
  exact neg_neg_of_pos (mul_pos ht hpos)

/-! ### 2. Depth identity `d346(x2) - d346(x0)` -/

/-- Exact collar identity `d346(x2) - d346(x0) = g6 + ((s - 1)/(s + t - 1)) * d346(x5)`
in `F.f 8` (`= -d346`) form. -/
theorem d346_x2_sub_x0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hu : 0 < s + t - 1)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    F.f 8 (x 0) - F.f 8 (x 2) =
      (F.f 8 (x 5) - F.f 8 (x 2)) + ((s - 1) / (s + t - 1)) * (-F.f 8 (x 5)) := by
  have hdot : ⟪F.N 8, x 3 - x 0⟫ = s * ⟪F.N 8, x 4 - x 0⟫ + t * ⟪F.N 8, x 5 - x 0⟫ := by
    rw [hx3, inner_add_right, inner_smul_right, inner_smul_right]
  rw [F.inner_sub 8 3 0, F.inner_sub 8 4 0, F.inner_sub 8 5 0,
    F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at hdot
  have hne : s + t - 1 ≠ 0 := hu.ne'
  field_simp [hne]
  linear_combination hdot

/-! ### 3. Lex row matrices for `V1` and `V2` -/

/-- Lex depth rows for `V1 = 12536/25/3-@02-6-`:
level 0 pairs `x j - x 3` (with `dsg` sign) against `x 2 - x 0`,
level 1 pairs the same difference against `x 6 - x 0`. -/
noncomputable def rowsV1_lex (x : Fin 7 → ℝ³) (v p q r : Fin 7) :
    Fin 4 → Fin 2 → Fin 3 → Fin 3 → ℝ :=
  let Y := frameY x v p q r
  ![![symOuter (Y 1 - Y 3) (Y 2 - Y 0), symOuter (Y 1 - Y 3) (Y 6 - Y 0)],
    ![symOuter (Y 2 - Y 3) (Y 2 - Y 0), symOuter (Y 2 - Y 3) (Y 6 - Y 0)],
    ![symOuter (Y 3 - Y 5) (Y 2 - Y 0), symOuter (Y 3 - Y 5) (Y 6 - Y 0)],
    ![symOuter (Y 6 - Y 3) (Y 2 - Y 0), symOuter (Y 6 - Y 3) (Y 6 - Y 0)]]

/-- Lex depth rows for `V2 = 12346/46/3+@06-2-`:
level 0 pairs `x j - x 3` (with `dsg` sign) against `x 6 - x 0`,
level 1 pairs the same difference against `x 2 - x 0`. -/
noncomputable def rowsV2_lex (x : Fin 7 → ℝ³) (v p q r : Fin 7) :
    Fin 4 → Fin 2 → Fin 3 → Fin 3 → ℝ :=
  let Y := frameY x v p q r
  ![![symOuter (Y 1 - Y 3) (Y 6 - Y 0), symOuter (Y 1 - Y 3) (Y 2 - Y 0)],
    ![symOuter (Y 2 - Y 3) (Y 6 - Y 0), symOuter (Y 2 - Y 3) (Y 2 - Y 0)],
    ![symOuter (Y 3 - Y 4) (Y 6 - Y 0), symOuter (Y 3 - Y 4) (Y 2 - Y 0)],
    ![symOuter (Y 6 - Y 3) (Y 6 - Y 0), symOuter (Y 6 - Y 3) (Y 2 - Y 0)]]

/-! ### 4. Leaf `V1 = 12536/25/3-@02-6-` -/

def tfC_edge_12536_25_3m_at02m6m : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
def tfP_edge_12536_25_3m_at02m6m : Fin 9 → Bool :=
  ![true, true, true, true, true, false, false, false, true]
def tfD_edge_12536_25_3m_at02m6m : ZMod 5 → ℤ := ![-1, -1, 1, 0, -1]
def tfR_edge_12536_25_3m_at02m6m : ZMod 5 → ℤ := ![-1, 0, 1, -1, -1]

/-- **V1 (`12536/25/3-@02-6-`):**
under `S0xFac 9 s0x_S24 x`, `CbarIn x`, `g5 > 0` (`F.f 2 (x 3) < F.f 2 (x 6)`),
`d346(x2) > d346(x0)` (`F.f 8 (x 0) < F.f 8 (x 2)`), and the 4 lex depth rows,
`IsRupert (univ.image x)`. -/
theorem edgeLeaf_V1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg5 : F.f 2 (x 3) < F.f 2 (x 6)) (hd346 : F.f 8 (x 2) < F.f 8 (x 0))
    (h : ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
      pairG (frameGram x 1 0 2 6) (rowsV1_lex x 1 0 2 6 o l)) :
    IsRupert (univ.image x) := by
  let T := type24OfFac F
  have hE : (frameE x 1 0 2 6).det ≠ 0 := by rw [frameE_det_eq_det24]; exact T.det_ne
  have hinj : Function.Injective tfC_edge_12536_25_3m_at02m6m := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hcyc : S0xCycOK s0x_S24 tfC_edge_12536_25_3m_at02m6m tfP_edge_12536_25_3m_at02m6m := by
    decide
  refine Gen.splitAny_isRupert F (EdgeViewLink.inj_of_fac24 F)
    (fun i j hij => ViewGen.s24_sep i j (Ne.symm hij)) ?_
  refine edgeInst_splitAny_lex F 0 2 6 0 (-1) (-1) 0 (by norm_num)
    tfC_edge_12536_25_3m_at02m6m hinj tfP_edge_12536_25_3m_at02m6m hcyc ?_ 1 3
    (by decide) (by decide) (-det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))
    tfD_edge_12536_25_3m_at02m6m tfR_edge_12536_25_3m_at02m6m (by decide) ?_ ?_
  · -- Facets t = 0..8
    intro fac
    fin_cases fac
    · simp [tfP_edge_12536_25_3m_at02m6m]
      refine lexPos3_of_tie2 ?_ ?_
      · linarith [show ⟪F.N 0, x 2 - x 0⟫ = 0 from tf_N_zero F 0 (by decide) (by decide)]
      · linarith [show ⟪F.N 0, x 6 - x 0⟫ < 0 from tf_N_neg F 0 (by decide) (by decide)]
    · simp [tfP_edge_12536_25_3m_at02m6m]
      exact lexPos3_of_strict (by linarith [show ⟪F.N 1, x 2 - x 0⟫ < 0 from tf_N_neg F 1 (by decide) (by decide)])
    · simp [tfP_edge_12536_25_3m_at02m6m]
      refine lexPos3_of_tie2 ?_ ?_
      · linarith [show ⟪F.N 2, x 2 - x 0⟫ = 0 from tf_N_zero F 2 (by decide) (by decide)]
      · linarith [show ⟪F.N 2, x 6 - x 0⟫ < 0 from tf_N_neg F 2 (by decide) (by decide)]
    · simp [tfP_edge_12536_25_3m_at02m6m]
      exact lexPos3_of_strict (by linarith [show ⟪F.N 3, x 2 - x 0⟫ < 0 from tf_N_neg F 3 (by decide) (by decide)])
    · simp [tfP_edge_12536_25_3m_at02m6m]
      exact lexPos3_of_strict (by linarith [show ⟪F.N 4, x 2 - x 0⟫ < 0 from tf_N_neg F 4 (by decide) (by decide)])
    · simp [tfP_edge_12536_25_3m_at02m6m]
      exact lexPos3_of_strict (by linarith [show 0 < ⟪F.N 5, x 2 - x 0⟫ from tf_N_pos F 5 (by decide) (by decide)])
    · simp [tfP_edge_12536_25_3m_at02m6m]
      exact lexPos3_of_strict (by linarith [show 0 < ⟪F.N 6, x 2 - x 0⟫ from tf_N_pos F 6 (by decide) (by decide)])
    · simp [tfP_edge_12536_25_3m_at02m6m]
      exact lexPos3_of_strict (by linarith [show 0 < ⟪F.N 7, x 2 - x 0⟫ from tf_N_pos F 7 (by decide) (by decide)])
    · simp [tfP_edge_12536_25_3m_at02m6m]
      have hf8 : ⟪F.N 8, x 2 - x 0⟫ = F.f 8 (x 2) - F.f 8 (x 0) := F.inner_sub 8 2 0
      exact lexPos3_of_strict (by linarith)
  · -- Depth rows from `h`
    have hlex : ∀ (o : Fin 4) (u : Fin 7) (dsg_val : ℤ),
        (dsg_val = -1 ∧ rowsV1_lex x 1 0 2 6 o 0 = symOuter (frameY x 1 0 2 6 u - frameY x 1 0 2 6 3) (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0) ∧
          rowsV1_lex x 1 0 2 6 o 1 = symOuter (frameY x 1 0 2 6 u - frameY x 1 0 2 6 3) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0)) ∨
        (dsg_val = 1 ∧ rowsV1_lex x 1 0 2 6 o 0 = symOuter (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 u) (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0) ∧
          rowsV1_lex x 1 0 2 6 o 1 = symOuter (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 u) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0)) →
        LexPos3 ((dsg_val : ℝ) * (-1 * ⟪x u - x 3, x 2 - x 0⟫))
                ((dsg_val : ℝ) * (-1 * ⟪x u - x 3, x 6 - x 0⟫))
                ((dsg_val : ℝ) * (0 * ⟪x u - x 3, x 0 - x 0⟫)) := by
      intro o u dsg_val hspec
      obtain ⟨l, hl0, hlpos⟩ := h o
      rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
      · dsimp only at hlpos
        rcases hspec with ⟨rfl, h0, _⟩ | ⟨rfl, h0, _⟩
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          exact lexPos3_of_strict (by push_cast; linarith)
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          exact lexPos3_of_strict (by push_cast; linarith [inner_flip x 3 u (x 2 - x 0)])
      · have hz := hl0 0 (by decide)
        dsimp only at hz hlpos
        rcases hspec with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hz
          rw [h1, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          exact lexPos3_of_tie2 (by push_cast; linarith) (by push_cast; linarith)
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hz
          rw [h1, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          exact lexPos3_of_tie2 (by push_cast; linarith [inner_flip x 3 u (x 2 - x 0)])
            (by push_cast; linarith [inner_flip x 3 u (x 6 - x 0)])
    intro j hj
    fin_cases j
    · exact hlex 0 1 (-1) (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact hlex 1 2 (-1) (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact hlex 2 5 1 (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact absurd rfl hj
    · exact hlex 3 6 (-1) (Or.inl ⟨rfl, rfl, rfl⟩)
  · -- Rim-edge rises `i ≠ 1` (`i ∈ {0, 2, 3, 4}`)
    have hdetE_eq : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
      rw [det24, vol3_eq_det3]
    have hd2 : 0 < det24 x * det24 x := mul_self_pos.mpr T.det_ne
    have h0 : tfC_edge_12536_25_3m_at02m6m (0 + 1) = 2 := rfl
    have ha : tfC_edge_12536_25_3m_at02m6m (1 + 1) = 5 := rfl
    have h2 : tfC_edge_12536_25_3m_at02m6m (2 + 1) = 3 := rfl
    have h3 : tfC_edge_12536_25_3m_at02m6m (3 + 1) = 6 := rfl
    have h4 : tfC_edge_12536_25_3m_at02m6m (4 + 1) = 1 := rfl
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by fin_cases i <;> tauto) with
      rfl | rfl | rfl | rfl | rfl
    · -- i = 0 (1 → 2): rise `oblX6 x 5 * (det24 x)^2 > 0`
      rw [h0, ha]
      simp [tfC_edge_12536_25_3m_at02m6m, tfR_edge_12536_25_3m_at02m6m, hdetE_eq]
      refine lexPos3_of_strict ?_
      have h5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
          oblX6 x 5 • (x 6 - x 1) := by have := T.rep 5; rw [this]; abel
      have h52 : x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) := by abel
      have h20 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
      have hdet : det3 (x 2 - x 1) (x 5 - x 2) (x 2 - x 0) = -oblX6 x 5 * det24 x := by
        rw [h52, h5, h20, det24, vol3_eq_det3]
        simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
      have hval : -((-det24 x) * (-det3 (x 2 - x 1) (x 5 - x 2) (x 2 - x 0))) =
          oblX6 x 5 * (det24 x * det24 x) := by rw [hdet]; ring
      linarith [mul_pos hc5 hd2]
    · exact absurd rfl hi
    · -- i = 2 (5 → 3): `d235(x0)` form
      rw [h2, ha]
      simp [tfC_edge_12536_25_3m_at02m6m, tfR_edge_12536_25_3m_at02m6m, hdetE_eq]
      refine lexPos3_of_strict ?_
      have hperm : det3 (x 3 - x 5) (x 5 - x 2) (x 2 - x 0) =
          det3 (x 5 - x 2) (x 3 - x 2) (x 0 - x 2) := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      have h235 := det3_235_x0x2_pos F hC hs hx3
      rw [← hperm] at h235
      linarith
    · -- i = 3 (3 → 6): `g5 > 0`
      rw [h3, ha]
      simp [tfC_edge_12536_25_3m_at02m6m, tfR_edge_12536_25_3m_at02m6m, hdetE_eq]
      refine lexPos3_of_strict ?_
      have hcr2 := s0x_det3_eq F 2 0 2 5 1 6 3 (by decide) (by decide) (by decide)
      have h50 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
          oblX6 x 5 • (x 6 - x 1) := by
        have := T.rep 5
        calc x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
          _ = _ := by rw [this]; module
      have h20 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
      have h10 : x 1 - x 0 = -(x 0 - x 1) := by abel
      have hdet21 : det3 (x 2 - x 0) (x 5 - x 0) (x 1 - x 0) = -oblX6 x 5 * det24 x := by
        rw [h20, h50, h10, det24, vol3_eq_det3]
        simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul]
        ring
      have hperm2 : det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 3) =
          -det3 (x 6 - x 3) (x 5 - x 2) (x 2 - x 0) := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      rw [hdet21, hperm2] at hcr2
      have hf2_1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
      have h2_63 : 0 < ⟪F.N 2, x 6 - x 3⟫ := by rw [F.inner_sub]; linarith
      have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
      have hmul : (-F.f 2 (x 1)) * (-(det24 x * det3 (x 6 - x 3) (x 5 - x 2) (x 2 - x 0))) =
          ⟪F.N 2, x 6 - x 3⟫ * (oblX6 x 5 * (det24 x * det24 x)) := by
        linear_combination det24 x * hcr2
      have hgt : 0 < (-F.f 2 (x 1)) * (-(det24 x * det3 (x 6 - x 3) (x 5 - x 2) (x 2 - x 0))) := by
        rw [hmul]; exact mul_pos h2_63 (mul_pos hc5 hd2)
      exact pos_of_mul_pos_right hgt (neg_pos.mpr hf2_1).le
    · -- i = 4 (6 → 1): `omega5 x * oblX6 x 5 * (det24 x)^2 > 0`
      rw [h4, ha]
      simp [tfC_edge_12536_25_3m_at02m6m, tfR_edge_12536_25_3m_at02m6m, hdetE_eq]
      refine lexPos3_of_strict ?_
      have h5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
          oblX6 x 5 • (x 6 - x 1) := by have := T.rep 5; rw [this]; abel
      have h16 : x 1 - x 6 = -(x 6 - x 1) := by abel
      have h52 : x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) := by abel
      have h20 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
      have hdet : det3 (x 1 - x 6) (x 5 - x 2) (x 2 - x 0) = -(oblX0 x 5 + oblX2 x 5 - 1) * det24 x := by
        rw [h16, h52, h5, h20, det24, vol3_eq_det3]
        simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul]
        ring
      have hω5 : 0 < omega5 x := hC.2.2.1
      have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
      have eq5 : oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 := by have := T.eq5; linarith
      have hval : -((-det24 x) * (-det3 (x 1 - x 6) (x 5 - x 2) (x 2 - x 0))) =
          omega5 x * oblX6 x 5 * (det24 x * det24 x) := by
        rw [hdet, eq5]; ring
      linarith [mul_pos (mul_pos hω5 hc5) hd2]

/-! ### 5. Leaf `V2 = 12346/46/3+@06-2-` -/

def tfC_edge_12346_46_3p_at06m2m : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 6]
def tfP_edge_12346_46_3p_at06m2m : Fin 9 → Bool :=
  ![true, true, true, true, true, false, true, false, false]
def tfD_edge_12346_46_3p_at06m2m : ZMod 5 → ℤ := ![-1, -1, 0, 1, -1]
def tfR_edge_12346_46_3p_at06m2m : ZMod 5 → ℤ := ![-1, -1, 1, 0, -1]

/-- **V2 (`12346/46/3+@06-2-`):**
under `S0xFac 9 s0x_S24 x`, `CbarIn x`, Lemma-M `hs, ht, hx3`, `g1 > 0` (`F.f 4 (x 3) < F.f 4 (x 2)`),
`g3 ≥ 0` (`F.f 6 (x 6) ≤ F.f 6 (x 4)`), and the 4 lex depth rows,
`IsRupert (univ.image x)`. -/
theorem edgeLeaf_V2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) < F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (h : ∀ o : Fin 4, LexPosL fun l : Fin 2 =>
      pairG (frameGram x 1 0 2 6) (rowsV2_lex x 1 0 2 6 o l)) :
    IsRupert (univ.image x) := by
  let T := type24OfFac F
  have hE : (frameE x 1 0 2 6).det ≠ 0 := by rw [frameE_det_eq_det24]; exact T.det_ne
  have ht1 : 1 < t := t_gt_one F hC hs ht hx3 hg1.le hg3 (Or.inl hg1)
  have hu : 0 < s + t - 1 := by linarith
  have hinj : Function.Injective tfC_edge_12346_46_3p_at06m2m := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hcyc : S0xCycOK s0x_S24 tfC_edge_12346_46_3p_at06m2m tfP_edge_12346_46_3p_at06m2m := by
    decide
  refine Gen.splitAny_isRupert F (EdgeViewLink.inj_of_fac24 F)
    (fun i j hij => ViewGen.s24_sep i j (Ne.symm hij)) ?_
  refine edgeInst_splitAny_lex F 0 6 2 0 (-1) (-1) 0 (by norm_num)
    tfC_edge_12346_46_3p_at06m2m hinj tfP_edge_12346_46_3p_at06m2m hcyc ?_ 3 2
    (by decide) (by decide) (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))
    tfD_edge_12346_46_3p_at06m2m tfR_edge_12346_46_3p_at06m2m (by decide) ?_ ?_
  · -- Facets t = 0..8
    intro fac
    fin_cases fac
    · simp [tfP_edge_12346_46_3p_at06m2m]
      exact lexPos3_of_strict (by linarith [show ⟪F.N 0, x 6 - x 0⟫ < 0 from tf_N_neg F 0 (by decide) (by decide)])
    · simp [tfP_edge_12346_46_3p_at06m2m]
      refine lexPos3_of_tie2 ?_ ?_
      · linarith [show ⟪F.N 1, x 6 - x 0⟫ = 0 from tf_N_zero F 1 (by decide) (by decide)]
      · linarith [show ⟪F.N 1, x 2 - x 0⟫ < 0 from tf_N_neg F 1 (by decide) (by decide)]
    · simp [tfP_edge_12346_46_3p_at06m2m]
      exact lexPos3_of_strict (by linarith [show ⟪F.N 2, x 6 - x 0⟫ < 0 from tf_N_neg F 2 (by decide) (by decide)])
    · simp [tfP_edge_12346_46_3p_at06m2m]
      exact lexPos3_of_strict (by linarith [show ⟪F.N 3, x 6 - x 0⟫ < 0 from tf_N_neg F 3 (by decide) (by decide)])
    · simp [tfP_edge_12346_46_3p_at06m2m]
      refine lexPos3_of_tie2 ?_ ?_
      · linarith [show ⟪F.N 4, x 6 - x 0⟫ = 0 from tf_N_zero F 4 (by decide) (by decide)]
      · linarith [show ⟪F.N 4, x 2 - x 0⟫ < 0 from tf_N_neg F 4 (by decide) (by decide)]
    · simp [tfP_edge_12346_46_3p_at06m2m]
      exact lexPos3_of_strict (by linarith [show 0 < ⟪F.N 5, x 6 - x 0⟫ from tf_N_pos F 5 (by decide) (by decide)])
    · -- t = 6 (235): `d235(x6) - d235(x0) = g3 + ((t-1)/(s+t-1)) * d235(x4) > 0`
      simp [tfP_edge_12346_46_3p_at06m2m]
      have hdot : ⟪F.N 6, x 3 - x 0⟫ = s * ⟪F.N 6, x 4 - x 0⟫ + t * ⟪F.N 6, x 5 - x 0⟫ := by
        rw [hx3, inner_add_right, inner_smul_right, inner_smul_right]
      rw [F.inner_sub 6 3 0, F.inner_sub 6 4 0, F.inner_sub 6 5 0,
        F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at hdot
      have hid : (s + t - 1) * (F.f 6 (x 0) - F.f 6 (x 6)) =
          (s + t - 1) * (F.f 6 (x 4) - F.f 6 (x 6)) + (t - 1) * (-F.f 6 (x 4)) := by
        linear_combination hdot
      have hf4 : 0 < -F.f 6 (x 4) := neg_pos.mpr (F.neg 6 4 (by decide))
      have hrhs : 0 < (s + t - 1) * (F.f 6 (x 0) - F.f 6 (x 6)) := by
        rw [hid]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le (by linarith)) (mul_pos (sub_pos.mpr ht1) hf4)
      have hpos : 0 < F.f 6 (x 0) - F.f 6 (x 6) := pos_of_mul_pos_right hrhs hu.le
      have hf6 : ⟪F.N 6, x 6 - x 0⟫ = F.f 6 (x 6) - F.f 6 (x 0) := F.inner_sub 6 6 0
      exact lexPos3_of_strict (by linarith)
    · simp [tfP_edge_12346_46_3p_at06m2m]
      exact lexPos3_of_strict (by linarith [show 0 < ⟪F.N 7, x 6 - x 0⟫ from tf_N_pos F 7 (by decide) (by decide)])
    · simp [tfP_edge_12346_46_3p_at06m2m]
      exact lexPos3_of_strict (by linarith [show 0 < ⟪F.N 8, x 6 - x 0⟫ from tf_N_pos F 8 (by decide) (by decide)])
  · -- Depth rows from `h`
    have hlex : ∀ (o : Fin 4) (u : Fin 7) (dsg_val : ℤ),
        (dsg_val = -1 ∧ rowsV2_lex x 1 0 2 6 o 0 = symOuter (frameY x 1 0 2 6 u - frameY x 1 0 2 6 3) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0) ∧
          rowsV2_lex x 1 0 2 6 o 1 = symOuter (frameY x 1 0 2 6 u - frameY x 1 0 2 6 3) (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0)) ∨
        (dsg_val = 1 ∧ rowsV2_lex x 1 0 2 6 o 0 = symOuter (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 u) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0) ∧
          rowsV2_lex x 1 0 2 6 o 1 = symOuter (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 u) (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0)) →
        LexPos3 ((dsg_val : ℝ) * (-1 * ⟪x u - x 3, x 6 - x 0⟫))
                ((dsg_val : ℝ) * (-1 * ⟪x u - x 3, x 2 - x 0⟫))
                ((dsg_val : ℝ) * (0 * ⟪x u - x 3, x 0 - x 0⟫)) := by
      intro o u dsg_val hspec
      obtain ⟨l, hl0, hlpos⟩ := h o
      rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
      · dsimp only at hlpos
        rcases hspec with ⟨rfl, h0, _⟩ | ⟨rfl, h0, _⟩
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          exact lexPos3_of_strict (by push_cast; linarith)
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          exact lexPos3_of_strict (by push_cast; linarith [inner_flip x 3 u (x 6 - x 0)])
      · have hz := hl0 0 (by decide)
        dsimp only at hz hlpos
        rcases hspec with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hz
          rw [h1, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          exact lexPos3_of_tie2 (by push_cast; linarith) (by push_cast; linarith)
        · rw [h0, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hz
          rw [h1, pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE] at hlpos
          exact lexPos3_of_tie2 (by push_cast; linarith [inner_flip x 3 u (x 6 - x 0)])
            (by push_cast; linarith [inner_flip x 3 u (x 2 - x 0)])
    intro j hj
    fin_cases j
    · exact hlex 0 1 (-1) (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact hlex 1 2 (-1) (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact absurd rfl hj
    · exact hlex 2 4 1 (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact hlex 3 6 (-1) (Or.inl ⟨rfl, rfl, rfl⟩)
  · -- Rim-edge rises `i ≠ 3` (`i ∈ {0, 1, 2, 4}`)
    have hdetE_eq : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
      rw [det24, vol3_eq_det3]
    have hd2 : 0 < det24 x * det24 x := mul_self_pos.mpr T.det_ne
    have h0 : tfC_edge_12346_46_3p_at06m2m (0 + 1) = 2 := rfl
    have h1 : tfC_edge_12346_46_3p_at06m2m (1 + 1) = 3 := rfl
    have h2 : tfC_edge_12346_46_3p_at06m2m (2 + 1) = 4 := rfl
    have ha : tfC_edge_12346_46_3p_at06m2m (3 + 1) = 6 := rfl
    have h4 : tfC_edge_12346_46_3p_at06m2m (4 + 1) = 1 := rfl
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by fin_cases i <;> tauto) with
      rfl | rfl | rfl | rfl | rfl
    · -- i = 0 (1 → 2): `omega4 x * oblX2 x 4 * (det24 x)^2 > 0`
      rw [h0, ha]
      simp [tfC_edge_12346_46_3p_at06m2m, tfR_edge_12346_46_3p_at06m2m, hdetE_eq]
      refine lexPos3_of_strict ?_
      have h4' : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
          oblX6 x 4 • (x 6 - x 1) := by have := T.rep 4; rw [this]; abel
      have h64 : x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) := by abel
      have h60 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
      have hdet : det3 (x 2 - x 1) (x 6 - x 4) (x 6 - x 0) =
          (oblX0 x 4 + oblX6 x 4 - 1) * det24 x := by
        rw [h64, h4', h60, det24, vol3_eq_det3]
        simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hω4 : 0 < omega4 x := hC.2.1
      have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
      have eq4 : oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by have := T.eq4; linarith
      have hval : -(det24 x * (-det3 (x 2 - x 1) (x 6 - x 4) (x 6 - x 0))) =
          omega4 x * oblX2 x 4 * (det24 x * det24 x) := by
        rw [hdet, eq4]; ring
      linarith [mul_pos (mul_pos hω4 hb4) hd2]
    · -- i = 1 (2 → 3): `g1 > 0`
      rw [h1, ha]
      simp [tfC_edge_12346_46_3p_at06m2m, tfR_edge_12346_46_3p_at06m2m, hdetE_eq]
      refine lexPos3_of_strict ?_
      have hcr4 := s0x_det3_eq F 4 0 4 6 1 3 2 (by decide) (by decide) (by decide)
      have h40 : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
          oblX6 x 4 • (x 6 - x 1) := by
        have := T.rep 4
        calc x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
          _ = _ := by rw [this]; module
      have h60 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
      have h10 : x 1 - x 0 = -(x 0 - x 1) := by abel
      have hdet41 : det3 (x 4 - x 0) (x 6 - x 0) (x 1 - x 0) = -oblX2 x 4 * det24 x := by
        rw [h40, h60, h10, det24, vol3_eq_det3]
        simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul]
        ring
      have hperm4 : det3 (x 4 - x 0) (x 6 - x 0) (x 3 - x 2) =
          -det3 (x 3 - x 2) (x 6 - x 4) (x 6 - x 0) := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      rw [hdet41, hperm4] at hcr4
      have hf4_1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
      have h4_32 : ⟪F.N 4, x 3 - x 2⟫ < 0 := by rw [F.inner_sub]; linarith
      have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
      have hmul : (-F.f 4 (x 1)) * (det24 x * det3 (x 3 - x 2) (x 6 - x 4) (x 6 - x 0)) =
          (-⟪F.N 4, x 3 - x 2⟫) * (oblX2 x 4 * (det24 x * det24 x)) := by
        linear_combination -det24 x * hcr4
      have hgt : 0 < (-F.f 4 (x 1)) * (det24 x * det3 (x 3 - x 2) (x 6 - x 4) (x 6 - x 0)) := by
        rw [hmul]; exact mul_pos (neg_pos.mpr h4_32) (mul_pos hb4 hd2)
      exact pos_of_mul_pos_right hgt (neg_pos.mpr hf4_1).le
    · -- i = 2 (3 → 4): `d346(x0)` form
      rw [h2, ha]
      simp [tfC_edge_12346_46_3p_at06m2m, tfR_edge_12346_46_3p_at06m2m, hdetE_eq]
      refine lexPos3_of_strict ?_
      have hperm : det3 (x 4 - x 3) (x 6 - x 4) (x 6 - x 0) =
          det3 (x 6 - x 4) (x 6 - x 3) (x 0 - x 3) := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      have h346 := det3_346_x0x3_neg F hC ht hx3
      rw [← hperm] at h346
      linarith
    · exact absurd rfl hi
    · -- i = 4 (6 → 1): `oblX2 x 4 * (det24 x)^2 > 0`
      rw [h4, ha]
      simp [tfC_edge_12346_46_3p_at06m2m, tfR_edge_12346_46_3p_at06m2m, hdetE_eq]
      refine lexPos3_of_strict ?_
      have h4' : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
          oblX6 x 4 • (x 6 - x 1) := by have := T.rep 4; rw [this]; abel
      have h16 : x 1 - x 6 = -(x 6 - x 1) := by abel
      have h64 : x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) := by abel
      have h60 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
      have hdet : det3 (x 1 - x 6) (x 6 - x 4) (x 6 - x 0) = oblX2 x 4 * det24 x := by
        rw [h16, h64, h4', h60, det24, vol3_eq_det3]
        simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul]
        ring
      have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
      have hval : -(det24 x * (-det3 (x 1 - x 6) (x 6 - x 4) (x 6 - x 0))) =
          oblX2 x 4 * (det24 x * det24 x) := by rw [hdet]; ring
      linarith [mul_pos hb4 hd2]

end Minimality.T24.TailCollar
