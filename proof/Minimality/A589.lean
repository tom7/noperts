module

public import Minimality.A585

/-!
# A589: the third closer `L235` (facet `235`, chord `2-3`, apex `5`, 4-rim `2-3-6-1`) on the R16 tie slice

Referee of Carbon A589 (w727/a589t).  View `V235 = footVec (x 2) (x 3) (x 5) = (x2 - x5) - λ (x2 - x3)`,
`λ = footLam (x 2) (x 3) (x 5)`.  The 4-rim `2 - 3 - 6 - 1` needs only five facet signs (`126`, `236` up;
`012`, `016`, `346` down; `S0xPathUD` with `U = {5, 7}`, `D = {0, 1, 8}`) and three distinct depths
`z3 = z2, z6, z1`.
* `inner_V235`, `n0_V235`, `n1_V235`, `n5_V235`, `n7_V235`, `n8_V235`: the facet signs as 1D conditions on `λ`
  (`236` up unconditionally).
* `l235_close`: the letter from the 1D conditions `L235Rows`.
* `c5_core`, `c8_core`, `z12_core` (pure) and `l235Rows_of_core`: `λ p < d` (`126` up), `346` down and `z1 < z2`
  derived from `016` down, `σ6 < 0`, `B1 ≥ 0`, `(S_n8)`, `M1` (Carbon's derivations).
* `sig6neg_rupert4`: `A585.sig6neg_rupert'''` with `hsplit` widened to
  `LC016Rows F ∨ z2(u4) < z5(u4) ∨ L235Rows F ∨ L235Rows5 F` (SAMPLED: FALSE at exact slice points,
  w727/a589t/uncov.raw; see the report).
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.A589

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.Split
open Minimality.T24.Kenobi Minimality.Cell2LC Minimality.LCCell Minimality.H24K.SAT Minimality.AxM
  Minimality.A584 Minimality.A585

variable {x : Fin 7 → ℝ³}

/-! ### The rim -/

/-- The rim `2 - 3 - 6 - 1`. -/
def r2361 : ZMod 4 → Fin 7 := ![2, 3, 6, 1]

theorem r2361_inj : Function.Injective r2361 := by decide

theorem r2361_path : S0xPathUD s0x_S24 r2361 {5, 7} {0, 1, 8} := by
  unfold S0xPathUD; decide

/-! ### Facet signs at `V235` -/

theorem inner_V235 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, footVec (x 2) (x 3) (x 5)⟫ =
      (F.f t (x 2) - F.f t (x 5)) - footLam (x 2) (x 3) (x 5) * (F.f t (x 2) - F.f t (x 3)) := by
  rw [footVec_eq, inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

/-- `012` down iff `f < λ r`. -/
theorem n0_V235 (F : S0xFac 9 s0x_S24 x)
    (h : oblX6 x 5 < footLam (x 2) (x 3) (x 5) * oblX6 x 3) :
    ⟪F.N 0, footVec (x 2) (x 3) (x 5)⟫ < 0 := by
  have e5 := lcFval F 0 5
  have e3 := lcFval F 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e5 e3
  rw [inner_V235, e5, e3, F.zero 0 2 (by decide)]
  have key : (0 - (0 + oblX0 x 5 * (0 - 0) + oblX2 x 5 * (0 - 0) + oblX6 x 5 * (F.f 0 (x 6) - 0))) -
      footLam (x 2) (x 3) (x 5) * (0 - (0 + oblX0 x 3 * (0 - 0) + oblX2 x 3 * (0 - 0) +
        oblX6 x 3 * (F.f 0 (x 6) - 0))) =
      F.f 0 (x 6) * (footLam (x 2) (x 3) (x 5) * oblX6 x 3 - oblX6 x 5) := by ring
  rw [key]
  exact mul_neg_of_neg_of_pos (F.neg 0 6 (by decide)) (by linarith)

/-- `016` down iff `λ (1 - q) < 1 - e`. -/
theorem n1_V235 (F : S0xFac 9 s0x_S24 x)
    (h : footLam (x 2) (x 3) (x 5) * (1 - oblX2 x 3) < 1 - oblX2 x 5) :
    ⟪F.N 1, footVec (x 2) (x 3) (x 5)⟫ < 0 := by
  have e5 := lcFval F 1 5
  have e3 := lcFval F 1 3
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e5 e3
  rw [inner_V235, e5, e3]
  have key : (F.f 1 (x 2) - (0 + oblX0 x 5 * (0 - 0) + oblX2 x 5 * (F.f 1 (x 2) - 0) + oblX6 x 5 * (0 - 0))) -
      footLam (x 2) (x 3) (x 5) * (F.f 1 (x 2) - (0 + oblX0 x 3 * (0 - 0) + oblX2 x 3 * (F.f 1 (x 2) - 0) +
        oblX6 x 3 * (0 - 0))) =
      F.f 1 (x 2) * ((1 - oblX2 x 5) - footLam (x 2) (x 3) (x 5) * (1 - oblX2 x 3)) := by ring
  rw [key]
  exact mul_neg_of_neg_of_pos (F.neg 1 2 (by decide)) (by linarith)

/-- `126` up iff `λ p < d`. -/
theorem n5_V235 (F : S0xFac 9 s0x_S24 x)
    (h : footLam (x 2) (x 3) (x 5) * oblX0 x 3 < oblX0 x 5) :
    0 < ⟪F.N 5, footVec (x 2) (x 3) (x 5)⟫ := by
  have e5 := lcFval F 5 5
  have e3 := lcFval F 5 3
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5 e3
  rw [inner_V235, e5, e3, F.zero 5 2 (by decide)]
  have key : (0 - (0 + oblX0 x 5 * (F.f 5 (x 0) - 0) + oblX2 x 5 * (0 - 0) + oblX6 x 5 * (0 - 0))) -
      footLam (x 2) (x 3) (x 5) * (0 - (0 + oblX0 x 3 * (F.f 5 (x 0) - 0) + oblX2 x 3 * (0 - 0) +
        oblX6 x 3 * (0 - 0))) =
      F.f 5 (x 0) * (footLam (x 2) (x 3) (x 5) * oblX0 x 3 - oblX0 x 5) := by ring
  rw [key]
  exact mul_pos_of_neg_of_neg (F.neg 5 0 (by decide)) (by linarith)

/-- `236` up, unconditionally. -/
theorem n7_V235 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, footVec (x 2) (x 3) (x 5)⟫ := by
  rw [inner_V235, F.zero 7 2 (by decide), F.zero 7 3 (by decide)]
  have := F.neg 7 5 (by decide)
  linarith

/-- `346` down iff `(1 - λ) f8(x2) < f8(x5)`. -/
theorem n8_V235 (F : S0xFac 9 s0x_S24 x)
    (h : (1 - footLam (x 2) (x 3) (x 5)) * F.f 8 (x 2) < F.f 8 (x 5)) :
    ⟪F.N 8, footVec (x 2) (x 3) (x 5)⟫ < 0 := by
  rw [inner_V235, F.zero 8 3 (by decide)]
  linarith

/-! ### The letter -/

/-- The 1D conditions of the 4-rim `2 - 3 - 6 - 1` at `V235` (`λ = footLam (x 2) (x 3) (x 5)`):
`012` down (`f < λ r`), `016` down (`λ (1 - q) < 1 - e`), `126` up (`λ p < d`), `346` down
(`(1 - λ) f8(x2) < f8(x5)`), and the depths `z1 < z2 < z6` (`z3 = z2` is the tie). -/
def L235Rows {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  oblX6 x 5 < footLam (x 2) (x 3) (x 5) * oblX6 x 3 ∧
  footLam (x 2) (x 3) (x 5) * (1 - oblX2 x 3) < 1 - oblX2 x 5 ∧
  footLam (x 2) (x 3) (x 5) * oblX0 x 3 < oblX0 x 5 ∧
  (1 - footLam (x 2) (x 3) (x 5)) * F.f 8 (x 2) < F.f 8 (x 5) ∧
  ⟪x 1 - x 2, footVec (x 2) (x 3) (x 5)⟫ < 0 ∧ ⟪x 2 - x 6, footVec (x 2) (x 3) (x 5)⟫ < 0

/-- **`L235` (Carbon A589)**: the level-chord letter on facet `235`, chord `2 - 3`, apex `5`, 4-rim
`2 - 3 - 6 - 1`, from `L235Rows`. -/
theorem l235_close (F : S0xFac 9 s0x_S24 x) (h : L235Rows F) : LCTriAny F := by
  obtain ⟨h0, h1, h5, h8, z12, z26⟩ := h
  have hx := Minimality.H24.SAT.inj_of_fac F
  set V := footVec (x 2) (x 3) (x 5) with hV
  have cell : CellAt F {5, 7} {0, 1, 8} V := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact n5_V235 F h5
      · exact n7_V235 F
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact n0_V235 F h0
      · exact n1_V235 F h1
      · exact n8_V235 F h8
  have t23 : ⟪x 2, V⟫ = ⟪x 3, V⟫ := footVec_tie (hx.ne (by decide))
  rw [inner_sub_left] at z12 z26
  have n63 : ⟪x 6, V⟫ ≠ ⟪x 3, V⟫ := by intro h; linarith
  have n31 : ⟪x 3, V⟫ ≠ ⟪x 1, V⟫ := by intro h; linarith
  have n61 : ⟪x 6, V⟫ ≠ ⟪x 1, V⟫ := by intro h; linarith
  have hdist : Function.Injective (skipAt (m := 3) (fun i => ⟪x (r2361 i), V⟫) 0) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij n63 | exact absurd hij.symm n63
      | exact absurd hij n31 | exact absurd hij.symm n31
      | exact absurd hij n61 | exact absurd hij.symm n61
  exact ⟨6, 2, 3, 5, by decide, by decide, by decide,
    lcRows_of_cell_four F (f := 6) (by decide) (by decide) (by decide) r2361 r2361_inj rfl rfl
      (by decide) r2361_path cell (hfac_of_tri F (by decide)) hdist⟩

/-! ### The 5-rim fallback `2 - 3 - 6 - 0 - 1` (`016` up) -/

/-- The rim `2 - 3 - 6 - 0 - 1`. -/
def r23601 : ZMod 5 → Fin 7 := ![2, 3, 6, 0, 1]

theorem r23601_inj : Function.Injective r23601 := by decide

theorem r23601_path : S0xPathUD s0x_S24 r23601 {1, 5, 7} {0, 4, 8} := by
  unfold S0xPathUD; decide

/-- `016` up iff `1 - e < λ (1 - q)`. -/
theorem n1_V235_up (F : S0xFac 9 s0x_S24 x)
    (h : 1 - oblX2 x 5 < footLam (x 2) (x 3) (x 5) * (1 - oblX2 x 3)) :
    0 < ⟪F.N 1, footVec (x 2) (x 3) (x 5)⟫ := by
  have e5 := lcFval F 1 5
  have e3 := lcFval F 1 3
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e5 e3
  rw [inner_V235, e5, e3]
  have key : (F.f 1 (x 2) - (0 + oblX0 x 5 * (0 - 0) + oblX2 x 5 * (F.f 1 (x 2) - 0) + oblX6 x 5 * (0 - 0))) -
      footLam (x 2) (x 3) (x 5) * (F.f 1 (x 2) - (0 + oblX0 x 3 * (0 - 0) + oblX2 x 3 * (F.f 1 (x 2) - 0) +
        oblX6 x 3 * (0 - 0))) =
      F.f 1 (x 2) * ((1 - oblX2 x 5) - footLam (x 2) (x 3) (x 5) * (1 - oblX2 x 3)) := by ring
  rw [key]
  exact mul_pos_of_neg_of_neg (F.neg 1 2 (by decide)) (by linarith)

/-- The rows of the 5-rim `2 - 3 - 6 - 0 - 1`: `012` down, `016` UP (`1 - e < λ (1 - q)`), `126` up, `346` down,
`046` down (as a facet sign), depths `z0 < z1 < z2 (= z3) < z6`. -/
def L235Rows5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  oblX6 x 5 < footLam (x 2) (x 3) (x 5) * oblX6 x 3 ∧
  1 - oblX2 x 5 < footLam (x 2) (x 3) (x 5) * (1 - oblX2 x 3) ∧
  footLam (x 2) (x 3) (x 5) * oblX0 x 3 < oblX0 x 5 ∧
  (1 - footLam (x 2) (x 3) (x 5)) * F.f 8 (x 2) < F.f 8 (x 5) ∧
  ⟪F.N 4, footVec (x 2) (x 3) (x 5)⟫ < 0 ∧
  ⟪x 0 - x 1, footVec (x 2) (x 3) (x 5)⟫ < 0 ∧ ⟪x 1 - x 2, footVec (x 2) (x 3) (x 5)⟫ < 0 ∧
  ⟪x 2 - x 6, footVec (x 2) (x 3) (x 5)⟫ < 0

/-- **`L235`, 5-rim `2 - 3 - 6 - 0 - 1`** (Carbon A589's fallback when `016` flips up). -/
theorem l235_close5 (F : S0xFac 9 s0x_S24 x) (h : L235Rows5 F) : LCTriAny F := by
  obtain ⟨h0, h1, h5, h8, h4, z01, z12, z26⟩ := h
  have hx := Minimality.H24.SAT.inj_of_fac F
  set V := footVec (x 2) (x 3) (x 5) with hV
  have cell : CellAt F {1, 5, 7} {0, 4, 8} V := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact n1_V235_up F h1
      · exact n5_V235 F h5
      · exact n7_V235 F
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact n0_V235 F h0
      · exact h4
      · exact n8_V235 F h8
  have t23 : ⟪x 2, V⟫ = ⟪x 3, V⟫ := footVec_tie (hx.ne (by decide))
  rw [inner_sub_left] at z01 z12 z26
  have l06 : ⟪x 0, V⟫ < ⟪x 6, V⟫ := by linarith
  have l13 : ⟪x 1, V⟫ < ⟪x 3, V⟫ := by linarith
  have n36 : ⟪x 3, V⟫ ≠ ⟪x 6, V⟫ := by intro h; linarith
  have n30 : ⟪x 3, V⟫ ≠ ⟪x 0, V⟫ := by intro h; linarith
  have n31 : ⟪x 3, V⟫ ≠ ⟪x 1, V⟫ := by intro h; linarith
  have n60 : ⟪x 6, V⟫ ≠ ⟪x 0, V⟫ := by intro h; linarith
  have n61 : ⟪x 6, V⟫ ≠ ⟪x 1, V⟫ := by intro h; linarith
  have n01 : ⟪x 0, V⟫ ≠ ⟪x 1, V⟫ := by intro h; linarith
  have hinj : Function.Injective (skipAt (m := 4) (fun i => ⟪x (r23601 i), V⟫) 0) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij n36 | exact absurd hij.symm n36
      | exact absurd hij n30 | exact absurd hij.symm n30
      | exact absurd hij n31 | exact absurd hij.symm n31
      | exact absurd hij n60 | exact absurd hij.symm n60
      | exact absurd hij n61 | exact absurd hij.symm n61
      | exact absurd hij n01 | exact absurd hij.symm n01
  have hU : IsCyclicUnimodal (skipAt (m := 4) (fun i => ⟪x (r23601 i), V⟫) 0) :=
    uni4_B hinj l06 (Or.inl l13)
  exact ⟨6, 2, 3, 5, by decide, by decide, by decide,
    lcRows_of_cell F (f := 6) (by decide) (by decide) (by decide) (N := 4) (by norm_num) r23601
      r23601_inj rfl rfl (by decide) r23601_path cell (hfac_of_tri F (by decide)) hU⟩

/-! ### Carbon's derivations (pure cores) -/

/-- `016` down + `σ6 < 0` + `B1 = r (1 - e) - f (1 - q) ≥ 0` ⇒ `λ p < d` (`126` up). -/
theorem c5_core {lam p q r d e f : ℝ} (hp : 0 < p) (hd : 0 < d) (hq : q ≤ 1)
    (h1 : lam * (1 - q) < 1 - e) (hσ : (p + r) * (1 - e) < (d + f) * (1 - q))
    (hB : f * (1 - q) ≤ r * (1 - e)) : lam * p < d := by
  have hA : p * (1 - e) < d * (1 - q) := by linarith
  have hq1 : q < 1 := by
    rcases lt_or_eq_of_le hq with h | h
    · exact h
    · subst h; nlinarith
  rcases le_or_gt lam 0 with hl | hl
  · nlinarith
  · have k : p * (lam * (1 - q)) < p * (1 - e) := mul_lt_mul_of_pos_left h1 hp
    have k2 : (lam * p) * (1 - q) < d * (1 - q) := by nlinarith
    exact lt_of_mul_lt_mul_right k2 (by linarith)

/-- `016` down + `σ6 < 0` + `q ≤ 1` ⇒ `q < 1`. -/
theorem q_lt_one_core {lam p q r d e f : ℝ} (hpr : 0 < p + r) (hq : q ≤ 1)
    (h1 : lam * (1 - q) < 1 - e) (hσ : (p + r) * (1 - e) < (d + f) * (1 - q)) : q < 1 := by
  rcases lt_or_eq_of_le hq with h | h
  · exact h
  · subst h; nlinarith

/-- `016` down + `(S_n8)` ⇒ `346` down (`F_i = f8(x_i)`, `f8(x3) = f8(x4) = f8(x6) = 0`). -/
theorem c8_core {lam p q r d e f F0 F1 F2 F5 : ℝ} (hF2 : F2 < 0) (hq : q < 1)
    (e3 : 0 = F1 + p * (F0 - F1) + q * (F2 - F1) + r * (0 - F1))
    (e5 : F5 = F1 + d * (F0 - F1) + e * (F2 - F1) + f * (0 - F1))
    (h1 : lam * (1 - q) < 1 - e)
    (hS : (-F1) * (r * (1 - e) - f * (1 - q)) ≤ (F0 - F1) * (d * (1 - q) - p * (1 - e))) :
    (1 - lam) * F2 < F5 := by
  have id : (1 - q) * F5 - (e - q) * F2 =
      (F0 - F1) * (d * (1 - q) - p * (1 - e)) - (-F1) * (r * (1 - e) - f * (1 - q)) := by
    linear_combination (1 - q) * e5 - (1 - e) * e3
  have k : 0 < F2 * (lam * (1 - q) - (1 - e)) := mul_pos_of_neg_of_neg hF2 (by linarith)
  have k2 : (1 - q) * ((1 - lam) * F2) < (1 - q) * F5 := by nlinarith
  exact lt_of_mul_lt_mul_left k2 (by linarith)

/-- `z1 < z2` at `V235`: `z2 - z1 = -(d - λ p) G01 + (1 - e - λ (1 - q)) G11 + (λ r - f) G12 > 0` from `012`,
`016` down, `σ6 < 0`, `G01 ≤ 0`, `G11 > 0` and `M1` (`G01 ≤ G12`). -/
theorem z12_core {lam p q r d e f G01 G11 G12 : ℝ} (hpr : 0 < p + r) (hq : q ≤ 1)
    (h0 : f < lam * r) (h1 : lam * (1 - q) < 1 - e) (hσ : (p + r) * (1 - e) < (d + f) * (1 - q))
    (hG01 : G01 ≤ 0) (hG11 : 0 < G11) (hM1 : G01 ≤ G12) :
    0 < -(d - lam * p) * G01 + (1 - e - lam * (1 - q)) * G11 + (lam * r - f) * G12 := by
  have hq1 := q_lt_one_core hpr hq h1 hσ
  have hK : 0 < (d + f) - lam * (p + r) := by
    have : (p + r) * (lam * (1 - q)) < (p + r) * (1 - e) := mul_lt_mul_of_pos_left h1 hpr
    have k : 0 < (1 - q) * ((d + f) - lam * (p + r)) := by nlinarith
    exact pos_of_mul_pos_right k (by linarith)
  have t1 : 0 ≤ (lam * r - f) * (G12 - G01) := mul_nonneg (by linarith) (by linarith)
  have t2 : 0 ≤ ((d + f) - lam * (p + r)) * (-G01) := mul_nonneg hK.le (by linarith)
  have t3 : 0 < (1 - e - lam * (1 - q)) * G11 := mul_pos (by linarith) hG11
  nlinarith

/-- Instances (`λ = p = q = r = e = 1/2`, `d = 1`, `f = 1/10`; `G01 = G12 = 0`, `G11 = 1`;
`F0 = 0`, `F1 = F2 = -1`, `F5 = 1/10`). -/
example : (1/2 : ℝ) * (1/2) < 1 :=
  c5_core (lam := 1/2) (p := 1/2) (q := 1/2) (r := 1/2) (d := 1) (e := 1/2) (f := 1/10) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (1/2 : ℝ) < 1 :=
  q_lt_one_core (lam := 1/2) (p := 1/2) (q := 1/2) (r := 1/2) (d := 1) (e := 1/2) (f := 1/10) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

example : (1 - 1/2 : ℝ) * (-1) < 1/10 :=
  c8_core (lam := 1/2) (p := 1/2) (q := 1/2) (r := 1/2) (d := 1) (e := 1/2) (f := 1/10) (F0 := 0) (F1 := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (0 : ℝ) < -(1 - 1/2 * (1/2)) * 0 + (1 - 1/2 - 1/2 * (1 - 1/2)) * 1 + (1/2 * (1/2) - 1/10) * 0 :=
  z12_core (lam := 1/2) (p := 1/2) (q := 1/2) (r := 1/2) (d := 1) (e := 1/2) (f := 1/10) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Bridges -/

/-- `z2 - z1` at `V235` in frame form. -/
theorem z21_V235 (F : S0xFac 9 s0x_S24 x) :
    ⟪x 2 - x 1, footVec (x 2) (x 3) (x 5)⟫ =
      -(oblX0 x 5 - footLam (x 2) (x 3) (x 5) * oblX0 x 3) * ⟪x 0 - x 1, x 2 - x 1⟫ +
      (1 - oblX2 x 5 - footLam (x 2) (x 3) (x 5) * (1 - oblX2 x 3)) * ⟪x 2 - x 1, x 2 - x 1⟫ +
      (footLam (x 2) (x 3) (x 5) * oblX6 x 3 - oblX6 x 5) * ⟪x 2 - x 1, x 6 - x 1⟫ := by
  obtain ⟨-, -, -, -, -, -, o20, o22, o26, -, -, -⟩ := Minimality.Cell2LC.obl_valsC F
  have a := z_diff F 2 5 (x 2 - x 1)
  have b := z_diff F 2 3 (x 2 - x 1)
  rw [o20, o22, o26] at a b
  rw [footVec_eq, inner_sub_right, real_inner_smul_right, real_inner_comm (x 2 - x 5) (x 2 - x 1),
    real_inner_comm (x 2 - x 3) (x 2 - x 1), a, b, real_inner_comm (x 2 - x 1) (x 6 - x 1)]
  ring

/-- Carbon's smaller hypothesis set: `012`, `016` down, `B1 ≥ 0`, `(S_n8)` (multiplied by `-f8(x1) > 0`),
`M1` (`h12 ≤ h01`) and `z2 < z6`. -/
def L235Core {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  oblX6 x 5 < footLam (x 2) (x 3) (x 5) * oblX6 x 3 ∧
  footLam (x 2) (x 3) (x 5) * (1 - oblX2 x 3) < 1 - oblX2 x 5 ∧
  oblX6 x 5 * (1 - oblX2 x 3) ≤ oblX6 x 3 * (1 - oblX2 x 5) ∧
  (-F.f 8 (x 1)) * (oblX6 x 3 * (1 - oblX2 x 5) - oblX6 x 5 * (1 - oblX2 x 3)) ≤
    (F.f 8 (x 0) - F.f 8 (x 1)) * (oblX0 x 5 * (1 - oblX2 x 3) - oblX0 x 3 * (1 - oblX2 x 5)) ∧
  ⟪x 0 - x 1, x 2 - x 1⟫ ≤ ⟪x 2 - x 1, x 6 - x 1⟫ ∧
  ⟪x 2 - x 6, footVec (x 2) (x 3) (x 5)⟫ < 0

/-- `L235Core ⇒ L235Rows` on `σ6 < 0` (`CbarIn`), `q ≤ 1`, `OB1`. -/
theorem l235Rows_of_core (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : T24.CbarIn x)
    (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0) (hq : oblX2 x 3 ≤ 1) (h : L235Core F) : L235Rows F := by
  obtain ⟨h0, h1, hB, hS, hM1, z26⟩ := h
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hr : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hd : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hσ' := sig6_form F hC hσ
  have hq1 := q_lt_one_core (by linarith) hq h1 hσ'
  have h5 := c5_core hp hd hq h1 hσ' hB
  have e3 := lcFval F 8 3
  have e5 := lcFval F 8 5
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 6 (by decide)] at e5
  have h8 := c8_core (F.neg 8 2 (by decide)) hq1 e3 e5 h1 hS
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hG11 : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (hx.ne (show (2 : Fin 7) ≠ 1 by decide)))
  have z := z12_core (by linarith) hq h0 h1 hσ' hO.1 hG11 hM1
  have z12 : ⟪x 1 - x 2, footVec (x 2) (x 3) (x 5)⟫ < 0 := by
    have : x 1 - x 2 = -(x 2 - x 1) := by abel
    rw [this, inner_neg_left, z21_V235 F]; linarith
  exact ⟨h0, h1, h5, h8, z12, z26⟩

/-! ### The 3-way slice theorem -/

/-- **`sig6neg_rupert4`**: `A585.sig6neg_rupert'''` with `hsplit` widened by the third closer:
`LC016Rows F ∨ z2(u4) < z5(u4) ∨ L235Rows F ∨ L235Rows5 F` (SAMPLED: FALSE at 20 exact slice points,
w727/a589t/uncov.raw; see the report). -/
theorem sig6neg_rupert4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : LC126Red.HoleRows x) (hq : TailK2Close.Yf x 3 1 ≤ 1) (hr : TailK2Close.Yf x 3 2 < 1)
    (hpr : 1 ≤ TailK2Close.Yf x 3 0 + TailK2Close.Yf x 3 2)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR16 : LC126Red.R16 ⟪F.N 2, FootView126.V126 x⟫ ⟪F.N 3, FootView126.V126 x⟫
      ⟪F.N 4, FootView126.V126 x⟫ ⟪F.N 6, FootView126.V126 x⟫ ⟪F.N 8, FootView126.V126 x⟫
      (FootView126.h126 x 5))
    (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0) (ha : oblX0 x 4 < 1) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h2 : Cell2LC.Uu x < omega5 x * Cell2LC.Vv x) (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x)
    (hS : A585Shape x)
    (hsplit : LC016Rows F ∨ 0 < ⟪x 5 - x 2, x 4 - x 0⟫ ∨ L235Rows F ∨ L235Rows5 F) :
    Gen.LexAny F ∨ Gen.SplitAny F ∨ LCTriAny F := by
  rcases hsplit with hL | h1 | hL235 | hL5
  · exact sig6neg_rupert''' F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 hS (Or.inl hL)
  · exact sig6neg_rupert''' F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 hS (Or.inr h1)
  · exact Or.inr (Or.inr (l235_close F hL235))
  · exact Or.inr (Or.inr (l235_close5 F hL5))

end Minimality.A589
