module

public import MathlibSubset
public import Minimality.A585
public import Minimality.Cell2Corner
public import Minimality.U36f

@[expose] public section

/-!
# a609t: ONE view `V236` for the whole `sigma6 < 0` tie slice, modulo one residue (Carbon A609)

`V236 = footVec (x 2) (x 6) (x 3)`, `lam = footLam (x 2) (x 6) (x 3)`.
* `lam_lt_r`: `lam < r = oblX6 x 3` (ring identity + `HoleRows.0` + PD; `Y` cancels).
* `sig6_V236`: the six unconditional facet signs `N0, N1, N5 > 0`, `N3, N6, N8 < 0`.
* `q1_close .. q4_close`: the four `(N2, N4)` quadrants, rims `![2,6,0]`, `![2,6,0,5]`, `![2,6,4,0]`,
  `![2,6,4,0,5]` (quadrants 1-3: pairwise distinct depths; quadrant 4: the depths do not alternate).
* `Residue236 F` (`N2 > 0, N4 > 0`, depths of `6, 4, 0, 5` alternate), `Nondeg236 F` (sign / depth distinctness).
* `sig6neg_rupert11`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.H24K.SAT
  Minimality.T24.Kenobi Minimality.Split Minimality.LCCell Minimality.Cell2LC

namespace Minimality.U36g

variable {x : Fin 7 → ℝ³}

/-! ### `1 - q < lam < r` (tie-free, A611 Sec. 2) -/

/-- strict Cauchy-Schwarz from independence. -/
private theorem gram2_pos (u v : ℝ³) (hu : 0 < ⟪u, u⟫) (hind : ∀ α β : ℝ, β ≠ 0 → α • u + β • v ≠ 0) :
    ⟪u, v⟫ ^ 2 < ⟪u, u⟫ * ⟪v, v⟫ := by
  have hC := real_inner_mul_inner_self_le u v
  by_contra hn
  have h0 : ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 = 0 := by nlinarith
  have hww : ⟪⟪u, u⟫ • v - ⟪u, v⟫ • u, ⟪u, u⟫ • v - ⟪u, v⟫ • u⟫ = 0 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    have e3 : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm _ _
    rw [e3]; nlinarith only [h0, hu, hC]
  have hz := inner_self_eq_zero.1 hww
  exact hind (-⟪u, v⟫) ⟪u, u⟫ hu.ne' (by rw [← hz]; module)

private theorem pdY (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    ⟪x 0 - x 1, x 6 - x 1⟫ ^ 2 < ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ := by
  obtain ⟨-, hg, -, -, -, -⟩ := A585.slice_data F hO
  have hdet := T24.HC.det3_e026_ne F
  refine gram2_pos _ _ hg (fun α β hβ h => hdet ?_)
  exact det3_eq_zero_of_lin (α := α) (β := 0) (γ := β) (by rw [← h]; simp) (by tauto)

private theorem pdX (F : S0xFac 9 s0x_S24 x) :
    ⟪x 0 - x 1, x 2 - x 1⟫ ^ 2 < ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ := by
  have h := C2E9.c2_gram_pos F
  simp only [C2E9.cG00, C2E9.cG11, C2E9.ch01] at h
  linarith only [h]

private theorem pd_core {o3 g X i : ℝ} (hX : 0 < X) (h0 : 0 ≤ -g + o3 * X + (o3 - 1) * i) (hpd : i ^ 2 < g * X)
    (hi : 0 ≤ i) : i < o3 * X := by
  have h1 : 0 < (X + i) * (o3 * X - i) := by nlinarith [mul_nonneg hX.le h0]
  have := (pos_iff_pos_of_mul_pos h1).1 (by linarith)
  linarith

theorem lam_core_gen {p q r o3 g X Y i j k lam : ℝ} (hp : 0 < p) (ho : p * o3 = q + r - 1)
    (hden : 0 < X + Y + 2 * k)
    (hlam : lam * (X + Y + 2 * k) = p * (i - j) + (1 - q) * (X + k) + r * (Y + k))
    (h0 : 0 ≤ -g + o3 * X + (o3 - 1) * i) (h4 : 0 ≤ -g + o3 * Y + (o3 - 1) * j) (hg : 0 < g)
    (pdX : i ^ 2 < g * X) (pdY : j ^ 2 < g * Y) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) :
    1 - q < lam ∧ lam < r := by
  have hX : 0 < X := by
    by_contra hX
    push Not at hX
    linarith only [sq_nonneg i, mul_nonpos_of_nonneg_of_nonpos hg.le hX, pdX, hg, hX]
  have hY : 0 < Y := by
    by_contra hY
    push Not at hY
    linarith only [sq_nonneg j, mul_nonpos_of_nonneg_of_nonpos hg.le hY, pdY, hg, hY]
  have ho3 : 0 < o3 := by
    by_contra hc
    push Not at hc
    linarith only [mul_nonpos_of_nonneg_of_nonpos hX.le hc, mul_nonneg hi hX.le,
      mul_nonneg hi (neg_nonneg.2 hc), h0, hg, hi, hX, hc]
  have a2 := pd_core hX h0 pdX hi
  have a1 := pd_core hY h4 pdY hj
  have k1 : (lam - (1 - q)) * (X + Y + 2 * k) = p * ((o3 * Y - j) + o3 * k + i) := by
    linear_combination hlam - (Y + k) * ho
  have k2 : (r - lam) * (X + Y + 2 * k) = p * ((o3 * X - i) + o3 * k + j) := by
    linear_combination (-1) * hlam - (X + k) * ho
  have m1 : 0 < (lam - (1 - q)) * (X + Y + 2 * k) := by
    rw [k1]; exact mul_pos hp (by linarith only [mul_nonneg ho3.le hk, hi, a1, ho3, hk])
  have m2 : 0 < (r - lam) * (X + Y + 2 * k) := by
    rw [k2]; exact mul_pos hp (by linarith only [mul_nonneg ho3.le hk, hj, a2, ho3, hk])
  have := (pos_iff_pos_of_mul_pos m1).2 hden
  have := (pos_iff_pos_of_mul_pos m2).2 hden
  constructor <;> linarith

private theorem holeRow0_frame (hR : LC126Red.HoleRows x) :
    0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      (omega3 x - 1) * -⟪x 0 - x 1, x 2 - x 1⟫ := by
  have h := hR.1
  have g00 : TailK2Close.Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [TailK2Close.Gm, CoverOB1.frameGram]
  have g11 : TailK2Close.Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := by simp [TailK2Close.Gm, CoverOB1.frameGram]
  have g01 : TailK2Close.Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [TailK2Close.Gm, CoverOB1.frameGram]
  rw [g00, g11, g01] at h
  exact h

/-- **A611 Sec. 2**: `1 - q < lam < r` at `V236`, with NO tie (all of Cell 1). -/
theorem lam_bounds (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) :
    1 - oblX2 x 3 < footLam (x 2) (x 6) (x 3) ∧ footLam (x 2) (x 6) (x 3) < oblX6 x 3 := by
  have T := T24.M4.type24OfFac F
  have hx := Minimality.H24.SAT.inj_of_fac F
  obtain ⟨-, hg, -, -, h01, h02⟩ := A585.slice_data F hO
  have h12 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
  have ho3 : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by linarith [T.eq3]
  have hd : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hN := U36f.num_expand F
  have hD := U36f.den_expand (x := x)
  have c := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  have hlam : footLam (x 2) (x 6) (x 3) * ⟪x 2 - x 6, x 2 - x 6⟫ = ⟪x 2 - x 3, x 2 - x 6⟫ := by
    unfold footLam; field_simp
  have hpdY := pdY F hO
  have hpdX := pdX F
  refine lam_core_gen (g := ⟪x 0 - x 1, x 0 - x 1⟫) (X := ⟪x 2 - x 1, x 2 - x 1⟫)
    (Y := ⟪x 6 - x 1, x 6 - x 1⟫) (i := -⟪x 0 - x 1, x 2 - x 1⟫) (j := -⟪x 0 - x 1, x 6 - x 1⟫)
    (k := -⟪x 2 - x 1, x 6 - x 1⟫)
    (o3 := omega3 x) (T.X0_pos (v := 3) (by decide)) ho3 (by rw [hD] at hd; linarith) ?_
    (holeRow0_frame hR) (U36f.holeRow4_frame hR) hg (by linarith only [hpdX, hpdY]) (by linarith only [hpdY, hpdX])
    (by linarith) (by linarith) (by linarith)
  rw [hD, hN] at hlam; linear_combination hlam - oblX6 x 3 * c

/-! ### facet signs at `V236` -/

/-- the unconditional six signs -/
def Sig6 (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, footVec (x 2) (x 6) (x 3)⟫ ∧ 0 < ⟪F.N 1, footVec (x 2) (x 6) (x 3)⟫ ∧
  0 < ⟪F.N 5, footVec (x 2) (x 6) (x 3)⟫ ∧ ⟪F.N 3, footVec (x 2) (x 6) (x 3)⟫ < 0 ∧
  ⟪F.N 6, footVec (x 2) (x 6) (x 3)⟫ < 0 ∧ ⟪F.N 8, footVec (x 2) (x 6) (x 3)⟫ < 0

theorem n0_V236 (F : S0xFac 9 s0x_S24 x) (h : footLam (x 2) (x 6) (x 3) < oblX6 x 3) :
    0 < ⟪F.N 0, footVec (x 2) (x 6) (x 3)⟫ := by
  rw [U36f.inner_V236, F.zero 0 2 (by decide), lcFval F 0 3, F.zero 0 0 (by decide), F.zero 0 1 (by decide),
    F.zero 0 2 (by decide)]
  have := F.neg 0 6 (by decide)
  linarith only [mul_pos (sub_pos.2 h) (neg_pos.2 this), h, this]

theorem n8_V236 (F : S0xFac 9 s0x_S24 x) (h1 : footLam (x 2) (x 6) (x 3) < 1) :
    ⟪F.N 8, footVec (x 2) (x 6) (x 3)⟫ < 0 := by
  rw [U36f.inner_V236, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]
  have := F.neg 8 2 (by decide)
  linarith only [mul_pos (sub_pos.2 h1) (neg_pos.2 this), h1, this]

/-! ### the four quadrants -/

def rim260 : ZMod 3 → Fin 7 := ![2, 6, 0]
def rim2640 : ZMod 4 → Fin 7 := ![2, 6, 4, 0]
def rim26405 : ZMod 5 → Fin 7 := ![2, 6, 4, 0, 5]

private theorem rim260_inj : Function.Injective rim260 := by decide
private theorem rim2640_inj : Function.Injective rim2640 := by decide
private theorem rim26405_inj : Function.Injective rim26405 := by decide

private theorem rim260_path : S0xPathUD s0x_S24 rim260 {0, 1, 5} {2, 4} := by unfold S0xPathUD; decide
private theorem rim2640_path : S0xPathUD s0x_S24 rim2640 {0, 4, 5} {2, 3, 8} := by unfold S0xPathUD; decide
private theorem rim26405_path : S0xPathUD s0x_S24 rim26405 {2, 4, 5} {3, 6, 8} := by unfold S0xPathUD; decide

private theorem unimodal_two (z : ZMod 2 → ℝ) (hinj : Function.Injective z) : IsCyclicUnimodal z := by
  have h01 : z 0 ≠ z 1 := fun h => absurd (hinj h) (by decide)
  by_cases h : z 1 < z 0
  · refine isCyclicUnimodal_of_top (le_refl 2) hinj 0 ?_
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · left; exact h
  · have h' : z 0 < z 1 := lt_of_le_of_ne (not_lt.1 h) h01
    refine isCyclicUnimodal_of_top (le_refl 2) hinj 1 ?_
    intro i hi
    fin_cases i
    · left; exact h'
    · exact absurd rfl hi

variable {F : S0xFac 9 s0x_S24 x}

/-- Quadrant 1: `N2 < 0, N4 < 0`, 3-rim `2 - 6 - 0`. -/
theorem q1_close (hS : Sig6 F) (h2 : ⟪F.N 2, footVec (x 2) (x 6) (x 3)⟫ < 0)
    (h4 : ⟪F.N 4, footVec (x 2) (x 6) (x 3)⟫ < 0)
    (n60 : ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 0, footVec (x 2) (x 6) (x 3)⟫) : LCTriAny F := by
  obtain ⟨s0, s1, s5, s3, s6, s8⟩ := hS
  have hx := Minimality.H24.SAT.inj_of_fac F
  have cell : CellAt F {0, 1, 5} {2, 4} (footVec (x 2) (x 6) (x 3)) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
  have hdist : Function.Injective (skipAt (m := 2) (fun i => ⟪x (rim260 i), footVec (x 2) (x 6) (x 3)⟫) 0) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij n60 | exact absurd hij.symm n60
  exact ⟨7, 2, 6, 3, by decide, by decide, by decide,
    lcRows_of_cell F (f := 7) (by decide) (by decide) (by decide) (N := 2) (by norm_num) rim260 rim260_inj rfl rfl
      (by decide) rim260_path cell (hfac_of_tri F (by decide)) (unimodal_two _ hdist)⟩

/-- Quadrant 2: `N2 > 0, N4 < 0`, 4-rim `2 - 6 - 0 - 5` (`U36f`). -/
theorem q2_close (hS : Sig6 F) (h2 : 0 < ⟪F.N 2, footVec (x 2) (x 6) (x 3)⟫)
    (h4 : ⟪F.N 4, footVec (x 2) (x 6) (x 3)⟫ < 0)
    (n60 : ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 0, footVec (x 2) (x 6) (x 3)⟫)
    (n65 : ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 5, footVec (x 2) (x 6) (x 3)⟫)
    (n05 : ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 5, footVec (x 2) (x 6) (x 3)⟫) : LCTriAny F := by
  obtain ⟨s0, s1, s5, s3, s6, s8⟩ := hS
  have hx := Minimality.H24.SAT.inj_of_fac F
  have cell : CellAt F {1, 2, 5} {3, 4, 6} (footVec (x 2) (x 6) (x 3)) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
  have hdist : Function.Injective
      (skipAt (m := 3) (fun i => ⟪x (U36f.r2605 i), footVec (x 2) (x 6) (x 3)⟫) 0) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij n60 | exact absurd hij.symm n60
      | exact absurd hij n65 | exact absurd hij.symm n65
      | exact absurd hij n05 | exact absurd hij.symm n05
  exact ⟨7, 2, 6, 3, by decide, by decide, by decide,
    lcRows_of_cell_four F (f := 7) (by decide) (by decide) (by decide) U36f.r2605 U36f.r2605_inj rfl rfl
      (by decide) U36f.r2605_path cell (hfac_of_tri F (by decide)) hdist⟩

/-- Quadrant 3: `N2 < 0, N4 > 0`, 4-rim `2 - 6 - 4 - 0`. -/
theorem q3_close (hS : Sig6 F) (h2 : ⟪F.N 2, footVec (x 2) (x 6) (x 3)⟫ < 0)
    (h4 : 0 < ⟪F.N 4, footVec (x 2) (x 6) (x 3)⟫)
    (n64 : ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 4, footVec (x 2) (x 6) (x 3)⟫)
    (n60 : ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 0, footVec (x 2) (x 6) (x 3)⟫)
    (n40 : ⟪x 4, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 0, footVec (x 2) (x 6) (x 3)⟫) : LCTriAny F := by
  obtain ⟨s0, s1, s5, s3, s6, s8⟩ := hS
  have hx := Minimality.H24.SAT.inj_of_fac F
  have cell : CellAt F {0, 4, 5} {2, 3, 8} (footVec (x 2) (x 6) (x 3)) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
  have hdist : Function.Injective
      (skipAt (m := 3) (fun i => ⟪x (rim2640 i), footVec (x 2) (x 6) (x 3)⟫) 0) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij n64 | exact absurd hij.symm n64
      | exact absurd hij n60 | exact absurd hij.symm n60
      | exact absurd hij n40 | exact absurd hij.symm n40
  exact ⟨7, 2, 6, 3, by decide, by decide, by decide,
    lcRows_of_cell_four F (f := 7) (by decide) (by decide) (by decide) rim2640 rim2640_inj rfl rfl
      (by decide) rim2640_path cell (hfac_of_tri F (by decide)) hdist⟩

/-- The depth alternation of the 5-rim `6, 4, 0, 5` at `V236`. -/
def Alt236 (x : Fin 7 → ℝ³) : Prop :=
  max ⟪x 4, footVec (x 2) (x 6) (x 3)⟫ ⟪x 5, footVec (x 2) (x 6) (x 3)⟫ <
      min ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ ∨
    max ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ <
      min ⟪x 4, footVec (x 2) (x 6) (x 3)⟫ ⟪x 5, footVec (x 2) (x 6) (x 3)⟫

/-- Quadrant 4: `N2 > 0, N4 > 0`, 5-rim `2 - 6 - 4 - 0 - 5`, depths not alternating. -/
theorem q4_close (hS : Sig6 F) (h2 : 0 < ⟪F.N 2, footVec (x 2) (x 6) (x 3)⟫)
    (h4 : 0 < ⟪F.N 4, footVec (x 2) (x 6) (x 3)⟫)
    (n64 : ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 4, footVec (x 2) (x 6) (x 3)⟫)
    (n60 : ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 0, footVec (x 2) (x 6) (x 3)⟫)
    (n65 : ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 5, footVec (x 2) (x 6) (x 3)⟫)
    (n40 : ⟪x 4, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 0, footVec (x 2) (x 6) (x 3)⟫)
    (n45 : ⟪x 4, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 5, footVec (x 2) (x 6) (x 3)⟫)
    (n05 : ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 5, footVec (x 2) (x 6) (x 3)⟫)
    (hA : ¬ Alt236 x) : LCTriAny F := by
  obtain ⟨s0, s1, s5, s3, s6, s8⟩ := hS
  have hx := Minimality.H24.SAT.inj_of_fac F
  have cell : CellAt F {2, 4, 5} {3, 6, 8} (footVec (x 2) (x 6) (x 3)) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
  set V := footVec (x 2) (x 6) (x 3) with hV
  set z : ZMod 4 → ℝ := skipAt (m := 4) (fun i => ⟪x (rim26405 i), V⟫) 0 with hz
  have e0 : z 0 = ⟪x 6, V⟫ := rfl
  have e1 : z 1 = ⟪x 4, V⟫ := rfl
  have e2 : z 2 = ⟪x 0, V⟫ := rfl
  have e3 : z 3 = ⟪x 5, V⟫ := rfl
  have hdist : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; first
          | exact n64 hij | exact n64 hij.symm | exact n60 hij | exact n60 hij.symm
          | exact n65 hij | exact n65 hij.symm | exact n40 hij | exact n40 hij.symm
          | exact n45 hij | exact n45 hij.symm | exact n05 hij | exact n05 hij.symm)
  have hU : IsCyclicUnimodal z := by
    refine RimCell.isCyclicUnimodal_four z hdist ?_ ?_
    · rw [e0, e1, e2, e3]
      by_contra hc
      push Not at hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      have l1 : ⟪x 4, V⟫ < ⟪x 6, V⟫ := lt_of_le_of_ne c1 n64.symm
      have l2 : ⟪x 5, V⟫ < ⟪x 6, V⟫ := lt_of_le_of_ne c2 n65.symm
      have l3 : ⟪x 4, V⟫ < ⟪x 0, V⟫ := lt_of_le_of_ne c3 n40
      have l4 : ⟪x 5, V⟫ < ⟪x 0, V⟫ := lt_of_le_of_ne c4 n05.symm
      exact hA (Or.inl (max_lt (lt_min l1 l3) (lt_min l2 l4)))
    · rw [e0, e1, e2, e3]
      by_contra hc
      push Not at hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      have l1 : ⟪x 6, V⟫ < ⟪x 4, V⟫ := lt_of_le_of_ne c1 n64
      have l2 : ⟪x 6, V⟫ < ⟪x 5, V⟫ := lt_of_le_of_ne c2 n65
      have l3 : ⟪x 0, V⟫ < ⟪x 4, V⟫ := lt_of_le_of_ne c3 n40.symm
      have l4 : ⟪x 0, V⟫ < ⟪x 5, V⟫ := lt_of_le_of_ne c4 n05
      exact hA (Or.inr (max_lt (lt_min l1 l2) (lt_min l3 l4)))
  exact ⟨7, 2, 6, 3, by decide, by decide, by decide,
    lcRows_of_cell F (f := 7) (by decide) (by decide) (by decide) (N := 4) (by norm_num) rim26405 rim26405_inj
      rfl rfl (by decide) rim26405_path cell (hfac_of_tri F (by decide)) hU⟩

/-! ### the residue and the slice theorem -/

/-- **`Residue236`**: `N2 > 0 ∧ N4 > 0` at `V236` and the depths of the rim `6, 4, 0, 5` alternate. -/
def Residue236 (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 2, footVec (x 2) (x 6) (x 3)⟫ ∧ 0 < ⟪F.N 4, footVec (x 2) (x 6) (x 3)⟫ ∧ Alt236 x

/-- Sign / depth distinctness at `V236` (codimension-one ties, excluded). -/
def Nondeg236 (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 2, footVec (x 2) (x 6) (x 3)⟫ ≠ 0 ∧ ⟪F.N 4, footVec (x 2) (x 6) (x 3)⟫ ≠ 0 ∧
  ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 4, footVec (x 2) (x 6) (x 3)⟫ ∧
  ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ ∧
  ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 5, footVec (x 2) (x 6) (x 3)⟫ ∧
  ⟪x 4, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ ∧
  ⟪x 4, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 5, footVec (x 2) (x 6) (x 3)⟫ ∧
  ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 5, footVec (x 2) (x 6) (x 3)⟫

end Minimality.U36g
