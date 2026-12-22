module
public import Minimality.U36
public import Minimality.U36e


@[expose] public section

/-!
# a607t: the sixth closer `L236` for `Hsplit9` (Carbon A607)

View `V236 = footVec (x 2) (x 6) (x 3) = (x2 - x3) - λ (x2 - x6)` (chord `2 - 6`, apex `3`), 4-rim `2 - 6 - 0 - 5`
(`S0xPathUD s0x_S24 r2605 {1, 2, 5} {3, 4, 6}`: only six facet signs).
* `n1_V236 .. n6_V236`: the facet signs as 1D conditions on `λ` (`126` up unconditionally; `235` down iff `0 < λ`).
* `L236Rows`, `l236_close`: the letter from the 1D conditions.
* `one_sub_q_lt_lam`: `1 - q < λ` on the R16 tie slice from `HoleRows.4`, `OB1`, `σ`-free (A607 (ii)).
* `Hsplit10 := Hsplit9 ∨ L236Rows`, `sig6neg_rupert10`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.H24K.SAT
  Minimality.T24.Kenobi Minimality.Split Minimality.LCCell Minimality.Cell2LC

namespace Minimality.U36f

variable {x : Fin 7 → ℝ³}

def r2605 : ZMod 4 → Fin 7 := ![2, 6, 0, 5]

theorem r2605_inj : Function.Injective r2605 := by decide

theorem r2605_path : S0xPathUD s0x_S24 r2605 {1, 2, 5} {3, 4, 6} := by
  unfold S0xPathUD; decide

theorem inner_V236 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, footVec (x 2) (x 6) (x 3)⟫ =
      (F.f t (x 2) - F.f t (x 3)) - footLam (x 2) (x 6) (x 3) * (F.f t (x 2) - F.f t (x 6)) := by
  rw [footVec_eq, inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

/-! ### pure cores -/

theorem core1 {f1 f0 f2 f3 f6 p q r lam : ℝ} (h1 : f2 < 0) (h6 : f6 = 0) (h0 : f0 = 0) (h1' : f1 = 0)
    (e3 : f3 = f1 + p * (f0 - f1) + q * (f2 - f1) + r * (f6 - f1)) (h : 1 - q < lam) :
    0 < (f2 - f3) - lam * (f2 - f6) := by
  subst h6 h0 h1'
  have := mul_pos_of_neg_of_neg h1 (sub_neg.2 h : (1 - q) - lam < 0)
  rw [e3]; nlinarith [this]

theorem core2 {f0 f1 f2 f3 f5 f6 p q r d e f lam : ℝ} (hf : 0 < f) (h1 : f1 < 0) (h0 : f0 = 0) (h2 : f2 = 0)
    (h5 : f5 = 0)
    (e3 : f3 = f1 + p * (f0 - f1) + q * (f2 - f1) + r * (f6 - f1))
    (e5 : f5 = f1 + d * (f0 - f1) + e * (f2 - f1) + f * (f6 - f1))
    (h : lam * (d + e + f - 1) < r * (d + e - 1) - f * (p + q - 1)) :
    0 < (f2 - f3) - lam * (f2 - f6) := by
  subst h0 h2 h5
  have key : f * ((0 - f3) - lam * (0 - f6)) =
      f1 * (lam * (d + e + f - 1) - (r * (d + e - 1) - f * (p + q - 1))) := by
    rw [e3]; linear_combination (r - lam) * e5
  have : 0 < f * ((0 - f3) - lam * (0 - f6)) := by
    rw [key]; exact mul_pos_of_neg_of_neg h1 (by linarith)
  by_contra hc
  push Not at hc
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hf.le hc]

theorem core4 {f0 f1 f2 f3 f4 f6 a b c p q r lam : ℝ} (hb : 0 < b) (h1 : f1 < 0) (h0 : f0 = 0) (h6 : f6 = 0)
    (h4 : f4 = 0)
    (e3 : f3 = f1 + p * (f0 - f1) + q * (f2 - f1) + r * (f6 - f1))
    (e4 : f4 = f1 + a * (f0 - f1) + b * (f2 - f1) + c * (f6 - f1))
    (h : lam * (a + b + c - 1) < b * (p + r) + (a + c - 1) * (1 - q)) :
    (f2 - f3) - lam * (f2 - f6) < 0 := by
  subst h0 h6 h4
  have key : b * ((f2 - f3) - lam * (f2 - 0)) =
      f1 * (b * (p + r) + (a + c - 1) * (1 - q) - lam * (a + b + c - 1)) := by
    rw [e3]; linear_combination (lam + q - 1) * e4
  have : b * ((f2 - f3) - lam * (f2 - 0)) < 0 := by
    rw [key]; exact mul_neg_of_neg_of_pos h1 (by linarith)
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hb.le hc]

/-! ### facet signs -/

theorem n1_V236 (F : S0xFac 9 s0x_S24 x) (h : 1 - oblX2 x 3 < footLam (x 2) (x 6) (x 3)) :
    0 < ⟪F.N 1, footVec (x 2) (x 6) (x 3)⟫ := by
  rw [inner_V236]
  exact core1 (F.neg 1 2 (by decide)) (F.zero 1 6 (by decide)) (F.zero 1 0 (by decide))
    (F.zero 1 1 (by decide)) (lcFval F 1 3) h

theorem n2_V236 (F : S0xFac 9 s0x_S24 x)
    (h : footLam (x 2) (x 6) (x 3) * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) <
      oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1) - oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1)) :
    0 < ⟪F.N 2, footVec (x 2) (x 6) (x 3)⟫ := by
  have T := T24.M4.type24OfFac F
  rw [inner_V236]
  exact core2 (T.X6_pos (v := 5) (by decide)) (F.neg 2 1 (by decide)) (F.zero 2 0 (by decide))
    (F.zero 2 2 (by decide)) (F.zero 2 5 (by decide)) (lcFval F 2 3) (lcFval F 2 5) h

theorem n3_V236 (F : S0xFac 9 s0x_S24 x) (h0 : 0 < footLam (x 2) (x 6) (x 3))
    (h1 : footLam (x 2) (x 6) (x 3) < 1) : ⟪F.N 3, footVec (x 2) (x 6) (x 3)⟫ < 0 := by
  rw [inner_V236, F.zero 3 3 (by decide)]
  have a := F.neg 3 2 (by decide)
  have b := F.neg 3 6 (by decide)
  nlinarith [mul_pos h0 (neg_pos.2 b), mul_pos (sub_pos.2 h1) (neg_pos.2 a)]

theorem n4_V236 (F : S0xFac 9 s0x_S24 x)
    (h : footLam (x 2) (x 6) (x 3) * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) <
      oblX2 x 4 * (oblX0 x 3 + oblX6 x 3) + (oblX0 x 4 + oblX6 x 4 - 1) * (1 - oblX2 x 3)) :
    ⟪F.N 4, footVec (x 2) (x 6) (x 3)⟫ < 0 := by
  have T := T24.M4.type24OfFac F
  rw [inner_V236]
  exact core4 (T.X2_pos (v := 4) (by decide)) (F.neg 4 1 (by decide)) (F.zero 4 0 (by decide))
    (F.zero 4 6 (by decide)) (F.zero 4 4 (by decide)) (lcFval F 4 3) (lcFval F 4 4) h

theorem n5_V236 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 5, footVec (x 2) (x 6) (x 3)⟫ := by
  rw [inner_V236, F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
  have := F.neg 5 3 (by decide)
  linarith

theorem n6_V236 (F : S0xFac 9 s0x_S24 x) (h0 : 0 < footLam (x 2) (x 6) (x 3)) :
    ⟪F.N 6, footVec (x 2) (x 6) (x 3)⟫ < 0 := by
  rw [inner_V236, F.zero 6 2 (by decide), F.zero 6 3 (by decide)]
  have := F.neg 6 6 (by decide)
  nlinarith [mul_pos h0 (neg_pos.2 this)]

/-! ### the letter -/

/-- The 1D conditions of the 4-rim `2 - 6 - 0 - 5` at `V236` (`λ = footLam (x 2) (x 6) (x 3)`): `016` up
(`1 - q < λ`), `λ < 1`, `025` up (B1), `046` down (B2), and the three depths `z0, z5, z2 = z6` distinct. -/
def L236Rows (x : Fin 7 → ℝ³) : Prop :=
  1 - oblX2 x 3 < footLam (x 2) (x 6) (x 3) ∧ footLam (x 2) (x 6) (x 3) < 1 ∧
  footLam (x 2) (x 6) (x 3) * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) <
    oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1) - oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1) ∧
  footLam (x 2) (x 6) (x 3) * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) <
    oblX2 x 4 * (oblX0 x 3 + oblX6 x 3) + (oblX0 x 4 + oblX6 x 4 - 1) * (1 - oblX2 x 3) ∧
  ⟪x 5 - x 0, footVec (x 2) (x 6) (x 3)⟫ ≠ 0 ∧ ⟪x 5 - x 2, footVec (x 2) (x 6) (x 3)⟫ ≠ 0 ∧
  ⟪x 0 - x 2, footVec (x 2) (x 6) (x 3)⟫ ≠ 0

/-- **`L236`**: the level-chord letter on facet `236`, chord `2 - 6`, apex `3`, 4-rim `2 - 6 - 0 - 5`. -/
theorem l236_close (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1) (h : L236Rows x) : LCTriAny F := by
  obtain ⟨c1, c2, b1, b2, ne1, ne2, ne3⟩ := h
  have hx := Minimality.H24.SAT.inj_of_fac F
  set V := footVec (x 2) (x 6) (x 3) with hV
  have c0 : 0 < footLam (x 2) (x 6) (x 3) := by linarith
  have cell : CellAt F {1, 2, 5} {3, 4, 6} V := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact n1_V236 F c1
      · exact n2_V236 F b1
      · exact n5_V236 F
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact n3_V236 F c0 c2
      · exact n4_V236 F b2
      · exact n6_V236 F c0
  have t26 : ⟪x 2, V⟫ = ⟪x 6, V⟫ := footVec_tie (hx.ne (by decide))
  rw [inner_sub_left] at ne1 ne2 ne3
  have n60 : ⟪x 6, V⟫ ≠ ⟪x 0, V⟫ := by intro h; apply ne3; linarith
  have n65 : ⟪x 6, V⟫ ≠ ⟪x 5, V⟫ := by intro h; apply ne2; linarith
  have n05 : ⟪x 0, V⟫ ≠ ⟪x 5, V⟫ := by intro h; apply ne1; linarith
  have hdist : Function.Injective (skipAt (m := 3) (fun i => ⟪x (r2605 i), V⟫) 0) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij n60 | exact absurd hij.symm n60
      | exact absurd hij n65 | exact absurd hij.symm n65
      | exact absurd hij n05 | exact absurd hij.symm n05
  exact ⟨7, 2, 6, 3, by decide, by decide, by decide,
    lcRows_of_cell_four F (f := 7) (by decide) (by decide) (by decide) r2605 r2605_inj rfl rfl
      (by decide) r2605_path cell (hfac_of_tri F (by decide)) hdist⟩

/-! ### `1 - q < λ` on the tie slice (A607 (ii)) -/

theorem lam_core {p q r o3 g X Y i j lam : ℝ} (hp : 0 < p) (ho : p * o3 = q + r - 1)
    (hden : 0 < X + Y + 2 * j)
    (hlam : lam * (X + Y + 2 * j) = p * (i - j) + (1 - q) * (X + j) + r * (Y + j))
    (h4 : 0 ≤ -g + o3 * Y + (o3 - 1) * j) (hg : 0 < g) (hi : 0 ≤ i) : 1 - q < lam := by
  have key : (lam - (1 - q)) * (X + Y + 2 * j) = p * (o3 * (Y + j) - j + i) := by
    linear_combination hlam - (Y + j) * ho
  have h5 : 0 < p * (o3 * (Y + j) - j + i) := mul_pos hp (by linarith)
  rw [← key] at h5
  have := (pos_iff_pos_of_mul_pos h5).2 hden
  linarith

theorem holeRow4_frame (hR : LC126Red.HoleRows x) :
    0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 6 - x 1, x 6 - x 1⟫ + (omega3 x - 1) * -⟪x 0 - x 1, x 6 - x 1⟫ := by
  have h4 := hR.2.2.1
  simp only [TailK2Close.Gm, CoverOB1.frameGram, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h4
  linear_combination h4

theorem num_core (u2 u6 w : ℝ³) : ⟪u2 - w, u2 - u6⟫ = ⟪u2, u2⟫ - ⟪u2, u6⟫ - (⟪w, u2⟫ - ⟪w, u6⟫) := by
  simp only [inner_sub_left, inner_sub_right]; ring

theorem den_core (u2 u6 : ℝ³) : ⟪u2 - u6, u2 - u6⟫ = ⟪u2, u2⟫ - 2 * ⟪u2, u6⟫ + ⟪u6, u6⟫ := by
  have := real_inner_comm u2 u6
  simp only [inner_sub_left, inner_sub_right]; linarith

/-- `⟪x2 - x3, x2 - x6⟫` in the frame (no tie). -/
theorem num_expand (F : S0xFac 9 s0x_S24 x) :
    ⟪x 2 - x 3, x 2 - x 6⟫ = ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ -
      (oblX0 x 3 * ⟪x 0 - x 1, x 2 - x 1⟫ - oblX0 x 3 * ⟪x 0 - x 1, x 6 - x 1⟫ +
        oblX2 x 3 * ⟪x 2 - x 1, x 2 - x 1⟫ - oblX2 x 3 * ⟪x 2 - x 1, x 6 - x 1⟫ +
        oblX6 x 3 * ⟪x 6 - x 1, x 2 - x 1⟫ - oblX6 x 3 * ⟪x 6 - x 1, x 6 - x 1⟫) := by
  have hx23 : x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) := by abel
  have hx26 : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  rw [hx23, hx26, num_core, T24.M4.inner_rep F 3 (x 2 - x 1), T24.M4.inner_rep F 3 (x 6 - x 1)]
  ring

theorem den_expand :
    ⟪x 2 - x 6, x 2 - x 6⟫ = ⟪x 2 - x 1, x 2 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 6 - x 1, x 6 - x 1⟫ := by
  have hx26 : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  rw [hx26, den_core]

/-- **A607 (ii)**: on the R16 tie slice, `1 - q < λ` (`λ = footLam (x 2) (x 6) (x 3)`), from `HoleRows.4`. -/
theorem one_sub_q_lt_lam (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫) :
    1 - oblX2 x 3 < footLam (x 2) (x 6) (x 3) := by
  have T := T24.M4.type24OfFac F
  have hx := Minimality.H24.SAT.inj_of_fac F
  obtain ⟨-, hg, -, -, h01, -⟩ := A585.slice_data F hO
  have ho3 : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by linarith [T.eq3]
  have hd : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have h4 := holeRow4_frame hR
  have hN := num_expand F
  have hD := den_expand (x := x)
  have c := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  have hlam : footLam (x 2) (x 6) (x 3) * ⟪x 2 - x 6, x 2 - x 6⟫ = ⟪x 2 - x 3, x 2 - x 6⟫ := by
    unfold footLam; field_simp
  refine lam_core (g := ⟪x 0 - x 1, x 0 - x 1⟫) (X := ⟪x 2 - x 1, x 2 - x 1⟫) (Y := ⟪x 6 - x 1, x 6 - x 1⟫)
    (i := -⟪x 0 - x 1, x 2 - x 1⟫) (j := -⟪x 2 - x 1, x 6 - x 1⟫) (o3 := omega3 x)
    (T.X0_pos (v := 3) (by decide)) ho3 (by linarith) ?_ ?_ hg (by linarith)
  · rw [hD, hN, htie] at hlam; linear_combination hlam - oblX6 x 3 * c
  · rw [htie] at h4; linarith

/-! ### the seventh split -/

def Hsplit10 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := U36e.Hsplit9 F ∨ L236Rows x

/-- **`sig6neg_rupert10`**: `U36e.sig6neg_rupert9` with `hsplit : Hsplit10 F` (the sixth closer `L236`). -/
theorem sig6neg_rupert10 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : LC126Red.HoleRows x) (hq : TailK2Close.Yf x 3 1 ≤ 1) (hr : TailK2Close.Yf x 3 2 < 1)
    (hpr : 1 ≤ TailK2Close.Yf x 3 0 + TailK2Close.Yf x 3 2)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR16 : LC126Red.R16 ⟪F.N 2, FootView126.V126 x⟫ ⟪F.N 3, FootView126.V126 x⟫
      ⟪F.N 4, FootView126.V126 x⟫ ⟪F.N 6, FootView126.V126 x⟫ ⟪F.N 8, FootView126.V126 x⟫
      (FootView126.h126 x 5))
    (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0) (ha : oblX0 x 4 < 1) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h2 : Cell2LC.Uu x < omega5 x * Cell2LC.Vv x) (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x)
    (hd : oblX0 x 5 ≤ 1) (hsplit : Hsplit10 F) :
    Gen.LexAny F ∨ Gen.SplitAny F ∨ LCTriAny F := by
  rcases hsplit with h | h
  · exact U36e.sig6neg_rupert9 F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 hd h
  · have hy := TailK1aClose.yf_obl F 3
    have hq' : oblX2 x 3 ≤ 1 := by rw [← hy.2.1]; exact hq
    exact Or.inr (Or.inr (l236_close F hq' h))

/-- With `L236Rows` split into its parts: the first conjunct `1 - q < λ` is automatic on the slice. -/
theorem l236_close_slice (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫) (hq : oblX2 x 3 ≤ 1)
    (h2 : footLam (x 2) (x 6) (x 3) < 1)
    (b1 : footLam (x 2) (x 6) (x 3) * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) <
      oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1) - oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1))
    (b2 : footLam (x 2) (x 6) (x 3) * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) <
      oblX2 x 4 * (oblX0 x 3 + oblX6 x 3) + (oblX0 x 4 + oblX6 x 4 - 1) * (1 - oblX2 x 3))
    (ne1 : ⟪x 5 - x 0, footVec (x 2) (x 6) (x 3)⟫ ≠ 0) (ne2 : ⟪x 5 - x 2, footVec (x 2) (x 6) (x 3)⟫ ≠ 0)
    (ne3 : ⟪x 0 - x 2, footVec (x 2) (x 6) (x 3)⟫ ≠ 0) : LCTriAny F :=
  l236_close F hq ⟨one_sub_q_lt_lam F hO hR htie, h2, b1, b2, ne1, ne2, ne3⟩

end Minimality.U36f
