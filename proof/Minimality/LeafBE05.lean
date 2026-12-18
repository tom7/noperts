module

public import Minimality.LeafBDone
public import Minimality.A101
public import Minimality.A65
public import Minimality.Forces
public import Minimality.OctaTools
public import Minimality.LeafBRows2

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.E05

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24

variable {x : Fin 7 → ℝ³}

/-- The three upper comparisons at `N = x5 - x0` (A138 (1)). -/
def Upper3 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ ∧ 0 < ⟪x 5 - x 6, x 5 - x 0⟫ ∧
    0 < ⟪x 5 - x 1, x 5 - x 0⟫

open Minimality.LexCell Minimality.A65 Minimality.A101 Minimality.T24.HC Minimality.O38Pencil Minimality.T24.ViewGen Minimality.A100 Minimality.TailK2Close Minimality.T24.Corner Minimality.CoverOB1

theorem facN (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : PW x F s t) :
    ⟪F.N 0, x 5 - x 0⟫ < 0 ∧ ⟪F.N 1, x 5 - x 0⟫ < 0 ∧ ⟪F.N 2, x 5 - x 0⟫ = 0 ∧
    ⟪F.N 2, x 4 - x 0⟫ < 0 ∧ ⟪F.N 3, x 5 - x 0⟫ = 0 ∧ ⟪F.N 3, x 4 - x 0⟫ = 0 ∧
    ⟪F.N 4, x 5 - x 0⟫ < 0 ∧ 0 < ⟪F.N 6, x 5 - x 0⟫ ∧ 0 < ⟪F.N 7, x 5 - x 0⟫ ∧
    0 < ⟪F.N 8, x 5 - x 0⟫ := by
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := h.cr.2.2.2.2.2.2.1
  have hs : 0 < s := h.cr.2.2.2.2.1
  have ht : 0 < t := h.cr.2.2.2.2.2.1
  have hs1 := h.s1
  have ht1 := h.t1
  have NL : ∀ k : Fin 9, ⟪F.N k, x 3 - x 0⟫ = s * ⟪F.N k, x 4 - x 0⟫ + t * ⟪F.N k, x 5 - x 0⟫ := by
    intro k; rw [hx3, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h6N : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have e6 : s * ⟪F.N 6, x 4 - x 0⟫ = (1 - t) * ⟪F.N 6, x 5 - x 0⟫ := by
    have h' := NL 6
    rw [F.inner_sub, F.zero 6 3 (by decide)] at h'
    have h'' : ⟪F.N 6, x 5 - x 0⟫ = -F.f 6 (x 0) := by
      rw [F.inner_sub, F.zero 6 5 (by decide)]; ring
    linarith
  have h8M : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
    rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]
  have e8 : t * ⟪F.N 8, x 5 - x 0⟫ = (1 - s) * ⟪F.N 8, x 4 - x 0⟫ := by
    have h' := NL 8
    rw [F.inner_sub, F.zero 8 3 (by decide)] at h'
    have h'' : ⟪F.N 8, x 4 - x 0⟫ = -F.f 8 (x 0) := by
      rw [F.inner_sub, F.zero 8 4 (by decide)]; ring
    linarith
  have h8N : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg ht.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 hs1) h8M]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h6N, (HB.hB_of_core h.cr h.q1 h.r1).2, h8N⟩
  · rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 5 (by decide)]
  · rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 5 (by decide)]
  · rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 5 (by decide)]; ring
  · rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  · rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]; ring
  · rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; ring
  · rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]

theorem n5N (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 5 - x 0⟫ = (oblX0 x 5 - 1) * F.f 5 (x 0) := by
  rw [F.inner_sub, f5_obl F 5]; ring

theorem n5M (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 4 - x 0⟫ = (oblX0 x 4 - 1) * F.f 5 (x 0) := by
  rw [F.inner_sub, f5_obl F 4]; ring

/-- generic third level with `n3 (e) > 0` -/
theorem exists_e (F : S0xFac 9 s0x_S24 x) :
    ∃ e : ℝ³, 0 < ⟪F.N 3, e⟫ ∧ ∀ v w : Fin 7, v ≠ w → ⟪x w - x v, e⟫ ≠ 0 := by
  obtain ⟨e, he1, he2⟩ := A100.generic_e F
  rcases lt_or_gt_of_ne (he1 3) with h | h
  · exact ⟨-e, by rw [inner_neg_right]; linarith, fun v w hvw => by
      rw [inner_neg_right]; exact neg_ne_zero.2 (he2 v w hvw)⟩
  · exact ⟨e, h, he2⟩

def patPP : Fin 9 → Bool := fun t => decide (t = 3 ∨ t = 6 ∨ t = 7 ∨ t = 8)

theorem facRowsP (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : PW x F s t) (hd : 1 < oblX0 x 5)
    (e : ℝ³) (he : 0 < ⟪F.N 3, e⟫) :
    ∀ k : Fin 9,
      LexPos3 (if patPP k then ⟪F.N k, x 5 - x 0⟫ else -⟪F.N k, x 5 - x 0⟫)
              (if patPP k then ⟪F.N k, x 4 - x 0⟫ else -⟪F.N k, x 4 - x 0⟫)
              (if patPP k then ⟪F.N k, e⟫ else -⟪F.N k, e⟫) := by
  obtain ⟨n0, n1, n2, m2, n3, m3, n4, n6, n7, n8⟩ := facN F h
  have f5 := F.neg 5 0 (by decide)
  have n5 : ⟪F.N 5, x 5 - x 0⟫ < 0 := by rw [n5N]; nlinarith
  intro k
  fin_cases k <;> simp [patPP] <;>
    first
    | exact Or.inl (by linarith)
    | exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    | exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

/-- `d <= 1`: up `{3,5,6,7,8}` (the rim `125046`). -/
theorem facRowsQ (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : PW x F s t) (hd : oblX0 x 5 ≤ 1)
    (e : ℝ³) (he : 0 < ⟪F.N 3, e⟫) :
    ∀ k : Fin 9,
      LexPos3 (if pat125046 k then ⟪F.N k, x 5 - x 0⟫ else -⟪F.N k, x 5 - x 0⟫)
              (if pat125046 k then ⟪F.N k, x 4 - x 0⟫ else -⟪F.N k, x 4 - x 0⟫)
              (if pat125046 k then ⟪F.N k, e⟫ else -⟪F.N k, e⟫) := by
  obtain ⟨n0, n1, n2, m2, n3, m3, n4, n6, n7, n8⟩ := facN F h
  have f5 := F.neg 5 0 (by decide)
  have ha : oblX0 x 4 < 1 := lt_trans (LeafB.P4c.pa_of h) h.p1
  have n5 : 0 < ⟪F.N 5, x 5 - x 0⟫ ∨ (⟪F.N 5, x 5 - x 0⟫ = 0 ∧ 0 < ⟪F.N 5, x 4 - x 0⟫) := by
    rw [n5N, n5M]
    rcases hd.lt_or_eq with hd | hd
    · left; nlinarith
    · right; constructor
      · rw [hd]; ring
      · nlinarith
  intro k
  fin_cases k <;> simp [pat125046] <;>
    first
    | exact Or.inl (by linarith)
    | exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    | exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
    | (rcases n5 with h5 | ⟨h5, h5'⟩
       · exact Or.inl h5
       · exact Or.inr ⟨h5, Or.inl h5'⟩)


theorem lexc_e05 {a b c a' b' c' : ℝ} (h : LexPos3 a b c) (ha : a = a') (hb : b = b') (hc : c = c') :
    LexPos3 a' b' c' := by subst ha hb hc; exact h

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem rimP_ok : S0xCycOK s0x_S24 rimP patPP := by
  unfold S0xCycOK; decide +kernel

theorem cv_A_0 : rimP 0 = 0 := by decide
theorem cw_A_0 : rimP (0 + 1) = 5 := by decide
theorem cv_A_1 : rimP 1 = 5 := by decide
theorem cw_A_1 : rimP (1 + 1) = 2 := by decide
theorem cv_A_2 : rimP 2 = 2 := by decide
theorem cw_A_2 : rimP (2 + 1) = 6 := by decide
theorem cv_A_3 : rimP 3 = 6 := by decide
theorem cw_A_3 : rimP (3 + 1) = 4 := by decide
theorem cv_A_4 : rimP 4 = 4 := by decide
theorem cw_A_4 : rimP (4 + 1) = 0 := by decide
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem rows_A : ∀ i j : ZMod 5, i ≠ 2 → (j = i ∨ j = i + 1) → j ≠ 1 →
    (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨ (i = 4 ∧ j = 0) := by decide

theorem split_A (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) (sg : ℝ)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if patPP t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
              (if patPP t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
              (if patPP t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫))
    (z0 : LexPos3 ⟪x 5 - x 0, b⟫ ⟪x 5 - x 0, d1⟫ ⟪x 5 - x 0, d2⟫)
    (z2 : LexPos3 ⟪x 2 - x 5, b⟫ ⟪x 2 - x 5, d1⟫ ⟪x 2 - x 5, d2⟫)
    (z4 : LexPos3 ⟪x 5 - x 4, b⟫ ⟪x 5 - x 4, d1⟫ ⟪x 5 - x 4, d2⟫)
    (z6 : LexPos3 ⟪x 5 - x 6, b⟫ ⟪x 5 - x 6, d1⟫ ⟪x 5 - x 6, d2⟫)
    (g0 : LexPos3 (-(sg * det3 (x 5 - x 0) (x 6 - x 2) b)) (-(sg * det3 (x 5 - x 0) (x 6 - x 2) d1)) (-(sg * det3 (x 5 - x 0) (x 6 - x 2) d2)))
    (g1 : LexPos3 (sg * det3 (x 2 - x 5) (x 6 - x 2) b) (sg * det3 (x 2 - x 5) (x 6 - x 2) d1) (sg * det3 (x 2 - x 5) (x 6 - x 2) d2))
    (g3 : LexPos3 (-(sg * det3 (x 4 - x 6) (x 6 - x 2) b)) (-(sg * det3 (x 4 - x 6) (x 6 - x 2) d1)) (-(sg * det3 (x 4 - x 6) (x 6 - x 2) d2)))
    (g4 : LexPos3 (-(sg * det3 (x 0 - x 4) (x 6 - x 2) b)) (-(sg * det3 (x 0 - x 4) (x 6 - x 2) d1)) (-(sg * det3 (x 0 - x 4) (x 6 - x 2) d2))) :
    Gen.SplitAny F := by

  refine Gen.splitAny_of_lex3 F (by norm_num) rimP rimP_inj patPP rimP_ok b d1 d2 hfac 2 1 (by decide) (by decide) sg ?_
  intro i hi j hj hjc

  rcases rows_A i j hi hj hjc with ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩

  · refine ⟨-1, lexc_e05 z0 ?_ ?_ ?_, lexc_e05 g0 ?_ ?_ ?_⟩ <;>
      simp only [cv_A_0, cw_A_0, cv_A_1, cw_A_1, cv_A_2, cw_A_2, cv_A_3, cw_A_3, cv_A_4, cw_A_4, inner_sub_left] <;> ring

  · refine ⟨1, lexc_e05 z2 ?_ ?_ ?_, lexc_e05 g1 ?_ ?_ ?_⟩ <;>
      simp only [cv_A_0, cw_A_0, cv_A_1, cw_A_1, cv_A_2, cw_A_2, cv_A_3, cw_A_3, cv_A_4, cw_A_4, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z6 ?_ ?_ ?_, lexc_e05 g3 ?_ ?_ ?_⟩ <;>
      simp only [cv_A_0, cw_A_0, cv_A_1, cw_A_1, cv_A_2, cw_A_2, cv_A_3, cw_A_3, cv_A_4, cw_A_4, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z4 ?_ ?_ ?_, lexc_e05 g3 ?_ ?_ ?_⟩ <;>
      simp only [cv_A_0, cw_A_0, cv_A_1, cw_A_1, cv_A_2, cw_A_2, cv_A_3, cw_A_3, cv_A_4, cw_A_4, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z4 ?_ ?_ ?_, lexc_e05 g4 ?_ ?_ ?_⟩ <;>
      simp only [cv_A_0, cw_A_0, cv_A_1, cw_A_1, cv_A_2, cw_A_2, cv_A_3, cw_A_3, cv_A_4, cw_A_4, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z0 ?_ ?_ ?_, lexc_e05 g4 ?_ ?_ ?_⟩ <;>
      simp only [cv_A_0, cw_A_0, cv_A_1, cw_A_1, cv_A_2, cw_A_2, cv_A_3, cw_A_3, cv_A_4, cw_A_4, inner_sub_left] <;> ring
theorem cv_B_0 : rim125046 0 = 1 := by decide
theorem cw_B_0 : rim125046 (0 + 1) = 2 := by decide
theorem cv_B_1 : rim125046 1 = 2 := by decide
theorem cw_B_1 : rim125046 (1 + 1) = 5 := by decide
theorem cv_B_2 : rim125046 2 = 5 := by decide
theorem cw_B_2 : rim125046 (2 + 1) = 0 := by decide
theorem cv_B_3 : rim125046 3 = 0 := by decide
theorem cw_B_3 : rim125046 (3 + 1) = 4 := by decide
theorem cv_B_4 : rim125046 4 = 4 := by decide
theorem cw_B_4 : rim125046 (4 + 1) = 6 := by decide
theorem cv_B_5 : rim125046 5 = 6 := by decide
theorem cw_B_5 : rim125046 (5 + 1) = 1 := by decide
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem rows_B : ∀ i j : ZMod 6, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 5) ∨ (i = 5 ∧ j = 0) := by decide

theorem split_B (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) (sg : ℝ)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if pat125046 t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
              (if pat125046 t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
              (if pat125046 t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫))
    (z0 : LexPos3 ⟪x 5 - x 0, b⟫ ⟪x 5 - x 0, d1⟫ ⟪x 5 - x 0, d2⟫)
    (z1 : LexPos3 ⟪x 5 - x 1, b⟫ ⟪x 5 - x 1, d1⟫ ⟪x 5 - x 1, d2⟫)
    (z2 : LexPos3 ⟪x 2 - x 5, b⟫ ⟪x 2 - x 5, d1⟫ ⟪x 2 - x 5, d2⟫)
    (z4 : LexPos3 ⟪x 5 - x 4, b⟫ ⟪x 5 - x 4, d1⟫ ⟪x 5 - x 4, d2⟫)
    (z6 : LexPos3 ⟪x 5 - x 6, b⟫ ⟪x 5 - x 6, d1⟫ ⟪x 5 - x 6, d2⟫)
    (g1 : LexPos3 (sg * det3 (x 5 - x 2) (x 2 - x 1) b) (sg * det3 (x 5 - x 2) (x 2 - x 1) d1) (sg * det3 (x 5 - x 2) (x 2 - x 1) d2))
    (g2 : LexPos3 (-(sg * det3 (x 0 - x 5) (x 2 - x 1) b)) (-(sg * det3 (x 0 - x 5) (x 2 - x 1) d1)) (-(sg * det3 (x 0 - x 5) (x 2 - x 1) d2)))
    (g3 : LexPos3 (-(sg * det3 (x 4 - x 0) (x 2 - x 1) b)) (-(sg * det3 (x 4 - x 0) (x 2 - x 1) d1)) (-(sg * det3 (x 4 - x 0) (x 2 - x 1) d2)))
    (g4 : LexPos3 (-(sg * det3 (x 6 - x 4) (x 2 - x 1) b)) (-(sg * det3 (x 6 - x 4) (x 2 - x 1) d1)) (-(sg * det3 (x 6 - x 4) (x 2 - x 1) d2)))
    (g5 : LexPos3 (-(sg * det3 (x 1 - x 6) (x 2 - x 1) b)) (-(sg * det3 (x 1 - x 6) (x 2 - x 1) d1)) (-(sg * det3 (x 1 - x 6) (x 2 - x 1) d2))) :
    Gen.SplitAny F := by

  refine Gen.splitAny_of_lex3 F (by norm_num) rim125046 rim125046_inj pat125046 rim125046_ok b d1 d2 hfac 0 2 (by decide) (by decide) sg ?_
  intro i hi j hj hjc

  rcases rows_B i j hi hj hjc with ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩

  · refine ⟨1, lexc_e05 z2 ?_ ?_ ?_, lexc_e05 g1 ?_ ?_ ?_⟩ <;>
      simp only [cv_B_0, cw_B_0, cv_B_1, cw_B_1, cv_B_2, cw_B_2, cv_B_3, cw_B_3, cv_B_4, cw_B_4, cv_B_5, cw_B_5, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z0 ?_ ?_ ?_, lexc_e05 g2 ?_ ?_ ?_⟩ <;>
      simp only [cv_B_0, cw_B_0, cv_B_1, cw_B_1, cv_B_2, cw_B_2, cv_B_3, cw_B_3, cv_B_4, cw_B_4, cv_B_5, cw_B_5, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z0 ?_ ?_ ?_, lexc_e05 g3 ?_ ?_ ?_⟩ <;>
      simp only [cv_B_0, cw_B_0, cv_B_1, cw_B_1, cv_B_2, cw_B_2, cv_B_3, cw_B_3, cv_B_4, cw_B_4, cv_B_5, cw_B_5, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z4 ?_ ?_ ?_, lexc_e05 g3 ?_ ?_ ?_⟩ <;>
      simp only [cv_B_0, cw_B_0, cv_B_1, cw_B_1, cv_B_2, cw_B_2, cv_B_3, cw_B_3, cv_B_4, cw_B_4, cv_B_5, cw_B_5, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z4 ?_ ?_ ?_, lexc_e05 g4 ?_ ?_ ?_⟩ <;>
      simp only [cv_B_0, cw_B_0, cv_B_1, cw_B_1, cv_B_2, cw_B_2, cv_B_3, cw_B_3, cv_B_4, cw_B_4, cv_B_5, cw_B_5, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z6 ?_ ?_ ?_, lexc_e05 g4 ?_ ?_ ?_⟩ <;>
      simp only [cv_B_0, cw_B_0, cv_B_1, cw_B_1, cv_B_2, cw_B_2, cv_B_3, cw_B_3, cv_B_4, cw_B_4, cv_B_5, cw_B_5, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z6 ?_ ?_ ?_, lexc_e05 g5 ?_ ?_ ?_⟩ <;>
      simp only [cv_B_0, cw_B_0, cv_B_1, cw_B_1, cv_B_2, cw_B_2, cv_B_3, cw_B_3, cv_B_4, cw_B_4, cv_B_5, cw_B_5, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z1 ?_ ?_ ?_, lexc_e05 g5 ?_ ?_ ?_⟩ <;>
      simp only [cv_B_0, cw_B_0, cv_B_1, cw_B_1, cv_B_2, cw_B_2, cv_B_3, cw_B_3, cv_B_4, cw_B_4, cv_B_5, cw_B_5, inner_sub_left] <;> ring
theorem cv_C_0 : rimP 0 = 0 := by decide
theorem cw_C_0 : rimP (0 + 1) = 5 := by decide
theorem cv_C_1 : rimP 1 = 5 := by decide
theorem cw_C_1 : rimP (1 + 1) = 2 := by decide
theorem cv_C_2 : rimP 2 = 2 := by decide
theorem cw_C_2 : rimP (2 + 1) = 6 := by decide
theorem cv_C_3 : rimP 3 = 6 := by decide
theorem cw_C_3 : rimP (3 + 1) = 4 := by decide
theorem cv_C_4 : rimP 4 = 4 := by decide
theorem cw_C_4 : rimP (4 + 1) = 0 := by decide
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem rows_C : ∀ i j : ZMod 5, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨ (i = 4 ∧ j = 0) := by decide

theorem split_C (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) (sg : ℝ)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if patPP t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
              (if patPP t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
              (if patPP t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫))
    (z0 : LexPos3 ⟪x 2 - x 0, b⟫ ⟪x 2 - x 0, d1⟫ ⟪x 2 - x 0, d2⟫)
    (z4 : LexPos3 ⟪x 2 - x 4, b⟫ ⟪x 2 - x 4, d1⟫ ⟪x 2 - x 4, d2⟫)
    (z5 : LexPos3 ⟪x 5 - x 2, b⟫ ⟪x 5 - x 2, d1⟫ ⟪x 5 - x 2, d2⟫)
    (z6 : LexPos3 ⟪x 2 - x 6, b⟫ ⟪x 2 - x 6, d1⟫ ⟪x 2 - x 6, d2⟫)
    (g1 : LexPos3 (sg * det3 (x 2 - x 5) (x 5 - x 0) b) (sg * det3 (x 2 - x 5) (x 5 - x 0) d1) (sg * det3 (x 2 - x 5) (x 5 - x 0) d2))
    (g2 : LexPos3 (-(sg * det3 (x 6 - x 2) (x 5 - x 0) b)) (-(sg * det3 (x 6 - x 2) (x 5 - x 0) d1)) (-(sg * det3 (x 6 - x 2) (x 5 - x 0) d2)))
    (g3 : LexPos3 (-(sg * det3 (x 4 - x 6) (x 5 - x 0) b)) (-(sg * det3 (x 4 - x 6) (x 5 - x 0) d1)) (-(sg * det3 (x 4 - x 6) (x 5 - x 0) d2)))
    (g4 : LexPos3 (-(sg * det3 (x 0 - x 4) (x 5 - x 0) b)) (-(sg * det3 (x 0 - x 4) (x 5 - x 0) d1)) (-(sg * det3 (x 0 - x 4) (x 5 - x 0) d2))) :
    Gen.SplitAny F := by

  refine Gen.splitAny_of_lex3 F (by norm_num) rimP rimP_inj patPP rimP_ok b d1 d2 hfac 0 2 (by decide) (by decide) sg ?_
  intro i hi j hj hjc

  rcases rows_C i j hi hj hjc with ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩

  · refine ⟨1, lexc_e05 z5 ?_ ?_ ?_, lexc_e05 g1 ?_ ?_ ?_⟩ <;>
      simp only [cv_C_0, cw_C_0, cv_C_1, cw_C_1, cv_C_2, cw_C_2, cv_C_3, cw_C_3, cv_C_4, cw_C_4, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z6 ?_ ?_ ?_, lexc_e05 g2 ?_ ?_ ?_⟩ <;>
      simp only [cv_C_0, cw_C_0, cv_C_1, cw_C_1, cv_C_2, cw_C_2, cv_C_3, cw_C_3, cv_C_4, cw_C_4, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z6 ?_ ?_ ?_, lexc_e05 g3 ?_ ?_ ?_⟩ <;>
      simp only [cv_C_0, cw_C_0, cv_C_1, cw_C_1, cv_C_2, cw_C_2, cv_C_3, cw_C_3, cv_C_4, cw_C_4, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z4 ?_ ?_ ?_, lexc_e05 g3 ?_ ?_ ?_⟩ <;>
      simp only [cv_C_0, cw_C_0, cv_C_1, cw_C_1, cv_C_2, cw_C_2, cv_C_3, cw_C_3, cv_C_4, cw_C_4, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z4 ?_ ?_ ?_, lexc_e05 g4 ?_ ?_ ?_⟩ <;>
      simp only [cv_C_0, cw_C_0, cv_C_1, cw_C_1, cv_C_2, cw_C_2, cv_C_3, cw_C_3, cv_C_4, cw_C_4, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z0 ?_ ?_ ?_, lexc_e05 g4 ?_ ?_ ?_⟩ <;>
      simp only [cv_C_0, cw_C_0, cv_C_1, cw_C_1, cv_C_2, cw_C_2, cv_C_3, cw_C_3, cv_C_4, cw_C_4, inner_sub_left] <;> ring
theorem cv_D_0 : rim125046 0 = 1 := by decide
theorem cw_D_0 : rim125046 (0 + 1) = 2 := by decide
theorem cv_D_1 : rim125046 1 = 2 := by decide
theorem cw_D_1 : rim125046 (1 + 1) = 5 := by decide
theorem cv_D_2 : rim125046 2 = 5 := by decide
theorem cw_D_2 : rim125046 (2 + 1) = 0 := by decide
theorem cv_D_3 : rim125046 3 = 0 := by decide
theorem cw_D_3 : rim125046 (3 + 1) = 4 := by decide
theorem cv_D_4 : rim125046 4 = 4 := by decide
theorem cw_D_4 : rim125046 (4 + 1) = 6 := by decide
theorem cv_D_5 : rim125046 5 = 6 := by decide
theorem cw_D_5 : rim125046 (5 + 1) = 1 := by decide
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem rows_D : ∀ i j : ZMod 6, i ≠ 2 → (j = i ∨ j = i + 1) → j ≠ 1 →
    (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 5) ∨ (i = 5 ∧ j = 0) := by decide

theorem split_D (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) (sg : ℝ)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if pat125046 t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
              (if pat125046 t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
              (if pat125046 t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫))
    (z0 : LexPos3 ⟪x 2 - x 0, b⟫ ⟪x 2 - x 0, d1⟫ ⟪x 2 - x 0, d2⟫)
    (z1 : LexPos3 ⟪x 2 - x 1, b⟫ ⟪x 2 - x 1, d1⟫ ⟪x 2 - x 1, d2⟫)
    (z4 : LexPos3 ⟪x 2 - x 4, b⟫ ⟪x 2 - x 4, d1⟫ ⟪x 2 - x 4, d2⟫)
    (z5 : LexPos3 ⟪x 5 - x 2, b⟫ ⟪x 5 - x 2, d1⟫ ⟪x 5 - x 2, d2⟫)
    (z6 : LexPos3 ⟪x 2 - x 6, b⟫ ⟪x 2 - x 6, d1⟫ ⟪x 2 - x 6, d2⟫)
    (g0 : LexPos3 (-(sg * det3 (x 2 - x 1) (x 0 - x 5) b)) (-(sg * det3 (x 2 - x 1) (x 0 - x 5) d1)) (-(sg * det3 (x 2 - x 1) (x 0 - x 5) d2)))
    (g1 : LexPos3 (sg * det3 (x 5 - x 2) (x 0 - x 5) b) (sg * det3 (x 5 - x 2) (x 0 - x 5) d1) (sg * det3 (x 5 - x 2) (x 0 - x 5) d2))
    (g3 : LexPos3 (-(sg * det3 (x 4 - x 0) (x 0 - x 5) b)) (-(sg * det3 (x 4 - x 0) (x 0 - x 5) d1)) (-(sg * det3 (x 4 - x 0) (x 0 - x 5) d2)))
    (g4 : LexPos3 (-(sg * det3 (x 6 - x 4) (x 0 - x 5) b)) (-(sg * det3 (x 6 - x 4) (x 0 - x 5) d1)) (-(sg * det3 (x 6 - x 4) (x 0 - x 5) d2)))
    (g5 : LexPos3 (-(sg * det3 (x 1 - x 6) (x 0 - x 5) b)) (-(sg * det3 (x 1 - x 6) (x 0 - x 5) d1)) (-(sg * det3 (x 1 - x 6) (x 0 - x 5) d2))) :
    Gen.SplitAny F := by

  refine Gen.splitAny_of_lex3 F (by norm_num) rim125046 rim125046_inj pat125046 rim125046_ok b d1 d2 hfac 2 1 (by decide) (by decide) sg ?_
  intro i hi j hj hjc

  rcases rows_D i j hi hj hjc with ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩

  · refine ⟨-1, lexc_e05 z1 ?_ ?_ ?_, lexc_e05 g0 ?_ ?_ ?_⟩ <;>
      simp only [cv_D_0, cw_D_0, cv_D_1, cw_D_1, cv_D_2, cw_D_2, cv_D_3, cw_D_3, cv_D_4, cw_D_4, cv_D_5, cw_D_5, inner_sub_left] <;> ring

  · refine ⟨1, lexc_e05 z5 ?_ ?_ ?_, lexc_e05 g1 ?_ ?_ ?_⟩ <;>
      simp only [cv_D_0, cw_D_0, cv_D_1, cw_D_1, cv_D_2, cw_D_2, cv_D_3, cw_D_3, cv_D_4, cw_D_4, cv_D_5, cw_D_5, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z0 ?_ ?_ ?_, lexc_e05 g3 ?_ ?_ ?_⟩ <;>
      simp only [cv_D_0, cw_D_0, cv_D_1, cw_D_1, cv_D_2, cw_D_2, cv_D_3, cw_D_3, cv_D_4, cw_D_4, cv_D_5, cw_D_5, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z4 ?_ ?_ ?_, lexc_e05 g3 ?_ ?_ ?_⟩ <;>
      simp only [cv_D_0, cw_D_0, cv_D_1, cw_D_1, cv_D_2, cw_D_2, cv_D_3, cw_D_3, cv_D_4, cw_D_4, cv_D_5, cw_D_5, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z4 ?_ ?_ ?_, lexc_e05 g4 ?_ ?_ ?_⟩ <;>
      simp only [cv_D_0, cw_D_0, cv_D_1, cw_D_1, cv_D_2, cw_D_2, cv_D_3, cw_D_3, cv_D_4, cw_D_4, cv_D_5, cw_D_5, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z6 ?_ ?_ ?_, lexc_e05 g4 ?_ ?_ ?_⟩ <;>
      simp only [cv_D_0, cw_D_0, cv_D_1, cw_D_1, cv_D_2, cw_D_2, cv_D_3, cw_D_3, cv_D_4, cw_D_4, cv_D_5, cw_D_5, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z6 ?_ ?_ ?_, lexc_e05 g5 ?_ ?_ ?_⟩ <;>
      simp only [cv_D_0, cw_D_0, cv_D_1, cw_D_1, cv_D_2, cw_D_2, cv_D_3, cw_D_3, cv_D_4, cw_D_4, cv_D_5, cw_D_5, inner_sub_left] <;> ring

  · refine ⟨-1, lexc_e05 z1 ?_ ?_ ?_, lexc_e05 g5 ?_ ?_ ?_⟩ <;>
      simp only [cv_D_0, cw_D_0, cv_D_1, cw_D_1, cv_D_2, cw_D_2, cv_D_3, cw_D_3, cv_D_4, cw_D_4, cv_D_5, cw_D_5, inner_sub_left] <;> ring

section Dets
open Minimality.LeafB.Rows Minimality.C2E36 Minimality.LeafB

theorem obl_vals05 (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 0 = 1 ∧ oblX2 x 0 = 0 ∧ oblX6 x 0 = 0 ∧ oblX0 x 1 = 0 ∧ oblX2 x 1 = 0 ∧
    oblX6 x 1 = 0 ∧ oblX0 x 2 = 0 ∧ oblX2 x 2 = 1 ∧ oblX6 x 2 = 0 ∧ oblX0 x 6 = 0 ∧
    oblX2 x 6 = 0 ∧ oblX6 x 6 = 1 := by
  have hD : vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := (T24.M4.type24OfFac F).det_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [oblX0, oblX2, oblX6, det24] <;> rw [div_eq_iff hD] <;>
    simp only [vol3, sub_self, PiLp.zero_apply] <;> ring

theorem lex2 {a b c : ℝ} (h : 0 < a ∨ (a = 0 ∧ 0 < b)) : LexPos3 a b c := by
  rcases h with h | ⟨h0, h1⟩
  · exact Or.inl h
  · exact Or.inr ⟨h0, Or.inl h1⟩

theorem rowpos {k P Q : ℝ} (hk : 0 < k) (hP : 0 < P) (h : Q = k * P) : 0 < Q := by
  rw [h]; exact mul_pos hk hP

theorem comb3 (F : S0xFac 9 s0x_S24 x) (i j : Fin 7) :
    x i - x j = (oblX0 x i - oblX0 x j) • (x 0 - x 1) + (oblX2 x i - oblX2 x j) • (x 2 - x 1) +
      (oblX6 x i - oblX6 x j) • (x 6 - x 1) := by
  have hi := Res236K.hrep' F i
  have hj := Res236K.hrep' F j
  have : x i - x j = (x i - x 1) - (x j - x 1) := by abel
  rw [this, hi, hj]; simp only [T24.HC.capView]; module

theorem D3 (F : S0xFac 9 s0x_S24 x) (i j k l m n : Fin 7) :
    det3 (x i - x j) (x k - x l) (x m - x n) =
      ((oblX0 x i - oblX0 x j) * ((oblX2 x k - oblX2 x l) * (oblX6 x m - oblX6 x n) - (oblX6 x k - oblX6 x l) * (oblX2 x m - oblX2 x n))
       - (oblX2 x i - oblX2 x j) * ((oblX0 x k - oblX0 x l) * (oblX6 x m - oblX6 x n) - (oblX6 x k - oblX6 x l) * (oblX0 x m - oblX0 x n))
       + (oblX6 x i - oblX6 x j) * ((oblX0 x k - oblX0 x l) * (oblX2 x m - oblX2 x n) - (oblX2 x k - oblX2 x l) * (oblX0 x m - oblX0 x n))) * det24 x := by
  conv_lhs => arg 1; rw [comb3 F i j]
  conv_lhs => arg 2; rw [comb3 F k l]
  conv_lhs => arg 3; rw [comb3 F m n]
  exact T24.M4.det3_frame x _ _ _ _ _ _ _ _ _

theorem c_gt_alpha {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) : 1 - oblX0 x 4 < oblX6 x 4 := by
  obtain ⟨hp, ha, hb, hc, hf, hd⟩ := posFacts F
  obtain ⟨hm, hh, -, -⟩ := A84.lam_range F h.cr h.q1 h.r1
  have hnb : nF x * oblX2 x 4 < mF x * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4)) := foot_nb F h
  have hmh := m_add_h (x := x)
  have hn := n_eq (x := x) F
  have hnm : 0 < nF x - mF x := by rw [hn]; linarith
  by_contra hcon; push Not at hcon
  nlinarith [mul_pos hnm hb, mul_nonneg hm.le (sub_nonneg.2 hcon)]

theorem sw13 (Y N M : ℝ³) : det3 Y N M = -det3 M N Y := by
  simp only [det3_expand]; ring

theorem negM (a b c : ℝ³) : det3 a (-b) c = -det3 a b c := by
  simp only [det3_expand, PiLp.neg_apply]; ring

theorem negL (a b c : ℝ³) : det3 (-a) b c = -det3 a b c := by
  simp only [det3_expand, PiLp.neg_apply]; ring

theorem d3z (a b : ℝ³) : det3 a b b = 0 := by
  simp only [det3_expand]; ring

theorem d3zD (a b : ℝ³) : det3 a (-b) b = 0 := by
  simp only [det3_expand, PiLp.neg_apply]; ring

theorem delta_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) : 0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 := by
  have DW := P4c.DW_pos F
  have hκ : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
  have hAB : 0 < ⟪F.N 3, x 0 - x 1⟫ - ⟪F.N 3, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have E4 := P4c.n3_frame_eqs F 4 (by decide)
  have E5 := P4c.n3_frame_eqs F 5 (by decide)
  have key : ⟪F.N 3, x 2 - x 1⟫ * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) =
      -(⟪F.N 3, x 0 - x 1⟫ * ((1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4)) := by
    linear_combination oblX6 x 4 * E5 - oblX6 x 5 * E4
  have hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4 := h.W
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (P4c.nB_neg h).le hc, mul_pos hκ hW]

theorem Kval (F : S0xFac 9 s0x_S24 x) :
    det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 1) =
      -(oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) * det24 x := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := obl_vals05 F
  rw [D3 F 4 0 5 0 0 1]
  simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; ring

theorem phi_sign (F : S0xFac 9 s0x_S24 x) (hM : ⟪F.N 3, x 4 - x 0⟫ = 0) (hN : ⟪F.N 3, x 5 - x 0⟫ = 0)
    (u : ℝ³) :
    det3 (x 4 - x 0) (x 5 - x 0) u * ⟪F.N 3, x 0 - x 1⟫ =
      ⟪F.N 3, u⟫ * det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 1) := by
  have h := det3_smul_eq (x 4 - x 0) (x 5 - x 0) u (F.N 3)
  have h2 := congrArg (fun v : ℝ³ => ⟪v, x 0 - x 1⟫) h
  simp only [inner_add_left, real_inner_smul_left, hM, hN, zero_mul, zero_add] at h2
  exact h2

/-- sign table of `det3 M N u * det24` against `⟪N3, u⟫` (`M = x4 - x0`, `N = x5 - x0`). -/
theorem phi3 {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (h : PW x F s t) (hM : ⟪F.N 3, x 4 - x 0⟫ = 0)
    (hN : ⟪F.N 3, x 5 - x 0⟫ = 0) (u : ℝ³) :
    (⟪F.N 3, u⟫ < 0 → 0 < det3 (x 4 - x 0) (x 5 - x 0) u * det24 x) ∧
    (0 < ⟪F.N 3, u⟫ → det3 (x 4 - x 0) (x 5 - x 0) u * det24 x < 0) ∧
    (⟪F.N 3, u⟫ = 0 → det3 (x 4 - x 0) (x 5 - x 0) u = 0) := by
  have Tt := M4.type24OfFac F
  have hD : det24 x ≠ 0 := Tt.det_ne
  have hD2 : 0 < det24 x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD))
  have hΔ := delta_pos h
  have hA : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
  have ps := phi_sign F hM hN u
  rw [Kval F] at ps
  have key : det3 (x 4 - x 0) (x 5 - x 0) u * det24 x * ⟪F.N 3, x 0 - x 1⟫ =
      -(⟪F.N 3, u⟫ * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) * det24 x ^ 2) := by
    linear_combination det24 x * ps
  refine ⟨fun hu => ?_, fun hu => ?_, fun hu => ?_⟩
  · by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) hA.le, mul_pos (mul_pos (neg_pos.2 hu) hΔ) hD2]
  · by_contra hc; push Not at hc
    nlinarith [mul_nonneg hc hA.le, mul_pos (mul_pos hu hΔ) hD2]
  · have k2 : det3 (x 4 - x 0) (x 5 - x 0) u * det24 x * ⟪F.N 3, x 0 - x 1⟫ = 0 := by
      rw [key, hu]; ring
    rcases mul_eq_zero.1 k2 with h1 | h1
    · exact (mul_eq_zero.1 h1).resolve_right hD
    · exact absurd h1 hA.ne'

theorem psi_vals {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (h : PW x F s t) :
    ⟪F.N 3, x 2 - x 5⟫ < 0 ∧ 0 < ⟪F.N 3, x 6 - x 2⟫ ∧ 0 < ⟪F.N 3, x 4 - x 6⟫ ∧
    ⟪F.N 3, x 0 - x 4⟫ = 0 ∧ ⟪F.N 3, x 2 - x 1⟫ < 0 ∧ 0 < ⟪F.N 3, x 5 - x 2⟫ ∧
    ⟪F.N 3, x 4 - x 0⟫ = 0 ∧ ⟪F.N 3, x 6 - x 4⟫ < 0 ∧ ⟪F.N 3, x 1 - x 6⟫ < 0 := by
  have hB := P4c.nB_neg h
  have hC := P4c.nC_pos h
  have f2 := F.neg 3 2 (by decide)
  have f6 := F.neg 3 6 (by decide)
  rw [F.inner_sub] at hB hC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [F.inner_sub, F.zero 3 5 (by decide)]; linarith
  · rw [F.inner_sub]; linarith
  · rw [F.inner_sub, F.zero 3 4 (by decide)]; linarith
  · rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; ring
  · rw [F.inner_sub]; linarith
  · rw [F.inner_sub, F.zero 3 5 (by decide)]; linarith
  · rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; ring
  · rw [F.inner_sub, F.zero 3 4 (by decide)]; linarith
  · rw [F.inner_sub]; linarith

theorem det_A (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : PW x F s t)
    (hd : 1 < oblX0 x 5) (e : ℝ³) :
    ∃ sg : ℝ, (LexPos3 (-(sg * det3 (x 5 - x 0) (x 6 - x 2) (x 5 - x 0))) (-(sg * det3 (x 5 - x 0) (x 6 - x 2) (x 4 - x 0))) (-(sg * det3 (x 5 - x 0) (x 6 - x 2) e))) ∧ (LexPos3 (sg * det3 (x 2 - x 5) (x 6 - x 2) (x 5 - x 0)) (sg * det3 (x 2 - x 5) (x 6 - x 2) (x 4 - x 0)) (sg * det3 (x 2 - x 5) (x 6 - x 2) e)) ∧ (LexPos3 (-(sg * det3 (x 4 - x 6) (x 6 - x 2) (x 5 - x 0))) (-(sg * det3 (x 4 - x 6) (x 6 - x 2) (x 4 - x 0))) (-(sg * det3 (x 4 - x 6) (x 6 - x 2) e))) ∧ (LexPos3 (-(sg * det3 (x 0 - x 4) (x 6 - x 2) (x 5 - x 0))) (-(sg * det3 (x 0 - x 4) (x 6 - x 2) (x 4 - x 0))) (-(sg * det3 (x 0 - x 4) (x 6 - x 2) e))) := by
  have Tt := M4.type24OfFac F
  have hD : det24 x ≠ 0 := Tt.det_ne
  have hD2 : 0 < det24 x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD))
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := obl_vals05 F
  obtain ⟨hp, ha, hb, hc, hf, hd'⟩ := Rows.posFacts F
  have he : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hα : oblX0 x 4 < 1 := lt_trans (P4c.pa_of h) h.p1
  have hα' : 0 < 1 - oblX0 x 4 := sub_pos.2 hα
  have hd1 : 0 < oblX0 x 5 - 1 := sub_pos.2 hd
  have A4 : 0 < (oblX2 x 5 + oblX6 x 5) * oblX0 x 4 - (oblX0 x 5 - 1) * (oblX2 x 4 + oblX6 x 4 - 1) := by
    obtain ⟨-, -, -, -, -, -, -, -, n7, -⟩ := facN F h
    have hco := LeafB.JE.n7_coef F n7
    have hpw := C2E36.omega3_mul_X0 F
    have hs7 := Rows.supp7 F 4 (by decide)
    rw [← hpw] at hs7
    have h1 : oblX2 x 4 + oblX6 x 4 - 1 < oblX0 x 4 * omega3 x :=
      lt_of_mul_lt_mul_left (by linarith : oblX0 x 3 * (oblX2 x 4 + oblX6 x 4 - 1) < oblX0 x 3 * (oblX0 x 4 * omega3 x)) hp.le
    nlinarith [mul_pos hd1 (sub_pos.2 h1), mul_pos ha (show 0 < oblX2 x 5 + oblX6 x 5 - (oblX0 x 5 - 1) * omega3 x by linarith)]
  refine ⟨det24 x, ?_, ?_, ?_, ?_⟩
  · -- g0
    exact lex2 (Or.inr ⟨(by rw [D3 F 5 0 6 2 5 0]; simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; ring), rowpos hD2 (show (0:ℝ) < ((oblX2 x 4)+(oblX6 x 4))*((oblX0 x 5)-1) + (1-(oblX0 x 4))*((oblX2 x 5)+(oblX6 x 5)) from by nlinarith [mul_pos (add_pos hb hc) hd1, mul_pos hα' (add_pos he hf)]) (by rw [D3 F 5 0 6 2 4 0]; simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; ring)⟩)
  · -- g1
    exact lex2 (Or.inl (rowpos hD2 (show (0:ℝ) < ((oblX2 x 5)+(oblX6 x 5)) + (oblX0 x 5) - 1 from by linarith) (by rw [D3 F 2 5 6 2 5 0]; simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; ring)))
  · -- g3
    exact lex2 (Or.inl (rowpos hD2 (show (0:ℝ) < ((oblX2 x 5)+(oblX6 x 5))*(oblX0 x 4) - ((oblX0 x 5)-1)*((oblX2 x 4)+(oblX6 x 4)-1) from by linarith [A4]) (by rw [D3 F 4 6 6 2 5 0]; simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; ring)))
  · -- g4
    exact lex2 (Or.inl (rowpos hD2 (show (0:ℝ) < (1-(oblX0 x 4))*((oblX2 x 5)+(oblX6 x 5)) + ((oblX0 x 5)-1)*((oblX2 x 4)+(oblX6 x 4)) from by nlinarith [mul_pos (add_pos hb hc) hd1, mul_pos hα' (add_pos he hf)]) (by rw [D3 F 0 4 6 2 5 0]; simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; ring)))

theorem det_B (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : PW x F s t)
    (hd : oblX0 x 5 ≤ 1) (e : ℝ³) :
    ∃ sg : ℝ, (LexPos3 (sg * det3 (x 5 - x 2) (x 2 - x 1) (x 5 - x 0)) (sg * det3 (x 5 - x 2) (x 2 - x 1) (x 4 - x 0)) (sg * det3 (x 5 - x 2) (x 2 - x 1) e)) ∧ (LexPos3 (-(sg * det3 (x 0 - x 5) (x 2 - x 1) (x 5 - x 0))) (-(sg * det3 (x 0 - x 5) (x 2 - x 1) (x 4 - x 0))) (-(sg * det3 (x 0 - x 5) (x 2 - x 1) e))) ∧ (LexPos3 (-(sg * det3 (x 4 - x 0) (x 2 - x 1) (x 5 - x 0))) (-(sg * det3 (x 4 - x 0) (x 2 - x 1) (x 4 - x 0))) (-(sg * det3 (x 4 - x 0) (x 2 - x 1) e))) ∧ (LexPos3 (-(sg * det3 (x 6 - x 4) (x 2 - x 1) (x 5 - x 0))) (-(sg * det3 (x 6 - x 4) (x 2 - x 1) (x 4 - x 0))) (-(sg * det3 (x 6 - x 4) (x 2 - x 1) e))) ∧ (LexPos3 (-(sg * det3 (x 1 - x 6) (x 2 - x 1) (x 5 - x 0))) (-(sg * det3 (x 1 - x 6) (x 2 - x 1) (x 4 - x 0))) (-(sg * det3 (x 1 - x 6) (x 2 - x 1) e))) := by
  have Tt := M4.type24OfFac F
  have hD : det24 x ≠ 0 := Tt.det_ne
  have hD2 : 0 < det24 x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD))
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := obl_vals05 F
  obtain ⟨hp, ha, hb, hc, hf, hd'⟩ := Rows.posFacts F
  have he : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hα : oblX0 x 4 < 1 := lt_trans (P4c.pa_of h) h.p1
  have hα' : 0 < 1 - oblX0 x 4 := sub_pos.2 hα
  have hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4 := h.W
  have hβ : 0 ≤ 1 - oblX0 x 5 := by linarith
  have hcα := c_gt_alpha h
  have B4 : 0 < oblX0 x 4 * oblX6 x 5 - (1 - oblX0 x 5) * (1 - oblX6 x 4) := by
    rcases le_or_gt 1 (oblX6 x 4) with h1 | h1
    · nlinarith [mul_nonneg hβ (sub_nonneg.2 h1), mul_pos ha hf]
    · have h2 : 0 < oblX0 x 4 * oblX6 x 5 - (1 - oblX0 x 5) * (1 - oblX6 x 4) ∨ True := Or.inr trivial
      by_contra hneg; push Not at hneg
      nlinarith [mul_pos hW (sub_pos.2 h1), mul_pos (sub_pos.2 hcα) hf, mul_nonneg hc.le (neg_nonneg.2 hneg)]
  refine ⟨det24 x, ?_, ?_, ?_, ?_, ?_⟩
  · -- g1
    exact lex2 (Or.inl (rowpos hD2 (show (0:ℝ) < (oblX6 x 5) from hf) (by rw [D3 F 5 2 2 1 5 0]; simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; ring)))
  · -- g2
    exact lex2 (Or.inr ⟨(by rw [D3 F 0 5 2 1 5 0]; simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; ring), rowpos hD2 (show (0:ℝ) < (1-(oblX0 x 4))*(oblX6 x 5) - (1-(oblX0 x 5))*(oblX6 x 4) from hW) (by rw [D3 F 0 5 2 1 4 0]; simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; ring)⟩)
  · -- g3
    exact lex2 (Or.inl (rowpos hD2 (show (0:ℝ) < (1-(oblX0 x 4))*(oblX6 x 5) - (1-(oblX0 x 5))*(oblX6 x 4) from hW) (by rw [D3 F 4 0 2 1 5 0]; simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; ring)))
  · -- g4
    exact lex2 (Or.inl (rowpos hD2 (show (0:ℝ) < (oblX0 x 4)*(oblX6 x 5) - (1-(oblX0 x 5))*(1-(oblX6 x 4)) from B4) (by rw [D3 F 6 4 2 1 5 0]; simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; ring)))
  · -- g5
    have e1 : -(det24 x * det3 (x 1 - x 6) (x 2 - x 1) (x 5 - x 0)) = det24 x ^ 2 * (1 - oblX0 x 5) := (by rw [D3 F 1 6 2 1 5 0]; simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; ring)
    rcases hβ.lt_or_eq with h1 | h1
    · exact Or.inl (by rw [e1]; exact mul_pos hD2 h1)
    · refine Or.inr ⟨by rw [e1, ← h1, mul_zero], Or.inl (rowpos hD2 (show (0:ℝ) < 1-(oblX0 x 4) from hα') (by rw [D3 F 1 6 2 1 4 0]; simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]; ring))⟩

theorem det_C (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : PW x F s t)
    (e : ℝ³) (he : 0 < ⟪F.N 3, e⟫) :
    ∃ sg : ℝ, (LexPos3 (sg * det3 (x 2 - x 5) (x 5 - x 0) (x 5 - x 0)) (sg * det3 (x 2 - x 5) (x 5 - x 0) (x 4 - x 0)) (sg * det3 (x 2 - x 5) (x 5 - x 0) e)) ∧ (LexPos3 (-(sg * det3 (x 6 - x 2) (x 5 - x 0) (x 5 - x 0))) (-(sg * det3 (x 6 - x 2) (x 5 - x 0) (x 4 - x 0))) (-(sg * det3 (x 6 - x 2) (x 5 - x 0) e))) ∧ (LexPos3 (-(sg * det3 (x 4 - x 6) (x 5 - x 0) (x 5 - x 0))) (-(sg * det3 (x 4 - x 6) (x 5 - x 0) (x 4 - x 0))) (-(sg * det3 (x 4 - x 6) (x 5 - x 0) e))) ∧ (LexPos3 (-(sg * det3 (x 0 - x 4) (x 5 - x 0) (x 5 - x 0))) (-(sg * det3 (x 0 - x 4) (x 5 - x 0) (x 4 - x 0))) (-(sg * det3 (x 0 - x 4) (x 5 - x 0) e))) := by
  obtain ⟨-, -, -, -, n3, m3, -, -, -, -⟩ := facN F h
  have ph := phi3 F h m3 n3
  obtain ⟨p1, p2, p3, p4, -, -, -, -, -⟩ := psi_vals F h
  have hneg : x 0 - x 4 = -(x 4 - x 0) := by abel
  refine ⟨-(det24 x), ?_, ?_, ?_, ?_⟩
  · refine lex2 (Or.inr ⟨by rw [d3z]; ring, ?_⟩)
    rw [sw13]; have := (ph (x 2 - x 5)).1 p1; nlinarith
  · refine lex2 (Or.inr ⟨by rw [d3z]; ring, ?_⟩)
    rw [sw13]; have := (ph (x 6 - x 2)).2.1 p2; nlinarith
  · refine lex2 (Or.inr ⟨by rw [d3z]; ring, ?_⟩)
    rw [sw13]; have := (ph (x 4 - x 6)).2.1 p3; nlinarith
  · refine Or.inr ⟨by rw [d3z]; ring, Or.inr ⟨?_, ?_⟩⟩
    · rw [sw13, (ph (x 0 - x 4)).2.2 p4]; ring
    · rw [hneg, negL]; have := (ph e).2.1 he; nlinarith

theorem det_D (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : PW x F s t)
    (e : ℝ³) (he : 0 < ⟪F.N 3, e⟫) :
    ∃ sg : ℝ, (LexPos3 (-(sg * det3 (x 2 - x 1) (x 0 - x 5) (x 5 - x 0))) (-(sg * det3 (x 2 - x 1) (x 0 - x 5) (x 4 - x 0))) (-(sg * det3 (x 2 - x 1) (x 0 - x 5) e))) ∧ (LexPos3 (sg * det3 (x 5 - x 2) (x 0 - x 5) (x 5 - x 0)) (sg * det3 (x 5 - x 2) (x 0 - x 5) (x 4 - x 0)) (sg * det3 (x 5 - x 2) (x 0 - x 5) e)) ∧ (LexPos3 (-(sg * det3 (x 4 - x 0) (x 0 - x 5) (x 5 - x 0))) (-(sg * det3 (x 4 - x 0) (x 0 - x 5) (x 4 - x 0))) (-(sg * det3 (x 4 - x 0) (x 0 - x 5) e))) ∧ (LexPos3 (-(sg * det3 (x 6 - x 4) (x 0 - x 5) (x 5 - x 0))) (-(sg * det3 (x 6 - x 4) (x 0 - x 5) (x 4 - x 0))) (-(sg * det3 (x 6 - x 4) (x 0 - x 5) e))) ∧ (LexPos3 (-(sg * det3 (x 1 - x 6) (x 0 - x 5) (x 5 - x 0))) (-(sg * det3 (x 1 - x 6) (x 0 - x 5) (x 4 - x 0))) (-(sg * det3 (x 1 - x 6) (x 0 - x 5) e))) := by
  obtain ⟨-, -, -, -, n3, m3, -, -, -, -⟩ := facN F h
  have ph := phi3 F h m3 n3
  obtain ⟨-, -, -, -, p5, p6, p7, p8, p9⟩ := psi_vals F h
  have hn0 : x 0 - x 5 = -(x 5 - x 0) := by abel
  have vD : ∀ Y : ℝ³, det3 Y (x 0 - x 5) (x 4 - x 0) = det3 (x 4 - x 0) (x 5 - x 0) Y := by
    intro Y; rw [hn0, negM, sw13]; ring
  refine ⟨-(det24 x), ?_, ?_, ?_, ?_, ?_⟩
  · refine lex2 (Or.inr ⟨by rw [hn0, d3zD]; ring, ?_⟩)
    rw [vD]; have := (ph (x 2 - x 1)).1 p5; nlinarith
  · refine lex2 (Or.inr ⟨by rw [hn0, d3zD]; ring, ?_⟩)
    rw [vD]; have := (ph (x 5 - x 2)).2.1 p6; nlinarith
  · refine Or.inr ⟨by rw [hn0, d3zD]; ring, Or.inr ⟨?_, ?_⟩⟩
    · rw [vD, (ph (x 4 - x 0)).2.2 p7]; ring
    · rw [hn0, negM]; have := (ph e).2.1 he; nlinarith
  · refine lex2 (Or.inr ⟨by rw [hn0, d3zD]; ring, ?_⟩)
    rw [vD]; have := (ph (x 6 - x 4)).1 p8; nlinarith
  · refine lex2 (Or.inr ⟨by rw [hn0, d3zD]; ring, ?_⟩)
    rw [vD]; have := (ph (x 1 - x 6)).1 p9; nlinarith

end Dets

theorem inner_sub_dec (a b c N : ℝ³) : ⟪a - c, N⟫ = ⟪a - b, N⟫ + ⟪b - c, N⟫ := by
  rw [← inner_add_left]; congr 1; abel

/-- A138 secs. 1b-1f.  Modulo the four determinant lemmas `det_A .. det_D` (OPEN). -/
theorem edge05_split (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : PW x F s t) (hH : H5 x ≤ 0)
    (hU : Upper3 x) : Gen.SplitAny F := by
  obtain ⟨hNP, h6, h1⟩ := hU
  have hU' : Upper3 x := ⟨hNP, h6, h1⟩
  obtain ⟨e, he, he2⟩ := exists_e F
  have pp0 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 (x_ne F (by decide))
  have p4 : 0 < ⟪x 5 - x 4, x 5 - x 0⟫ := by
    have := inner_sub_dec (x 5) (x 0) (x 4) (x 5 - x 0)
    have e1 : ⟪x 0 - x 4, x 5 - x 0⟫ = -⟪x 4 - x 0, x 5 - x 0⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    linarith
  have K5 : ⟪x 5 - x 2, x 5 - x 0⟫ ≤ 0 := by
    have k := K5_eq x
    have := inner_sub_dec (x 5) (x 0) (x 2) (x 5 - x 0)
    have e1 : ⟪x 0 - x 2, x 5 - x 0⟫ = -⟪x 2 - x 0, x 5 - x 0⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    have := h.p5
    linarith
  have dich := lexpos3_dich (a := ⟪x 2 - x 5, x 5 - x 0⟫) (b := ⟪x 2 - x 5, x 4 - x 0⟫)
    (c := ⟪x 2 - x 5, e⟫) (he2 5 2 (by decide))
  rcases dich with z25 | z52
  · rcases lt_or_ge 1 (oblX0 x 5) with hd | hd
    · obtain ⟨sg, g0, g1, g3, g4⟩ := det_A F h hd e
      exact split_A F _ _ e sg (facRowsP F h hd e he) (z2 := z25) (z0 := Or.inl pp0)
        (z4 := Or.inl p4) (z6 := Or.inl h6) g0 g1 g3 g4
    · obtain ⟨sg, g1, g2, g3, g4, g5⟩ := det_B F h hd e
      exact split_B F _ _ e sg (facRowsQ F h hd e he) (z2 := z25) (z0 := Or.inl pp0)
        (z1 := Or.inl h1) (z4 := Or.inl p4) (z6 := Or.inl h6) g1 g2 g3 g4 g5
  · have t0 : ⟪x 5 - x 2, x 5 - x 0⟫ = 0 := by
      have := lexpos3_nonneg z52
      have e1 : ⟪x 5 - x 2, x 5 - x 0⟫ = -⟪x 2 - x 5, x 5 - x 0⟫ := by
        rw [← inner_neg_left]; congr 1; abel
      linarith
    have z5 : LexPos3 ⟪x 5 - x 2, x 5 - x 0⟫ ⟪x 5 - x 2, x 4 - x 0⟫ ⟪x 5 - x 2, e⟫ := by
      refine lexc_e05 z52 ?_ ?_ ?_ <;> simp only [inner_sub_left] <;> ring
    have q : ∀ v : Fin 7, 0 < ⟪x 5 - x v, x 5 - x 0⟫ → 0 < ⟪x 2 - x v, x 5 - x 0⟫ := by
      intro v hv
      have := inner_sub_dec (x 2) (x 5) (x v) (x 5 - x 0)
      have e1 : ⟪x 2 - x 5, x 5 - x 0⟫ = -⟪x 5 - x 2, x 5 - x 0⟫ := by
        rw [← inner_neg_left]; congr 1; abel
      linarith
    rcases lt_or_ge 1 (oblX0 x 5) with hd | hd
    · obtain ⟨sg, g1, g2, g3, g4⟩ := det_C F h e he
      exact split_C F _ _ e sg (facRowsP F h hd e he) (z5 := z5) (z0 := Or.inl (q 0 pp0))
        (z4 := Or.inl (q 4 p4)) (z6 := Or.inl (q 6 h6)) g1 g2 g3 g4
    · obtain ⟨sg, g0, g1, g3, g4, g5⟩ := det_D F h e he
      exact split_D F _ _ e sg (facRowsQ F h hd e he) (z5 := z5) (z0 := Or.inl (q 0 pp0))
        (z1 := Or.inl (q 1 h1)) (z4 := Or.inl (q 4 p4)) (z6 := Or.inl (q 6 h6)) g0 g1 g3 g4 g5

theorem posW_false {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) (hU : Upper3 x) : False := by
  have hE := P4c.part4_of_B2 B2.b2pos_proof x F s t h
  exact A48b.noSplit_of_dom F h.cr (edge05_split F h hE.2.1 hU)

theorem leafB_rest (hU : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t → Upper3 x)
    (ha : Part11a_Double) (hb : Part11b_Walls) (hc : Part11c_Open) (hd : Part11d_Single) :
    A100.LeafBRestP1T4 := by
  intro x F s t hL hS hS' hR hR'
  rcases lt_or_ge 0 (WW x) with hW | hW
  · exact posW_false (pw_of_leaf hL hW) (hU x F s t (pw_of_leaf hL hW))
  rcases lt_or_ge 0 (WW (x ∘ Sym.pi24)) with hW' | hW'
  · exact posW_false (pw_mirror hL hW') (hU _ _ _ _ (pw_mirror hL hW'))
  obtain ⟨hU1, hV1⟩ := part1_proof x F s t hL.1 hW hW'
  exact part11_of ha hb hc hd x F s t hL hW hW' hU1 hV1 hS hS'


end Minimality.LeafB.E05
