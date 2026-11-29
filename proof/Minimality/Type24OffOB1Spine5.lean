module

public import Minimality.Type24OffOB1Spine4

/-!
# Type 24 off-`OB1`: the `B1T` face chord with the cone letters derived (job SPINE5)

nopert229 notes/SPINE-TABLE.md sections SPINE3, SPINE4, SPINE5.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Q45
  Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **Dual-basis cone lemma**: `v1 v2 v3` with dual functionals `Na Nb Nc` (`Na ⟂ v2 v3`, ...) and nonzero diagonal. -/
theorem sp5_cone (v1 v2 v3 w Na Nb Nc : ℝ³)
    (a2 : ⟪Na, v2⟫ = 0) (a3 : ⟪Na, v3⟫ = 0) (b1 : ⟪Nb, v1⟫ = 0) (b3 : ⟪Nb, v3⟫ = 0)
    (c1 : ⟪Nc, v1⟫ = 0) (c2 : ⟪Nc, v2⟫ = 0)
    (da : ⟪Na, v1⟫ ≠ 0) (db : ⟪Nb, v2⟫ ≠ 0) (dc : ⟪Nc, v3⟫ ≠ 0) :
    w = (⟪Na, w⟫ / ⟪Na, v1⟫) • v1 + (⟪Nb, w⟫ / ⟪Nb, v2⟫) • v2 + (⟪Nc, w⟫ / ⟪Nc, v3⟫) • v3 := by
  have li : LinearIndependent ℝ ![v1, v2, v3] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg
    have ha := congrArg (fun v => ⟪Na, v⟫) hg
    have hb := congrArg (fun v => ⟪Nb, v⟫) hg
    have hc := congrArg (fun v => ⟪Nc, v⟫) hg
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, a2, a3, b1, b3, c1, c2] at ha hb hc
    intro i
    fin_cases i
    · simpa [da] using ha
    · simpa [db] using hb
    · simpa [dc] using hc
  have top := li.span_eq_top_of_card_eq_finrank' (by simp)
  have hw : w ∈ Submodule.span ℝ (Set.range ![v1, v2, v3]) := by rw [top]; trivial
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  have ha : ⟪Na, w⟫ = g 0 * ⟪Na, v1⟫ := by
    rw [← hg]; simp only [inner_add_right, real_inner_smul_right, a2, a3]; ring
  have hb : ⟪Nb, w⟫ = g 1 * ⟪Nb, v2⟫ := by
    rw [← hg]; simp only [inner_add_right, real_inner_smul_right, b1, b3]; ring
  have hc : ⟪Nc, w⟫ = g 2 * ⟪Nc, v3⟫ := by
    rw [← hg]; simp only [inner_add_right, real_inner_smul_right, c1, c2]; ring
  rw [ha, hb, hc, mul_div_cancel_right₀ _ da, mul_div_cancel_right₀ _ db, mul_div_cancel_right₀ _ dc]
  exact hg.symm

/-- Cone at the vertex `4` (edges `40`, `46`, `43`, dual facets `8`, `3`, `4`). -/
theorem sp5_dec4 (F : S0xFac 9 s0x_S24 x) (q : Fin 7) :
    x q - x 4 = (F.f 8 (x q) / F.f 8 (x 0)) • (x 0 - x 4) + (F.f 3 (x q) / F.f 3 (x 6)) • (x 6 - x 4) +
      (F.f 4 (x q) / F.f 4 (x 3)) • (x 3 - x 4) := by
  have z8 : ∀ i j, i ∈ s0x_S24 8 → j ∈ s0x_S24 8 → ⟪F.N 8, x i - x j⟫ = 0 := fun i j hi hj => by
    rw [F.inner_sub, F.zero 8 i hi, F.zero 8 j hj, sub_self]
  have z3 : ∀ i j, i ∈ s0x_S24 3 → j ∈ s0x_S24 3 → ⟪F.N 3, x i - x j⟫ = 0 := fun i j hi hj => by
    rw [F.inner_sub, F.zero 3 i hi, F.zero 3 j hj, sub_self]
  have z4 : ∀ i j, i ∈ s0x_S24 4 → j ∈ s0x_S24 4 → ⟪F.N 4, x i - x j⟫ = 0 := fun i j hi hj => by
    rw [F.inner_sub, F.zero 4 i hi, F.zero 4 j hj, sub_self]
  have e8 : ∀ i, ⟪F.N 8, x i - x 4⟫ = F.f 8 (x i) := fun i => by
    rw [F.inner_sub, F.zero 8 4 (by decide), sub_zero]
  have e3 : ∀ i, ⟪F.N 3, x i - x 4⟫ = F.f 3 (x i) := fun i => by
    rw [F.inner_sub, F.zero 3 4 (by decide), sub_zero]
  have e4 : ∀ i, ⟪F.N 4, x i - x 4⟫ = F.f 4 (x i) := fun i => by
    rw [F.inner_sub, F.zero 4 4 (by decide), sub_zero]
  have h := sp5_cone (x 0 - x 4) (x 6 - x 4) (x 3 - x 4) (x q - x 4) (F.N 8) (F.N 3) (F.N 4)
    (z8 _ _ (by decide) (by decide)) (z8 _ _ (by decide) (by decide))
    (z3 _ _ (by decide) (by decide)) (z3 _ _ (by decide) (by decide))
    (z4 _ _ (by decide) (by decide)) (z4 _ _ (by decide) (by decide))
    (by rw [e8]; exact (F.neg 8 0 (by decide)).ne) (by rw [e3]; exact (F.neg 3 6 (by decide)).ne)
    (by rw [e4]; exact (F.neg 4 3 (by decide)).ne)
  rw [e8, e8, e3, e3, e4, e4] at h
  exact h

/-- Cone at the vertex `5` (edges `50`, `52`, `53`, dual facets `6`, `3`, `2`). -/
theorem sp5_dec5 (F : S0xFac 9 s0x_S24 x) (q : Fin 7) :
    x q - x 5 = (F.f 6 (x q) / F.f 6 (x 0)) • (x 0 - x 5) + (F.f 3 (x q) / F.f 3 (x 2)) • (x 2 - x 5) +
      (F.f 2 (x q) / F.f 2 (x 3)) • (x 3 - x 5) := by
  have z6 : ∀ i j, i ∈ s0x_S24 6 → j ∈ s0x_S24 6 → ⟪F.N 6, x i - x j⟫ = 0 := fun i j hi hj => by
    rw [F.inner_sub, F.zero 6 i hi, F.zero 6 j hj, sub_self]
  have z3 : ∀ i j, i ∈ s0x_S24 3 → j ∈ s0x_S24 3 → ⟪F.N 3, x i - x j⟫ = 0 := fun i j hi hj => by
    rw [F.inner_sub, F.zero 3 i hi, F.zero 3 j hj, sub_self]
  have z2 : ∀ i j, i ∈ s0x_S24 2 → j ∈ s0x_S24 2 → ⟪F.N 2, x i - x j⟫ = 0 := fun i j hi hj => by
    rw [F.inner_sub, F.zero 2 i hi, F.zero 2 j hj, sub_self]
  have e6 : ∀ i, ⟪F.N 6, x i - x 5⟫ = F.f 6 (x i) := fun i => by
    rw [F.inner_sub, F.zero 6 5 (by decide), sub_zero]
  have e3 : ∀ i, ⟪F.N 3, x i - x 5⟫ = F.f 3 (x i) := fun i => by
    rw [F.inner_sub, F.zero 3 5 (by decide), sub_zero]
  have e2 : ∀ i, ⟪F.N 2, x i - x 5⟫ = F.f 2 (x i) := fun i => by
    rw [F.inner_sub, F.zero 2 5 (by decide), sub_zero]
  have h := sp5_cone (x 0 - x 5) (x 2 - x 5) (x 3 - x 5) (x q - x 5) (F.N 6) (F.N 3) (F.N 2)
    (z6 _ _ (by decide) (by decide)) (z6 _ _ (by decide) (by decide))
    (z3 _ _ (by decide) (by decide)) (z3 _ _ (by decide) (by decide))
    (z2 _ _ (by decide) (by decide)) (z2 _ _ (by decide) (by decide))
    (by rw [e6]; exact (F.neg 6 0 (by decide)).ne) (by rw [e3]; exact (F.neg 3 2 (by decide)).ne)
    (by rw [e2]; exact (F.neg 2 3 (by decide)).ne)
  rw [e6, e6, e3, e3, e2, e2] at h
  exact h

/-- `P < H3` (cone at `5`, uses `X6`) as scalars. -/
theorem sp5_H35 (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusB1 x)
    (hX6 : F.f 3 (x 6) < F.f 3 (x 2)) :
    ⟪x 5 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ := by
  have hT1 := hT.1
  have hT2 := hT.2
  have f6_0 := F.neg 6 0 (by decide)
  have f3_2 := F.neg 3 2 (by decide)
  have f2_3 := F.neg 2 3 (by decide)
  have f6_4 := F.neg 6 4 (by decide)
  have f2_4 := F.neg 2 4 (by decide)
  have f6_6 := F.neg 6 6 (by decide)
  have f2_6 := F.neg 2 6 (by decide)
  have f3_4 := F.zero 3 4 (by decide)
  have hP := sp4_P_pos F
  have hI : ∀ a b : Fin 7, ⟪x a - x b, x 5 - x 0⟫ = ⟪x a, x 5 - x 0⟫ - ⟪x b, x 5 - x 0⟫ :=
    fun a b => inner_sub_left _ _ _
  have d4 := congrArg (fun v => ⟪v, x 5 - x 0⟫) (sp5_dec5 F 4)
  have d6 := congrArg (fun v => ⟪v, x 5 - x 0⟫) (sp5_dec5 F 6)
  simp only [inner_add_left, real_inner_smul_left, hI, f3_4, zero_div, zero_mul, add_zero] at d4 d6
  have hPI : ⟪x 5 - x 0, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫ := hI 5 0
  have hHI : ⟪x 3 - x 0, x 5 - x 0⟫ = ⟪x 3, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫ := hI 3 0
  set al' := F.f 6 (x 4) / F.f 6 (x 0) with hal'
  set ga' := F.f 2 (x 4) / F.f 2 (x 3) with hga'
  set al := F.f 6 (x 6) / F.f 6 (x 0) with hal
  set be := F.f 3 (x 6) / F.f 3 (x 2) with hbe
  set ga := F.f 2 (x 6) / F.f 2 (x 3) with hga
  have pal' : 0 < al' := div_pos_of_neg_of_neg f6_4 f6_0
  have pga' : 0 < ga' := div_pos_of_neg_of_neg f2_4 f2_3
  have pal : 0 < al := div_pos_of_neg_of_neg f6_6 f6_0
  have pga : 0 < ga := div_pos_of_neg_of_neg f2_6 f2_3
  have pbe : 1 < be := by
    rw [hbe, one_lt_div_of_neg f3_2]; exact hX6
  by_contra hcon
  push_neg at hcon
  set P := ⟪x 5 - x 0, x 5 - x 0⟫
  set H := ⟪x 3 - x 0, x 5 - x 0⟫
  have hk1 : ⟪x 4, x 5 - x 0⟫ - ⟪x 5, x 5 - x 0⟫ < 0 := by
    have := mul_pos pal' hP
    have := mul_nonneg pga'.le (sub_nonneg.mpr hcon)
    nlinarith
  have hk2 : (1 - be) * (⟪x 4, x 5 - x 0⟫ - ⟪x 5, x 5 - x 0⟫) < 0 := by
    have := mul_pos pal hP
    have := mul_nonneg pga.le (sub_nonneg.mpr hcon)
    nlinarith
  nlinarith [mul_pos (sub_pos.mpr pbe) (neg_pos.mpr hk1)]

/-- `c < H3`, `N7 . u < 0`, `0 < N8 . u` (cone at `4`; the last two use `X6`). -/
theorem sp5_N78 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x)
    (hX6 : F.f 3 (x 6) < F.f 3 (x 2)) :
    ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ ∧ ⟪F.N 7, sp4U x⟫ < 0 ∧ 0 < ⟪F.N 8, sp4U x⟫ := by
  have hs := sp4_s_pos F hd
  have ht := sp4_t_pos F hd
  have hc := sp4_c_pos F hnH
  have hx6 := (sp4_x6x4 hnH hT).1
  have hT1 := hT.1
  have f8_0 := F.neg 8 0 (by decide)
  have f8_2 := F.neg 8 2 (by decide)
  have f3_6 := F.neg 3 6 (by decide)
  have f3_2 := F.neg 3 2 (by decide)
  have f4_3 := F.neg 4 3 (by decide)
  have f4_2 := F.neg 4 2 (by decide)
  have hI : ∀ a b : Fin 7, ⟪x a - x b, x 5 - x 0⟫ = ⟪x a, x 5 - x 0⟫ - ⟪x b, x 5 - x 0⟫ :=
    fun a b => inner_sub_left _ _ _
  have d2 := sp5_dec4 F 2
  have dh := congrArg (fun v => ⟪v, x 5 - x 0⟫) d2
  simp only [inner_add_left, real_inner_smul_left, hI] at dh
  have hx6' : ⟪x 6, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ := by
    have := hI 6 4; rw [hx6] at this; linarith
  have hcI : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫ := hI 4 0
  have hHI : ⟪x 3 - x 0, x 5 - x 0⟫ = ⟪x 3, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫ := hI 3 0
  have hH : ⟪x 3 - x 0, x 5 - x 0⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  set al := F.f 8 (x 2) / F.f 8 (x 0) with hal
  set be := F.f 3 (x 2) / F.f 3 (x 6) with hbe
  set ga := F.f 4 (x 2) / F.f 4 (x 3) with hga
  have pal : 0 < al := div_pos_of_neg_of_neg f8_2 f8_0
  have pga : 0 < ga := div_pos_of_neg_of_neg f4_2 f4_3
  have pbe : be < 1 := by
    rw [hbe, div_lt_one_of_neg f3_6]; exact hX6
  have hP := sp4_P_pos F
  set c := ⟪x 4 - x 0, x 5 - x 0⟫ with hcdef
  set H := ⟪x 3 - x 0, x 5 - x 0⟫ with hHdef
  set P := ⟪x 5 - x 0, x 5 - x 0⟫ with hPdef
  -- c < H
  have E2 : ga * (H - c) = al * c := by
    have h2 : ⟪x 2, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ := hT1
    have h6 := hx6'
    have h0 : ⟪x 0, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ - c := by linarith
    have h3 : ⟪x 3, x 5 - x 0⟫ = H + ⟪x 4, x 5 - x 0⟫ - c := by linarith
    rw [h2, h6, h0, h3] at dh
    linarith
  have hHc : c < H := by
    have : 0 < ga * (H - c) := by rw [E2]; exact mul_pos pal hc
    have := pos_of_mul_pos_right this pga.le
    linarith
  refine ⟨hHc, ?_, ?_⟩
  · -- N7
    have n7 : ∀ i j, ⟪F.N 7, x i - x j⟫ = F.f 7 (x i) - F.f 7 (x j) := fun i j => F.inner_sub 7 i j
    have z2 := F.zero 7 2 (by decide)
    have z3 := F.zero 7 3 (by decide)
    have z6 := F.zero 7 6 (by decide)
    have a0 := F.neg 7 0 (by decide)
    have b4 := F.neg 7 4 (by decide)
    set a := F.f 7 (x 0)
    set b := F.f 7 (x 4)
    set d := F.f 7 (x 5)
    have hd7 := congrArg (fun v => ⟪F.N 7, v⟫) hd
    simp only [inner_add_right, real_inner_smul_right, n7, z3] at hd7
    have dec7 := congrArg (fun v => ⟪F.N 7, v⟫) d2
    simp only [inner_add_right, real_inner_smul_right, n7, z2, z6, z3] at dec7
    rw [sp4_inner, n7, n7]
    have E1 : b * (be + ga - 1) = al * (a - b) := by linear_combination dec7
    have key : t * (P * (b - a) - c * (d - a)) = H * (b - a) + c * a := by
      rw [hH]; linear_combination c * hd7
    have ha : a = b * (al + be + ga - 1) / al := by field_simp; linarith
    have hH' : H = c * (ga + al) / ga := by field_simp; linarith
    have fin : H * (b - a) + c * a = b * c * (1 - be) / ga := by
      rw [ha, hH']; field_simp; ring
    have neg : t * (P * (b - a) - c * (d - a)) < 0 := by
      rw [key, fin]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos b4 hc) (sub_pos.mpr pbe)) pga
    exact neg_of_mul_neg_right neg ht.le
  · -- N8
    have n8 : ∀ i j, ⟪F.N 8, x i - x j⟫ = F.f 8 (x i) - F.f 8 (x j) := fun i j => F.inner_sub 8 i j
    have z3 := F.zero 8 3 (by decide)
    have z4 := F.zero 8 4 (by decide)
    have hd8 := congrArg (fun v => ⟪F.N 8, v⟫) hd
    simp only [inner_add_right, real_inner_smul_right, n8, z3, z4] at hd8
    rw [sp4_inner, n8, n8, z4]
    set a := F.f 8 (x 0)
    set d := F.f 8 (x 5)
    have key : t * (P * (0 - a) - c * (d - a)) = -a * (H - c) := by
      rw [hH]; linear_combination c * hd8
    have : 0 < t * (P * (0 - a) - c * (d - a)) := by rw [key]; nlinarith
    exact pos_of_mul_pos_right this ht.le

/-- **Binet-Cauchy**. -/
theorem sp5_binet (a b c d : ℝ³) :
    ⟪cross a b, cross c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp; ring

/-- The foot of `x 6` is off the line `03` (so `hfar`): `<N3, e3 x e6> /= 0`, from `Γ > 0`, `t > 0`, `H3 > 0`
and `<x6 - x4, e4> >= 0`. -/
theorem sp5_foot (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x) :
    ⟪F.N 3, cross (x 3 - x 0) (x 6 - x 0)⟫ ≠ 0 := by
  have hs := sp4_s_pos F hd
  have ht := sp4_t_pos F hd
  have hc := sp4_c_pos F hnH
  have hP := sp4_P_pos F
  have hG := sp4_gamma_pos F hc
  have hx := sp4_x6x4 hnH hT
  rw [sp4_inner] at hG
  have hn : cross (x 4 - x 0) (x 5 - x 0) ≠ 0 := by
    intro h0
    have := sp5_binet (x 4 - x 0) (x 5 - x 0) (x 4 - x 0) (x 5 - x 0)
    rw [h0, inner_zero_left] at this
    rw [real_inner_comm (x 4 - x 0) (x 5 - x 0)] at this
    nlinarith
  obtain ⟨l, hl⟩ := eq_smul_cross_of_perp hn (d := F.N 3)
    (sp4_N_e4 F 3 (by decide) (by decide)) (sp4_N_e5 F 3 (by decide) (by decide))
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hl
    have := F.inner_sub 3 2 0
    rw [hl, inner_zero_left, F.zero 3 0 (by decide)] at this
    have := F.neg 3 2 (by decide)
    linarith
  rw [hl, real_inner_smul_left, sp5_binet]
  refine mul_ne_zero hl0 ?_
  have i43 : ⟪x 4 - x 0, x 3 - x 0⟫ = s * ⟪x 4 - x 0, x 4 - x 0⟫ + t * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have i53 : ⟪x 5 - x 0, x 3 - x 0⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 4 - x 0)]
  have e6 : x 6 - x 0 = (x 6 - x 4) + (x 4 - x 0) := by abel
  have i56 : ⟪x 5 - x 0, x 6 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [e6, inner_add_right, ← real_inner_comm (x 5 - x 0) (x 6 - x 4), hx.1, real_inner_comm]; ring
  have i46 : ⟪x 4 - x 0, x 6 - x 0⟫ = ⟪x 6 - x 4, x 4 - x 0⟫ + ⟪x 4 - x 0, x 4 - x 0⟫ := by
    rw [e6, inner_add_right, real_inner_comm]
  rw [i43, i53, i56, i46]
  have hH : 0 < s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by positivity
  nlinarith [mul_nonneg hx.2 hH.le, mul_pos ht hG]

/-- **`B1TLet'`**: what remains of `B1TLet` after SPINE5: only the rim split at `u` (rim `0 3 6` with `016` down, or
rim `0 3 6 1` with `016` up, `012`, `126` down, `f6 < f1` and the depth of `1` off those of `0`, `3`, `6`).
The letters `c < H3`, `P < H3`, `N7 . u < 0`, `0 < N8 . u` and the foot of `6` off the line `03` are derived. -/
def B1TLet' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 1, sp4U x⟫ < 0 ∨
    (0 < ⟪F.N 1, sp4U x⟫ ∧ ⟪F.N 0, sp4U x⟫ < 0 ∧ ⟪F.N 5, sp4U x⟫ < 0 ∧ F.f 3 (x 6) < F.f 3 (x 1) ∧
      ⟪x 1, sp4U x⟫ ≠ ⟪x 0, sp4U x⟫ ∧ ⟪x 1, sp4U x⟫ ≠ ⟪x 3, sp4U x⟫ ∧ ⟪x 1, sp4U x⟫ ≠ ⟪x 6, sp4U x⟫)

/-- **SPINE5: the `B1T` face chord on the `X6` side from the rim split alone.** -/
theorem sp5_faceChordView (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hX6 : F.f 3 (x 6) < F.f 3 (x 2)) (hL : B1TLet' F) : FaceChordView F 3 := by
  obtain ⟨h1, h2, h3⟩ := sp5_N78 F hd hnH hT hX6
  exact sp4_faceChordView F hd hs1 hnH hT hX6
    ⟨h1, sp5_H35 F hT hX6, sp5_foot F hd hnH hT, h2, h3, hL⟩

/-- **`B1TCut'`**: the letters `B1TLet'` fail on `B1T` with `X6`. -/
def B1TCut' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ s t : ℝ, x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) → s < 1 → ¬ HlexB1 x → Q45TieLocusB1 x →
    F.f 3 (x 6) < F.f 3 (x 2) → ¬ B1TLet' F

/-- **On the hole, `B1TCut'` holds on both sides.** -/
theorem b1tCut'_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F) :
    B1TCut' F ∧ B1TCut' (Sym.sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨fun s t hd hs hnH hT hX hL => hA ⟨3, sp5_faceChordView F hd hs hnH hT hX hL⟩, ?_⟩
  intro s t hd hs hnH hT hX hL
  exact hA ⟨_, faceChordView_sym F (sp5_faceChordView (Sym.sym24 F) hd hs hnH hT hX hL)⟩

end Minimality.T24.OSpec

