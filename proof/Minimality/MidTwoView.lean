module

public import Minimality.MidAssembly

@[expose] public section

/-!
# s173: the two-view closer of the middle piece (scratch, not in the tree)

View A: base `u = x3 - x2`, tilt `x0 - x2`, rim `![0,5,3,6]`, U = {3,4,8}, Dn = {0,1,2,5,6,7}.
View B: base `u`, tilt `x2 - x0`, rim `![0,5,2,6]`, U = {3,4,6,7,8}, Dn = {0,1,2,5}.
First keys only: the piercing `hpierce_of_facts` gives `min(z5,z6) < max(z0,z3)` and
`max(z5,z6) > min(z0,z2)`; so A closes when `z0 < z5 or z0 < z6`, B when `z5 < z0 or z6 < z0`.
-/

set_option autoImplicit false

namespace Minimality.MidTwoView

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly

/-- View A: `LexCell` on rim `![0,5,3,6]` at `(x3 - x2, x0 - x2, 0)`. -/
private theorem isRupert_mid_viewA {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hR : RobUniLex (fun i => (⟪x (cQuad23 i), x 3 - x 2⟫, ⟪x (cQuad23 i), x 0 - x 2⟫,
      ⟪x (cQuad23 i), (0 : ℝ³)⟫))) :
    IsRupert (univ.image x) := by
  let U0 : Finset (Fin 9) := {3, 4, 8}
  let Dn0 : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}
  have hcyc : S0xCycUD s0x_S24 cQuad23 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (by norm_num : 4 ≤ 4) F
    (EdgeViewLink.inj_of_fac24 F) inj_cQuad23 hcyc (x 3 - x 2) (x 0 - x 2) 0 ?_ ?_ hR
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 3 3 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 3 2 (by decide))
    · exact Or.inl hE
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 8 3 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 8 2 (by decide))
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 0 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 0 3 (by decide))
    · exact Or.inl (neg_pos.mpr hB)
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 2 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 2 3 (by decide))
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 5 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 5 3 (by decide))
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_zero, neg_zero]
      · rw [F.inner_sub, F.zero 6 2 (by decide), sub_zero]
        exact neg_pos.mpr (F.neg 6 0 (by decide))
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_zero, neg_zero]
      · rw [F.inner_sub, F.zero 7 2 (by decide), sub_zero]
        exact neg_pos.mpr (F.neg 7 0 (by decide))

/-- View A at `g = 0` (facet E edge-on at `u`, up by the tilt `x0 - x2`). -/
theorem isRupert_mid_viewA_g0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (hR : RobUniLex (fun i => (⟪x (cQuad23 i), x 3 - x 2⟫, ⟪x (cQuad23 i), x 0 - x 2⟫,
      ⟪x (cQuad23 i), (0 : ℝ³)⟫))) :
    IsRupert (univ.image x) := by
  let U0 : Finset (Fin 9) := {3, 4, 8}
  let Dn0 : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}
  have hcyc : S0xCycUD s0x_S24 cQuad23 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (by norm_num : 4 ≤ 4) F
    (EdgeViewLink.inj_of_fac24 F) inj_cQuad23 hcyc (x 3 - x 2) (x 0 - x 2) 0 ?_ ?_ hR
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 3 3 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 3 2 (by decide))
    · refine Or.inr ⟨hE0, Or.inl ?_⟩
      rw [F.inner_sub, F.zero 4 0 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 4 2 (by decide))
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 8 3 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 8 2 (by decide))
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 0 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 0 3 (by decide))
    · exact Or.inl (neg_pos.mpr hB)
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 2 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 2 3 (by decide))
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 5 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 5 3 (by decide))
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_zero, neg_zero]
      · rw [F.inner_sub, F.zero 6 2 (by decide), sub_zero]
        exact neg_pos.mpr (F.neg 6 0 (by decide))
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_zero, neg_zero]
      · rw [F.inner_sub, F.zero 7 2 (by decide), sub_zero]
        exact neg_pos.mpr (F.neg 7 0 (by decide))

/-- View B: `LexCell` on rim `![0,5,2,6]` at `(x3 - x2, x2 - x0, 0)`. -/
private theorem isRupert_mid_viewB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hR : RobUniLex (fun i => (⟪x (cQuad32 i), x 3 - x 2⟫, ⟪x (cQuad32 i), x 2 - x 0⟫,
      ⟪x (cQuad32 i), (0 : ℝ³)⟫))) :
    IsRupert (univ.image x) := by
  let U0 : Finset (Fin 9) := {3, 4, 6, 7, 8}
  let Dn0 : Finset (Fin 9) := {0, 1, 2, 5}
  have hcyc : S0xCycUD s0x_S24 cQuad32 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (by norm_num : 4 ≤ 4) F
    (EdgeViewLink.inj_of_fac24 F) inj_cQuad32 hcyc (x 3 - x 2) (x 2 - x 0) 0 ?_ ?_ hR
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 3 3 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 3 2 (by decide))
    · exact Or.inl hE
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_zero]
      · rw [F.inner_sub, F.zero 6 2 (by decide), zero_sub]
        exact neg_pos.mpr (F.neg 6 0 (by decide))
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_zero]
      · rw [F.inner_sub, F.zero 7 2 (by decide), zero_sub]
        exact neg_pos.mpr (F.neg 7 0 (by decide))
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 8 3 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 8 2 (by decide))
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 0 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 0 3 (by decide))
    · exact Or.inl (neg_pos.mpr hB)
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 2 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 2 3 (by decide))
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 5 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 5 3 (by decide))

/-- First-key facts from the piercing `a0 x0 + a2 x2 + a3 x3 = m5 x5 + m6 x6` and `z2 < z3`. -/
theorem mid_firstkey {z0 z2 z3 z5 z6 a0 a2 a3 m5 m6 : ℝ}
    (ha0 : 0 < a0) (ha2 : 0 < a2) (ha3 : 0 < a3) (hm5 : 0 < m5) (hm6 : 0 < m6)
    (hasum : a0 + a2 + a3 = 1) (hmsum : m5 + m6 = 1)
    (hdot : a0 * z0 + a2 * z2 + a3 * z3 = m5 * z5 + m6 * z6) (h23 : z2 < z3) :
    (z5 < z3 ∨ z6 < z3 ∨ z5 < z0 ∨ z6 < z0) ∧ (z0 < z5 ∨ z0 < z6 ∨ z2 < z5 ∨ z2 < z6) := by
  obtain rfl : a0 = 1 - a2 - a3 := by linarith
  obtain rfl : m6 = 1 - m5 := by linarith
  constructor
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    rcases le_total z0 z3 with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h1 hm5.le, mul_le_mul_of_nonneg_left h2 hm6.le,
        mul_le_mul_of_nonneg_left h ha0.le, mul_lt_mul_of_pos_left h23 ha2]
    · nlinarith [mul_le_mul_of_nonneg_left h3 hm5.le, mul_le_mul_of_nonneg_left h4 hm6.le,
        mul_le_mul_of_nonneg_left h ha3.le, mul_lt_mul_of_pos_left h23 ha2,
        mul_le_mul_of_nonneg_left h ha2.le]
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    rcases le_total z0 z2 with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h1 hm5.le, mul_le_mul_of_nonneg_left h2 hm6.le,
        mul_le_mul_of_nonneg_left h ha2.le, mul_lt_mul_of_pos_left h23 ha3,
        mul_le_mul_of_nonneg_left h ha3.le]
    · nlinarith [mul_le_mul_of_nonneg_left h3 hm5.le, mul_le_mul_of_nonneg_left h4 hm6.le,
        mul_le_mul_of_nonneg_left h ha0.le, mul_lt_mul_of_pos_left h23 ha3]

/-- **s173**: every middle shape with `g > 0` off `T056` is Rupert (views A / B). -/
private theorem isRupert_mid_notT056 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hT : ¬ (⟪x 5 - x 0, x 3 - x 2⟫ = 0 ∧ ⟪x 6 - x 0, x 3 - x 2⟫ = 0)) :
    IsRupert (univ.image x) := by
  obtain ⟨a0, a2, a3, m5, m6, ha0, ha2, ha3, hm5, hm6, hasum, hmsum, heq⟩ :=
    hpierce_of_facts F hs ht hx3
  have hdot := congrArg (fun v => ⟪v, x 3 - x 2⟫) heq
  simp only [inner_add_left, real_inner_smul_left] at hdot
  have h23 : ⟪x 2, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
    have hne : x 3 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h =>
      absurd (EdgeViewLink.inj_of_fac24 F (a₁ := 3) (a₂ := 2) h) (by decide))
    have hpos : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := real_inner_self_pos.mpr hne
    rw [inner_sub_left] at hpos; linarith
  obtain ⟨L1, L2⟩ := mid_firstkey ha0 ha2 ha3 hm5 hm6 hasum hmsum hdot h23
  have hT' : ⟪x 5, x 3 - x 2⟫ ≠ ⟪x 0, x 3 - x 2⟫ ∨ ⟪x 6, x 3 - x 2⟫ ≠ ⟪x 0, x 3 - x 2⟫ := by
    by_contra hc; push Not at hc
    exact hT ⟨by rw [inner_sub_left, hc.1, sub_self], by rw [inner_sub_left, hc.2, sub_self]⟩
  have hA : (⟪x 0, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ ∨ ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫) →
      IsRupert (univ.image x) := by
    intro hn
    refine isRupert_mid_viewA F hB hE (LexCell.robUniLex_four_of_mixed ?_ ?_)
    · rcases hn with h | h
      · exact ⟨(0, 1), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
      · exact ⟨(0, 3), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
    · rcases L1 with h | h | h | h
      · exact ⟨(2, 1), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
      · exact ⟨(2, 3), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
      · exact ⟨(0, 1), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
      · exact ⟨(0, 3), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
  have hBv : (⟪x 5, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ ∨ ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) →
      IsRupert (univ.image x) := by
    intro hp
    refine isRupert_mid_viewB F hB hE (LexCell.robUniLex_four_of_mixed ?_ ?_)
    · rcases L2 with h | h | h | h
      · exact ⟨(0, 1), by decide, Or.inl (by simpa [cQuad32] using sub_pos.mpr h)⟩
      · exact ⟨(0, 3), by decide, Or.inl (by simpa [cQuad32] using sub_pos.mpr h)⟩
      · exact ⟨(2, 1), by decide, Or.inl (by simpa [cQuad32] using sub_pos.mpr h)⟩
      · exact ⟨(2, 3), by decide, Or.inl (by simpa [cQuad32] using sub_pos.mpr h)⟩
    · rcases hp with h | h
      · exact ⟨(0, 1), by decide, Or.inl (by simpa [cQuad32] using sub_pos.mpr h)⟩
      · exact ⟨(0, 3), by decide, Or.inl (by simpa [cQuad32] using sub_pos.mpr h)⟩
  rcases hT' with h | h
  · rcases lt_or_gt_of_ne h with h' | h'
    · exact hBv (Or.inl h')
    · exact hA (Or.inl h')
  · rcases lt_or_gt_of_ne h with h' | h'
    · exact hBv (Or.inr h')
    · exact hA (Or.inr h')

private theorem midTieOpen_s173 : MidTieOpen := by
  intro x F s t hM hg _ hT
  obtain ⟨hdom, hb⟩ := hM
  obtain ⟨_, _, _, _, hs, ht, hx3, _⟩ := hdom
  exact isRupert_mid_notT056 F hs ht hx3 (mid_hB F hb) (mid_hE F hg) hT

private theorem midS12ZeroOpen_s173 : MidS12ZeroOpen := by
  intro x F s t hM hg hd _ _
  obtain ⟨hdom, hb⟩ := hM
  obtain ⟨_, _, _, _, hs, ht, hx3, _⟩ := hdom
  refine isRupert_mid_notT056 F hs ht hx3 (mid_hB F hb) (mid_hE F hg) ?_
  rintro ⟨h5, -⟩
  exact hd 5 (by decide) 0 (by decide) (by decide) (by decide) (by decide) h5

/-- **s173, g = 0 half**: at `g = 0`, view A closes whenever `z0 < z5` or `z0 < z6`. -/
theorem isRupert_mid_g0_up {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (hn : ⟪x 0, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ ∨ ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫) :
    IsRupert (univ.image x) := by
  obtain ⟨a0, a2, a3, m5, m6, ha0, ha2, ha3, hm5, hm6, hasum, hmsum, heq⟩ :=
    hpierce_of_facts F hs ht hx3
  have hdot := congrArg (fun v => ⟪v, x 3 - x 2⟫) heq
  simp only [inner_add_left, real_inner_smul_left] at hdot
  have h23 : ⟪x 2, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
    have hne : x 3 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h =>
      absurd (EdgeViewLink.inj_of_fac24 F (a₁ := 3) (a₂ := 2) h) (by decide))
    have hpos : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := real_inner_self_pos.mpr hne
    rw [inner_sub_left] at hpos; linarith
  obtain ⟨L1, -⟩ := mid_firstkey ha0 ha2 ha3 hm5 hm6 hasum hmsum hdot h23
  refine isRupert_mid_viewA_g0 F hB hE0 (LexCell.robUniLex_four_of_mixed ?_ ?_)
  · rcases hn with h | h
    · exact ⟨(0, 1), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
    · exact ⟨(0, 3), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
  · rcases L1 with h | h | h | h
    · exact ⟨(2, 1), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
    · exact ⟨(2, 3), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
    · exact ⟨(0, 1), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
    · exact ⟨(0, 3), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩

end Minimality.MidTwoView

namespace Minimality.MidTwoView

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly

/-- The middle piece with the tie and `sig1 = sig2 = 0` strata discharged by the two views
`(u, ±(x0 - x2))`: open only at `g = 0` (residue) and the obtuse triple tie. -/
theorem middle_rupert_2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hM : MidShape x F s t) (hg : 0 ≤ gdet x)
    (o0 : MidG0Open) (oO : MidT056ObtuseOpen) :
    IsRupert (univ.image x) :=
  middle_rupert hM hg o0 oO midTieOpen_s173 midS12ZeroOpen_s173

end Minimality.MidTwoView
