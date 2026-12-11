module

public import Minimality.LexCell
public import Minimality.MidQuad2

@[expose] public section

/-!
# Middle piece triple tie `T056`, acute part (HT148)

Formalizes Section 4 of `t056_REPORT145.md`:
* `isRupert_mid_tilt0536`: `LexCell.isRupert_of_lexCell` instance on the quad rim `![0, 5, 3, 6]`
  with base direction `x 3 - x 2`, first-order tilt `l • (x 5 - x 2) + (x 6 - x 2)` (`l > 0`),
  `U = {3, 4, 8}`, `Dn = {0, 1, 2, 5, 6, 7}`, and `robUniLex_four_of_mixed`.
* `isRupert_T056_acute`: on `T056` (`⟪x 5 - x 0, x 3 - x 2⟫ = 0`, `⟪x 6 - x 0, x 3 - x 2⟫ = 0`),
  if `0 < ⟪x 3 - x 0, x 3 - x 2⟫` and at least one of the angles `x0-x5-x2` or `x0-x6-x2` is acute
  (`⟪x 2 - x 5, x 5 - x 0⟫ < 0 ∨ ⟪x 2 - x 6, x 6 - x 0⟫ < 0`), choosing `l > 0` closes `T056`.
* `isRupert_T056_acute_of_facts`: discharges `0 < ⟪x 3 - x 0, x 3 - x 2⟫` from `hs, ht, hx3`
  via `MidQuad2.hpierce_of_facts`.
-/

namespace Minimality.T056Acute

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell

/-- **HT148 (`isRupert_mid_tilt0536`)**: `LexCell.isRupert_of_lexCell` on rim `![0, 5, 3, 6]`. -/
theorem isRupert_mid_tilt0536 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE : 0 < ⟪F.N 4, x 3 - x 2⟫)
    {l : ℝ} (hl : 0 < l)
    (hn : LexLt3 (⟪x 0, x 3 - x 2⟫, ⟪x 0, l • (x 5 - x 2) + (x 6 - x 2)⟫, (0 : ℝ))
                 (⟪x 5, x 3 - x 2⟫, ⟪x 5, l • (x 5 - x 2) + (x 6 - x 2)⟫, (0 : ℝ)) ∨
          LexLt3 (⟪x 0, x 3 - x 2⟫, ⟪x 0, l • (x 5 - x 2) + (x 6 - x 2)⟫, (0 : ℝ))
                 (⟪x 6, x 3 - x 2⟫, ⟪x 6, l • (x 5 - x 2) + (x 6 - x 2)⟫, (0 : ℝ)))
    (hp : LexLt3 (⟪x 5, x 3 - x 2⟫, ⟪x 5, l • (x 5 - x 2) + (x 6 - x 2)⟫, (0 : ℝ))
                 (⟪x 3, x 3 - x 2⟫, ⟪x 3, l • (x 5 - x 2) + (x 6 - x 2)⟫, (0 : ℝ)) ∨
          LexLt3 (⟪x 6, x 3 - x 2⟫, ⟪x 6, l • (x 5 - x 2) + (x 6 - x 2)⟫, (0 : ℝ))
                 (⟪x 3, x 3 - x 2⟫, ⟪x 3, l • (x 5 - x 2) + (x 6 - x 2)⟫, (0 : ℝ))) :
    IsRupert (univ.image x) := by
  let b : ℝ³ := x 3 - x 2
  let d1 : ℝ³ := l • (x 5 - x 2) + (x 6 - x 2)
  let U0 : Finset (Fin 9) := {3, 4, 8}
  let Dn0 : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}
  have hcyc : S0xCycUD s0x_S24 cQuad23 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (by norm_num : 4 ≤ 4) F
    (EdgeViewLink.inj_of_fac24 F) inj_cQuad23 hcyc b d1 0 ?_ ?_ ?_
  · intro t ht
    fin_cases t <;> simp [U0] at ht <;> dsimp [b]
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 3 3 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 3 2 (by decide))
    · exact Or.inl hE
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 8 3 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 8 2 (by decide))
  · intro t ht
    fin_cases t <;> simp [Dn0] at ht <;> dsimp [b, d1]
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
      · rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
          F.zero 6 5 (by decide), F.zero 6 2 (by decide)]
        simpa using neg_pos.mpr (F.neg 6 6 (by decide))
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_zero, neg_zero]
      · rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
          F.zero 7 6 (by decide), F.zero 7 2 (by decide)]
        simpa using mul_pos hl (neg_pos.mpr (F.neg 7 5 (by decide)))
  · refine LexCell.robUniLex_four_of_mixed ?_ ?_
    · rcases hn with h05 | h06
      · exact ⟨(0, 1), by decide, by simpa [cQuad23, b, d1] using h05⟩
      · exact ⟨(0, 3), by decide, by simpa [cQuad23, b, d1] using h06⟩
    · rcases hp with h53 | h63
      · exact ⟨(2, 1), by decide, by simpa [cQuad23, b, d1] using h53⟩
      · exact ⟨(2, 3), by decide, by simpa [cQuad23, b, d1] using h63⟩

/-- **HT148 (`isRupert_T056_acute`)**: closes the acute part of `T056` (`⟪x 2 - x 5, x 5 - x 0⟫ < 0`
or `⟪x 2 - x 6, x 6 - x 0⟫ < 0`) by choosing `l > 0` in `isRupert_mid_tilt0536`. -/
theorem isRupert_T056_acute {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hT5 : ⟪x 5 - x 0, x 3 - x 2⟫ = 0)
    (hT6 : ⟪x 6 - x 0, x 3 - x 2⟫ = 0)
    (hz3 : 0 < ⟪x 3 - x 0, x 3 - x 2⟫)
    (hL : ⟪x 2 - x 5, x 5 - x 0⟫ < 0 ∨ ⟪x 2 - x 6, x 6 - x 0⟫ < 0) :
    IsRupert (univ.image x) := by
  let u := x 3 - x 2
  have he5 : ⟪x 5, u⟫ = ⟪x 0, u⟫ := by
    have h := hT5; rw [inner_sub_left] at h; exact sub_eq_zero.mp h
  have he6 : ⟪x 6, u⟫ = ⟪x 0, u⟫ := by
    have h := hT6; rw [inner_sub_left] at h; exact sub_eq_zero.mp h
  have hlt3 : ⟪x 0, u⟫ < ⟪x 3, u⟫ := by
    have h := hz3; rw [inner_sub_left] at h; linarith
  let L1 := ⟪x 2 - x 5, x 6 - x 0⟫
  let L2 := ⟪x 2 - x 6, x 6 - x 0⟫
  let L3 := ⟪x 2 - x 5, x 5 - x 0⟫
  let L4 := ⟪x 2 - x 6, x 5 - x 0⟫
  have hid5 : ∀ l : ℝ, ⟪x 5, l • (x 5 - x 2) + (x 6 - x 2)⟫ -
      ⟪x 0, l • (x 5 - x 2) + (x 6 - x 2)⟫ = -l * L3 - L4 := by
    intro l
    rw [← inner_sub_left, inner_add_right, real_inner_smul_right]
    have h1 : ⟪x 5 - x 0, x 5 - x 2⟫ = -L3 := by
      dsimp [L3]; rw [real_inner_comm, ← inner_neg_left, neg_sub]
    have h2 : ⟪x 5 - x 0, x 6 - x 2⟫ = -L4 := by
      dsimp [L4]; rw [real_inner_comm, ← inner_neg_left, neg_sub]
    rw [h1, h2]; ring
  have hid6 : ∀ l : ℝ, ⟪x 6, l • (x 5 - x 2) + (x 6 - x 2)⟫ -
      ⟪x 0, l • (x 5 - x 2) + (x 6 - x 2)⟫ = -l * L1 - L2 := by
    intro l
    rw [← inner_sub_left, inner_add_right, real_inner_smul_right]
    have h1 : ⟪x 6 - x 0, x 5 - x 2⟫ = -L1 := by
      dsimp [L1]; rw [real_inner_comm, ← inner_neg_left, neg_sub]
    have h2 : ⟪x 6 - x 0, x 6 - x 2⟫ = -L2 := by
      dsimp [L2]; rw [real_inner_comm, ← inner_neg_left, neg_sub]
    rw [h1, h2]; ring
  rcases hL with hL3 | hL2
  · have hpos_den : 0 < -L3 := neg_pos.mpr hL3
    let l : ℝ := (L4 ^ 2 + 1) / (-L3)
    have hl : 0 < l := div_pos (by positivity) hpos_den
    have hdiff : 0 < ⟪x 5, l • (x 5 - x 2) + (x 6 - x 2)⟫ -
        ⟪x 0, l • (x 5 - x 2) + (x 6 - x 2)⟫ := by
      rw [hid5 l]
      have hl_eq : -l * L3 = L4 ^ 2 + 1 := by
        dsimp [l]; rw [neg_mul, ← mul_neg, div_mul_cancel₀ _ hpos_den.ne']
      rw [hl_eq]
      nlinarith [sq_nonneg (L4 - 1 / 2)]
    refine isRupert_mid_tilt0536 F hB hE hl (Or.inl ?_) (Or.inl ?_)
    · exact Or.inr ⟨by simpa [u] using sub_eq_zero.mpr he5, Or.inl hdiff⟩
    · exact Or.inl (sub_pos.mpr (by simpa [u, he5] using hlt3))
  · have hpos_num : 0 < -L2 := neg_pos.mpr hL2
    have hpos_den : 0 < L1 ^ 2 + 1 := by positivity
    let l : ℝ := (-L2) / (L1 ^ 2 + 1)
    have hl : 0 < l := div_pos hpos_num hpos_den
    have hdiff : 0 < ⟪x 6, l • (x 5 - x 2) + (x 6 - x 2)⟫ -
        ⟪x 0, l • (x 5 - x 2) + (x 6 - x 2)⟫ := by
      rw [hid6 l]
      have hmul : (-l * L1 - L2) * (L1 ^ 2 + 1) = (-L2) * (L1 ^ 2 - L1 + 1) := by
        dsimp [l]; field_simp [hpos_den.ne']; ring
      have hquad : 0 < L1 ^ 2 - L1 + 1 := by nlinarith [sq_nonneg (L1 - 1 / 2)]
      have hprod : 0 < (-l * L1 - L2) * (L1 ^ 2 + 1) := by
        rw [hmul]; exact mul_pos hpos_num hquad
      exact (mul_pos_iff_of_pos_right hpos_den).mp hprod
    refine isRupert_mid_tilt0536 F hB hE hl (Or.inr ?_) (Or.inr ?_)
    · exact Or.inr ⟨by simpa [u] using sub_eq_zero.mpr he6, Or.inl hdiff⟩
    · exact Or.inl (sub_pos.mpr (by simpa [u, he6] using hlt3))

/-- **HT148 (`isRupert_T056_acute_of_facts`)**: discharges `0 < ⟪x 3 - x 0, x 3 - x 2⟫`
from `hs, ht, hx3` via `MidQuad2.hpierce_of_facts`. -/
theorem isRupert_T056_acute_of_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hT5 : ⟪x 5 - x 0, x 3 - x 2⟫ = 0)
    (hT6 : ⟪x 6 - x 0, x 3 - x 2⟫ = 0)
    (hL : ⟪x 2 - x 5, x 5 - x 0⟫ < 0 ∨ ⟪x 2 - x 6, x 6 - x 0⟫ < 0) :
    IsRupert (univ.image x) := by
  have hz3 : 0 < ⟪x 3 - x 0, x 3 - x 2⟫ := by
    obtain ⟨a0, a2, a3, m5, m6, ha0, ha2, ha3, hm5, hm6, hasum, hmsum, heq⟩ :=
      hpierce_of_facts F hs ht hx3
    have hdot := congrArg (fun v => ⟪v, x 3 - x 2⟫) heq
    simp only [inner_add_left, real_inner_smul_left] at hdot
    have he5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ := by
      have h := hT5; rw [inner_sub_left] at h; exact sub_eq_zero.mp h
    have he6 : ⟪x 6, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ := by
      have h := hT6; rw [inner_sub_left] at h; exact sub_eq_zero.mp h
    rw [he5, he6] at hdot
    have hu : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h =>
        absurd (EdgeViewLink.inj_of_fac24 F (a₁ := 3) (a₂ := 2) h) (by decide))))
    have hsub : ⟪x 3 - x 0, x 3 - x 2⟫ - ⟪x 2 - x 0, x 3 - x 2⟫ = ⟪x 3 - x 2, x 3 - x 2⟫ := by
      simp only [inner_sub_left]; ring
    have hsum1 : (a0 + a2 + a3) * ⟪x 0, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ := by rw [hasum, one_mul]
    have hsum2 : (m5 + m6) * ⟪x 0, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ := by rw [hmsum, one_mul]
    have hlin : a2 * ⟪x 2 - x 0, x 3 - x 2⟫ + a3 * ⟪x 3 - x 0, x 3 - x 2⟫ = 0 := by
      simp only [inner_sub_left]; linarith [hdot, hsum1, hsum2]
    nlinarith
  exact isRupert_T056_acute F hB hE hT5 hT6 hz3 hL

end Minimality.T056Acute

#print axioms Minimality.T056Acute.isRupert_mid_tilt0536
#print axioms Minimality.T056Acute.isRupert_T056_acute
#print axioms Minimality.T056Acute.isRupert_T056_acute_of_facts
