module

public import Minimality.SeamT1Wire
public import Minimality.SeamT1Neg
public import Minimality.MidG0SeamT1B

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.SeamT1Strata

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.MidQuad
  Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly
  Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0 Minimality.MidG0Seam
  Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.SeamRoute3 Minimality.Seam311 Minimality.Seam316
  Minimality.T24.A1 Minimality.Seam333 Minimality.Seam341
  Minimality.Seam353 Minimality.Seam356 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame Minimality.SeamView32One
  Minimality.SeamGeView32 Minimality.SeamUniform Minimality.SeamT1Neg Minimality.SeamT1Pos
  Minimality.SeamT1NegS Minimality.T24.SeamCarve Minimality.T24.Corner Minimality.T24.Stmt
  Minimality.MidG0SeamT1 Minimality.MidG0SeamT1B Minimality.SeamT1Wire

private theorem isRupert_seam_t1_s_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs1 : s = 1) (ht : t = 1) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) : IsRupert (Finset.univ.image x) := by
  subst hs1 ht
  have hE0 := mid_hE0 F hg
  have hP : x 3 = x 4 + x 5 - x 0 := by
    ext i
    have h1 := congrArg (fun v : ℝ³ => v i) hx3
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
    linarith
  have hE : ⟪F.N 4, x 2 - x 3⟫ = 0 := by
    have e : x 2 - x 3 = -(x 3 - x 2) := by abel
    rw [e, inner_neg_right, hE0, neg_zero]
  by_cases hR : (⟪x 5 - x 0, x 2 - x 3⟫ = 0 ∧ ⟪x 5 - x 0, x 6 - x 0⟫ = 0 ∧
      0 ≤ ⟪x 6 - x 0, x 2 - x 3⟫ ∧ ⟪x 2 - x 0, x 4 - x 0⟫ = 0 ∧
      ⟪x 6 - x 0, x 4 - x 0⟫ = ⟪x 4 - x 0, x 4 - x 0⟫)
  · exact T24.Par.isRupert_box_of_facets F hP hE hR.1 hR.2.1 hR.2.2.2.1 hR.2.2.2.2
  · exact T24.Par.isRupert_eg_par4 F hP hE hR

theorem seamT1SOne_proof : SeamT1SOne := by
  intro x F s t ctx hs1 _
  obtain ⟨_, _, _, _, hs, ht0, hx3, _⟩ := id ctx.hM.1
  have ht : t = 1 := t_eq_one F hs ht0 hx3 ctx.hg ctx.hγ
  exact isRupert_seam_t1_s_one F hs1 ht hx3 ctx.hg


/-! ### identities (I1)-(I3) -/

section ids
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

private theorem lit43_I1 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 6 - x 3) (x 2 - x 5) (x 2 - x 3) = Dv x * (s * A) := by
  subst ht
  rw [det_vb C 6 3 2 5 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)]
  congr 1; simp [cfx]

private theorem litJb_I2 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 2 - x 6) (x 4 - x 0) (x 2 - x 3) = Dv x * (-A) := by
  subst ht
  rw [det_vb C 2 6 4 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)]
  congr 1; simp [cfx]

private theorem litJc_I3 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 4 - x 0) (x 6 - x 2) (x 2 - x 3) = Dv x * (-A) := by
  subst ht
  rw [det_vb C 4 0 6 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)]
  congr 1; simp [cfx]

end ids

/-! ### wedge and tie facings -/

private theorem wedge38 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ∀ t ∈ ({3, 8} : Finset (Fin 9)), ⟪F.N t, x 2 - x 3⟫ < 0 := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;> exact face_down_of_mem F (by decide) (by decide)

private theorem zd43 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ∀ t ∈ ({3, 8} : Finset (Fin 9)), ⟪F.N t, x 4 - x 3⟫ = 0 := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
  · rw [F.inner_sub, F.zero _ 4 (by decide), F.zero _ 3 (by decide)]; simp

private theorem zd34 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ∀ t ∈ ({3, 8} : Finset (Fin 9)), ⟪F.N t, x 3 - x 4⟫ = 0 := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
  · rw [F.inner_sub, F.zero _ 4 (by decide), F.zero _ 3 (by decide)]; simp

/-! ### FO parallel-pair literals -/

private theorem ppJbFO {x : Fin 7 → ℝ³} {d : ℝ³} (g0 : 0 < det3 (x 2 - x 6) (x 0 - x 6) (x 4 - x 3))
    (g1 : det3 (x 2 - x 6) (x 4 - x 0) (x 4 - x 3) ≤ 0)
    (g2 : det3 (x 2 - x 6) (x 4 - x 0) (x 4 - x 3) = 0 →
      det3 (x 2 - x 6) (x 4 - x 0) d * det3 (x 2 - x 6) (x 0 - x 6) (x 4 - x 3) < 0) :
    ParPairFO (fun i => x (Jb.c i)) (x 4 - x 3) d Jb.a Jb.b := by
  intro j hj
  rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) j with rfl | rfl | rfl | rfl
  · exact absurd rfl hj
  · rcases g1.lt_or_eq with h | h
    · left
      change det3 (x 2 - x 6) (x 4 - x 0) (x 4 - x 3) * det3 (x 2 - x 6) (x 0 - x 6) (x 4 - x 3) < 0
      exact mul_neg_of_neg_of_pos h g0
    · right
      exact ⟨h, g2 h⟩
  · left
    change det3 (x 2 - x 6) (x 6 - x 0) (x 4 - x 3) * det3 (x 2 - x 6) (x 0 - x 6) (x 4 - x 3) < 0
    rw [detA]; nlinarith
  · left
    change det3 (x 2 - x 6) (x 2 - x 0) (x 4 - x 3) * det3 (x 2 - x 6) (x 0 - x 6) (x 4 - x 3) < 0
    rw [detB]; nlinarith

private theorem ppJcFO {x : Fin 7 → ℝ³} {d : ℝ³} (g0 : 0 < det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3))
    (g1 : det3 (x 4 - x 0) (x 6 - x 2) (x 4 - x 3) ≤ 0)
    (g2 : det3 (x 4 - x 0) (x 6 - x 2) (x 4 - x 3) = 0 →
      det3 (x 4 - x 0) (x 6 - x 2) d * det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) < 0) :
    ParPairFO (fun i => x (Jc.c i)) (x 4 - x 3) d Jc.a Jc.b := by
  intro j hj
  rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) j with rfl | rfl | rfl | rfl
  · left
    change det3 (x 4 - x 0) (x 0 - x 2) (x 4 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) < 0
    rw [detA]; nlinarith
  · left
    change det3 (x 4 - x 0) (x 4 - x 2) (x 4 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) < 0
    rw [detB]; nlinarith
  · rcases g1.lt_or_eq with h | h
    · left
      change det3 (x 4 - x 0) (x 6 - x 2) (x 4 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) < 0
      exact mul_neg_of_neg_of_pos h g0
    · right
      exact ⟨h, g2 h⟩
  · exact absurd rfl hj

private theorem pp43FO {x : Fin 7 → ℝ³} (g0 : det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) < 0)
    (g1 : 0 ≤ det3 (x 6 - x 3) (x 2 - x 5) (x 3 - x 4))
    (g2 : 0 < det3 (x 6 - x 3) (x 2 - x 5) (x 2 - x 3)) :
    ParPairFO (fun i => x (I43.c i)) (x 3 - x 4) (x 2 - x 3) I43.a I43.b := by
  have n2 : det3 (x 6 - x 3) (x 3 - x 5) (x 3 - x 4) = - det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have n3 : det3 (x 6 - x 3) (x 6 - x 5) (x 3 - x 4) = - det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) j with rfl | rfl | rfl | rfl
  · rcases g1.lt_or_eq with h | h
    · left
      change det3 (x 6 - x 3) (x 2 - x 5) (x 3 - x 4) * det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) < 0
      exact mul_neg_of_pos_of_neg h g0
    · right
      exact ⟨h.symm, mul_neg_of_pos_of_neg g2 g0⟩
  · exact absurd rfl hj
  · left
    change det3 (x 6 - x 3) (x 3 - x 5) (x 3 - x 4) * det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) < 0
    rw [n2]; nlinarith
  · left
    change det3 (x 6 - x 3) (x 6 - x 5) (x 3 - x 4) * det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) < 0
    rw [n3]; nlinarith

/-! ### (c) `s < 1`, `B ≤ A`, `1 - A - sB ≤ 0` -/

private theorem core_lt_AgeB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs1 : s < 1)
    (hs0 : 0 < s) (ht : t = 1) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x) (R : Rows x)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B ≤ 0)
    (hAB : ∀ B A : ℝ, Coord x B A s t → B ≤ A)
    (hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)
    (hap : frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨B, A, C, hB, hA0, hA1, hDv, f04, f24, f26⟩ := lt_data F hs1 hs0 ht hx3 hg hD R
  have hba := hAB B A C
  have hk := hκ B A C
  have hTU : ∀ I ∈ ({Ja, Jb, Jc} : Set (EdgeInst 9 7 s0x_S24)), I.U = {0, 4, 5} := by
    intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl <;> rfl
  have hTD : ∀ I ∈ ({Ja, Jb, Jc} : Set (EdgeInst 9 7 s0x_S24)), I.Dn = {2, 3, 7, 8} := by
    intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl <;> rfl
  refine isRupert_edgeOn_closedTie' F (EdgeViewLink.inj_of_fac24 F) (u := x 4 - x 3) ∅ {3, 8}
    (by simp) (zd43 F) (x 2 - x 3) ⟨by simp, wedge38 F⟩ {Ja, Jb, Jc}
    (((Set.finite_singleton _).insert _).insert _) ?_ ?_ ?_ ?_
    (cover34_AgtB (x 4 - x 3) f04 f24 f26)
  · intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · exact cycJa
    · exact cycJb
    · exact cycJc
  · intro I hI k hk'
    right
    rw [hTU I hI] at hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
    rcases hk' with rfl | rfl | rfl
    · exact fF0_up F hcr
    · exact face_up_of_mem F (by decide) (by decide)
    · exact fF5_up F hap
  · intro I hI k hk'
    rw [hTD I hI] at hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
    rcases hk' with rfl | rfl | rfl | rfl
    · exact Or.inr (fF2_lt F hx3 hs1)
    · exact Or.inl (by simp)
    · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    · exact Or.inl (by simp)
  · intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · refine parPairFO_of_parPairAt (ppJa ?_ ?_) _
      · rw [litJa0 C ht]; exact mul_pos hDv hB
      · rw [litJa1 C ht]
        have : 0 < Dv x * (A + B - 1) :=
          mul_pos hDv (by linarith only [mul_pos (sub_pos.2 hs1) hB, hk, hs1, hB])
        linarith only [this]
    · refine ppJbFO ?_ ?_ ?_
      · rw [litJb0 C ht]; exact mul_pos hDv (by linarith)
      · rw [litJb1 C ht]; linarith only [mul_nonneg hDv.le (sub_nonneg.2 hba), hDv, hba]
      · intro _
        rw [litJb_I2 C ht, litJb0 C ht]
        linarith only [mul_pos (mul_pos hDv hDv) (mul_pos hA0 (sub_pos.2 (lt_of_le_of_lt hba hA1))),
          hDv, hA0, hba, hA1]
    · refine ppJcFO ?_ ?_ ?_
      · rw [litJc0 C ht]; exact mul_pos hDv hA0
      · rw [litJc1 C ht]; linarith only [mul_nonneg hDv.le (sub_nonneg.2 hba), hDv, hba]
      · intro _
        rw [litJc_I3 C ht, litJc0 C ht]
        linarith only [mul_pos (mul_pos hDv hDv) (mul_pos hA0 hA0), hDv, hA0]

private theorem core_lt_AltB' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs1 : s < 1)
    (hs0 : 0 < s) (ht : t = 1) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x) (R : Rows x)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B ≤ 0)
    (hAB : ∀ B A : ℝ, Coord x B A s t → A < B)
    (hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)
    (hap : frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨B, A, C, hB, hA0, hA1, hDv, f04, f24, f26⟩ := lt_data F hs1 hs0 ht hx3 hg hD R
  have hba := hAB B A C
  have hk := hκ B A C
  refine bridge_lt F hx3 hs1 hcr hap {Ja, JP, JQ} (((Set.finite_singleton _).insert _).insert _)
    ?_ ?_ ?_ ?_ (cover34_AltB (x 4 - x 3) f04 f24 f26)
  · intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    all_goals rfl
  · intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    all_goals rfl
  · intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · exact cycJa
    · exact cycJP
    · exact cycJQ
  · intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · refine ppJa ?_ ?_
      · rw [litJa0 C ht]; exact mul_pos hDv hB
      · rw [litJa1 C ht]
        have : 0 < Dv x * (A + B - 1) :=
          mul_pos hDv (by linarith only [mul_pos (sub_pos.2 hs1) hB, hk, hs1, hB])
        linarith only [this]
    · refine ppJP ?_ ?_
      · rw [litJP0 C ht]; exact mul_pos hDv (sub_pos.2 hA1)
      · rw [litJP1 C ht]; linarith only [mul_pos hDv (sub_pos.2 hba), hDv, hba]
    · refine ppJQ ?_ ?_
      · rw [litJQ0 C ht]; exact mul_pos hDv hB
      · rw [litJQ1 C ht]; linarith only [mul_pos hDv (sub_pos.2 hba), hDv, hba]

/-! ### (b) `s > 1`, `1 - A - sB ≤ 0` -/

private theorem core_gt' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs1 : 1 < s) (ht : t = 1)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0) (hD : 0 < Delta x)
    (R : Rows x) (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B ≤ 0)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2))) :
    IsRupert (Finset.univ.image x) := by
  have hs : 0 < s := by linarith
  have ht0 : 0 < t := by rw [ht]; norm_num
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs ht0 hx3 hg
  have hk := hκ B A C
  have hDv := Dv_pos_free F hs ht0 hx3 hD
  have hom := one_sub_sB_pos F C hD hDv
  have g13 := r_h5 C R.h5
  have g23 := g23_zero C ht hA0 hs R.h5 R.ha5 R.ha56
  obtain ⟨hAG, hm⟩ := gram_gt C ht hs1 hB g13 g23 hDv (r_h43 C h43) (r_h40p C R.h40')
    (r_h40 C R.h40)
  have h05 : x 0 ≠ x 5 := fun h => absurd (EdgeViewLink.inj_of_fac24 F h) (by decide)
  have g33 := sq05 C h05
  have f25 : 0 < ⟪x 5 - x 2, x 3 - x 4⟫ := by
    rw [k25 C ht g13 g23 hAG]; exact mul_pos (mul_pos hom (sub_pos.2 hs1)) hm
  have f53 : 0 < ⟪x 3 - x 5, x 3 - x 4⟫ := by
    rw [k35 C ht g13 g23 hAG]
    exact mul_pos (mul_pos (mul_pos hs hB) (sub_pos.2 hs1)) hm
  have f65 : 0 < ⟪x 5 - x 6, x 3 - x 4⟫ := by rw [k56 C ht g13 g23 hAG]; exact g33
  have d0 : det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) < 0 := by
    rw [lit43_d0 C ht]; linarith only [mul_pos hDv (mul_pos hs hB), hDv, hs, hB]
  have d2 : 0 ≤ det3 (x 6 - x 3) (x 2 - x 5) (x 3 - x 4) := by
    rw [lit43_d2 C ht]; exact mul_nonneg hDv.le (by linarith)
  have d2' : 0 < det3 (x 6 - x 3) (x 2 - x 5) (x 2 - x 3) := by
    rw [lit43_I1 C ht]; exact mul_pos hDv (mul_pos hs hA0)
  have hTU : ∀ I ∈ ({I43} : Set (EdgeInst 9 7 s0x_S24)), I.U = {6, 7} := by
    intro I hI; rw [Set.mem_singleton_iff] at hI; subst hI; rfl
  have hTD : ∀ I ∈ ({I43} : Set (EdgeInst 9 7 s0x_S24)), I.Dn = {2, 3, 5, 8} := by
    intro I hI; rw [Set.mem_singleton_iff] at hI; subst hI; rfl
  refine isRupert_edgeOn_closedTie' F (EdgeViewLink.inj_of_fac24 F) (u := x 3 - x 4) ∅ {3, 8}
    (by simp) (zd34 F) (x 2 - x 3) ⟨by simp, wedge38 F⟩ {I43} (Set.finite_singleton _) ?_ ?_ ?_ ?_
    (cover43 (x := x) (x 3 - x 4) f25 f65 f53)
  · intro I hI; rw [Set.mem_singleton_iff] at hI; subst hI; exact cyc43
  · intro I hI k hk'
    right
    rw [hTU I hI] at hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
    rcases hk' with rfl | rfl <;> exact face_up_of_mem F (by decide) (by decide)
  · intro I hI k hk'
    rw [hTD I hI] at hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
    rcases hk' with rfl | rfl | rfl | rfl
    · exact Or.inr (fF2_down F hx3 hs1)
    · exact Or.inl (by simp)
    · exact Or.inr (fF5_down F hx3 hs1 ht0 hS)
    · exact Or.inl (by simp)
  · intro I hI; rw [Set.mem_singleton_iff] at hI; subst hI; exact pp43FO d0 d2 d2'


/-! ### wrappers (both orientations) -/

private theorem isRupert_seam_t1_s_gt_one' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs1 : 1 < s) (ht : t = 1) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B ≤ 0)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2))) :
    IsRupert (Finset.univ.image x) := by
  have R : Rows x := ⟨h5, ha5, ha56, h40, h40'⟩
  rcases lt_or_gt_of_ne (Minimality.SeamGeView32.Delta_ne' F) with hneg | hpos
  · refine isRupert_neg _ ?_
    let x' : Fin 7 → ℝ³ := fun i => -x i
    have himg : (Finset.univ.image x).image Neg.neg = Finset.univ.image x' := by
      ext v; simp [x']
    rw [himg]
    have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := fY_neg (frameE_det_ne F)
    refine core_gt' (facNeg F) hs1 ht ?_ ?_ ?_ R.neg ?_ ?_ ?_
    · simp only [x']; linear_combination (norm := module) -hx3
    · unfold gdet; rw [hY]; exact hg
    · rw [show x' = fun i => -x i from rfl, Delta_neg']; linarith
    · simp only [x', i1']; exact h43
    · intro B A C; exact hκ B A (coord_neg C)
    · rw [hY]; exact hS
  · exact core_gt' F hs1 ht hx3 hg hpos R h43 hκ hS

private theorem isRupert_seam_t1_s_lt_one_AgeB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht : t = 1)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B ≤ 0)
    (hAB : ∀ B A : ℝ, Coord x B A s t → B ≤ A)
    (hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧
      frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
      frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
      (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨
        frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2))) :
    IsRupert (Finset.univ.image x) := by
  have ht0 : 0 < t := by rw [ht]; norm_num
  obtain ⟨B, A, C, hB, hA0, -⟩ := seam_base0 F hs0 ht0 hx3 hg
  have hap := hap_of_notS2 F C hB hA0 (q_gt_one F hs0 ht0 hx3 hg) hcr hS
  have R : Rows x := ⟨h5, ha5, ha56, h40, h40'⟩
  rcases lt_or_gt_of_ne (Minimality.SeamGeView32.Delta_ne' F) with hneg | hpos
  · refine isRupert_neg _ ?_
    let x' : Fin 7 → ℝ³ := fun i => -x i
    have himg : (Finset.univ.image x).image Neg.neg = Finset.univ.image x' := by
      ext v; simp [x']
    rw [himg]
    have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := fY_neg (frameE_det_ne F)
    refine core_lt_AgeB (facNeg F) hs1 hs0 ht ?_ ?_ ?_ R.neg ?_ ?_ ?_ ?_
    · simp only [x']; linear_combination (norm := module) -hx3
    · unfold gdet; rw [hY]; exact hg
    · rw [show x' = fun i => -x i from rfl, Delta_neg']; linarith
    · intro B A C; exact hκ B A (coord_neg C)
    · intro B A C; exact hAB B A (coord_neg C)
    · rw [hY]; exact hcr
    · rw [hY]; exact hap
  · exact core_lt_AgeB F hs1 hs0 ht hx3 hg hpos R hκ hAB hcr hap

private theorem isRupert_seam_t1_s_lt_one_AltB'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht : t = 1)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B ≤ 0)
    (hAB : ∀ B A : ℝ, Coord x B A s t → A < B)
    (hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧
      frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
      frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
      (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨
        frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2))) :
    IsRupert (Finset.univ.image x) := by
  have ht0 : 0 < t := by rw [ht]; norm_num
  obtain ⟨B, A, C, hB, hA0, -⟩ := seam_base0 F hs0 ht0 hx3 hg
  have hap := hap_of_notS2 F C hB hA0 (q_gt_one F hs0 ht0 hx3 hg) hcr hS
  have R : Rows x := ⟨h5, ha5, ha56, h40, h40'⟩
  rcases lt_or_gt_of_ne (Minimality.SeamGeView32.Delta_ne' F) with hneg | hpos
  · refine isRupert_neg _ ?_
    let x' : Fin 7 → ℝ³ := fun i => -x i
    have himg : (Finset.univ.image x).image Neg.neg = Finset.univ.image x' := by
      ext v; simp [x']
    rw [himg]
    have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := fY_neg (frameE_det_ne F)
    refine core_lt_AltB' (facNeg F) hs1 hs0 ht ?_ ?_ ?_ R.neg ?_ ?_ ?_ ?_
    · simp only [x']; linear_combination (norm := module) -hx3
    · unfold gdet; rw [hY]; exact hg
    · rw [show x' = fun i => -x i from rfl, Delta_neg']; linarith
    · intro B A C; exact hκ B A (coord_neg C)
    · intro B A C; exact hAB B A (coord_neg C)
    · rw [hY]; exact hcr
    · rw [hY]; exact hap
  · exact core_lt_AltB' F hs1 hs0 ht hx3 hg hpos R hκ hAB hcr hap

/-! ### the four deliverables -/

theorem seamT1AeqB_proof : SeamT1AeqB := by
  intro x F s t ctx hs1 hcr hκ hAB
  obtain ⟨_, _, _, _, hs, ht0, hx3, _⟩ := id ctx.hM.1
  have ht : t = 1 := t_eq_one F hs ht0 hx3 ctx.hg ctx.hγ
  exact isRupert_seam_t1_s_lt_one_AgeB F hs hs1 ht hx3 ctx.hg ctx.h5 ctx.ha5 ctx.ha56
    ctx.h40 ctx.h40' (fun B A C => (hκ B A C).le) (fun B A C => (hAB B A C).ge) hcr ctx.hS

/-- Residue: `t = 1`, `s < 1`, `¬ c < r`, `kappa = 0`. -/
def SeamT1GeZero : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), T1Ctx x F s t → s < 1 →
    ¬ (frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2) →
    (∀ B A : ℝ, Coord x B A s t → 1 - A - s * B = 0) → IsRupert (univ.image x)

theorem seamT1KappaZero_of (h : SeamT1GeZero) : SeamT1KappaZero := by
  intro x F s t ctx hκ
  obtain ⟨_, _, _, _, hs, ht0, hx3, _⟩ := id ctx.hM.1
  have ht : t = 1 := t_eq_one F hs ht0 hx3 ctx.hg ctx.hγ
  obtain ⟨B0, A0, C0, hB0, hA0, hA1⟩ := seam_base0 F hs ht0 hx3 ctx.hg
  have hDv := Dv_ne F hs ht0 hx3
  have U : ∀ {B A : ℝ}, Coord x B A s t → B = B0 ∧ A = A0 := fun C => coord_unique hDv C C0
  have key : ∀ (P : ℝ → ℝ → Prop), P B0 A0 → ∀ B A : ℝ, Coord x B A s t → P B A := by
    intro P hP B A C; obtain ⟨rfl, rfl⟩ := U C; exact hP
  have hk0 : 1 - A0 - s * B0 = 0 := hκ B0 A0 C0
  have hκ' : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B ≤ 0 :=
    fun B A C => (hκ B A C).le
  rcases lt_trichotomy s 1 with hs1 | hs1 | hs1
  · by_cases hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2
    · rcases lt_or_ge A0 B0 with hab | hab
      · exact isRupert_seam_t1_s_lt_one_AltB'' F hs hs1 ht hx3 ctx.hg ctx.h5 ctx.ha5 ctx.ha56
          ctx.h40 ctx.h40' hκ' (key (fun B A => A < B) hab) hcr ctx.hS
      · exact isRupert_seam_t1_s_lt_one_AgeB F hs hs1 ht hx3 ctx.hg ctx.h5 ctx.ha5 ctx.ha56
          ctx.h40 ctx.h40' hκ' (key (fun B A => B ≤ A) hab) hcr ctx.hS
    · exact h x F s t ctx hs1 hcr hκ
  · subst hs1
    exact isRupert_seam_t1_s_one F rfl ht hx3 ctx.hg
  · exact isRupert_seam_t1_s_gt_one' F hs1 ht hx3 ctx.hg ctx.h5 ctx.ha5 ctx.ha56 ctx.h40
      ctx.h40' ctx.h43 hκ' ctx.hS

end Minimality.SeamT1Strata
