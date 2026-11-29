module

public import Minimality.Type24OffOB1Spine5

/-!
# Type 24 off-`OB1`: the `B1T` face chord with both far-vertex orders (job SPINE6)

nopert229 notes/SPINE-TABLE.md sections SPINE3 to SPINE6.

SPINE5 kept the letter `f6 < f1` (far vertex `6` on the rim `0 3 6 1`).  Here the far vertex is not assumed:
rim `0 3 6 1` is closed for `f6 < f1` (`sp4_fcv_k4`) and for `f1 < f6` (`sp6_fcv_k4_far1`, far vertex `1`, which needs
the foot of `x 1` off the line `03`), as in `Type24OffOB1R25z`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Q45
  Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **Engine, rim `0 3 6 1`, far vertex `1`** (`f1 < f6`; transversality of the foot of `x 1`). -/
theorem sp6_fcv_k4_far1 (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (hN3 : ⟪F.N 3, u⟫ = 0)
    (hN1 : 0 < ⟪F.N 1, u⟫) (hN0 : ⟪F.N 0, u⟫ < 0) (hN5 : ⟪F.N 5, u⟫ < 0) (hN7 : ⟪F.N 7, u⟫ < 0)
    (hN8 : 0 < ⟪F.N 8, u⟫) (hN4 : 0 < ⟪F.N 4, u⟫)
    (hmid : ∀ q ∈ s0x_S24 3, q ≠ 0 → q ≠ 3 → ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      x q = x 0 + s • (x 3 - x 0) + δ • u)
    (h03 : ⟪x 0, u⟫ < ⟪x 3, u⟫) (h36 : ⟪x 3, u⟫ < ⟪x 6, u⟫)
    (h10 : ⟪x 1, u⟫ ≠ ⟪x 0, u⟫) (h13 : ⟪x 1, u⟫ ≠ ⟪x 3, u⟫) (h16 : ⟪x 1, u⟫ ≠ ⟪x 6, u⟫)
    (hf : F.f 3 (x 1) < F.f 3 (x 6))
    (hfar : ⟪F.N 3, cross (x 3 - x 0) (x 1 - x 0)⟫ ≠ 0) : FaceChordView F 3 := by
  have r0 : r25zRim6 0 = 0 := rfl
  have r1 : r25zRim6 1 = 3 := rfl
  have r2 : r25zRim6 2 = 6 := rfl
  have r3 : r25zRim6 3 = 1 := rfl
  have a01 : (0 : ZMod 4) + 1 = 1 := rfl
  have a12 : (1 : ZMod 4) + 1 = 2 := rfl
  have a23 : (2 : ZMod 4) + 1 = 3 := rfl
  have a30 : (3 : ZMod 4) + 1 = 0 := rfl
  refine faceChordView_of_rimCert_cr (k := 4) (by norm_num) F 3 u r25zRim6 0
    r25zTn6 r25zTp6 r25zSp6 r25z_cert6 hN3 ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hN8⟩
    · exact ⟨hN5, hN1⟩
    · exact ⟨hN0, hN1⟩
  · rw [a01, r0, r1]; exact sp4_cross_ne F u hN4 hN8
  · intro q hq hqr
    rw [a01, r0, r1]
    exact hmid q hq (fun h => hqr 0 (by rw [r0]; exact h)) (fun h => hqr 1 (by rw [r1]; exact h))
  · intro i j hij
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl
    all_goals simp only [r0, r1, r2, r3] at hij ⊢
    all_goals first | (exfalso; linarith) | (exfalso; apply h10; linarith) |
      (exfalso; apply h13; linarith) | (exfalso; apply h16; linarith)
  · refine Or.inl (strictUnimodal_four_of_adj _ ?_ ?_ ?_)
    · intro i
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> simp only [a01, a12, a23, a30, r0, r1, r2, r3]
      · exact h03.ne
      · exact h36.ne
      · exact h16.symm
      · exact h10
    · exact Or.inl (by simp only [r0, r1]; exact h03)
    · exact Or.inr (Or.inr (Or.inl (by simp only [r1, r2]; exact h36)))
  · rw [a01, r0, r1]
    refine ⟨3, by rw [r3]; decide, ?_, Or.inl ?_⟩
    · intro m hm hmT
      rcases zmod4_cases m with rfl | rfl | rfl | rfl
      · exact absurd (by decide) hmT
      · exact absurd (by decide) hmT
      · rw [r2, r3]; exact hf
      · exact absurd rfl hm
    · rw [r3]; exact hfar


/-- **`B1TLet''`**: what remains of `B1TLet'` after SPINE6.  Rim `0 3 6` (`016` down), or rim `0 3 6 1` (`016` up,
`012`, `126` down) with the ties `f1 = f6` and `z1 = z0, z3, z6` excluded, and, only when `1` is the far vertex
(`f1 < f6`), the foot of `x 1` off the line `03`.  The far-vertex order `f6 < f1` is no longer a letter. -/
def B1TLet'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 1, sp4U x⟫ < 0 ∨
    (0 < ⟪F.N 1, sp4U x⟫ ∧ ⟪F.N 0, sp4U x⟫ < 0 ∧ ⟪F.N 5, sp4U x⟫ < 0 ∧ F.f 3 (x 6) ≠ F.f 3 (x 1) ∧
      (F.f 3 (x 1) < F.f 3 (x 6) → ⟪F.N 3, cross (x 3 - x 0) (x 1 - x 0)⟫ ≠ 0) ∧
      ⟪x 1, sp4U x⟫ ≠ ⟪x 0, sp4U x⟫ ∧ ⟪x 1, sp4U x⟫ ≠ ⟪x 3, sp4U x⟫ ∧ ⟪x 1, sp4U x⟫ ≠ ⟪x 6, sp4U x⟫)

/-- **SPINE6: the `B1T` face chord on the `X6` side, both far-vertex orders.** -/
theorem sp6_faceChordView (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hX6 : F.f 3 (x 6) < F.f 3 (x 2)) (hL : B1TLet'' F) : FaceChordView F 3 := by
  obtain ⟨hH3c, hN7, hN8⟩ := sp5_N78 F hd hnH hT hX6
  have hH35 := sp5_H35 F hT hX6
  have hcr := sp5_foot F hd hnH hT
  have hs := sp4_s_pos F hd
  have ht := sp4_t_pos F hd
  have hc := sp4_c_pos F hnH
  have hP := sp4_P_pos F
  have hG := sp4_gamma_pos F hc
  have hN4 := sp4_N4u F hc
  have hN3 := sp4_N3u F
  have hz3 := sp4_z3 hd
  have hz6 := sp4_z6 F hnH hT
  have hH : ⟪x 3 - x 0, x 5 - x 0⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hHpos : 0 < ⟪x 3 - x 0, x 5 - x 0⟫ := hc.trans hH3c
  have i3 : ⟪x 3 - x 0, sp4U x⟫ = ⟪x 3, sp4U x⟫ - ⟪x 0, sp4U x⟫ := inner_sub_left _ _ _
  have i4 : ⟪x 4 - x 0, sp4U x⟫ = ⟪x 4, sp4U x⟫ - ⟪x 0, sp4U x⟫ := inner_sub_left _ _ _
  have i6 : ⟪x 6 - x 0, sp4U x⟫ = ⟪x 6, sp4U x⟫ - ⟪x 0, sp4U x⟫ := inner_sub_left _ _ _
  have h03 : ⟪x 0, sp4U x⟫ < ⟪x 3, sp4U x⟫ := by nlinarith
  have h36 : ⟪x 3, sp4U x⟫ < ⟪x 6, sp4U x⟫ := by nlinarith
  have hmid : ∀ q ∈ s0x_S24 3, q ≠ 0 → q ≠ 3 → ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      x q = x 0 + s • (x 3 - x 0) + δ • sp4U x := by
    intro q hq hq0 hq3
    have hq' : q = 4 ∨ q = 5 := by revert q; decide
    rcases hq' with rfl | rfl
    · exact ⟨_, _, div_pos hc hHpos, (div_lt_one hHpos).mpr hH3c, (div_pos ht hHpos).ne',
        sp4_mid4 (x 0) (x 3) (x 4) (x 5) s t _ _ _ hd hH hHpos.ne'⟩
    · exact ⟨_, _, div_pos hP hHpos, (div_lt_one hHpos).mpr hH35,
        (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hHpos).ne,
        sp4_mid5 (x 0) (x 3) (x 4) (x 5) s t _ _ _ hd hH hHpos.ne'⟩
  rcases hL with hN1 | ⟨hN1, hN0, hN5, hne, hfoot, h10, h13, h16⟩
  · exact sp4_fcv_k3 F (sp4U x) hN3 hN1 hN7 hN8 hN4 hmid h03 h36 hcr
  · rcases lt_or_gt_of_ne hne with hf | hf
    · exact sp4_fcv_k4 F (sp4U x) hN3 hN1 hN0 hN5 hN7 hN8 hN4 hmid h03 h36 h10 h13 h16 hf hcr
    · exact sp6_fcv_k4_far1 F (sp4U x) hN3 hN1 hN0 hN5 hN7 hN8 hN4 hmid h03 h36 h10 h13 h16 hf (hfoot hf)

/-- **`B1TCut''`**: the letters `B1TLet''` fail on `B1T` with `X6`. -/
def B1TCut'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ s t : ℝ, x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) → s < 1 → ¬ HlexB1 x → Q45TieLocusB1 x →
    F.f 3 (x 6) < F.f 3 (x 2) → ¬ B1TLet'' F

/-- **On the hole, `B1TCut''` holds on both sides.** -/
theorem b1tCut''_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F) :
    B1TCut'' F ∧ B1TCut'' (Sym.sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨fun s t hd hs hnH hT hX hL => hA ⟨3, sp6_faceChordView F hd hs hnH hT hX hL⟩, ?_⟩
  intro s t hd hs hnH hT hX hL
  exact hA ⟨_, faceChordView_sym F (sp6_faceChordView (Sym.sym24 F) hd hs hnH hT hX hL)⟩

end Minimality.T24.OSpec
