module

public import Minimality.Type24ROff

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.RCell Minimality.T24.Sym
  Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.A19 Minimality.T24 Minimality.T24.Q45

namespace Minimality.T24.Reg

/-! ### Class brackets under `x ∘ pi24` -/

private theorem chi24_comp_pi24 (x : Fin 7 → ℝ³) : chi24 (x ∘ pi24) = - chi24 x := by
  unfold chi24 det3
  simp [Function.comp_apply, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

private theorem b1234_comp_pi24 (x : Fin 7 → ℝ³) : b1234 (x ∘ pi24) = b1356 x := by
  unfold b1234 b1356 det3
  simp [Function.comp_apply, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

private theorem b1356_comp_pi24 (x : Fin 7 → ℝ³) : b1356 (x ∘ pi24) = b1234 x := by
  unfold b1234 b1356 det3
  simp [Function.comp_apply, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

private theorem b1245_comp_pi24 (x : Fin 7 → ℝ³) : b1245 (x ∘ pi24) = - b1456 x := by
  unfold b1245 b1456 det3
  simp [Function.comp_apply, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

private theorem b1456_comp_pi24 (x : Fin 7 → ℝ³) : b1456 (x ∘ pi24) = - b1245 x := by
  unfold b1245 b1456 det3
  simp [Function.comp_apply, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

private theorem b2456_comp_pi24 (x : Fin 7 → ℝ³) : b2456 (x ∘ pi24) = b2456 x := by
  unfold b2456 det3
  simp [Function.comp_apply, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem resid24_comp_pi24 {x : Fin 7 → ℝ³} (h : Resid24 x) : Resid24 (x ∘ pi24) := by
  rcases h with h | h | h | h
  · exact Or.inl ((ob1_comp_pi24 x).2 h)
  · refine Or.inr (Or.inl ?_)
    unfold ZRes24 clsz24 at h ⊢
    simp only [sgz, flipz, sg, Bool.not_true, Bool.not_false] at h ⊢
    simp only [chi24_comp_pi24, b1234_comp_pi24, b1356_comp_pi24, b1245_comp_pi24, b1456_comp_pi24,
      b2456_comp_pi24]
    rcases h with ⟨a, b, c, d, e, f⟩ | ⟨a, b, c, d, e, f⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, f⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, f⟩
  · refine Or.inr (Or.inr (Or.inr ?_))
    unfold cls24 at h ⊢
    simp only [sg, Bool.not_true, Bool.not_false] at h ⊢
    simp only [chi24_comp_pi24, b1234_comp_pi24, b1356_comp_pi24, b1245_comp_pi24, b1456_comp_pi24,
      b2456_comp_pi24]
    rcases h with ⟨a, b, c, d, e, f⟩ | ⟨a, b, c, d, e, f⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · refine Or.inr (Or.inr (Or.inl ?_))
    unfold cls24 at h ⊢
    simp only [sg, Bool.not_true, Bool.not_false] at h ⊢
    simp only [chi24_comp_pi24, b1234_comp_pi24, b1356_comp_pi24, b1245_comp_pi24, b1456_comp_pi24,
      b2456_comp_pi24]
    rcases h with ⟨a, b, c, d, e, f⟩ | ⟨a, b, c, d, e, f⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem q45_det_comp_pi24 (x : Fin 7 → ℝ³) :
    det3 ((x ∘ pi24) 5 - (x ∘ pi24) 6) ((x ∘ pi24) 2 - (x ∘ pi24) 6) ((x ∘ pi24) 4 - (x ∘ pi24) 6) =
      det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) := by
  unfold det3
  simp [Function.comp_apply, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem anyFaceChord_of_sym {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : AnyFaceChord (sym24 F)) :
    AnyFaceChord F := by
  obtain ⟨t, ht⟩ := h
  exact ⟨_, faceChordView_sym F ht⟩

/-! ### Coordinate maps -/

theorem oblX0_comp_pi24_4 (x : Fin 7 → ℝ³) : oblX0 (x ∘ pi24) 4 = oblX0 x 5 := by
  simp [oblX0_comp_pi24]

theorem oblX0_comp_pi24_5 (x : Fin 7 → ℝ³) : oblX0 (x ∘ pi24) 5 = oblX0 x 4 := by
  simp [oblX0_comp_pi24]

/-! ### Region maps -/

end Minimality.T24.Reg
