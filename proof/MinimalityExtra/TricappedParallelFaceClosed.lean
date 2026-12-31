module

public import MinimalityExtra.TricappedParallelFaceElimination
public import MinimalityExtra.TricappedTieOfTwoFacesClosed
public import MinimalityExtra.FaceParallelToABaseEdge

/-!
# A tricapped tetrahedron with one parallel outer face and no close outer face is locally Rupert

Proof of `TricappedWithSecondOuterFaceParallelAndNoCloseOuterFaceIsLocallyRupert`. The three ties are covered by
statements about a face that is parallel to an edge of the base, for the numberings `123`, `132` and `231` of the corners. In the other case
the seven inequalities of `Minimality.ParallelFace.SevenRows` contradict each other.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.TricappedRows

namespace MinimalityExtra

open Minimality.ParallelFace

theorem tricappedWithSecondOuterFaceParallelAndNoCloseOuterFaceIsLocallyRupert :
    TricappedWithSecondOuterFaceParallelAndNoCloseOuterFaceIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c3 h12 h13 h23
  obtain ⟨L, hL⟩ : ∃ L : Letters, L = ⟨d₁, b₁₂, b₁₃, 1, b₂₁, b₂₃, d₃, b₃₁, b₃₂, ⟪x 1 - x 0, x 1 - x 0⟫, ⟪x 2 - x 0, x 2 - x 0⟫,
      ⟪x 3 - x 0, x 3 - x 0⟫, ⟪x 1 - x 0, x 2 - x 0⟫, ⟪x 1 - x 0, x 3 - x 0⟫, ⟪x 2 - x 0, x 3 - x 0⟫⟩ := ⟨_, rfl⟩
  have M : Model x L := by
    have hs : Solid x := hS
    subst hL
    exact ⟨hs.injective, hs, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ic : ∀ π : Equiv.Perm (Fin 7), univ.image (x ∘ π) = univ.image x := fun π => by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  rcases h13.eq_or_lt with e13 | l13
  · have N := M.swap
    rw [← ic perm132]
    refine tricappedWithTwoParallelFacesIsLocallyRupert (x ∘ perm132) _ _ _ _ _ _ _ _ _ N.solid N.k1 N.k2 N.k3 ?_ ?_ (Or.inl ?_)
    all_goals subst hL
    exacts [e13, rfl, h23]
  rcases h12.eq_or_lt with e12 | l12
  · exact tricappedWithFaceParallelToABaseEdgeIsLocallyRupert x d₁ b₁₂ b₁₃ d₃ b₃₁ b₃₂ hS n1 n3 e12 (Or.inl c3.ne')
  rcases h23.eq_or_lt with e23 | l23
  · have N := M.rot
    rw [← ic perm231]
    rcases c1.lt_or_eq with d11 | d11
    · refine tricappedWithFaceParallelToABaseEdgeIsLocallyRupert (x ∘ perm231) _ _ _ _ _ _ N.solid N.k1 N.k3 ?_ (Or.inl ?_)
      all_goals subst hL
      exacts [e23, d11.ne']
    · refine tricappedWithTwoParallelFacesIsLocallyRupert (x ∘ perm231) _ _ _ _ _ _ _ _ _ N.solid N.k1 N.k2 N.k3 ?_ ?_ (Or.inl ?_)
      all_goals subst hL
      exacts [e23, d11.symm, l13.le.trans d11.ge]
  by_contra hN
  obtain ⟨rg, ab, bw, H⟩ := sevenRows_of_not_locallyRupert x d₁ b₁₂ b₁₃ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c3 l12 l13 l23 hN
  exact sevenRows_false rg ab bw H

/-! The conditions on the numbers can hold together, strictly (with `b_ij b_ji > d_i d_j`, which every such solid has). -/
example : let d₁ : ℝ := 1; let b₁₂ : ℝ := 3 / 4; let b₁₃ : ℝ := 3 / 4; let b₂₁ : ℝ := 2; let b₂₃ : ℝ := 1 / 2; let d₃ : ℝ := 3 / 2
    let b₃₁ : ℝ := 5 / 2; let b₃₂ : ℝ := 4
    1 ≤ d₁ ∧ 1 < d₃ ∧ b₁₂ < d₁ ∧ b₁₃ < d₁ ∧ b₂₃ < 1 ∧ d₁ * 1 < b₁₂ * b₂₁ ∧ d₁ * d₃ < b₁₃ * b₃₁ ∧ 1 * d₃ < b₂₃ * b₃₂ := by
  norm_num

end MinimalityExtra
