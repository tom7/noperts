module

public import MinimalityExtra.TricappedInequalities.NormalOrder
public import MinimalityExtra.TricappedInequalities.CapAboveTheFourthCap
public import MinimalityExtra.TricappedInequalities.CapFive
public import MinimalityExtra.TricappedInequalities.CornerTwo
public import MinimalityExtra.TricappedInequalities.ShapeInequalityProved
public import MinimalityExtra.TricappedMiddleRange.Solved
public import MinimalityExtra.TwoCloseOuterFaces
public import MinimalityExtra.TricappedBaseLevelViews
public import MinimalityExtra.TricappedOneCloseFace
public import MinimalityExtra.TricappedTieOfTwoFacesClosed
public import MinimalityExtra.FaceParallelToABaseEdge
public import MinimalityExtra.TricappedParallelFaceClosed

/-!
# Every tetrahedron with three caps is locally Rupert, from one statement about numbers

The statement is `CornerOne`. `isLocallyRupert_of_numbers_gt_one` is the case in which all three
numbers of the caps are larger than `1`, where it is used. `isLocallyRupert_of_tricapped` is the theorem for all solids.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.TricappedRows
  MinimalityExtra.TricappedInnerShapeInequalities MinimalityExtra.TricappedShapeInequality
  MinimalityExtra.TricappedShapeInequality.SevenLettersCover

namespace MinimalityExtra.TricappedInequalities

variable {x : Fin 7 → ℝ³} {d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ}

/-- All three numbers are larger than `1` and the three comparisons are strict. -/
theorem isLocallyRupert_of_numbers_gt_one (h1 : CornerOne)
    (C : Caps x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂) (e1 : 1 < d₁) (e2 : 1 < d₂) (e3 : 1 < d₃)
    (s12 : b₁₂ < d₁) (s13 : b₁₃ < d₁) (s23 : b₂₃ < d₂) : IsLocallyRupert (univ.image x) := by
  have M : Model x ⟨d₁, b₁₂, b₁₃, d₂, b₂₁, b₂₃, d₃, b₃₁, b₃₂, ⟪x 1 - x 0, x 1 - x 0⟫, ⟪x 2 - x 0, x 2 - x 0⟫,
      ⟪x 3 - x 0, x 3 - x 0⟫, ⟪x 1 - x 0, x 2 - x 0⟫, ⟪x 1 - x 0, x 3 - x 0⟫, ⟪x 2 - x 0, x 3 - x 0⟫⟩ :=
    ⟨C.inj, C.solid, C.k1, C.k2, C.k3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_contra hN
  exact hN (isLocallyRupert_of_shape
    (fun S _ _ => hN (isLocallyRupert_of_statements shapeInequality TricappedCapFive.capFive cornerTwo capFour h1 M S e1 e2)) M e1.le e2.le e3 s12 s13
        s23)

set_option maxRecDepth 10000 in
/-- The solids in the normal order. -/
theorem isLocallyRupert_of_normal (h1 : CornerOne)
    (C : Caps x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂) (O : Order d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  have hS := C.solid
  have two : ¬ (d₁ < 1 ∧ d₂ < 1 ∨ d₁ < 1 ∧ d₃ < 1 ∨ d₂ < 1 ∧ d₃ < 1) := fun h =>
    hN (tricappedWithTwoCloseOuterFacesInAnyOrderIsLocallyRupert x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS C.k1 C.k2 C.k3 h)
  push Not at two
  obtain ⟨t12, t13, t23⟩ := two
  have one : 1 ≤ d₁ := not_lt.1 fun h =>
    hN (tricappedWithSmallFirstNumberAndLargeThirdNumberIsLocallyRupert x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS C.k1 C.k2 C.k3 h.le (t13 h) O.h12 O.h13
        O.h23)
  have two : 1 ≤ d₂ := not_lt.1 fun h =>
    hN (tricappedWithSecondOuterFaceCloseAndThirdNotCloseIsLocallyRupert x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS C.k1 C.k2 C.k3 (t23 h) h O.h12 O.h13
        O.h23)
  -- an outer face parallel to a hub edge
  have e12 : ¬ b₁₂ = d₁ := fun e => by
    by_cases c : d₃ = 1
    · exact hN (tricappedWithTwoParallelFacesIsLocallyRupert x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS C.k1 C.k2 C.k3 e c (Or.inr (Or.inr ⟨O.h13,
          O.h23⟩)))
    · exact hN (tricappedWithFaceParallelToABaseEdgeIsLocallyRupert x d₁ b₁₂ b₁₃ d₃ b₃₁ b₃₂ hS C.k1 C.k3 e (Or.inl c))
  have e13 : ¬ b₁₃ = d₁ := fun e => by
    have Q := caps132 C
    refine hN (image_perm x perm132.bijective ▸ ?_)
    by_cases c : d₂ = 1
    · exact tricappedWithTwoParallelFacesIsLocallyRupert _ d₁ b₁₃ b₁₂ d₃ b₃₁ b₃₂ d₂ b₂₁ b₂₃ Q.solid Q.k1 Q.k2 Q.k3 e c (Or.inl (O.h23.trans c.le))
    · exact tricappedWithFaceParallelToABaseEdgeIsLocallyRupert _ d₁ b₁₃ b₁₂ d₂ b₂₁ b₂₃ Q.solid Q.k1 Q.k3 e (Or.inl c)
  have e23 : ¬ b₂₃ = d₂ := fun e => by
    have Q := caps231 C
    refine hN (image_perm x perm231.bijective ▸ ?_)
    by_cases c : d₁ = 1
    · exact tricappedWithTwoParallelFacesIsLocallyRupert _ d₂ b₂₃ b₂₁ d₃ b₃₂ b₃₁ d₁ b₁₂ b₁₃ Q.solid Q.k1 Q.k2 Q.k3 e c (Or.inl (O.h13.trans c.le))
    · exact tricappedWithFaceParallelToABaseEdgeIsLocallyRupert _ d₂ b₂₃ b₂₁ d₁ b₁₂ b₁₃ Q.solid Q.k1 Q.k3 e (Or.inl c)
  have s12 := lt_of_le_of_ne O.h12 e12
  have s13 := lt_of_le_of_ne O.h13 e13
  have s23 := lt_of_le_of_ne O.h23 e23
  rcases lt_or_ge 1 d₃ with h3 | h3
  · have one' : 1 < d₁ := lt_of_le_of_ne one fun e =>
      hN (tricappedWithSmallFirstNumberAndLargeThirdNumberIsLocallyRupert x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS C.k1 C.k2 C.k3 e.ge h3.le O.h12 O.h13
          O.h23)
    have two' : 1 < d₂ := lt_of_le_of_ne two fun e =>
      hN (tricappedWithSecondOuterFaceParallelAndNoCloseOuterFaceIsLocallyRupert x d₁ b₁₂ b₁₃ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS C.k1 (e ▸ C.k2) C.k3 one h3 O.h12
          O.h13 (O.h23.trans e.ge))
    exact hN (isLocallyRupert_of_numbers_gt_one h1 C one' two' h3 s12 s13 s23)
  have mid := MinimalityExtra.TricappedMiddleRange.isLocallyRupert_of_high_or_narrow x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS C.k1 C.k2 C.k3 O.h12 s13
      s23 h3 (Or.inl s12) one two
  rcases le_or_gt ((b₂₁ - d₂) * b₃₁) (d₃ * b₂₁) with narrow | wide
  · exact absurd (mid (Or.inr narrow)) hN
  exact absurd (isLocallyRupert_of_narrow C (O.d20.trans O.h21) (O.d30.trans O.h31) wide) hN

/-- **Every tetrahedron with three caps is locally Rupert**, from one statement. -/
theorem isLocallyRupert_of_tricapped (h1 : CornerOne) (W : Finset ℝ³)
    (hW : IsTricappedTetrahedron W) : IsLocallyRupert W := by
  obtain ⟨x, hx, rfl, hf⟩ := hW
  by_contra hN
  obtain ⟨y, d₁, b₁₂, b₁₃, d₂, b₂₁, b₂₃, d₃, b₃₁, b₃₂, e, C, O⟩ := exists_normal hx (solid_of_hasFaces hf) hN
  rw [← e] at hN
  exact hN (isLocallyRupert_of_normal h1 C O)

end MinimalityExtra.TricappedInequalities
