module

public import MinimalityExtra.PentagonalBipyramid.NarrowVertexWithNoVisibleSide
public import MinimalityExtra.PentagonalBipyramid.TwoPairsOfParallelFaces

/-!
# The narrow vertex with the faces `045` and `046` not hidden

`altB_isLocallyRupert`: every solid with numbers in `Nums.AltB` is locally Rupert, and so is every image of it under a linear bijection.
So of the three regions of `BipyramidThatIsNotRupertIsInOneOfThreeRegions` two remain.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

/-- All signs and ties of `Nums.AltB`. -/
theorem altB_isLocallyRupert (R : N.Ring x U V) (L : N.Label) (B : N.AltB) : Loc x := by
  by_contra hN
  rcases (noOne R L hN).1.lt_or_eq with mb | mb
  · rcases le_or_gt N.K 0 with K | K
    · exact hN (altB_nonpos R L B mb K)
    · exact hN (TwoSeenApexFaces.locallyRupert_below R L B mb K)
  have ck : N.c + N.k ≤ 1 := by
    have := B.2.1
    rw [mb, sub_self, mul_zero, add_zero] at this
    linarith
  rcases ck.lt_or_eq with ck | ck
  · exact hN (TwoSeenApexFaces.locallyRupert_level R L mb ck)
  by_cases tie : N.b = 1 ∧ N.J + N.c = 1
  · have a1 : 1 < N.a := by linarith [B.2.2]
    exact hN (TwoSeenApexFaces.locallyRupert_tie R L a1 mb ck tie.1 tie.2)
  · exact hN (TwoSeenApexFaces.locallyRupert_level_edge R L B mb ck fun t => tie t.2)

end MinimalityExtra.PentagonalBipyramid

namespace MinimalityExtra

open PentagonalBipyramid

theorem bipyramidWithANarrowVertexAndTwoFacesNotHiddenIsLocallyRupert : BipyramidWithANarrowVertexAndTwoFacesNotHiddenIsLocallyRupert := by
  intro x a b m i d f J c k H s0 s1 h B1 B2 B3 A
  obtain ⟨U, V, R, L⟩ := exists_ring h
  exact altB_isLocallyRupert R L ⟨B1, B2, B3⟩ A

theorem bipyramidThatIsNotRupertIsInOneOfTwoRegions : BipyramidThatIsNotRupertIsInOneOfTwoRegions := by
  intro W hW hR
  obtain ⟨x, hx, a, b, m, i, d, f, J, c, k, H, s0, s1, h, mb, r⟩ := bipyramidThatIsNotRupertIsInOneOfThreeRegions W hW hR
  refine ⟨x, hx, a, b, m, i, d, f, J, c, k, H, s0, s1, h, mb, ?_⟩
  rcases r with A | ⟨⟨B1, B2, B3⟩, -⟩ | C
  · exact .inl A
  · have l := bipyramidWithANarrowVertexAndTwoFacesNotHiddenIsLocallyRupert x a b m i d f J c k H s0 s1 h B1 B2 B3 (LinearEquiv.refl ℝ ℝ³)
    exact (hR (hx ▸ l.isRupert)).elim
  · exact .inr C

end MinimalityExtra
