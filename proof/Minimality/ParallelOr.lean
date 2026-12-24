module

public import Minimality.TieFrame
public import Minimality.ParallelFacets

@[expose] public section

/-!
# Lemma T views under either general position

The views of the per-type theorems accept either the tie-tolerant general
position (`TriGenTie`; `EdgeTieR`: no segment parallel to the view line, except between two
middles of one face or two hidden vertices) or
the parallel-tolerant one (`TriGenFarP`, `EdgeFarP`: distinct far depths, or a tie when exactly
one face has a vertical far edge). A segment parallel
to the view line then matters only together with a far tie that is not settled by a vertical
far edge on exactly one face (codimension 3).
-/

namespace Minimality

/-- **Lemma T over an edge, either general position.** -/
theorem isLocallyRupert_of_facets_edge_tieR_or (V : Finset ℝ³) (hgen : NoThreeCollinear V)
    (Q1 Q2 : Finset ℝ³) (h1V : Q1 ⊆ V) (h2V : Q2 ⊆ V) (h1f : IsFacet V Q1) (h2f : IsFacet V Q2)
    (v w : ℝ³) (hvw : v ≠ w) (hint : Q1 ∩ Q2 = {v, w})
    (hne1 : ∃ p ∈ Q1, p ∉ Q2) (hne2 : ∃ p ∈ Q2, p ∉ Q1)
    (hfarZ : EdgeTieR V Q1 Q2 v w ∨ EdgeFarP V Q1 Q2 v w)
    (hin : ∃ xa ∈ Q1, ∃ xb ∈ Q2, xa ∉ Q2 ∧ xb ∉ Q1 ∧ ∀ f1 f2 : ℝ³ →ᵃ[ℝ] ℝ,
      (∀ p ∈ Q1, f1 p = 0) → (∀ p ∈ V, p ∉ Q1 → f1 p < 0) →
      (∀ p ∈ Q2, f2 p = 0) → (∀ p ∈ V, p ∉ Q2 → f2 p < 0) →
      ∀ y ∈ V, y ∉ Q1 → y ∉ Q2 → f2 y / f2 xa + f1 y / f1 xb < 1)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) : IsLocallyRupert V := by
  rcases hfarZ with h | h
  · exact isLocallyRupert_of_facets_edge_tieR V hgen Q1 Q2 h1V h2V h1f h2f v w hvw hint hne1 hne2 h hin hsol
  · exact isLocallyRupert_of_facets_edge_par V hgen Q1 Q2 h1V h2V h1f h2f v w hvw hint hne1 hne2 h hin

/-- **Lemma T over an edge with a triangle face, either general position**
(`EdgePar`: no other segment parallel to the edge, except between two middles of one face or two
hidden vertices; or `EdgeFarP`). -/
theorem isLocallyRupert_of_facets_edge_tri_or (V : Finset ℝ³) (hgen : NoThreeCollinear V)
    (Q1 Q2 : Finset ℝ³) (h1V : Q1 ⊆ V) (h2V : Q2 ⊆ V) (h1f : IsFacet V Q1) (h2f : IsFacet V Q2)
    (v w : ℝ³) (hvw : v ≠ w) (hint : Q1 ∩ Q2 = {v, w})
    (hne1 : ∃ p ∈ Q1, p ∉ Q2) (hne2 : ∃ p ∈ Q2, p ∉ Q1)
    (hcard : Q1.card = 3 ∨ Q2.card = 3) (hpar : EdgePar V Q1 Q2 v w ∨ EdgeFarP V Q1 Q2 v w)
    (hin : ∃ xa ∈ Q1, ∃ xb ∈ Q2, xa ∉ Q2 ∧ xb ∉ Q1 ∧ ∀ f1 f2 : ℝ³ →ᵃ[ℝ] ℝ,
      (∀ p ∈ Q1, f1 p = 0) → (∀ p ∈ V, p ∉ Q1 → f1 p < 0) →
      (∀ p ∈ Q2, f2 p = 0) → (∀ p ∈ V, p ∉ Q2 → f2 p < 0) →
      ∀ y ∈ V, y ∉ Q1 → y ∉ Q2 → f2 y / f2 xa + f1 y / f1 xb < 1)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) : IsLocallyRupert V := by
  rcases hpar with h | h
  · exact isLocallyRupert_of_facets_edge_tri V hgen Q1 Q2 h1V h2V h1f h2f v w hvw hint hne1 hne2 hcard h
      hin hsol
  · exact isLocallyRupert_of_facets_edge_par V hgen Q1 Q2 h1V h2V h1f h2f v w hvw hint hne1 hne2 h hin

open scoped RealInnerProductSpace in
/-- `EdgeFarP` does not depend on the orientation of the edge. -/
theorem EdgeFarP.swap {V Q1 Q2 : Finset ℝ³} {v w : ℝ³} (h : EdgeFarP V Q1 Q2 v w) :
    EdgeFarP V Q1 Q2 w v := by
  intro f1 f2 z1 n1 z2 n2
  refine (h f1 f2 z1 n1 z2 n2).neg_depth (fun x => ?_)
  rw [show v - w = -(w - v) by abel, inner_neg_right]

end Minimality

end
