module

public import Minimality.Type08S.C2K20B

/-!
# Truncated prisms over a perpendicular base are locally Rupert

Let `p` be a strictly convex polygon in the plane `z = 0`, and put one vertex above each vertex of `p`, at any positive
heights. The side edges are parallel, and they are perpendicular to the base; the top need not be parallel to the base (and
its vertices need not even lie in a plane). The set of these `2 k` points is locally Rupert. This is
`Minimality.Type08Sp.C2.k20_truncPrism_gen` without extra points, for a generic direction of the tilt.

Among the solids with the faces of a cube, these are the ones that can have neither a view with exactly one visible face nor a
view with one hill.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Minimality

namespace MinimalityExtra

open Classical in
/-- The polygon `p` in the plane `z = 0` and the points at the heights `h j` above its vertices. -/
noncomputable def truncatedPrism {k : ℕ} [NeZero k] (p : ZMod k → ℝ²) (h : ZMod k → ℝ) : Finset ℝ³ :=
  (Finset.univ.image fun j => liftPt (p j) 0) ∪ Finset.univ.image fun j => liftPt (p j) (h j)

theorem isLocallyRupert_truncatedPrism {k : ℕ} [NeZero k] (p : ZMod k → ℝ²) (hp : IsCcwPolygon p)
    (h : ZMod k → ℝ) (hh : ∀ j, 0 < h j) : IsLocallyRupert (truncatedPrism p h) := by
  classical
  obtain ⟨v, hv1, hv2⟩ := exists_generic_dir (ι := ZMod k)
    (κ := {q : ZMod k × ZMod k // q.1 ≠ q.2}) (fun i => p (i + 1) - p i)
    (fun i => hp.edge_ne_zero i) (fun q => p q.1.1 - p q.1.2)
    (fun q => sub_ne_zero.mpr (hp.injective.ne q.2))
  refine HasInwardMotion.isLocallyRupert <| Type08Sp.C2.k20_truncPrism_gen p hp h hh _ (fun j => ?_) (fun j => ?_) v hv1
    (fun i j hij => hv2 ⟨(i, j), hij⟩) ?_
  · simp [truncatedPrism]
  · simp [truncatedPrism]
  · intro ψ M
    refine Filter.Eventually.of_forall fun lam κ => Filter.Eventually.of_forall fun ε y hy hb ht => ?_
    simp only [truncatedPrism, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd rfl (hb j)
    · exact absurd rfl (ht j)

end MinimalityExtra

end
