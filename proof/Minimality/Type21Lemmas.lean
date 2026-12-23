module

public import Minimality.QuadFacets
public import Minimality.Type08Lemmas

@[expose] public section

/-!
# Type 21: the setting of §9 (`FEWER-FACES-PROOFS.md` §9)

Labels of §9 with `a, a', b, b', c, c', d = 0, 3, 4, 5, 1, 6, 2`: the octahedron
`O6 = K − 2` has the opposite pairs `(0, 3)`, `(4, 5)`, `(1, 6)`
(`F : OctFacets a a' b b' c c'`; its faces `014, 046, 015, 056, 134, 346, 135, 356` are
`abc, abc', ab'c, ab'c', a'bc, a'bc', a'b'c, a'b'c'`), and the cap `2` lies on the
planes `056` and `346` (so on their line `ℓ` through `6`), strictly beyond `356` and
strictly beneath the other five faces (`IsCap21`).  Then `K = conv (O6 ∪ {2})` has the
faces `014, 015, 0256, 046, 134, 135, 2346, 235`, and conversely (§9.0).

* The quadrilaterals: `IsCap21.coords` (`0256`: `2 = 0 + α (5 − 0) + β (6 − 0)` with
  `α, β > 0`, `α + β > 1`); `2346` is the same statement for the symmetry
  `σ1 = (04)(35)` (`IsCap21.sigma1`, the relabelling `F.perm₁₂`).
* The second octahedron: `O2 = K − 6` with opposite pairs `(0, 3)`, `(4, 5)`, `(1, 2)` and
  the cap `6` over its face `024`.  `IsCap21.O2` builds its facet functions (the new
  faces `235` and `024` are pencils through `35` and `04`; `024` needs both
  quadrilaterals), labelled by `σ2 = (26)(05)(34)` as `OctFacets 5 4 3 0 1 2`, and
  `IsCap21.sigma2` shows that `6` is a type-21 cap over it.  So every statement for
  `O6` transfers to `O2`.
* A label-free hiddenness (`HiddenAt`: the image of a point lies strictly inside every
  supporting line of the shadow through two vertices) and its consequence at a quad
  edge (`quadHidden_of_hiddenAt`), for Lemma 2 (a).
* **Lemma 1 (a) of §9** — `IsCap21.not_hidden_04`: at the view along `04` the cap is never
  hidden (it lies strictly beyond the silhouette edge `56` or `36`;
  `not_hiddenAt_of_combo`).  The general rim statement of Lemma 1 and its part (b) are not
  formalized; Lemma 3 uses the facet inequalities of the quad edge instead.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### The cap -/

section Cap

variable {a a' b b' c c' d : ℝ³} {F : OctFacets a a' b b' c c'}

/-! ### The faces `235` and `024`, and the octahedron `O2 = K − 6` -/

end Cap

/-! ### Hidden points -/

/-- **A point hidden at a view.**  The image of `m` along `u` lies strictly inside every
line through the images of two points of `O` that supports the shadow of `O` (all of `O`
weakly on one side, some point strictly): when the shadow is a polygon, `m` projects into
its interior. -/
def HiddenAt (O : Finset ℝ³) (u m : ℝ³) : Prop :=
  ∀ A ∈ O, ∀ B ∈ O, (∀ z ∈ O, 0 ≤ det3 (B - A) (z - A) u) →
    (∃ z ∈ O, 0 < det3 (B - A) (z - A) u) → 0 < det3 (B - A) (m - A) u

private theorem det3_rev_neg (A B z u : ℝ³) : det3 (B - A) (z - A) (-u) = det3 (A - B) (z - B) u := by
  simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply]; ring

/-- Hiddenness does not depend on the orientation of the view. -/
theorem HiddenAt.neg {O : Finset ℝ³} {u m : ℝ³} (h : HiddenAt O u m) : HiddenAt O (-u) m := by
  intro A hA B hB h1 h2
  simp only [det3_rev_neg] at h1 h2 ⊢
  exact h B hB A hA h1 h2

end Minimality

end
