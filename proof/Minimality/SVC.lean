module

public import Minimality.GenQuad

@[expose] public section

/-!
# Single-view closure (SVC), type-free

Spec: nopert229 notes/GENERALIZE-1122B.md section 1. Fix a view `w`, a point list `P`
(indices of the rim vertices) and a list of rims around `w` (cycles with up/down facets and a
tilt signature for the facets edge-on at `w`). A strict depth order of `P` at `w` is excluded if
it violates a forced pair, or separates the positive from the negative support of a signed
affine dependency (`radon_no_sep`). If every order of `P` is excluded or passes every alternating
quadruple of some rim (a finite Bool check `check`, closed by `decide`), then `Gen.LexAny F`.

Geometry enters only through: the facing signature `sw` at `w` (`hsw`), one tilt `d1` per rim
realizing the rim's tilt signature on the edge-on facets (`hR`), the signed dependencies
(`hdeps`; signs e.g. from `dep_sign_of_facet`), and distinct depths (`hgen`).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.LexCell Minimality.H21

namespace Minimality.SVC

/-- A rim around the view: a cycle of indices into the point list, the up and down facets, and
the tilt signature `sd` (read only on the facets edge-on at the view). -/
structure Rim (m p : ℕ) where
  k : ℕ
  [nz : NeZero k]
  c : ZMod k → Fin p
  U : Finset (Fin m)
  Dn : Finset (Fin m)
  sd : Fin m → SignType

attribute [instance] Rim.nz

/-! ### Support lemmas -/

/-- Depth form of a dependency. -/
theorem dep_depth {p : ℕ} (mu : Fin p → ℝ) (y : Fin p → ℝ³) (hdep : ∑ i, mu i • y i = 0)
    (w : ℝ³) : ∑ i, mu i * ⟪y i, w⟫ = 0 := by
  have h := congrArg (fun v => ⟪v, w⟫) hdep
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h
  exact h

/-! ### Soundness of the pieces -/

/-! ### Main theorem -/

end Minimality.SVC
