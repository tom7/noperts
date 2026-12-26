module

public import SnubCube.Definition

@[expose] public section

/-!
# A curve of solids through the snub cube

Wikipedia's snub cube times `t` has the vertices with the coordinates `±t`, `±1`, `±t²`, for the permutations and signs in `wikiIndex` (`SnubCube/Definition.lean`). The solid `curveSolid w`
has `x = (w + 1) / (w - 1)` instead of `t`, and `w` instead of `t²`. So `x w = x + w + 1`, and at `w = t²` it is the snub cube times `t`.

The theorems are only about `w` near `t² ≈ 3.383`. At `w = 1` the quotient has no meaning (Lean gives it the value 0).
-/

open Noperts Noperts.Pipeline

namespace SnubCube

/-- `(x, 1, w)` with `x = (w + 1) / (w - 1)`. Wikipedia has `(1, 1/t, t)` here, which is `(t, 1, t²)` divided by `t`. -/
noncomputable def curveBase (w : ℝ) : Fin 3 → ℝ := ![(w + 1) / (w - 1), 1, w]

/-- The point of a permutation σ and signs s: coordinate i is s_i · (x, 1, w)_{σ(i)}. -/
noncomputable def curvePoint (w : ℝ) (ps : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) : ℝ³ :=
  WithLp.toLp 2 fun i => (if ps.2 i then 1 else -1) * curveBase w (ps.1 i)

/-- The solid at `w`. -/
noncomputable def curveSolid (w : ℝ) : Finset ℝ³ := wikiIndex.image (curvePoint w)

end SnubCube

end
