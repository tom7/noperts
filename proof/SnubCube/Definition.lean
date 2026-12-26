module

public import Nopert
public import Pipeline.TribQ

@[expose] public section

/-!
# The snub cube

Wikipedia's definition (Snub cube, Cartesian coordinates): with t ≈ 1.83929
the tribonacci constant (the real root of t³ = t² + t + 1, `tribonacci`), the
24 vertices are the even permutations of (±1, ±1/t, ±t) with an even number
of plus signs, together with the odd permutations with an odd number of plus
signs. `snubCube` is that set, literally: coordinate i of the point for a
permutation σ and signs s is s_i · (1, 1/t, t)_{σ(i)}, kept when σ is even
exactly when the number of plus signs is even. A polyhedron is *a* snub cube
(`IsSnubCube`) when its vertices are the image of these under a similarity: an
orthogonal map (possibly a reflection), a positive scaling and a translation.
Both mirror images are included.
-/

open Noperts Noperts.Pipeline

namespace SnubCube

open scoped Matrix

/-! ### Wikipedia's snub cube -/

/-- (1, 1/t, t). -/
noncomputable def wikiBase : Fin 3 → ℝ := ![1, 1 / tribonacci, tribonacci]

/-- The number of plus signs. -/
def plusCount (s : Fin 3 → Bool) : ℕ := (Finset.univ.filter fun i => s i = true).card

/-- The permutations and signs of Wikipedia's points: σ even exactly when the number of plus
signs is even. -/
def wikiIndex : Finset (Equiv.Perm (Fin 3) × (Fin 3 → Bool)) :=
  Finset.univ.filter fun ps => (Equiv.Perm.sign ps.1 = 1 ↔ Even (plusCount ps.2))

/-- The point of a permutation σ and signs s: coordinate i is s_i · (1, 1/t, t)_{σ(i)}. -/
noncomputable def wikiPoint (ps : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) : ℝ³ :=
  WithLp.toLp 2 fun i => (if ps.2 i then 1 else -1) * wikiBase (ps.1 i)

/-- Wikipedia's snub cube. -/
noncomputable def snubCube : Finset ℝ³ := wikiIndex.image wikiPoint

/-- A snub cube: the image of `snubCube` under a similarity (an orthogonal map, possibly a
reflection, a positive scaling and a translation). -/
def IsSnubCube (V : Finset ℝ³) : Prop :=
  ∃ (c : ℝ³) (s : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ), 0 < s ∧
    M ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
    V = snubCube.image fun x => c + s • M.toEuclideanLin x

/-- Wikipedia's vertices are themselves a snub cube (the identity similarity). -/
theorem isSnubCube_snubCube : IsSnubCube snubCube := by
  refine ⟨0, 1, 1, one_pos, Submonoid.one_mem _, ?_⟩
  ext v
  simp

end SnubCube
