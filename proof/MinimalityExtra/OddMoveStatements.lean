module

public import Nopert
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.Normed.Affine.Isometry

/-!
# Centrally symmetric noperts that are not isolated: the statements

Is there a nopert `C` such that all noperts close to `C` are similar to it? Not if `C` is centrally symmetric and has an
*odd move*: a move of the vertices for which opposite faces move in the same direction, and which is not a translation.
Then the differences of the points of the moved solid still form `2 C`, and a solid whose difference body is a nopert is
a nopert (`DifferenceBodyIsRupert`). The proofs are in `OddMove.lean` and `Rhombicosidodecahedron.lean`.
-/

@[expose] public section

namespace MinimalityExtra

open scoped RealInnerProductSpace Pointwise

/-- Arbitrarily close to the solid with the vertices `v i` there are noperts with as many vertices that are not
similar to it (reflections count as similarities). So the solid is not an isolated nopert. -/
def HasNopertsNearby {ι : Type} [Fintype ι] (v : ι → ℝ³) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w : ι → ℝ³, (∀ i, ‖w i - v i‖ < ε) ∧ ConvexIndependent ℝ w ∧
    IsNopert (Finset.univ.image w) ∧
    ¬ ∃ (r : ℝ) (f : ℝ³ →ᵃⁱ[ℝ] ℝ³), Set.range w = (fun x => r • f x) '' Set.range v

/-- An *odd move* of the solid with the vertices `v i`, symmetric about the origin: opposite vertices move by the same
vector `d i`, and a highest vertex, in any direction `n`, is still a highest one after the move. So the pairs of
opposite faces move in the same direction. The move is not a translation. -/
def IsOddMove {ι : Type} (v d : ι → ℝ³) : Prop :=
  (∀ i, ∃ j, v j = -v i ∧ d j = d i) ∧
  (∀ i n, (∀ j, ⟪n, v j⟫ ≤ ⟪n, v i⟫) → ∀ j, ⟪n, v j + d j⟫ ≤ ⟪n, v i + d i⟫) ∧
  ∃ i j, d i ≠ d j

/-- **A nopert with an odd move is not isolated.** -/
def NopertWithOddMoveIsNotIsolated : Prop :=
  ∀ (ι : Type) [Fintype ι] (v d : ι → ℝ³), ConvexIndependent ℝ v → IsNopert (Finset.univ.image v) →
    IsOddMove v d → HasNopertsNearby v

/-- **When there is an odd move.** A solid that is symmetric about the origin has an odd move exactly if it is the
Minkowski sum of two convex polytopes that are not both centrally symmetric (it is enough to ask it of one of them). -/
def OddMoveIffAsymmetricSummand : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → ℝ³), ConvexIndependent ℝ v → (∀ i, ∃ j, v j = -v i) →
    ((∃ d, IsOddMove v d) ↔ ∃ A B : Finset ℝ³,
      convexHull ℝ (Set.range v) = convexHull ℝ (A : Set ℝ³) + convexHull ℝ (B : Set ℝ³) ∧
      ¬ ∃ c : ℝ³, ∀ x ∈ convexHull ℝ (B : Set ℝ³), c - x ∈ convexHull ℝ (B : Set ℝ³))

/-- The rhombicosidodecahedron with edge length 2: the 60 points that arise from `(1, 1, φ³)`, `(φ², φ, 2φ)` and
`(2 + φ, 0, φ²)`, `φ` the golden ratio, by cyclic shifts of the coordinates and all changes of signs. -/
noncomputable def rhombicosidodecahedron : Finset ℝ³ :=
  let φ : ℝ := (1 + √5) / 2
  let generator : Fin 3 → Fin 3 → ℝ := ![![1, 1, φ ^ 3], ![φ ^ 2, φ, 2 * φ], ![2 + φ, 0, φ ^ 2]]
  Finset.univ.image fun p : Fin 3 × (Fin 3 → Bool) × Fin 3 =>
    WithLp.toLp 2 fun i => (if p.2.1 (i + p.2.2) then -1 else 1) * generator p.1 (i + p.2.2)

/-- **If the rhombicosidodecahedron is a nopert, it is not an isolated one.** Then there are noperts with 60 vertices as
close to it as we like that are not similar to it. (That it is a nopert is a hypothesis here.) -/
def RhombicosidodecahedronIsNotIsolated : Prop :=
  ∃ v : Fin 60 → ℝ³, Finset.univ.image v = rhombicosidodecahedron ∧
    (IsNopert rhombicosidodecahedron → HasNopertsNearby v)

end MinimalityExtra

end
