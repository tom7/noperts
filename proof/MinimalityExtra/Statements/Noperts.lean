module

public import MinimalityExtra.Statements.Basics

/-!
# Locally Rupert solids, isolated and robust Noperts

Which solids are Noperts along with all their neighbors, and which have only local or only global passages. Start with
`RigidNopertIsRobust`, `CountablyManyIsolatedNoperts` and `NopertsHaveAtLeastSevenFaces`. Then follow margins, explicit
solids with eight and nine faces, and passages near a symmetry.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace

open Finset

/-- **A symmetric solid is a limit of Rupert solids.** Let the points `v 0, ..., v (n - 1)` span a
solid, and let `g` be an isometry of space that maps each of them to one of them. If `g` is neither
the identity nor a point reflection, then arbitrarily small moves of the points give a Rupert set.
So a Nopert with a rotation, mirror or rotary reflection symmetry is not in the interior of the set of
Noperts with its number of vertices. The method says nothing about point reflections. -/
def SymmetricIsLimitOfRupert : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), (interior (convexHull ℝ (Set.range v))).Nonempty →
    ∀ g : ℝ³ →ᵃⁱ[ℝ] ℝ³, Set.MapsTo g (Set.range v) (Set.range v) → g ≠ AffineIsometry.id →
      (∀ c : ℝ³, ⇑g ≠ AffineEquiv.pointReflection ℝ c) →
      ∀ ε : ℝ, 0 < ε → ∃ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) ∧ IsRupert (Finset.univ.image w)

/-- **A robust Nopert has at most a central symmetry.** If a solid stays a Nopert under all small moves
of its vertices, then every isometry that maps its vertex set to itself is the identity or a point
reflection. -/
def RobustNopertSymmetry : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), (interior (convexHull ℝ (Set.range v))).Nonempty →
    (∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)) →
    ∀ g : ℝ³ →ᵃⁱ[ℝ] ℝ³, Set.MapsTo g (Set.range v) (Set.range v) →
      g = AffineIsometry.id ∨ ∃ c : ℝ³, ⇑g = AffineEquiv.pointReflection ℝ c

/-- **A robust Nopert with an odd number of vertices has no symmetry.** A point reflection pairs the
vertices, so with an odd number of them (for example seven) one vertex would be the center, which is
impossible for points in convex position. -/
def RobustOddNopertHasNoSymmetry : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), Odd n → (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) →
    (interior (convexHull ℝ (Set.range v))).Nonempty →
    (∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)) →
    ∀ g : ℝ³ →ᵃⁱ[ℝ] ℝ³, Set.MapsTo g (Set.range v) (Set.range v) → g = AffineIsometry.id

/-- **A criterion for robust Noperts.** Suppose that the points `v` are rigid to first order at every
view, and that no shadow fits into a shadow, even with contact, except when the two copies have the same
orientation. Then all point families close to `v` are Noperts. Both conditions are pointwise: compactness
gives the uniform bounds.

A solid with 8 vertices and integer coordinates satisfies the hypotheses (`Small8.small8IsRobustNopert`).
`RobustNopertsExist` has solids for every large number of vertices, but gives no explicit one. The hypotheses
exclude every symmetry (`MinimalityExtra.eq_id_of_rigid`). For solids with a central symmetry
see `CentralRigidNopertIsRobust`. -/
def RigidNopertIsRobust : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), RigidToFirstOrder v →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → Ri = Ro) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)

/-- **The vertices of a robust Nopert can be split.** Let `v` satisfy the hypotheses of `RigidNopertIsRobust`,
and let every `v i` be a vertex of the convex hull. Replace each vertex by one or more points: `σ` says which
of the `N` new points belong to which vertex. Then there are positions `w` for the new points, arbitrarily
close to the old vertices, such that `w` and all families close to `w` are Noperts with interior points and
with exactly `N` vertices.

It is not assumed that `v` has interior points, since this follows from rigidity
(`MinimalityExtra.interior_nonempty_of_rigid`). It is not claimed that `w` satisfies the hypotheses again. A
solid with 8 vertices satisfies them (see `RigidNopertIsRobust`). -/
def RigidNopertVerticesCanBeSplit : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), RigidToFirstOrder v →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → Ri = Ro) →
    (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) →
    ∀ (N : ℕ) (σ : Fin N → Fin n), Function.Surjective σ → ∀ δ : ℝ, 0 < δ →
      ∃ w : Fin N → ℝ³, (∀ k, ‖w k - v (σ k)‖ < δ) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin N → ℝ³, (∀ k, ‖x k - w k‖ < ε) →
          (∀ k, x k ∉ convexHull ℝ (x '' {l | l ≠ k})) ∧ IsNopert (Finset.univ.image x)

/-- **One robust Nopert gives robust Noperts with every larger number of vertices.** If `n` points in convex
position satisfy the hypotheses of `RigidNopertIsRobust`, then for every `N ≥ n` there is a solid with `N`
vertices such that all families close to it are Noperts with `N` vertices. Such points are known for `n = 8`,
so there are robust Noperts with every number of vertices from 8 on (`Small8.robustNopertsFrom_eight`). -/
def RigidNopertGivesAllLargerNumbers : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), RigidToFirstOrder v →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → Ri = Ro) →
    (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) →
    ∀ N : ℕ, n ≤ N → ∃ w : Fin N → ℝ³,
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin N → ℝ³, (∀ k, ‖x k - w k‖ < ε) →
        (∀ k, x k ∉ convexHull ℝ (x '' {l | l ≠ k})) ∧ IsNopert (Finset.univ.image x)

/-- **The criterion for centrally symmetric solids.** If `v` is symmetric about the point `c`, each
shadow also fits onto itself after a half-turn about the viewing direction. If this and the same
orientation are the only ways to fit a shadow into a shadow, and `v` is rigid to first order at every
view, then all point families close to `v` are Noperts, whether they are symmetric or not. No solid is
known that satisfies the hypotheses. -/
def CentralRigidNopertIsRobust : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (c : ℝ³), (∀ i, ∃ j, v j = (2 : ℝ) • c - v i) → RigidToFirstOrder v →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → Ri = Ro ∨ Ri = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] * Ro) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)

/-- **Noperts that stay Noperts while they keep their rotations.** A solid with a rotation symmetry is a
limit of Rupert solids (`SymmetricIsLimitOfRupert`), so it is not robust under all small moves. It can be
robust under the moves that keep its rotations. Let `H` be a set of rotations (for example all rotation
symmetries of `v`). Suppose that `v` is rigid to first order at every view, and that a shadow fits into a
shadow, even with contact, only if the inner copy is the outer copy turned by some `h` in `H` first, or,
for a centrally symmetric `v`, this followed by the half-turn about the viewing direction. Then every
point family `w` close to `v` that is symmetric under `H` is a Nopert. The axes of `w` may be shifted: each
`h` need only map the points of `w` to themselves after a translation. No central symmetry of `w` is
required.

`H` need not be finite or a group. If `v` itself is not symmetric under `H`, there is no such `w` close to
`v`. With `H = {1}` this contains `RigidNopertIsRobust` and `CentralRigidNopertIsRobust`. Rigidity excludes
mirror symmetries (`RigidHasNoMirror`). No solid has been proved to satisfy the hypotheses. -/
def RigidNopertIsRobustInClass : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (H : Set (Matrix (Fin 3) (Fin 3) ℝ)), 0 < n → RigidToFirstOrder v →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → ∃ h ∈ H, Ri = Ro * h ∨
        (∃ c : ℝ³, ∀ i, ∃ j, v j = (2 : ℝ) • c - v i) ∧ Ri = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] * Ro * h) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) →
      (∀ h ∈ H, ∃ b : ℝ³, Set.MapsTo (fun x => h.toEuclideanLin x + b) (Set.range w) (Set.range w)) →
      ¬ IsRupert (Finset.univ.image w)

/-- **A mirror symmetry excludes rigidity.** Look along the normal `m` of the mirror plane through `c`.
Each corner of the shadow then lies under two mirror images (or one point of the plane), and a rotation
about an axis in the mirror plane moves them in opposite directions. -/
def RigidHasNoMirror : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (c m : ℝ³), 0 < n → ‖m‖ = 1 →
    (∀ i, ∃ j, v j = v i - (2 * ⟪m, v i - c⟫) • m) → ¬ RigidToFirstOrder v

/-- **Such a Nopert is not isolated.** Suppose that the solid `v` satisfies the hypotheses of
`RigidNopertIsRobustInClass` for a set `H` of rotation symmetries of `v` with a common axis direction `e`.
Then there are Noperts arbitrarily close to `v` that are not similar to `v`: stretch `v` along `e`. -/
def RigidNopertWithAxisIsNotIsolated : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (H : Set (Matrix (Fin 3) (Fin 3) ℝ)) (e : ℝ³), e ≠ 0 →
    (interior (convexHull ℝ (Set.range v))).Nonempty →
    (∀ h ∈ H, h ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ h.toEuclideanLin e = e ∧
      ∃ b : ℝ³, Set.MapsTo (fun x => h.toEuclideanLin x + b) (Set.range v) (Set.range v)) →
    RigidToFirstOrder v →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → ∃ h ∈ H, Ri = Ro * h ∨
        (∃ c : ℝ³, ∀ i, ∃ j, v j = (2 : ℝ) • c - v i) ∧ Ri = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] * Ro * h) →
    ∀ ε : ℝ, 0 < ε → ∃ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) ∧ ¬ IsRupert (Finset.univ.image w) ∧
      ¬ ∃ (r : ℝ) (f : ℝ³ →ᵃⁱ[ℝ] ℝ³), Set.range w = (fun x => r • f x) '' Set.range v

section Margin

/-- The solid `K` has the *margin* `c`: For any two rotations `Ri`, `Ro` and any shift `o` there is a
direction `m` in the screen in which the inner shadow (turned by `Ri`, shifted by `o`) reaches farther than
the outer shadow (turned by `Ro`), by at least `c` times the distance of the two rotations. This distance is
the largest `‖Ri x - Ro x‖` over the unit vectors `x`. The point `p` is one that reaches farthest. For
`c = 0` this says that no shadow is smaller than another in all directions. A margin `c > 0` is a uniform
way of not being Rupert. For a polytope it is enough to look at the vertices. -/
def HasMargin (K : Set ℝ³) (c : ℝ) : Prop :=
  ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ o : EuclideanSpace ℝ (Fin 2), ∃ m : EuclideanSpace ℝ (Fin 2), ‖m‖ = 1 ∧
    ∃ p ∈ K, ∀ q ∈ K, ∀ x : ℝ³, ‖x‖ = 1 →
      c * ‖Ri.toEuclideanLin x - Ro.toEuclideanLin x‖ ≤
        ⟪m, o + proj_xy (Ri.toEuclideanLin p) - proj_xy (Ro.toEuclideanLin q)⟫

/-- **The margin of a nearby solid.** Suppose that in every direction `u` the sets `K` and `P` have farthest
points `x` and `y` with distance at most `δ`. If `K` has the margin `c ≥ δ`, then `P` has the margin
`c - δ`. It is not enough that `K` and `P` are close as sets: `x` and `y` have to be close for the same
`u`. -/
def MarginOfNearbySolid : Prop :=
  ∀ (K P : Set ℝ³) (c δ : ℝ), HasMargin K c → δ ≤ c →
    (∀ u : ℝ³, u ≠ 0 → ∃ x ∈ K, ∃ y ∈ P, (∀ q ∈ K, ⟪u, q⟫ ≤ ⟪u, x⟫) ∧ (∀ q ∈ P, ⟪u, q⟫ ≤ ⟪u, y⟫) ∧
      ‖x - y‖ ≤ δ) →
    HasMargin P (c - δ)

/-- **Inscribed polytopes keep the margin.** Let `K` be a strictly convex body with the margin `c`. For
every `c' < c`, `c' ≥ 0`, and every large number `n` there are `n` points on the boundary of `K`, all of
them vertices of their convex hull, with the margin `c'`. -/
def InscribedPolytopesHaveMargin : Prop :=
  ∀ (K : Set ℝ³) (c c' : ℝ), IsCompact K → StrictConvex ℝ K → HasMargin K c → 0 ≤ c' → c' < c →
    ∃ N : ℕ, ∀ n ≥ N, ∃ v : Fin n → ℝ³, (∀ i, v i ∈ frontier K) ∧
      (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧ HasMargin (Set.range v) c'

/-- **A margin gives the hypotheses of `RigidNopertIsRobust`.** If finitely many points have a margin
`c > 0`, then they are rigid to first order at every view, and a shadow fits into a shadow, even with
contact, only if the two copies have the same orientation. -/
def MarginImpliesRigid : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (c : ℝ), 0 < c → HasMargin (Set.range v) c →
    RigidToFirstOrder v ∧
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → Ri = Ro

/-- **Robust Noperts from a body with a margin.** Suppose that some strictly convex body `K` has a margin
`c > 0`. Then for every large number `n` there is a robust Nopert with `n` vertices: a solid, inscribed in
`K`, that stays a Nopert under all small moves of its vertices. The existence of such a body `K` is a
hypothesis here; see `BodyWithMarginExists`. -/
def RobustNopertsFromMargin : Prop :=
  ∀ (K : Set ℝ³) (c : ℝ), IsCompact K → StrictConvex ℝ K → 0 < c → HasMargin K c →
    ∃ N : ℕ, ∀ n ≥ N, ∃ v : Fin n → ℝ³, (∀ i, v i ∈ frontier K) ∧
      (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧
      (interior (convexHull ℝ (Set.range v))).Nonempty ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)

/-- **A body with a margin exists.** Some strictly convex body has a positive margin. The proof finds a body
of constant width near the ball. It gives no explicit body. -/
def BodyWithMarginExists : Prop :=
  ∃ (K : Set ℝ³) (c : ℝ), IsCompact K ∧ StrictConvex ℝ K ∧ 0 < c ∧ HasMargin K c

end Margin

section LocallyRupert

/-! A solid is locally Rupert (`IsLocallyRupert`, `Rupert/LocallyRupert.lean`) if it has passages arbitrarily
close to the trivial position: For every `ε > 0` the entries of the inner and outer rotations may
be required to differ by less than `ε`, and the offset to be shorter than `ε`. -/

/-- A locally Rupert solid is Rupert. -/
def LocallyRupertIsRupert : Prop :=
  ∀ vs : Finset ℝ³, IsLocallyRupert vs → IsRupert vs

/-- **Near a solid that is not a simplicial solid with seven vertices, every solid is locally Rupert.** Let seven points
span a solid. Suppose that one of the points lies in the hull of the others, or that the solid has a face that is not a
triangle. Then all solids spanned by seven points close to the given ones are locally Rupert. (Points may coincide, so
solids with fewer vertices are included.) -/
def NearNonSimplicialLocallyRupert : Prop :=
  ∀ v : Fin 7 → ℝ³, (interior (convexHull ℝ (Set.range v))).Nonempty →
    (¬ ConvexIndependent ℝ v ∨ ∃ face : Set ℝ³,
      (IsExtreme ℝ (convexHull ℝ (Set.range v)) face ∧ (affineSpan ℝ face).finDim = 2 ∧ Convex ℝ face) ∧
        (face.extremePoints ℝ).ncard ≠ 3) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - v i‖ < ε) → IsLocallyRupert (Finset.univ.image w)

/-- **Rigid solids have no local passages.** Let the points `v` be rigid to first order at every view. Then
`v` is not locally Rupert, and the same is true for all point families close to `v`. (With no points at all,
every pose counts as a passage.) -/
def RigidIsNotLocallyRupert : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), 0 < n → RigidToFirstOrder v →
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsLocallyRupert (Finset.univ.image w)

/-- **Only global passages, from symmetry.** Let the solid `v` be rigid to first order at every view, with a
symmetry `g` that is neither the identity nor a point reflection. Then arbitrarily near `v` there are solids
that are Rupert, but not locally Rupert. -/
def SymmetricRigidHasOnlyGlobalNeighbors : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), (interior (convexHull ℝ (Set.range v))).Nonempty → RigidToFirstOrder v →
    ∀ g : ℝ³ →ᵃⁱ[ℝ] ℝ³, Set.MapsTo g (Set.range v) (Set.range v) → g ≠ AffineIsometry.id →
      (∀ c : ℝ³, ⇑g ≠ AffineEquiv.pointReflection ℝ c) →
      ∀ ε : ℝ, 0 < ε → ∃ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) ∧
        IsRupert (Finset.univ.image w) ∧ ¬ IsLocallyRupert (Finset.univ.image w)

/-- **A rigid solid with seven vertices.** The seven points of `Strict7SeptIsRupert`, a solid near
Septopert Classic without its symmetry, are rigid to first order at every view. -/
def Strict7SeptIsRigid : Prop :=
  RigidToFirstOrder (![!₂[-112/125, 157/500, 311/1000], !₂[157/500, -179/200, 39/125], !₂[63/200, 31/100, -897/1000], !₂[331/500, 47/1000, 11/200], !₂[1/25, 329/500, 29/500], !₂[11/250, 53/1000, 327/500], !₂[-477/1000, -487/1000, -123/250]] : Fin 7 → ℝ³)

/-- **A solid with only global passages.** The solid of `Strict7SeptIsRupert` and all solids near it are
Rupert, but not locally Rupert: They have passages, but none close to the trivial position, where both
copies are turned the same way. Seven is the least number of vertices of such a solid
(`AtMostSixVerticesLocallyRupert`). -/
def Strict7SeptHasOnlyGlobalPassages : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-112/125, 157/500, 311/1000], !₂[157/500, -179/200, 39/125], !₂[63/200, 31/100, -897/1000], !₂[331/500, 47/1000, 11/200], !₂[1/25, 329/500, 29/500], !₂[11/250, 53/1000, 327/500], !₂[-477/1000, -487/1000, -123/250]] : Fin 7 → ℝ³) i‖ < ε) →
    IsRupert (Finset.univ.image w) ∧ ¬ IsLocallyRupert (Finset.univ.image w)

/-- Outer normals of the eight faces of the solid in `EightFacesIsRobustNopert`. -/
noncomputable def eightFaceNopertNormals : Fin 8 → ℝ³ :=
  ![!₂[1059, 1200, 795], !₂[-1234, 1826, -1082], !₂[-1323, -555, -1746], !₂[409, -1547, -585], !₂[-1675, -298, 610],
    !₂[1425, -528, 542], !₂[-534, -262, 1606], !₂[1047, 1438, -931]]

/-- **A robust Nopert with eight faces**, given by its planes. It has 12 vertices `v`, it is not Rupert, and neither is any solid with
vertices close to these (`EightFaces.eightFacesIsRobustNopert`). -/
def EightFacesIsRobustNopert : Prop :=
  ∃ v : Fin 12 → ℝ³, convexHull ℝ (Set.range v) = {x : ℝ³ | ∀ f, ⟪eightFaceNopertNormals f, x⟫ ≤ 1000} ∧
    ¬ IsRupert (Finset.univ.image v) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 12 → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)

/-- **All solids with eight faces close to an explicit one are not Rupert.** Move the eight planes a little, each in any direction. The new
solid has eight faces again, and it is not Rupert (`EightFaces.nopertsWithEightFaces`). -/
def NopertsWithEightFaces : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n : Fin 8 → ℝ³, (∀ f, ‖n f - eightFaceNopertNormals f‖ < ε) →
    let K : Set ℝ³ := {x | ∀ f, ⟪n f, x⟫ ≤ 1000}
    Function.Injective n ∧ (interior K).Nonempty ∧
    (∀ f, ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K, LinearIndependent ℝ ![x, y, z] ∧
      ⟪n f, x⟫ = 1000 ∧ ⟪n f, y⟫ = 1000 ∧ ⟪n f, z⟫ = 1000) ∧
    ∃ vs : Finset ℝ³, convexHull ℝ vs = K ∧ IsNopert vs

/-- Outer normals of the nine faces of the solid in `NineFacesNotLocallyRupert`. -/
noncomputable def nineFaceNormals : Fin 9 → ℝ³ :=
  ![!₂[124, 2009, 908], !₂[1943, 106, -6], !₂[-844, 879, 2019], !₂[1022, 1015, -1591],
    !₂[-704, 1031, -1119], !₂[1575, -1412, 109], !₂[-1479, -273, -1440], !₂[-15, -1543, 1175],
    !₂[-1397, -1431, 275]]

/-- **A solid with nine faces that is not locally Rupert.** The polytope is given by nine planes, with explicit integer
normals (`nineFaceNormals`). It has 14 vertices `v`, and each plane contains three of them that are linearly independent, so it carries a face. The
solid is rigid to first order at every view. So it is not locally Rupert, and neither is any solid whose vertices are close to
the points `v`. This statement is only about passages close to the trivial one. For all passages see
`ExistsNopertWithNineFaces`. -/
def NineFacesNotLocallyRupert : Prop :=
  ∃ v : Fin 14 → ℝ³,
    convexHull ℝ (Set.range v) = {x : ℝ³ | ∀ f, ⟪nineFaceNormals f, x⟫ ≤ 1000} ∧
    (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧
    (∀ f, ∃ i j k, LinearIndependent ℝ ![v i, v j, v k] ∧
      ∀ l ∈ ({i, j, k} : Set (Fin 14)), ⟪nineFaceNormals f, v l⟫ = 1000) ∧
    RigidToFirstOrder v ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 14 → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsLocallyRupert (Finset.univ.image w)

/-- **A solid with nine faces that is not Rupert**, given by half-spaces: The set where nine linear inequalities hold is the convex hull
of finitely many points, it has interior points, and it is not Rupert. No inequality is superfluous: the nine normals are different, and
each of the nine planes contains three linearly independent points of the solid, so it carries a face. So ten is not the least number of
faces of a solid that is not Rupert (`NineFaces.existsNopertWithNineFaces`). -/
def ExistsNopertWithNineFaces : Prop :=
  ∃ n : Fin 9 → ℝ³, let K : Set ℝ³ := {x | ∀ f, ⟪n f, x⟫ ≤ 1}
    Function.Injective n ∧ (interior K).Nonempty ∧
    (∀ f, ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K, LinearIndependent ℝ ![x, y, z] ∧ ⟪n f, x⟫ = 1 ∧ ⟪n f, y⟫ = 1 ∧ ⟪n f, z⟫ = 1) ∧
    ∃ vs : Finset ℝ³, convexHull ℝ vs = K ∧ IsNopert vs

/-- **All solids with nine faces close to an explicit one are not Rupert.** Take the solid of `NineFacesNotLocallyRupert` and move its nine
planes a little, each in any direction. The new solid has nine faces again, and it is not Rupert
(`NineFaces.nopertsWithNineFaces`). -/
def NopertsWithNineFaces : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n : Fin 9 → ℝ³, (∀ f, ‖n f - nineFaceNormals f‖ < ε) →
    let K : Set ℝ³ := {x | ∀ f, ⟪n f, x⟫ ≤ 1000}
    Function.Injective n ∧ (interior K).Nonempty ∧
    (∀ f, ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K, LinearIndependent ℝ ![x, y, z] ∧
      ⟪n f, x⟫ = 1000 ∧ ⟪n f, y⟫ = 1000 ∧ ⟪n f, z⟫ = 1000) ∧
    ∃ vs : Finset ℝ³, convexHull ℝ vs = K ∧ IsNopert vs

/-- Outer normals of the eight faces of the solid in `EightFacesNotLocallyRupert`. -/
noncomputable def eightFaceNormals : Fin 8 → ℝ³ :=
  ![!₂[32, -10, 26], !₂[-7, -39, 15], !₂[-26, -25, 30], !₂[45, 6, -5], !₂[-9, 10, 41],
    !₂[-17, -26, -27], !₂[-20, 31, 3], !₂[-1, 14, -32]]

/-- **A solid with eight faces that is not locally Rupert.** The polytope is given by eight planes, with explicit integer
normals (`eightFaceNormals`). It has 12 vertices `v`, and each plane contains three of them that are linearly independent, so it carries a face. The
solid is rigid to first order at every view. So it is not locally Rupert, and neither is any solid whose vertices are close to
the points `v`. It is not claimed that it has no passages: numerically it has some, far from the trivial one. -/
def EightFacesNotLocallyRupert : Prop :=
  ∃ v : Fin 12 → ℝ³,
    convexHull ℝ (Set.range v) = {x : ℝ³ | ∀ f, ⟪eightFaceNormals f, x⟫ ≤ 20} ∧
    (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧
    (∀ f, ∃ i j k, LinearIndependent ℝ ![v i, v j, v k] ∧
      ∀ l ∈ ({i, j, k} : Set (Fin 12)), ⟪eightFaceNormals f, v l⟫ = 20) ∧
    RigidToFirstOrder v ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 12 → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsLocallyRupert (Finset.univ.image w)

end LocallyRupert

section OnlyLocalPassages

/-! ## Solids with only local passages

The aim is a Rupert solid all of whose passages are close to a trivial pose, where the inner copy lies in the hole
"as it was", up to a symmetry of the solid. Such solids are looked for next to a Nopert `v` with a mirror symmetry:
Change `v` a little, keeping its symmetries, so that it becomes locally Rupert. By compactness its passages
are close to the poses in which a shadow of `v` fits into a closed shadow of `v`. -/

/-- The inner rotation `Ri` differs in every entry by less than `ε` from a *trivial pose* over the outer rotation
`Ro`: First apply a symmetry of the solid `v`, with linear part `g`, then `Ro`. In a trivial pose the two shadows are
equal up to a shift.

Mirror symmetries have to be included. If `g` is a reflection, then `Ro * g` is not a rotation, but the
reflection `diag(1, 1, -1)` in the screen plane does not change the shadow, and `diag(1, 1, -1) * Ro * g` is a rotation.
So these are poses with equal shadows as well. They are in general far from `Ri = Ro`: If the view is at the angle `θ`
to the normal of the mirror, then the two copies differ by a rotation by `2 θ`. Passages next to them cannot be
avoided: If a solid has a mirror symmetry, then a passage near `Ri = Ro` gives another one near the mirror pose, with
the same outer rotation (`PassageSymmetry`). -/
def IsNearSymmetryPose {n : ℕ} (v : Fin n → ℝ³) (ε : ℝ) (Ri Ro : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
    (∃ b : ℝ³, Set.MapsTo (fun x => g.toEuclideanLin x + b) (Set.range v) (Set.range v)) ∧
    ∀ i j, |(Ri - Matrix.diagonal ![1, 1, g.det] * Ro * g) i j| < ε

/-- Every passage of `v` is within `ε` of a trivial pose. (The passages are those of `IsRupert`. If there are none,
this is true.) -/
def HasOnlyPassagesNearSymmetry {n : ℕ} (v : Fin n → ℝ³) (ε : ℝ) : Prop :=
  ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : EuclideanSpace ℝ (Fin 2),
    ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    { o + proj_xy (Ri.toEuclideanLin p) | p ∈ convexHull ℝ ((Finset.univ.image v : Finset ℝ³) : Set ℝ³) } ⊆
      interior { proj_xy (Ro.toEuclideanLin p) | p ∈ convexHull ℝ ((Finset.univ.image v : Finset ℝ³) : Set ℝ³) } →
    IsNearSymmetryPose v ε Ri Ro

/-- Every pose in which a shadow of `v` fits into a closed shadow of `v` is within `ε` of a trivial pose. The
trivial poses are such fits themselves, and so are all passages. -/
def ShadowFitsOnlyNearSymmetry {n : ℕ} (v : Fin n → ℝ³) (ε : ℝ) : Prop :=
  ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ o, ShadowFits v Ri o Ro → IsNearSymmetryPose v ε Ri Ro

/-- Passages are fits, so a bound for all fits is one for all passages. -/
def FitsNearSymmetryBoundPassages : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (ε : ℝ), ShadowFitsOnlyNearSymmetry v ε → HasOnlyPassagesNearSymmetry v ε

/-- **Compactness.** If the shadows of `v` fit into closed shadows of `v` only within `ε` of the trivial poses, then
the same is true, with the same `ε`, for all point families `w` close to `v` that keep the symmetries of `v`. The
symmetries of `w` may have shifted axes: only the linear parts have to be the same. -/
def FitsNearSymmetryIsStable : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (ε : ℝ), ShadowFitsOnlyNearSymmetry v ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < δ) →
      (∀ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
        (∃ b : ℝ³, Set.MapsTo (fun x => g.toEuclideanLin x + b) (Set.range v) (Set.range v)) →
        ∃ b : ℝ³, Set.MapsTo (fun x => g.toEuclideanLin x + b) (Set.range w) (Set.range w)) →
      ShadowFitsOnlyNearSymmetry w ε

/-- The Septopert with integer coordinates, with the vertex `(7, 7, 7)` moved to `(7 + h, 7 + h, 7 + h)`. -/
noncomputable def septopertPulled (h : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4], !₂[-4, -4, 3],
    !₂[7 + h, 7 + h, 7 + h]]

/-- The solid SeptopertM18, with the vertex `(-9/32, -9/32, -9/32)` moved outward along the axis by `h` in each
coordinate. -/
noncomputable def septopertM18Pulled (h : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[-9/16, 9/32, 9/32], !₂[9/32, -9/16, 9/32], !₂[9/32, 9/32, -9/16], !₂[17/32, 3/32, 3/32],
    !₂[3/32, 17/32, 3/32], !₂[3/32, 3/32, 17/32], !₂[-9/32 - h, -9/32 - h, -9/32 - h]]

/-- **Pulling out the right-angled corner of the Septopert.** The three edges at the vertex `(7, 7, 7)` of the
Septopert are perpendicular. If this vertex is pulled out along the axis, by any amount, the angles become
acute and the solid is locally Rupert (`AcuteCornerLocally`). -/
def PulledSeptopertLocally : Prop :=
  ∀ h : ℝ, 0 < h → IsLocallyRupert (Finset.univ.image (septopertPulled h))

/-- The same for the SeptopertM18. (The bound `6` is many times the size of the solid. For `h > 99/16` the
position conditions of the acute corner theorem fail.) -/
def PulledSeptopertM18Locally : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 6 → IsLocallyRupert (Finset.univ.image (septopertM18Pulled h))

/-- **Only local passages, conditional.** Suppose that the shadows of the Septopert fit into its closed shadows only
within `ε` of the trivial poses. Then for all small `h > 0` the pulled Septopert is locally Rupert, and all its passages
are within `ε` of its trivial poses.

The hypothesis is stronger than "the Septopert is a Nopert", which excludes only fits without contact. It holds for
every `ε > 0`: `Septopert.shadowFitsOnlyNearSymmetry`. See `PassagesOfPulledSeptopertShrink`. -/
def PulledSeptopertHasOnlyLocalPassages : Prop :=
  ∀ ε : ℝ, ShadowFitsOnlyNearSymmetry (septopertPulled 0) ε →
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      IsLocallyRupert (Finset.univ.image (septopertPulled h)) ∧
      HasOnlyPassagesNearSymmetry (septopertPulled h) ε

/-- The same for the SeptopertM18. -/
def PulledSeptopertM18HasOnlyLocalPassages : Prop :=
  ∀ ε : ℝ, ShadowFitsOnlyNearSymmetry (septopertM18Pulled 0) ε →
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      IsLocallyRupert (Finset.univ.image (septopertM18Pulled h)) ∧
      HasOnlyPassagesNearSymmetry (septopertM18Pulled h) ε

end OnlyLocalPassages

section FewFaces

/-! ## Solids with few faces -/

/-- **A Nopert has at least seven faces.** If a solid is given by `n` linear inequalities and is not Rupert, then
`n ≥ 7`. (See `SolidsWithAtMostSixFacesLocally`. There are Noperts with eight faces if the hypothesis of
`NopertsWithEightFaces` holds.) -/
def NopertsHaveAtLeastSevenFaces : Prop :=
  ∀ (n : ℕ) (N : Fin n → ℝ³) (c : Fin n → ℝ) (vs : Finset ℝ³),
    convexHull ℝ (vs : Set ℝ³) = {x | ∀ f, ⟪N f, x⟫ ≤ c f} → IsNopert vs → 7 ≤ n

end FewFaces

section IsolatedNoperts

/-! ## Isolated noperts -/

/-- The points `p` span a nopert: their hull has an interior and is not Rupert. -/
def SpansNopert {n : ℕ} (p : Fin n → ℝ³) : Prop :=
  IsNopert (Finset.univ.image p)

/-- The nopert spanned by the points `p` is *isolated* (totally singular): each nopert spanned by `n` points that are
close enough to the points `p` is similar to it, possibly with the points in another order. -/
def IsIsolatedNopert {n : ℕ} (p : Fin n → ℝ³) : Prop :=
  SpansNopert p ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ q : Fin n → ℝ³, SpansNopert q →
    (∀ i, dist (q i) (p i) < ε) → ∃ σ : Equiv.Perm (Fin n), Similar q (p ∘ σ)

/-- **There are at most countably many isolated noperts with `n` vertices, up to similarity.** -/
def CountablyManyIsolatedNoperts : Prop :=
  ∀ n : ℕ, ∃ C : Set (Fin n → ℝ³), C.Countable ∧ (∀ c ∈ C, IsIsolatedNopert c) ∧
    ∀ p, IsIsolatedNopert p → ∃ c ∈ C, Similar p c

/-- **From a nopert that is not isolated, a path of noperts leads away.** All its points after the start are noperts that
are not similar to `p`, in any order of the points. (And conversely.) -/
def NonIsolatedNopertsCanBeDeformed : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ³), SpansNopert p → (¬ IsIsolatedNopert p ↔
    ∃ γ : ℝ → Fin n → ℝ³, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = p ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, SpansNopert (γ t) ∧ ∀ σ : Equiv.Perm (Fin n), ¬ Similar (γ t) (p ∘ σ))

/-- **The two definitions of a totally singular nopert agree.** `p` is isolated (each nopert close to it is similar to it)
if and only if every continuous path of noperts that begins at `p` ends at a nopert similar to `p`. -/
def IsolatedIffNoDeformation : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ³), SpansNopert p → (IsIsolatedNopert p ↔
    ∀ γ : ℝ → Fin n → ℝ³, ContinuousOn γ (Set.Icc 0 1) → γ 0 = p → (∀ t ∈ Set.Icc (0 : ℝ) 1, SpansNopert (γ t)) →
      Similar (γ 1) p)

end IsolatedNoperts

end MinimalityExtra
