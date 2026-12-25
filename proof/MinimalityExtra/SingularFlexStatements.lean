module

public import MinimalityExtra

/-!
# Isolated noperts: which moves are always possible

A nopert is isolated if all noperts close to it are similar to it. No isolated nopert is known. The statements here
exclude it for solids with a hidden vertex, with a loose framework of critical vertices, or with only one exceptional
infinitesimal rotation. The proofs are in `SingularFlex.lean` and `SingularStretch.lean`.

If solids close to a nopert `v` have passages, the passages tend to a fit of `v`: a pose in which the inner shadow lies in
the outer one and touches it. Either the two copies are turned differently in the limit, or they coincide, and then the
difference of the two poses, divided by its size, tends to a first-order motion that no extreme vertex forbids. So only
these fits and these motions matter.
-/

@[expose] public section

namespace MinimalityExtra

open scoped RealInnerProductSpace

/-- Three-dimensional space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **A free motion at the view `u`.** The velocity field `x ↦ ω × x + τ`, `ω ≠ 0`, moves for each screen direction `m`
some vertex that is extreme in the direction `m` not outward. A solid is rigid to first order (`RigidToFirstOrder`) if and
only if it has no free motion. -/
def IsFreeMotion {n : ℕ} (v : Fin n → ℝ³) (u ω τ : ℝ³) : Prop :=
  u ≠ 0 ∧ ω ≠ 0 ∧ ∀ m : ℝ³, ⟪m, u⟫ = 0 →
    ∃ i, (∀ j, ⟪m, v j⟫ ≤ ⟪m, v i⟫) ∧ ⟪m, cross ω (v i) + τ⟫ ≤ 0

/-- The point `v i` is seen on the boundary of the shadow along `u`, at a corner or inside of a side. -/
def IsOnRim {n : ℕ} (v : Fin n → ℝ³) (u : ℝ³) (i : Fin n) : Prop :=
  ∃ m : ℝ³, m ≠ 0 ∧ ⟪m, u⟫ = 0 ∧ ∀ j, ⟪m, v j⟫ ≤ ⟪m, v i⟫

/-- The inner shadow reaches as far as the outer one in the screen direction `m`. -/
def IsContactDirection {n : ℕ} (v : Fin n → ℝ³) (Ri : Matrix (Fin 3) (Fin 3) ℝ) (o : EuclideanSpace ℝ (Fin 2))
    (Ro : Matrix (Fin 3) (Fin 3) ℝ) (m : EuclideanSpace ℝ (Fin 2)) : Prop :=
  m ≠ 0 ∧ ∃ i, ∀ j, ⟪m, proj_xy (Ro.toEuclideanLin (v j))⟫ ≤ ⟪m, o + proj_xy (Ri.toEuclideanLin (v i))⟫

/-- In the copy turned by `R`, the point `v i` is extreme in a direction in which the two shadows touch. -/
def IsOnContact {n : ℕ} (v : Fin n → ℝ³) (Ri : Matrix (Fin 3) (Fin 3) ℝ) (o : EuclideanSpace ℝ (Fin 2))
    (Ro R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin n) : Prop :=
  ∃ m, IsContactDirection v Ri o Ro m ∧
    ∀ j, ⟪m, proj_xy (R.toEuclideanLin (v j))⟫ ≤ ⟪m, proj_xy (R.toEuclideanLin (v i))⟫

/-- **Critical pairs.** Two vertices form a critical pair if both are seen on the boundary of the shadow at a view with a
free motion, or if both are extreme at contacts of one fit whose two copies are turned differently, in the same copy
(both in the inner one, or both in the outer one). -/
def IsCriticalPair {n : ℕ} (v : Fin n → ℝ³) (i j : Fin n) : Prop :=
  (∃ u ω τ, IsFreeMotion v u ω τ ∧ IsOnRim v u i ∧ IsOnRim v u j) ∨
  ∃ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ o,
    ShadowFits v Ri o Ro ∧ Ri ≠ Ro ∧
      ((IsOnContact v Ri o Ro Ri i ∧ IsOnContact v Ri o Ro Ri j) ∨
        (IsOnContact v Ri o Ro Ro i ∧ IsOnContact v Ri o Ro Ro j))

/-- **Only the lengths of the critical pairs matter.** If the points `v` span a nopert, all families `w` close to `v` with
the same distances between the points of each critical pair are noperts.

Why: if such solids `w` had passages, these would tend to a fit of `v`. The vertices that matter at the contacts form
critical pairs. So these vertices of `w` lie as those of `v`, up to a small rigid motion for each copy, and the same
passage, corrected by these motions, would be a passage of `v`.

A solid with a rotation symmetry has fits whose copies are turned differently, and these make almost all pairs critical. So
the theorem is of use mainly for solids without symmetry. If `v` satisfies the hypotheses of `RigidNopertIsRobust`, there are
no critical pairs, and the theorem says that `v` is robust. -/
def CriticalLengthsKeepNopert : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), SpansNopert v →
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, dist (w i) (v i) < ε) →
      (∀ i j, IsCriticalPair v i j → dist (w i) (w j) = dist (v i) (v j)) → SpansNopert w

/-- **The framework of the critical pairs of an isolated nopert is rigid.** Suppose that arbitrarily close to `v` there are
points `w` with the same distances in all critical pairs, such that one distance of two different points is the same and
some other distance is not. Then `v` is not an isolated nopert. (The one distance excludes a change of scale.) -/
def FlexibleNopertIsNotIsolated : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³),
    (∀ ε : ℝ, 0 < ε → ∃ w : Fin n → ℝ³, (∀ i, dist (w i) (v i) < ε) ∧
      (∀ i j, IsCriticalPair v i j → dist (w i) (w j) = dist (v i) (v j)) ∧
      (∃ i j, v i ≠ v j ∧ dist (w i) (w j) = dist (v i) (v j)) ∧
      ∃ i j, dist (w i) (w j) ≠ dist (v i) (v j)) →
    ¬ IsIsolatedNopert v

/-- **The graph of an isolated nopert is 3-connected.** Join the vertices of a solid by an edge if they form a critical
pair. If at most two vertices `S` separate the graph (a nonempty set `A` of vertices has no edge to the rest, which is not
empty either), the solid is not an isolated nopert.

Why: turn `A` a little about a line through the vertices `S`. -/
def SeparatedNopertIsNotIsolated : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³), ConvexIndependent ℝ v → ∀ S A : Finset (Fin n), S.card ≤ 2 → Disjoint S A →
    A.Nonempty → (∃ j, j ∉ S ∧ j ∉ A) → (∀ i ∈ A, ∀ j, j ∉ S → j ∉ A → ¬ IsCriticalPair v i j) →
    ¬ IsIsolatedNopert v

/-- **A hidden vertex can move.** Let `v` be a solid such that a shadow fits into a shadow, even with contact, only if the
two copies have the same orientation. Suppose that the vertex `v h` is seen strictly inside of the shadow at every view
with a free motion. Then the solid stays a nopert if `v h` moves a little, in any direction, and all other vertices stay.
So it is not isolated.

`RigidNopertIsRobust` is the case without free motions. A solid with 8 vertices satisfies its hypotheses, given a checked
table. -/
def HiddenVertexCanMove : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (h : Fin n), (interior (convexHull ℝ (Set.range v))).Nonempty →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → Ri = Ro) →
    (∀ u ω τ, IsFreeMotion v u ω τ → ¬ IsOnRim v u h) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ³, dist x (v h) < ε → SpansNopert (Function.update v h x)) ∧ ¬ IsIsolatedNopert v

/-- **A stretching that keeps a nopert.** Let `B` be a symmetric matrix that is not a multiple of the identity. Suppose
that `B` is larger on the inner screen plane than on the outer one, by the same positive amount in all directions, at each
fit whose copies are turned differently; and that at each free motion `(u, ω, τ)` the derivative of the form `B` along the
rotation is in the same way a positive multiple of the identity on the plane orthogonal to `u`. The amount can depend on
the fit or motion. Then the solid stretched by `1 + t B` is a nopert for all small `t > 0`, and it is not similar to `v`,
in any order of the points.

Why: a passage of the stretched solid, seen in the old metric, is a passage of the old solid whose inner shadow is
enlarged a little in all directions. The gain is as small as `t` times the angle between the two copies, and all errors
are smaller. -/
def StretchedNopertIsNopert : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (B : Matrix (Fin 3) (Fin 3) ℝ), SpansNopert v → B.IsSymm →
    (∀ c : ℝ, B ≠ c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → Ri ≠ Ro → ∃ c : ℝ, 0 < c ∧ ∀ m : ℝ³, m 2 = 0 →
        ⟪Ri.transpose.toEuclideanLin m, B.toEuclideanLin (Ri.transpose.toEuclideanLin m)⟫ =
          ⟪Ro.transpose.toEuclideanLin m, B.toEuclideanLin (Ro.transpose.toEuclideanLin m)⟫ + c * ‖m‖ ^ 2) →
    (∀ u ω τ, IsFreeMotion v u ω τ → ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ³, ⟪x, u⟫ = 0 →
      ⟪cross ω x, B.toEuclideanLin x⟫ = -(c * ‖x‖ ^ 2)) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, SpansNopert (fun i => v i + t • B.toEuclideanLin (v i)) ∧
      ∀ σ : Equiv.Perm (Fin n), ¬ Similar (fun i => v i + t • B.toEuclideanLin (v i)) (v ∘ σ)

/-- **One exceptional rotation does not isolate a nopert.** Let `v` be a solid such that a shadow fits into a shadow, even
with contact, only if the two copies have the same orientation. Suppose that all free motions have the same view `±u₀` and
the same rotation part `ω₀`, up to a positive factor (or that there is none). If `ω₀` is neither parallel nor orthogonal to
`u₀`, the solid is a nopert that is not isolated.

If `ω₀` is orthogonal to `u₀` (a pure tilt) or parallel to it (a pure turn of the screen), no `B` satisfies the condition
of `StretchedNopertIsNopert`. -/
def OneExceptionalRotationIsNotIsolated : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (u₀ ω₀ : ℝ³), (interior (convexHull ℝ (Set.range v))).Nonempty →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → Ri = Ro) →
    ‖u₀‖ = 1 → ⟪ω₀, u₀⟫ ≠ 0 → cross u₀ ω₀ ≠ 0 →
    (∀ u ω τ, IsFreeMotion v u ω τ → ∃ a c : ℝ, 0 < c ∧ u = a • u₀ ∧ ω = c • ω₀) →
    SpansNopert v ∧ ¬ IsIsolatedNopert v

end MinimalityExtra
