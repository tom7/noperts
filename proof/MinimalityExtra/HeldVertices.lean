module

public import MinimalityExtra.ClosingRotations
public import MinimalityExtra.CompactFamily
public import MinimalityExtra.Simplicial.Types
public import Nopert

/-!
# Held vertices of a nopert

Move one vertex `v k` of a nopert a little into the solid, and keep the other vertices. If the new solids are Rupert, however
small the move is, then something holds the vertex in its place. There are two ways.

* A fit holds it: a shadow of the nopert fits into a shadow of the nopert, the two copies are turned differently, and `v k`
  touches the outline of the outer shadow from inside.
* A free motion holds it: the two copies coincide, but the inner one can start to move such that in each direction some extreme
  vertex does not move outward. `v k` is extreme in some direction, and there it does not move inward.

So an extremal nopert has many held vertices. Among the noperts of a type, take one for which two chosen vertices `p`, `q` are
as far apart as possible, compared with the distances of all vertices from `v p`. Each other vertex would make this ratio
larger if it moved towards `v p`. So all of them are held.
-/

@[expose] public section

namespace MinimalityExtra

open scoped RealInnerProductSpace

/-- **A fit holds the vertex `v k` from inside.** A shadow of the solid fits into a shadow of the solid, the two copies are
turned differently, and the point `v k` of the inner copy reaches the outline of the outer shadow, in the screen direction
`m`. -/
def IsHeldByFit {n : ℕ} (v : Fin n → ℝ³) (k : Fin n) : Prop :=
  ∃ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ o,
    ShadowFits v Ri o Ro ∧ Ri ≠ Ro ∧ ∃ m : EuclideanSpace ℝ (Fin 2), m ≠ 0 ∧
      ∀ j, ⟪m, proj_xy (Ro.toEuclideanLin (v j))⟫ ≤ ⟪m, o + proj_xy (Ri.toEuclideanLin (v k))⟫

/-- **A free motion holds the vertex `v k` from inside.** At the view `u` of a free motion `x ↦ ω × x + τ`, the point `v k` is
extreme in a screen direction `m`, and the motion does not move it inward there. If `v k` is a corner of the shadow, it does
not move outward either (`HeldCornerDoesNotMove`). -/
def IsHeldByFreeMotion {n : ℕ} (v : Fin n → ℝ³) (k : Fin n) : Prop :=
  ∃ u ω τ, IsFreeMotion v u ω τ ∧ ∃ m : ℝ³, m ≠ 0 ∧ ⟪m, u⟫ = 0 ∧ (∀ j, ⟪m, v j⟫ ≤ ⟪m, v k⟫) ∧
    0 ≤ ⟪m, cross ω (v k) + τ⟫

/-- **A fit holds the vertex `v k` from outside.** A shadow fits into a shadow, the two copies are turned differently, some
point `v i` of the inner copy reaches the outline of the outer shadow in the direction `m`, and the point `v k` of the outer
copy is extreme there. -/
def IsHeldByFitFromOutside {n : ℕ} (v : Fin n → ℝ³) (k : Fin n) : Prop :=
  ∃ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ o,
    ShadowFits v Ri o Ro ∧ Ri ≠ Ro ∧ ∃ m : EuclideanSpace ℝ (Fin 2), m ≠ 0 ∧
      (∃ i, ∀ j, ⟪m, proj_xy (Ro.toEuclideanLin (v j))⟫ ≤ ⟪m, o + proj_xy (Ri.toEuclideanLin (v i))⟫) ∧
      ∀ j, ⟪m, proj_xy (Ro.toEuclideanLin (v j))⟫ ≤ ⟪m, proj_xy (Ro.toEuclideanLin (v k))⟫

/-- **A free motion holds the vertex `v k` from outside.** At the view of a free motion, `v k` and some point `v i` are both
extreme in a screen direction `m`, and the motion does not move `v i` inward there. (`i = k` is possible.) -/
def IsHeldByFreeMotionFromOutside {n : ℕ} (v : Fin n → ℝ³) (k : Fin n) : Prop :=
  ∃ u ω τ, IsFreeMotion v u ω τ ∧ ∃ m : ℝ³, m ≠ 0 ∧ ⟪m, u⟫ = 0 ∧
    (∃ i, (∀ j, ⟪m, v j⟫ ≤ ⟪m, v i⟫) ∧ 0 ≤ ⟪m, cross ω (v i) + τ⟫) ∧ ∀ j, ⟪m, v j⟫ ≤ ⟪m, v k⟫

/-- **A vertex that cannot move into the solid is held.** Let `v` be a nopert, and suppose that arbitrarily close to `v k` there
are points `y` of the solid such that the solid with `y` in the place of `v k` is Rupert. Then a fit or a free motion holds
`v k`. No position is excluded, and the solid need not be rigid.

Why: passages of the new solids tend to a fit of `v`. The new solid is a part of the old one, but the old one has no passage at
the same pose. So in some direction a point of the inner copy of `v` sticks out. It can only be `v k`, since the other points
belong to the new solid, too. In the limit `v k` touches. If the two copies coincide in the limit, the difference of the poses,
divided by its size, tends to a free motion, and in the limit direction it does not move `v k` inward.

For a solid with a rotation symmetry the conclusion says nothing (`SymmetryHoldsAllVertices`). If `v` satisfies the hypotheses of
`RigidNopertIsRobust`, there are no such points `y`. -/
def VertexIsHeldFromInside : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (k : Fin n), SpansNopert v →
    (∀ ε : ℝ, 0 < ε → ∃ y ∈ convexHull ℝ (Set.range v), dist y (v k) < ε ∧
      IsRupert (Finset.univ.image (Function.update v k y))) →
    IsHeldByFit v k ∨ IsHeldByFreeMotion v k

/-- **A vertex that cannot move out of the solid is held.** The same as `VertexIsHeldFromInside` for moves of `v k` to points `y`
such that `v k` lies in the new solid.

Why: now the old solid is a part of the new one. So where the inner copy of the old solid sticks out of its outer copy, only the
moved vertex of the outer copy reaches farther. -/
def VertexIsHeldFromOutside : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (k : Fin n), SpansNopert v →
    (∀ ε : ℝ, 0 < ε → ∃ y, v k ∈ convexHull ℝ (Set.range (Function.update v k y)) ∧ dist y (v k) < ε ∧
      IsRupert (Finset.univ.image (Function.update v k y))) →
    IsHeldByFitFromOutside v k ∨ IsHeldByFreeMotionFromOutside v k

/-- **A free motion does not move a held corner.** Let `v k` be a corner of the shadow at the view of a free motion. In no
direction in which `v k` is extreme it moves outward. So if a free motion holds `v k` in the direction `m`, the speed in this
direction is exactly `0`.

Why: next to `m` there are directions in which `v k` is alone extreme. There it is the vertex that does not move outward. -/
def HeldCornerDoesNotMove : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (k : Fin n) (u ω τ m : ℝ³), IsFreeMotion v u ω τ → IsCorner v u k → ⟪m, u⟫ = 0 →
    (∀ j, ⟪m, v j⟫ ≤ ⟪m, v k⟫) → ⟪m, cross ω (v k) + τ⟫ ≤ 0

/-- **A rotation symmetry holds all vertices.** If a rotation `S ≠ 1`, followed by a shift, permutes the points, then a fit
holds each point `v k` that is extreme in some direction: the solid and its turned copy have the same shadows. So for symmetric
noperts, such as the Septopert, the conclusion of `VertexIsHeldFromInside` is true for every vertex, whether it can move or
not. -/
def SymmetryHoldsAllVertices : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (S : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ³) (σ : Equiv.Perm (Fin n)),
    S ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ → S ≠ 1 → (∀ i, v (σ i) = S.toEuclideanLin (v i) + c) →
    ∀ (k : Fin n) (m : ℝ³), m ≠ 0 → (∀ j, ⟪m, v j⟫ ≤ ⟪m, v k⟫) → IsHeldByFit v k

/-- **A compact kind of noperts has a member with all but two vertices held.** Let `T` be a property of `n` labelled points that
does not change under small moves, shifts and scaling, and suppose that the noperts with this property, scaled to the diameter
`1`, form a compact set. If there is one with `v p ≠ v q`, then there is one in which each point different from `v p` and `v q`
is held from inside, and `v q` is held from outside.

Why: take a nopert for which `|v p - v q| ^ 2 / ∑ i, |v i - v p| ^ 2` is as large as possible. The ratio grows if another point
moves towards `v p`, or if `v q` moves away from `v p`. So these moves give no noperts, although they keep the property `T`. -/
def CompactKindHasHeldNopert : Prop :=
  ∀ (n : ℕ) [NeZero n] (T : (Fin n → ℝ³) → Prop), IsOpen {v | T v} → IsCompact (nopertsOfDiameterOne n ∩ {v | T v}) →
    (∀ v a (c : ℝ), 0 < c → T v → T fun i => c • (a + v i)) →
    ∀ p q, (∃ v, SpansNopert v ∧ T v ∧ v p ≠ v q) →
      ∃ v, SpansNopert v ∧ T v ∧ v p ≠ v q ∧
        (∀ k, k ≠ q → v k ≠ v p → IsHeldByFit v k ∨ IsHeldByFreeMotion v k) ∧
        (IsHeldByFitFromOutside v q ∨ IsHeldByFreeMotionFromOutside v q)

/-- **The noperts of a simplicial type with seven vertices are compact.** A limit of noperts of the type `30 + t`, scaled to the
diameter `1`, is a nopert of the same type. -/
def SimplicialTypeIsCompact : Prop :=
  ∀ t : Fin 5, IsCompact (nopertsOfDiameterOne 7 ∩ {v | Simplicial.HasType t v})

/-- **An extremal nopert with seven vertices has five held vertices.** If there is a nopert of the simplicial type `30 + t`, then
for any two labels `p`, `q` there is one of the same type in which each of the five other vertices is held from inside, by a fit
or by a free motion, and `v q` is held from outside. It is not known whether there are noperts of the types 30 and 33. There are
none of the types 31 and 32.

Why: `CompactKindHasHeldNopert` and `SimplicialTypeIsCompact`. -/
def SevenVertexTypeHasHeldNopert : Prop :=
  ∀ (t : Fin 5) (p q : Fin 7), p ≠ q → (∃ v, SpansNopert v ∧ Simplicial.HasType t v) →
    ∃ v, SpansNopert v ∧ Simplicial.HasType t v ∧
      (∀ k, k ≠ p → k ≠ q → IsHeldByFit v k ∨ IsHeldByFreeMotion v k) ∧
      (IsHeldByFitFromOutside v q ∨ IsHeldByFreeMotionFromOutside v q)

end MinimalityExtra

open Filter Topology Minimality
open Minimality.Classify (det4_eq)
open scoped RealInnerProductSpace Matrix

namespace Robust.Held

open MinimalityExtra hiding cross

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "cr" => MinimalityExtra.cross

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

variable {n : ℕ}

/-! ## The limit of the passages -/

/-- A point of a hull does not reach farther than all points that span it. -/
theorem exists_ge_of_mem_hull {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : ι → E} {x : E}
    (hx : x ∈ convexHull ℝ (Set.range f)) (m : E) : ∃ i, ⟪m, x⟫ ≤ ⟪m, f i⟫ := by
  by_contra! h
  have h1 : ⟪m, x⟫ < ⟪m, x⟫ := convexHull_min (t := {z | ⟪m, z⟫ < ⟪m, x⟫}) (by rintro _ ⟨i, rfl⟩; exact h i)
    (convex_halfSpace_lt (innerₛₗ ℝ m).isLinear _) hx
  exact lt_irrefl _ h1

/-- The same for the image on the screen. -/
theorem exists_sh_ge {w : Fin n → ℝ³} {x : ℝ³} (hx : x ∈ convexHull ℝ (Set.range w)) (M : M₃) (m : ℝ²) :
    ∃ i, ⟪m, sh M x⟫ ≤ ⟪m, sh M (w i)⟫ := by
  obtain ⟨i, hi⟩ := exists_ge_of_mem_hull hx (Mᵀ.toEuclideanLin !₂[m 0, m 1, 0])
  exact ⟨i, by rwa [inner_lift, inner_lift] at hi⟩

/-- A copy with the same orientation fits only without a shift. -/
theorem offset_eq_zero [Nonempty (Fin n)] {v : Fin n → ℝ³} {R : M₃} {o : ℝ²} (h : ShadowFits v R o R) : o = 0 := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ⟪o, sh R (v i)⟫
  obtain ⟨l, hl⟩ := exists_ge_of_mem_hull (h i) o
  have h1 : ⟪o, o + sh R (v i)⟫ ≤ ⟪o, sh R (v l)⟫ := hl
  rw [inner_add_right] at h1
  have h2 : ⟪o, o⟫ ≤ 0 := by linarith [hi l]
  exact inner_self_eq_zero.1 (le_antisymm h2 real_inner_self_nonneg)

/-- **The limit of passages of solids `w j` that tend to `v`**, if at the same poses the point `v i` of the inner copy of `v`
sticks out of the outer copy, in the directions `m j`, and a point close to `v p` is at least as far out as the outer copy. -/
theorem limit_of_passages [Nonempty (Fin n)] {v : Fin n → ℝ³} {w : ℕ → Fin n → ℝ³}
    (lw : ∀ i, Tendsto (fun j => w j i) atTop (𝓝 (v i)))
    {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} (hRi : ∀ j, Ri j ∈ SO3) (hRo : ∀ j, Ro j ∈ SO3)
    (hp : ∀ j, Pass (w j) (Ri j) (o j) (Ro j)) {m : ℕ → ℝ²} (hm : ∀ j, ‖m j‖ = 1) {i p : Fin n} {y : ℕ → ℝ³}
    (ly : Tendsto y atTop (𝓝 (v p)))
    (h1 : ∀ j l, ⟪m j, sh (Ro j) (v l)⟫ ≤ ⟪m j, o j + sh (Ri j) (v i)⟫)
    (h2 : ∀ j l, ⟪m j, sh (Ro j) (v l)⟫ ≤ ⟪m j, sh (Ro j) (y j)⟫) :
    (∃ A ∈ SO3, ∃ R ∈ SO3, ∃ o₀, ShadowFits v A o₀ R ∧ A ≠ R ∧ ∃ m₀ : ℝ², m₀ ≠ 0 ∧
      (∀ l, ⟪m₀, sh R (v l)⟫ ≤ ⟪m₀, o₀ + sh A (v i)⟫) ∧ ∀ l, ⟪m₀, sh R (v l)⟫ ≤ ⟪m₀, sh R (v p)⟫) ∨
    ∃ u ω τ, IsFreeMotion v u ω τ ∧ ∃ m₀ : ℝ³, m₀ ≠ 0 ∧ ⟪m₀, u⟫ = 0 ∧
      ((∀ l, ⟪m₀, v l⟫ ≤ ⟪m₀, v i⟫) ∧ 0 ≤ ⟪m₀, cr ω (v i) + τ⟫) ∧ ∀ l, ⟪m₀, v l⟫ ≤ ⟪m₀, v p⟫ := by
  obtain ⟨φ, hφ, A, hA, R, hR, o₀, lA, lR, lo, hfit⟩ := exists_limit_pose lw hRi hRo hp
  obtain ⟨m₀, hm₀, ψ, hψ, lm⟩ := (isCompact_sphere (0 : ℝ²) 1).tendsto_subseq (x := fun j => m (φ j)) (fun j => by simp [hm])
  have hm0 : m₀ ≠ 0 := by rintro rfl; simp at hm₀
  have tφ := hφ.tendsto_atTop
  have tψ := hψ.tendsto_atTop
  have LA := lA.comp tψ
  have LR := lR.comp tψ
  have Lo := lo.comp tψ
  have Ly := ly.comp (tφ.comp tψ)
  have c1 : ∀ l, ⟪m₀, sh R (v l)⟫ ≤ ⟪m₀, o₀ + sh A (v i)⟫ := fun l =>
    le_of_tendsto_of_tendsto' (lm.inner (tendsto_sh LR tendsto_const_nhds))
      (lm.inner (Lo.add (tendsto_sh LA tendsto_const_nhds))) fun j => h1 (φ (ψ j)) l
  have c2 : ∀ l, ⟪m₀, sh R (v l)⟫ ≤ ⟪m₀, sh R (v p)⟫ := fun l =>
    le_of_tendsto_of_tendsto' (lm.inner (tendsto_sh LR tendsto_const_nhds)) (lm.inner (tendsto_sh LR Ly))
      fun j => h2 (φ (ψ j)) l
  by_cases hAR : A = R
  · right
    subst hAR
    have ho : o₀ = 0 := offset_eq_zero hfit
    obtain ⟨χ, hχ, s, E, E₀, ω, τ, hs, lE, hE, hE₀, -, ⟨r, lr, hτ⟩, hfree⟩ :=
      exists_free_motion_offset (w := fun j => w (φ (ψ j))) (Ri := fun j => Ri (φ (ψ j))) (Ro := fun j => Ro (φ (ψ j)))
        (o := fun j => o (φ (ψ j))) hR (fun l => (lw l).comp (tφ.comp tψ)) (fun _ => hRi _) (fun _ => hRo _) LA LR
        fun _ => hp _
    have tχ := hχ.tendsto_atTop
    have c3 : 0 ≤ ⟪m₀, r + sh E₀ (v i)⟫ := by
      refine ge_of_tendsto' ((lm.comp tχ).inner (𝕜 := ℝ) (lr.add (tendsto_sh lE (tendsto_const_nhds (x := v i))))) fun j => ?_
      have h3 := h1 (φ (ψ (χ j))) i
      have e : sh (Ri (φ (ψ (χ j)))) (v i) = sh (Ro (φ (ψ (χ j)))) (v i) + s j • sh (E j) (v i) := by
        rw [hE j]; ext l; fin_cases l <;> simp [sh_eq] <;> ring
      rw [e, inner_add_right, inner_add_right, inner_smul_right] at h3
      refine nonneg_of_mul_nonneg_right (a := s j) ?_ (hs j)
      simp only [Function.comp_apply]
      rw [inner_add_right, inner_smul_right, mul_add, ← mul_assoc, mul_inv_cancel₀ (hs j).ne', one_mul]
      linarith
    refine ⟨viewOf A, ω, τ, hfree, Aᵀ.toEuclideanLin !₂[m₀ 0, m₀ 1, 0], lift_ne_zero hR hm0, lift_orthogonal hR m₀,
      ⟨fun l => ?_, ?_⟩, fun l => ?_⟩
    · have := c1 l
      rwa [ho, zero_add, ← inner_lift, ← inner_lift] at this
    · have e1 : sh A (cr ω (v i)) = sh E₀ (v i) := by rw [sh, sh, hE₀]
      have e2 : sh A τ = r := by
        rw [hτ, sh, ← MinimalityExtra.tel_mul, mul_transpose_self_of_mem hR]
        ext l; fin_cases l <;> simp [proj_xy]
      rw [inner_lift, sh_add_right, e1, e2, add_comm]
      exact c3
    · have := c2 l
      rwa [← inner_lift, ← inner_lift] at this
  · exact Or.inl ⟨A, hA, R, hR, o₀, hfit, hAR, m₀, hm0, c1, c2⟩

/-- The solids with one moved vertex, their passages, and the directions in which the old solid has no passage. -/
theorem exists_moves {v : Fin n → ℝ³} {k : Fin n} (hv : SpansNopert v) {P : ℝ³ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, P y ∧ dist y (v k) < ε ∧ IsRupert (Finset.univ.image (Function.update v k y))) :
    ∃ (y : ℕ → ℝ³) (Ri Ro : ℕ → M₃) (o m : ℕ → ℝ²) (i : ℕ → Fin n), (∀ j, P (y j)) ∧ Tendsto y atTop (𝓝 (v k)) ∧
      (∀ j, Ri j ∈ SO3) ∧ (∀ j, Ro j ∈ SO3) ∧ (∀ j, Pass (Function.update v k (y j)) (Ri j) (o j) (Ro j)) ∧
      (∀ j, ‖m j‖ = 1) ∧ ∀ j l, ⟪m j, sh (Ro j) (v l)⟫ ≤ ⟪m j, o j + sh (Ri j) (v (i j))⟫ := by
  choose y hP hy hR using fun j : ℕ => h (1 / ((j : ℝ) + 1)) (by positivity)
  choose Ri hRi Ro hRo o hp using fun j => exists_pass_of_isRupert (hR j)
  have bad : ∀ j, ∃ m : ℝ², ‖m‖ = 1 ∧ ∃ i, ∀ l, ⟪m, sh (Ro j) (v l)⟫ ≤ ⟪m, o j + sh (Ri j) (v i)⟫ := fun j => by
    obtain ⟨m, hm, i, hi⟩ := exists_bad_direction hv (hRi j) (hRo j) (one_mem _) (one_mem _) (o j)
    exact ⟨m, hm, i, fun l => by simpa using hi l⟩
  choose m hm i hi using bad
  exact ⟨y, Ri, Ro, o, m, i, hP, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun j => (hy j).le)
    tendsto_one_div_add_atTop_nhds_zero_nat), hRi, hRo, hp, hm, hi⟩

theorem tendsto_update {v : Fin n → ℝ³} {k : Fin n} {y : ℕ → ℝ³} (ly : Tendsto y atTop (𝓝 (v k))) (i : Fin n) :
    Tendsto (fun j => Function.update v k (y j) i) atTop (𝓝 (v i)) := by
  by_cases h : i = k
  · subst h; simpa using ly
  · simp [Function.update_of_ne h]

theorem ne_zero_of_norm_one {m : ℝ²} (h : ‖m‖ = 1) : m ≠ 0 := by rintro rfl; simp at h

theorem _root_.MinimalityExtra.vertexIsHeldFromInside : VertexIsHeldFromInside := by
  intro n v k hv h
  have := nonempty_of_spans hv.interior_nonempty
  obtain ⟨y, Ri, Ro, o, m, i, hy, ly, hRi, hRo, hp, hm, hi⟩ := exists_moves hv (P := (· ∈ convexHull ℝ (Set.range v)))
    fun ε hε => by obtain ⟨y, h1, h2, h3⟩ := h ε hε; exact ⟨y, h1, h2, h3⟩
  -- only the moved vertex can stick out
  have hik : ∀ j, i j = k := fun j => by
    by_contra hne
    obtain ⟨l, hl⟩ := hp j (m j) (ne_zero_of_norm_one (hm j)) (i j)
    rw [Function.update_of_ne hne] at hl
    have hmem : Function.update v k (y j) l ∈ convexHull ℝ (Set.range v) := by
      by_cases hlk : l = k
      · subst hlk; simpa using hy j
      · rw [Function.update_of_ne hlk]; exact subset_convexHull ℝ _ ⟨l, rfl⟩
    obtain ⟨l', hl'⟩ := exists_sh_ge hmem (Ro j) (m j)
    exact absurd (hl.trans_le hl') (not_lt.2 (hi j l'))
  choose l hl using fun j => Finite.exists_max fun l => ⟪m j, sh (Ro j) (v l)⟫
  obtain ⟨p, φ, hφ, hpφ⟩ := exists_const_subseq l
  have tφ := hφ.tendsto_atTop
  rcases limit_of_passages (v := v) (i := k) (p := p) (y := fun _ => v p) (fun a => (tendsto_update ly a).comp tφ)
    (fun j => hRi (φ j)) (fun j => hRo (φ j)) (fun j => hp (φ j)) (fun j => hm (φ j)) tendsto_const_nhds
    (fun j a => by have := hi (φ j) a; rwa [hik] at this) (fun j a => by have := hl (φ j) a; rwa [hpφ] at this) with
    ⟨A, hA, R, hR, o₀, hfit, hne, m₀, hm₀, c, -⟩ | ⟨u, ω, τ, hf, m₀, hm₀, hu, ⟨c1, c2⟩, -⟩
  · exact Or.inl ⟨A, hA, R, hR, o₀, hfit, hne, m₀, hm₀, c⟩
  · exact Or.inr ⟨u, ω, τ, hf, m₀, hm₀, hu, c1, c2⟩

theorem _root_.MinimalityExtra.vertexIsHeldFromOutside : VertexIsHeldFromOutside := by
  intro n v k hv h
  have := nonempty_of_spans hv.interior_nonempty
  obtain ⟨y, Ri, Ro, o, m, i, hy, ly, hRi, hRo, hp, hm, hi⟩ :=
    exists_moves hv (P := fun y => v k ∈ convexHull ℝ (Set.range (Function.update v k y))) h
  -- only the moved vertex of the outer copy is farther out
  have far : ∀ j a, ⟪m j, sh (Ro j) (v a)⟫ ≤ ⟪m j, sh (Ro j) (y j)⟫ := fun j => by
    have hmem : v (i j) ∈ convexHull ℝ (Set.range (Function.update v k (y j))) := by
      by_cases hik : i j = k
      · rw [hik]; exact hy j
      · exact subset_convexHull ℝ _ ⟨i j, Function.update_of_ne hik _ _⟩
    obtain ⟨b, hb⟩ := exists_sh_ge hmem (Ri j) (m j)
    obtain ⟨l, hl⟩ := hp j (m j) (ne_zero_of_norm_one (hm j)) b
    rw [inner_add_right] at hl
    have key : ∀ a, ⟪m j, sh (Ro j) (v a)⟫ < ⟪m j, sh (Ro j) (Function.update v k (y j) l)⟫ := fun a => by
      have := hi j a
      rw [inner_add_right] at this
      linarith
    have hlk : l = k := by
      by_contra hne
      have := key l
      rw [Function.update_of_ne hne] at this
      exact lt_irrefl _ this
    subst hlk
    intro a
    simpa using (key a).le
  obtain ⟨i₀, φ, hφ, hiφ⟩ := exists_const_subseq i
  have tφ := hφ.tendsto_atTop
  rcases limit_of_passages (v := v) (i := i₀) (p := k) (y := fun j => y (φ j)) (fun a => (tendsto_update ly a).comp tφ)
    (fun j => hRi (φ j)) (fun j => hRo (φ j)) (fun j => hp (φ j)) (fun j => hm (φ j)) (ly.comp tφ)
    (fun j a => by have := hi (φ j) a; rwa [hiφ] at this) (fun j a => far (φ j) a) with
    ⟨A, hA, R, hR, o₀, hfit, hne, m₀, hm₀, c, c'⟩ | ⟨u, ω, τ, hf, m₀, hm₀, hu, c, c'⟩
  · exact Or.inl ⟨A, hA, R, hR, o₀, hfit, hne, m₀, hm₀, ⟨i₀, c⟩, c'⟩
  · exact Or.inr ⟨u, ω, τ, hf, m₀, hm₀, hu, ⟨i₀, c⟩, c'⟩

theorem _root_.MinimalityExtra.heldCornerDoesNotMove : HeldCornerDoesNotMove := by
  rintro n v k u ω τ m ⟨-, -, hf⟩ ⟨m', hm'u, hm'⟩ hmu hm
  have key : ∀ ε : ℝ, 0 < ε → ⟪m, cr ω (v k) + τ⟫ + ε * ⟪m', cr ω (v k) + τ⟫ ≤ 0 := fun ε hε => by
    obtain ⟨i, hi, hr⟩ := hf (m + ε • m') (by rw [inner_add_left, real_inner_smul_left, hmu, hm'u]; ring)
    have hik : i = k := by
      by_contra hne
      have h1 := hi k
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
      linarith only [h1, hm i, mul_pos hε (sub_pos.2 (hm' i hne))]
    subst hik
    rwa [inner_add_left, real_inner_smul_left] at hr
  have l : Tendsto (fun ε : ℝ => ⟪m, cr ω (v k) + τ⟫ + ε * ⟪m', cr ω (v k) + τ⟫) (𝓝[>] 0) (𝓝 ⟪m, cr ω (v k) + τ⟫) := by
    have c : Continuous fun ε : ℝ => ⟪m, cr ω (v k) + τ⟫ + ε * ⟪m', cr ω (v k) + τ⟫ := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  exact le_of_tendsto l (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)

theorem _root_.MinimalityExtra.symmetryHoldsAllVertices : SymmetryHoldsAllVertices := by
  intro n v S c σ hS hS1 hσ k m hm hk
  -- the direction in which the image of `v k` is extreme
  obtain ⟨m', hm'⟩ : ∃ m', m' = S.toEuclideanLin m := ⟨_, rfl⟩
  have hin : ∀ x, ⟪m', S.toEuclideanLin x⟫ = ⟪m, x⟫ := fun x => by
    rw [hm', ← inner_transpose, ← MinimalityExtra.tel_mul, transpose_mul_self_of_mem hS]; simp
  have hm'0 : m' ≠ 0 := by
    rintro h0
    have := hin m
    rw [h0, inner_zero_left] at this
    exact hm (inner_self_eq_zero.1 this.symm)
  obtain ⟨u, hu0, hu⟩ := exists_orthogonal hm'0
  obtain ⟨R, hR, r, -, h⟩ := exists_rotation_to_ez u hu0
  have hur : u = r • viewOf R := by
    have h1 : Rᵀ.toEuclideanLin (R.toEuclideanLin u) = u := by
      rw [← MinimalityExtra.tel_mul, transpose_mul_self_of_mem hR]; simp
    rw [← h1, h, map_smul]; rfl
  have hr : r ≠ 0 := by rintro rfl; exact hu0 (by rw [hur, zero_smul])
  have hv : ⟪m', viewOf R⟫ = 0 := by
    rw [hur, inner_smul_right] at hu
    exact (mul_eq_zero.1 hu).resolve_left hr
  obtain ⟨a, ha, ha'⟩ := exists_screen hR hv
  have e : ∀ i, sh R c + sh (R * S) (v i) = sh R (v (σ i)) := fun i => by
    rw [hσ, sh_add_right, ← sh_mul, add_comm]
  refine ⟨R * S, mul_mem hR hS, R, hR, sh R c, fun i => ?_, fun h => hS1 ?_, a, ?_, fun j => ?_⟩
  · exact subset_convexHull ℝ _ ⟨σ i, (e i).symm⟩
  · have := congrArg (Rᵀ * ·) h
    simpa [← Matrix.mul_assoc, transpose_mul_self_of_mem hR] using this
  · rintro rfl
    apply hm'0
    rw [ha']
    have : (!₂[(0 : ℝ²) 0, (0 : ℝ²) 1, 0] : ℝ³) = 0 := by ext i; fin_cases i <;> simp
    rw [this, map_zero]
  · change ⟪a, sh R (v j)⟫ ≤ ⟪a, sh R c + sh (R * S) (v k)⟫
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [e, ha, ha, hσ, hσ, inner_add_right, inner_add_right, hin, hin]
    linarith [hk i]

/-! ## The extremal nopert -/

/-- The square of the distance of two points, compared with the distances of all points from the first one. -/
noncomputable def spread (p q : Fin n) (v : Fin n → ℝ³) : ℝ := ‖v q - v p‖ ^ 2 / ∑ i, ‖v i - v p‖ ^ 2

theorem spread_similar (p q : Fin n) (v : Fin n → ℝ³) (a : ℝ³) {c : ℝ} (hc : 0 < c) :
    spread p q (fun i => c • (a + v i)) = spread p q v := by
  have h : ∀ i j, ‖c • (a + v i) - c • (a + v j)‖ ^ 2 = c ^ 2 * ‖v i - v j‖ ^ 2 := fun i j => by
    rw [← smul_sub, add_sub_add_left_eq_sub, norm_smul, mul_pow, Real.norm_of_nonneg hc.le]
  simp only [spread, h, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (by positivity)

theorem sum_pos_of_ne {p q : Fin n} {v : Fin n → ℝ³} (h : v p ≠ v q) : 0 < ∑ i, ‖v i - v p‖ ^ 2 :=
  Finset.sum_pos' (fun _ _ => by positivity) ⟨q, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (sub_ne_zero.2 h.symm)) 2⟩

theorem spread_pos {p q : Fin n} {v : Fin n → ℝ³} (h : v p ≠ v q) : 0 < spread p q v :=
  div_pos (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 h.symm)) 2) (sum_pos_of_ne h)

theorem ne_of_spread_pos {p q : Fin n} {v : Fin n → ℝ³} (h : 0 < spread p q v) : v p ≠ v q := by
  intro h0
  rw [spread, h0] at h
  simp at h

theorem continuousOn_spread [NeZero n] (p q : Fin n) : ContinuousOn (spread p q) (nopertsOfDiameterOne n) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv h0 => ?_
  have h1 : ∀ i, v i = v p := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h0 i (Finset.mem_univ i)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  obtain ⟨i, j, hij⟩ := CompactFamily.exists_dist_eq_diam v
  rw [h1 i, h1 j, dist_self, hv.2.1] at hij
  exact zero_ne_one hij

/-- The ratio grows if another point moves towards `v p`. -/
theorem spread_lt_inward {p q k : Fin n} {v : Fin n → ℝ³} (hpq : v p ≠ v q) (hkp : v k ≠ v p) (hkq : k ≠ q) {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) : spread p q v < spread p q (Function.update v k (v k + s • (v p - v k))) := by
  have hp : p ≠ k := fun h => hkp (by rw [h])
  have hk : ‖v k + s • (v p - v k) - v p‖ ^ 2 < ‖v k - v p‖ ^ 2 := by
    have e : v k + s • (v p - v k) - v p = (1 - s) • (v k - v p) := by module
    have h0 : 0 < ‖v k - v p‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hkp)) 2
    rw [e, norm_smul, mul_pow, Real.norm_of_nonneg (by linarith)]
    have : (1 - s) ^ 2 < 1 := by nlinarith only [hs, hs1]
    nlinarith only [h0, this]
  have hpq' : Function.update v k (v k + s • (v p - v k)) p ≠ Function.update v k (v k + s • (v p - v k)) q := by
    rwa [Function.update_of_ne hp, Function.update_of_ne hkq.symm]
  have hpos := sum_pos_of_ne hpq'
  unfold spread
  rw [Function.update_of_ne hp, Function.update_of_ne hkq.symm] at *
  refine div_lt_div_of_pos_left (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)) 2) hpos ?_
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k, Finset.mem_univ _, by simpa using hk⟩
  by_cases hi : i = k
  · subst hi; simpa using hk.le
  · rw [Function.update_of_ne hi]

/-- The points of a solid are not only two points. -/
theorem exists_third {v : Fin n → ℝ³} (hs : (interior (convexHull ℝ (Set.range v))).Nonempty) {p q : Fin n} (hpq : v p ≠ v q) :
    ∃ i, v i ≠ v p ∧ v i ≠ v q := by
  by_contra! h
  obtain ⟨f, hf, hf'⟩ := exists_orthogonal (sub_ne_zero.2 hpq)
  refine hf (eq_zero_of_inner_const hs (c := ⟪f, v p⟫) fun i => ?_)
  by_cases hi : v i = v p
  · rw [hi]
  · rw [h i hi]
    rw [real_inner_comm, inner_sub_right] at hf'
    linarith

/-- The ratio grows if `v q` moves away from `v p`. -/
theorem spread_lt_outward {p q : Fin n} {v : Fin n → ℝ³} (hs : (interior (convexHull ℝ (Set.range v))).Nonempty)
    (hpq : v p ≠ v q) {s : ℝ} (h0 : 0 < s) :
    spread p q v < spread p q (Function.update v q (v q + s • (v q - v p))) := by
  have hp : p ≠ q := fun h => hpq (by rw [h])
  obtain ⟨a, ha⟩ : ∃ a, a = ‖v q - v p‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ i, ‖v i - v p‖ ^ 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)) 2
  have hq : ‖v q + s • (v q - v p) - v p‖ ^ 2 = (1 + s) ^ 2 * a := by
    have e : v q + s • (v q - v p) - v p = (1 + s) • (v q - v p) := by module
    rw [e, norm_smul, mul_pow, Real.norm_of_nonneg (by linarith), ha]
  have hsum : ∑ i, ‖Function.update v q (v q + s • (v q - v p)) i - v p‖ ^ 2 = D + ((1 + s) ^ 2 - 1) * a := by
    have : ∀ i, ‖Function.update v q (v q + s • (v q - v p)) i - v p‖ ^ 2 =
        ‖v i - v p‖ ^ 2 + if i = q then ((1 + s) ^ 2 - 1) * a else 0 := fun i => by
      by_cases hi : i = q
      · subst hi; rw [Function.update_self, hq, ite_eq_left rfl, ← ha]; ring
      · rw [Function.update_of_ne hi, ite_eq_right hi, add_zero]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← hD]
  have haD : a < D := by
    obtain ⟨i, hi, hi'⟩ := exists_third hs hpq
    have hiq : i ≠ q := fun h => hi' (by rw [h])
    have h1 := Finset.add_le_sum (f := fun i => ‖v i - v p‖ ^ 2) (s := Finset.univ) (fun _ _ => by positivity)
      (Finset.mem_univ i) (Finset.mem_univ q) hiq
    have h2 : 0 < ‖v i - v p‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hi)) 2
    rw [hD, ha]; linarith
  have hc : 1 < (1 + s) ^ 2 := by nlinarith only [h0]
  unfold spread
  rw [Function.update_of_ne hp, hsum, Function.update_self, hq, ← ha, ← hD, div_lt_div_iff₀ (by linarith) (by nlinarith only [hq, haD])]
  linarith only [mul_pos (mul_pos ha0 (sub_pos.2 hc)) (sub_pos.2 haD)]

/-- At a nopert with the largest ratio, moves that make the ratio larger give Rupert solids. -/
theorem isRupert_of_larger [NeZero n] {T : (Fin n → ℝ³) → Prop} (hO : IsOpen {v | T v})
    (hT : ∀ v a (c : ℝ), 0 < c → T v → T fun i => c • (a + v i)) {p q : Fin n} {v : Fin n → ℝ³}
    (hs : (interior (convexHull ℝ (Set.range v))).Nonempty) (hTv : T v) (hpq : v p ≠ v q)
    (hmax : ∀ w ∈ nopertsOfDiameterOne n ∩ {v | T v}, spread p q w ≤ spread p q v) {k : Fin n} {x : ℝ³}
    (hup : ∀ s : ℝ, 0 < s → s < 1 → spread p q v < spread p q (Function.update v k (v k + s • x))) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ dist (v k + s • x) (v k) < ε ∧
      IsRupert (Finset.univ.image (Function.update v k (v k + s • x))) := by
  obtain ⟨r, hr, hint⟩ := VertexSplitting.exists_interior_nonempty hs
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO v hTv
  obtain ⟨η, hη⟩ : ∃ η, η = min ε (min r δ) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min hε (lt_min hr hδ)
  obtain ⟨s, hs0, hs1, hsx⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s * ‖x‖ < η := by
    refine ⟨min (1 / 2) (η / (‖x‖ + 1)), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    calc min (1 / 2) (η / (‖x‖ + 1)) * ‖x‖ ≤ η / (‖x‖ + 1) * ‖x‖ := by gcongr; exact min_le_right _ _
      _ < η / (‖x‖ + 1) * (‖x‖ + 1) := by gcongr; linarith
      _ = η := by field_simp
  have hd : dist (v k + s • x) (v k) < η := by
    rwa [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le]
  have hw : ∀ i, dist (Function.update v k (v k + s • x) i) (v i) < η := fun i => by
    by_cases hi : i = k
    · subst hi; simpa using hd
    · rw [Function.update_of_ne hi, dist_self]; exact hη0
  refine ⟨s, hs0, hs1, hd.trans_le (by rw [hη]; exact min_le_left _ _), ?_⟩
  by_contra hR
  have hgt := hup s hs0 hs1
  obtain ⟨w, hwdef⟩ : ∃ w, w = Function.update v k (v k + s • x) := ⟨_, rfl⟩
  rw [← hwdef] at hw hR hgt
  have hTw : T w := hball ((dist_pi_lt_iff hδ).2 fun i => (hw i).trans_le
    (by rw [hη]; exact (min_le_right _ _).trans (min_le_right _ _)))
  have hsw := hint w fun i => by
    rw [← dist_eq_norm]; exact (hw i).trans_le (by rw [hη]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hD : 0 < Metric.diam (Set.range w) :=
    (dist_pos.2 (ne_of_spread_pos ((spread_pos hpq).trans hgt))).trans_le (CompactFamily.dist_le_diam w p q)
  have := hmax _ ⟨CompactFamily.normalized_mem hsw hR hD, hT w (-w 0) _ (inv_pos.2 hD) hTw⟩
  rw [spread_similar p q w _ (inv_pos.2 hD)] at this
  exact absurd hgt (not_lt.2 this)

theorem _root_.MinimalityExtra.compactKindHasHeldNopert : CompactKindHasHeldNopert := by
  rintro n _ T hO hK hT p q ⟨v₁, hv₁, hT₁, h₁⟩
  have hD₁ : 0 < Metric.diam (Set.range v₁) := (dist_pos.2 h₁).trans_le (CompactFamily.dist_le_diam v₁ p q)
  have hmem₁ := CompactFamily.normalized_mem hv₁.interior_nonempty hv₁.2 hD₁
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn ⟨_, hmem₁, hT v₁ (-v₁ 0) _ (inv_pos.2 hD₁) hT₁⟩
    ((continuousOn_spread p q).mono Set.inter_subset_left)
  rw [isMaxOn_iff] at hmax
  have hpq : v p ≠ v q := by
    have := hmax _ ⟨hmem₁, hT v₁ (-v₁ 0) _ (inv_pos.2 hD₁) hT₁⟩
    rw [spread_similar p q v₁ _ (inv_pos.2 hD₁)] at this
    exact ne_of_spread_pos ((spread_pos h₁).trans_le this)
  have hs : SpansNopert v := hv.1.2.2
  refine ⟨v, hs, hv.2, hpq, fun k hkq hkp => ?_, ?_⟩
  · refine vertexIsHeldFromInside n v k hs fun ε hε => ?_
    obtain ⟨s, hs0, hs1, hd, hR⟩ := isRupert_of_larger hO hT hs.interior_nonempty hv.2 hpq hmax (k := k) (x := v p - v k)
      (fun s h0 h1 => spread_lt_inward hpq hkp hkq h0 h1) hε
    refine ⟨_, ?_, hd, hR⟩
    exact (convex_convexHull ℝ (Set.range v)).add_smul_sub_mem (subset_convexHull ℝ _ ⟨k, rfl⟩)
      (subset_convexHull ℝ _ ⟨p, rfl⟩) ⟨hs0.le, hs1.le⟩
  · refine vertexIsHeldFromOutside n v q hs fun ε hε => ?_
    obtain ⟨s, hs0, hs1, hd, hR⟩ := isRupert_of_larger hO hT hs.interior_nonempty hv.2 hpq hmax (k := q) (x := v q - v p)
      (fun s h0 _ => spread_lt_outward hs.interior_nonempty hpq h0) hε
    refine ⟨_, ?_, hd, hR⟩
    have hpq' : p ≠ q := fun h => hpq (by rw [h])
    have h1 : v p ∈ convexHull ℝ (Set.range (Function.update v q (v q + s • (v q - v p)))) :=
      subset_convexHull ℝ _ ⟨p, Function.update_of_ne hpq' _ _⟩
    have h2 : v q + s • (v q - v p) ∈ convexHull ℝ (Set.range (Function.update v q (v q + s • (v q - v p)))) :=
      subset_convexHull ℝ _ ⟨q, Function.update_self _ _ _⟩
    have h3 := (convex_convexHull ℝ (Set.range (Function.update v q (v q + s • (v q - v p))))).add_smul_sub_mem h1 h2
      (t := (1 + s)⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
    have e : v p + (1 + s)⁻¹ • (v q + s • (v q - v p) - v p) = v q := by
      have : v q + s • (v q - v p) - v p = (1 + s) • (v q - v p) := by module
      rw [this, smul_smul, inv_mul_cancel₀ (by linarith), one_smul, add_sub_cancel]
    rwa [e] at h3

/-! ## The simplicial types with seven vertices -/

theorem det4_neg (a b c d : ℝ³) : det4 (-a) (-b) (-c) (-d) = -det4 a b c d := by
  simp only [det4_eq, PiLp.neg_apply]; ring

theorem det4_similar (a b c d z : ℝ³) (r : ℝ) :
    det4 (r • (z + a)) (r • (z + b)) (r • (z + c)) (r • (z + d)) = r ^ 3 * det4 a b c d := by
  simp only [det4_eq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring

theorem continuous_det4 (a b c d : Fin 7) : Continuous fun v : Fin 7 → ℝ³ => det4 (v a) (v b) (v c) (v d) := by
  simp only [det4_eq]; fun_prop

/-- Points in convex position are not collinear. -/
theorem cross_ne_zero {v : Fin 7 → ℝ³} (hv : ConvexIndependent ℝ v) {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Minimality.cross (v b - v a) (v c - v a) ≠ 0 := by
  intro h0
  have h1 := eq_smul_of_cross_eq_zero (sub_ne_zero.2 (hv.injective.ne hab.symm)) h0
  obtain ⟨t, ht⟩ : ∃ t : ℝ, v c - v a = t • (v b - v a) := ⟨_, h1⟩
  have hcol : Collinear ℝ ({v a, v b, v c} : Set ℝ³) := by
    rw [collinear_iff_of_mem (p₀ := v a) (by simp)]
    refine ⟨v b - v a, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨t, by rw [← ht]; simp⟩
  have key : ∀ i j l : Fin 7, i ≠ j → l ≠ j → ¬ Wbtw ℝ (v i) (v j) (v l) := fun i j l hij hlj hw => by
    refine convexIndependent_iff_notMem_convexHull_sdiff.1 hv j Set.univ ?_
    exact segment_subset_convexHull (s := v '' (Set.univ \ {j})) ⟨i, ⟨Set.mem_univ i, hij⟩, rfl⟩ ⟨l, ⟨Set.mem_univ l, hlj⟩, rfl⟩
      (mem_segment_iff_wbtw.2 hw)
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact key _ _ _ hab hbc.symm h
  · exact key _ _ _ hbc hac h
  · exact key _ _ _ hac.symm hab.symm h

theorem faces_distinct : ∀ t : Fin 5, ∀ f ∈ Simplicial.faces t, f.1 ≠ f.2.1 ∧ f.1 ≠ f.2.2 ∧ f.2.1 ≠ f.2.2 := by
  decide +kernel

/-- At a nopert, the weak inequalities of a type are strict, for both orientations `r = 1` and `r = -1`. -/
theorem strict_of_weak {v : Fin 7 → ℝ³} (hv : SpansNopert v) {t : Fin 5} {r : ℝ} (hr : r ≠ 0)
    (h : ∀ f ∈ Simplicial.faces t, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 → 0 ≤ r * det4 (v f.1) (v f.2.1) (v f.2.2) (v l)) :
    ∀ f ∈ Simplicial.faces t, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 → 0 < r * det4 (v f.1) (v f.2.1) (v f.2.2) (v l) := by
  rintro ⟨a, b, c⟩ hf l ha hb hc
  obtain ⟨hab, hac, hbc⟩ := faces_distinct t _ hf
  have H := h _ hf
  dsimp only at *
  refine lt_of_le_of_ne (H l ha hb hc) fun h0 => ?_
  obtain ⟨N, hN⟩ : ∃ N, N = -(r • Minimality.cross (v b - v a) (v c - v a)) := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := by
    rw [hN]
    exact neg_ne_zero.2 (smul_ne_zero hr (cross_ne_zero (CompactFamily.convexIndependent_of_nopert hv.interior_nonempty hv.2) hab hac hbc))
  have hNd : ∀ x, ⟪N, v x - v a⟫ = -(r * det4 (v a) (v b) (v c) (v x)) := fun x => by
    rw [hN, inner_neg_left, real_inner_smul_left]; rfl
  have hNb : ⟪N, v b - v a⟫ = 0 := by
    rw [hN, inner_neg_left, real_inner_smul_left, Minimality.inner_cross_left, mul_zero, neg_zero]
  have hNc : ⟪N, v c - v a⟫ = 0 := by
    rw [hN, inner_neg_left, real_inner_smul_left, Minimality.inner_cross_right, mul_zero, neg_zero]
  have hle : ∀ x, ⟪N, v x - v a⟫ ≤ 0 := fun x => by
    by_cases h1 : x = a
    · rw [h1]; simp
    by_cases h2 : x = b
    · rw [h2, hNb]
    by_cases h3 : x = c
    · rw [h3, hNc]
    rw [hNd]; linarith [H x h1 h2 h3]
  have hcard : 4 ≤ ({a, b, c, l} : Finset (Fin 7)).card := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, ha.symm]), Finset.card_insert_of_notMem (by simp [hbc, hb.symm]),
      Finset.card_insert_of_notMem (by simp [hc.symm]), Finset.card_singleton]
  obtain ⟨i, hi, j, hij⟩ := CompactFamily.exists_inner_pos hv.interior_nonempty hv.2 hN0 hcard
  have hi0 : ⟪N, v i - v a⟫ = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · simp
    · exact hNb
    · exact hNc
    · rw [hNd, ← h0, neg_zero]
  have := hle j
  rw [inner_sub_right] at this hi0 hij
  linarith

theorem orientedFaces_neg_iff {t : Fin 5} {v : Fin 7 → ℝ³} : Simplicial.OrientedFaces t (fun i => -v i) ↔
    ∀ f ∈ Simplicial.faces t, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 → 0 < -1 * det4 (v f.1) (v f.2.1) (v f.2.2) (v l) := by
  simp only [Simplicial.OrientedFaces, det4_neg, neg_one_mul]

theorem orientedFaces_iff {t : Fin 5} {v : Fin 7 → ℝ³} : Simplicial.OrientedFaces t v ↔
    ∀ f ∈ Simplicial.faces t, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 → 0 < 1 * det4 (v f.1) (v f.2.1) (v f.2.2) (v l) := by
  simp only [Simplicial.OrientedFaces, one_mul]

theorem isOpen_oriented (t : Fin 5) (r : ℝ) : IsOpen {v : Fin 7 → ℝ³ | ∀ f ∈ Simplicial.faces t, ∀ l, l ≠ f.1 → l ≠ f.2.1 →
    l ≠ f.2.2 → 0 < r * det4 (v f.1) (v f.2.1) (v f.2.2) (v l)} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun f => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun l =>
    isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (continuous_const.mul (continuous_det4 _ _ _ _))

theorem isClosed_oriented (t : Fin 5) (r : ℝ) : IsClosed {v : Fin 7 → ℝ³ | ∀ f ∈ Simplicial.faces t, ∀ l, l ≠ f.1 →
    l ≠ f.2.1 → l ≠ f.2.2 → 0 ≤ r * det4 (v f.1) (v f.2.1) (v f.2.2) (v l)} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_iInter fun l =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.mul (continuous_det4 _ _ _ _))

theorem isOpen_hasType (t : Fin 5) : IsOpen {v : Fin 7 → ℝ³ | Simplicial.HasType t v} := by
  simp only [Simplicial.HasType, orientedFaces_neg_iff]
  simp only [orientedFaces_iff, Set.ofPred_or]
  exact (isOpen_oriented t 1).union (isOpen_oriented t (-1))

theorem hasType_similar {t : Fin 5} (v : Fin 7 → ℝ³) (a : ℝ³) (c : ℝ) (hc : 0 < c) (h : Simplicial.HasType t v) :
    Simplicial.HasType t fun i => c • (a + v i) := by
  have hc3 : 0 < c ^ 3 := by positivity
  rw [Simplicial.HasType, orientedFaces_neg_iff, orientedFaces_iff] at h ⊢
  refine h.imp (fun h f hf l h1 h2 h3 => ?_) fun h f hf l h1 h2 h3 => ?_ <;>
  · have := mul_pos hc3 (h f hf l h1 h2 h3)
    rw [det4_similar]
    linarith

theorem _root_.MinimalityExtra.simplicialTypeIsCompact : SimplicialTypeIsCompact := by
  intro t
  have e : nopertsOfDiameterOne 7 ∩ {v | Simplicial.HasType t v} = nopertsOfDiameterOne 7 ∩
      ({v : Fin 7 → ℝ³ | ∀ f ∈ Simplicial.faces t, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 →
        0 ≤ 1 * det4 (v f.1) (v f.2.1) (v f.2.2) (v l)} ∪
      {v : Fin 7 → ℝ³ | ∀ f ∈ Simplicial.faces t, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 →
        0 ≤ -1 * det4 (v f.1) (v f.2.1) (v f.2.2) (v l)}) := by
    ext v
    refine and_congr_right fun hv => ?_
    change Simplicial.HasType t v ↔ _
    rw [Simplicial.HasType, orientedFaces_neg_iff, orientedFaces_iff]
    refine or_congr ⟨fun h f hf l h1 h2 h3 => (h f hf l h1 h2 h3).le, strict_of_weak hv.2.2 one_ne_zero⟩
      ⟨fun h f hf l h1 h2 h3 => (h f hf l h1 h2 h3).le, strict_of_weak hv.2.2 (by norm_num)⟩
  rw [e]
  exact (nopertsAreCompact 7).inter_right ((isClosed_oriented t 1).union (isClosed_oriented t (-1)))

theorem _root_.MinimalityExtra.sevenVertexTypeHasHeldNopert : SevenVertexTypeHasHeldNopert := by
  rintro t p q hpq ⟨v₁, hv₁, hT₁⟩
  have inj : ∀ {v : Fin 7 → ℝ³}, SpansNopert v → Function.Injective v := fun hv =>
    (CompactFamily.convexIndependent_of_nopert hv.interior_nonempty hv.2).injective
  obtain ⟨v, hv, hT, -, h1, h2⟩ := compactKindHasHeldNopert 7 (Simplicial.HasType t) (isOpen_hasType t)
    (simplicialTypeIsCompact t) hasType_similar p q ⟨v₁, hv₁, hT₁, (inj hv₁).ne hpq⟩
  exact ⟨v, hv, hT, fun k hkp hkq => h1 k hkq ((inj hv).ne hkp), h2⟩

end Robust.Held
