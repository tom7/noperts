module

public import MinimalityExtra.ClosingMoves
public import MinimalityExtra.SingularStretch
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Moves of the vertices that close the free motions of a nopert

Move the vertices `v i` of a nopert with the velocities `d i`. If solids `v + t d` with small `t > 0` have passages, these
tend to a fit of `v`. `ClosingMoves.lean` treats the limits whose two copies are turned differently. Here the two copies
coincide in the limit. The difference of the two poses, divided by its size `s`, tends to a free motion `(ω, τ)` of `v` at
some view `u`. An extreme point `v i` moves outward in the screen direction `y` with the speed `⟪y, ω × v i + τ⟫`; this
number is called the row of `(i, y)`.

Compare a passage of `v + t d` with a pose of the old solid `v` nearby. The old pose is not a passage, so it has a bad
direction `y` and a point `v i` that sticks out there. In the limit the row of `(i, y)` is not negative.

* The point is a corner of the shadow. Then its row is `0`, since the new passage excludes a positive one. If the row grows
  along the move, the point sticks out of the new shadow too, by about `t s` times the growth.
* The point is hidden behind a side `a b`, so the triangle `a b c` is seen edge-on. A positive row is possible here, and it
  is the usual case. The depth of `v c` behind the side is proportional to the determinant of the view and the normal of the
  triangle. The old view is chosen such that this depth is `1 + M t` times the new one. For large `M` this beats all other
  terms of size `t s`. Such a choice for all triangles together needs independent normals.
-/

@[expose] public section

namespace MinimalityExtra

open scoped RealInnerProductSpace

/-- The point `v i` is alone extreme in some screen direction of the view `u`: it is seen as a corner of the shadow. -/
def IsCorner {n : ℕ} (v : Fin n → ℝ³) (u : ℝ³) (i : Fin n) : Prop :=
  ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ ∀ j, j ≠ i → ⟪m, v j⟫ < ⟪m, v i⟫

/-- **The point `v c` is hidden behind the side from `v a` to `v b`.** Along `u` it is seen on the boundary of the shadow, in
the open segment between `v a` and `v b`, and no other point is extreme in the direction in which these three points are
extreme. So these three points form a facet that is seen edge-on. -/
def IsBehindSide {n : ℕ} (v : Fin n → ℝ³) (u : ℝ³) (a b c : Fin n) : Prop :=
  IsOnRim v u c ∧ (∃ μ q : ℝ, 0 < μ ∧ μ < 1 ∧ v c + q • u = (1 - μ) • v a + μ • v b) ∧
  ∀ y : ℝ³, y ≠ 0 → ⟪y, u⟫ = 0 → (∀ j, ⟪y, v j⟫ ≤ ⟪y, v c⟫) → ∀ j, ⟪y, v j⟫ = ⟪y, v c⟫ → j = a ∨ j = b ∨ j = c

/-- **The boundary of the shadow is simple at the view `u`.** Each point seen on the boundary of the shadow is a corner of
the shadow, or it is hidden behind a side; and the facets that are seen edge-on in this way have independent normals, so
there are at most two of them. If no facet is seen edge-on, only the first case occurs. -/
def HasSimpleRim {n : ℕ} (v : Fin n → ℝ³) (u : ℝ³) : Prop :=
  ∃ a b : Fin n → Fin n, (∀ c, IsOnRim v u c → ¬ IsCorner v u c → IsBehindSide v u (a c) (b c) c) ∧
    LinearIndependent ℝ fun c : {c // IsOnRim v u c ∧ ¬ IsCorner v u c} => cross (v (b c) - v (a c)) (v c - v (a c))

/-- **The velocities `d` close the free motion `(ω, τ)` at the view `u`.** The *row* of an extreme point `v i` in the screen
direction `y` is the speed `⟪y, ω × v i + τ⟫` with which the motion moves it outward. The view may turn with a velocity `w`,
the motion may change with a velocity `(ω', τ')`, and each direction `y` may turn with a velocity `ψ`, such that

* the facets that are seen edge-on stay edge-on;
* each point `v i` with a row of value `0` is a corner of the shadow, it stays extreme, and its row becomes positive.

Rows with a positive or negative value need no condition. -/
def ClosesFreeMotion {n : ℕ} (v d : Fin n → ℝ³) (u ω τ : ℝ³) : Prop :=
  ∃ w ω' τ' : ℝ³,
    (∀ a b c, IsBehindSide v u a b c → ⟪w, cross (v b - v a) (v c - v a)⟫ +
      ⟪u, cross (d b - d a) (v c - v a) + cross (v b - v a) (d c - d a)⟫ = 0) ∧
    ∀ i y, y ≠ 0 → ⟪y, u⟫ = 0 → (∀ j, ⟪y, v j⟫ ≤ ⟪y, v i⟫) → ⟪y, cross ω (v i) + τ⟫ = 0 →
      IsCorner v u i ∧ ∃ ψ : ℝ³, ⟪ψ, u⟫ + ⟪y, w⟫ = 0 ∧
        (∀ j, ⟪y, v j⟫ = ⟪y, v i⟫ → ⟪ψ, v j - v i⟫ + ⟪y, d j - d i⟫ ≤ 0) ∧
        0 < ⟪ψ, cross ω (v i) + τ⟫ + ⟪y, cross ω (d i) + (cross ω' (v i) + τ')⟫

/-- **The velocities `d` close the solid `v`**: they close each fit whose two copies are turned differently, and each free
motion, and at the view of each free motion the boundary of the shadow is simple. -/
def ClosesSolid {n : ℕ} (v d : Fin n → ℝ³) : Prop :=
  (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ o, ShadowFits v Ri o Ro → Ri ≠ Ro → ClosesFit v d Ri o Ro) ∧
  ∀ u ω τ, IsFreeMotion v u ω τ → HasSimpleRim v u ∧ ClosesFreeMotion v d u ω τ

/-- **A closing move keeps a nopert, also with free motions.** Let `v` be a nopert and let the velocities `d` close it. Then
`v + t d` is a nopert for all small `t > 0`. If `v` is rigid to first order, there are no free motions, and this is
`ClosingMoveKeepsNopert`.

Not covered are views of free motions at which three facets are seen edge-on, or two parallel ones, or a facet with more than
three vertices, or an edge along the line of sight; and free motions that have a row of value `0` at a vertex hidden behind a
side. For these cases nothing is claimed. -/
def ClosingMoveKeepsNopertWithFreeMotions : Prop :=
  ∀ (n : ℕ) (v d : Fin n → ℝ³), SpansNopert v → ClosesSolid v d →
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, SpansNopert fun i => v i + t • d i

/-- **An infinitesimal similarity**: to first order the velocities `d` change the squares of all distances by the same
factor. -/
def IsInfinitesimalSimilarity {n : ℕ} (v d : Fin n → ℝ³) : Prop :=
  ∃ c : ℝ, ∀ i j, ⟪v i - v j, d i - d j⟫ = c * ‖v i - v j‖ ^ 2

/-- **A nopert that can be closed is not isolated**, unless the closing velocities are an infinitesimal similarity. -/
def ClosableNopertIsNotIsolated : Prop :=
  ∀ (n : ℕ) (v d : Fin n → ℝ³), ClosesSolid v d → ¬ IsInfinitesimalSimilarity v d → ¬ IsIsolatedNopert v

/-- **Independent walls do not isolate a nopert.** Suppose that finitely many linear functionals `L g` of the velocities, at
least one, decide the closing: if all `L g d` are positive, `d` closes `v`. If the `L g` are linearly independent and vanish
on the infinitesimal similarities, `v` is not an isolated nopert. -/
def IndependentWallsDoNotIsolate : Prop :=
  ∀ (n m : ℕ) (v : Fin n → ℝ³) (L : Fin (m + 1) → Module.Dual ℝ (Fin n → ℝ³)), LinearIndependent ℝ L →
    (∀ g d, IsInfinitesimalSimilarity v d → L g d = 0) → (∀ d, (∀ g, 0 < L g d) → ClosesSolid v d) →
    ¬ IsIsolatedNopert v

end MinimalityExtra

open Filter Topology Minimality
open scoped RealInnerProductSpace Matrix

namespace Robust

open MinimalityExtra hiding cross

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "cr" => MinimalityExtra.cross

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

variable {n : ℕ}

/-! ## Vector algebra -/

theorem tendsto_cross {x y : ℕ → ℝ³} {x₀ y₀ : ℝ³} (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun k => cr (x k) (y k)) atTop (𝓝 (cr x₀ y₀)) := by
  have c : Continuous fun p : ℝ³ × ℝ³ => cr p.1 p.2 := by
    unfold MinimalityExtra.cross
    fun_prop
  exact (c.tendsto (x₀, y₀)).comp (hx.prodMk_nhds hy)

/-- A vector orthogonal to `u`, in the frame of `u × e` and the part of `e` orthogonal to `u`. -/
theorem frame_identity {u e y : ℝ³} (h : ⟪y, u⟫ = 0) :
    ⟪cr u e, cr u e⟫ • y = ⟪y, cr u e⟫ • cr u e + ⟪y, e⟫ • (⟪u, u⟫ • e - ⟪u, e⟫ • u) := by
  have key : ⟪cr u e, cr u e⟫ • y = ⟪y, cr u e⟫ • cr u e + ⟪y, e⟫ • (⟪u, u⟫ • e - ⟪u, e⟫ • u) +
      ⟪y, u⟫ • (⟪e, e⟫ • u - ⟪u, e⟫ • e) := by
    ext i; simp only [inner3]; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring
  rw [key, h, zero_smul, add_zero]

theorem inner_cross_left_self (u e : ℝ³) : ⟪cr u e, u⟫ = 0 := by
  simp only [inner3]; simp [MinimalityExtra.cross]; ring

theorem inner_cross_right_self (u e : ℝ³) : ⟪cr u e, e⟫ = 0 := by
  simp only [inner3]; simp [MinimalityExtra.cross]; ring

/-- The normal `(b - a) × (c - a)` of a triangle. -/
theorem depth_eq (u a b c : ℝ³) : ⟪cr u (b - a), a - c⟫ = -⟪u, cr (b - a) (c - a)⟫ := by
  simp only [inner3]; simp [MinimalityExtra.cross]; ring

theorem normal_eq_smul {u a b c : ℝ³} {μ q : ℝ} (h : c + q • u = (1 - μ) • a + μ • b) :
    cr (b - a) (c - a) = q • cr u (b - a) := by
  have hc : c = (1 - μ) • a + μ • b - q • u := by rw [← h]; abel
  rw [hc]
  ext i; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring

/-- Independent vectors have a dual family. -/
theorem exists_dual {H : Type*} [Fintype H] [DecidableEq H] {N : H → ℝ³} (h : LinearIndependent ℝ N) :
    ∃ p : H → ℝ³, ∀ c c', ⟪p c, N c'⟫ = if c' = c then 1 else 0 := by
  obtain ⟨g, hg⟩ := h.repr.exists_extend
  refine ⟨fun c => (InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap ((FunLike.evalLinearMap ℝ (H →₀ ℝ) c) ∘ₗ g)), fun c c' => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have h1 : g (N c') = Finsupp.single c' 1 := by
    have := LinearMap.congr_fun hg ⟨N c', Submodule.subset_span ⟨c', rfl⟩⟩
    rw [LinearMap.comp_apply] at this
    exact this.trans (h.repr_eq_single c' _ rfl)
  simp [h1, Finsupp.single_apply, eq_comm]

/-! ## Passages and bad directions in the coordinates of the solid -/

/-- A nopert `v` has at each view `u`, for each rotation `Q` and shift `σ` of the inner copy, a bad direction. -/
theorem exists_bad_row {v : Fin n → ℝ³} (hv : SpansNopert v) (u : ℝ³) {Q : M₃} (hQ : Q ∈ SO3) (σ : ℝ³) :
    ∃ y : ℝ³, ‖y‖ = 1 ∧ ⟪y, u⟫ = 0 ∧ ∃ i, ∀ j, ⟪y, v j⟫ ≤ ⟪y, Q.toEuclideanLin (v i) + σ⟫ := by
  obtain ⟨R, hR, r, hu⟩ : ∃ R ∈ SO3, ∃ r : ℝ, u = r • viewOf R := by
    by_cases h0 : u = 0
    · exact ⟨1, one_mem _, 0, by rw [h0, zero_smul]⟩
    · obtain ⟨R, hR, r, -, h⟩ := exists_rotation_to_ez u h0
      refine ⟨R, hR, r, ?_⟩
      have h1 : Rᵀ.toEuclideanLin (R.toEuclideanLin u) = u := by
        rw [← MinimalityExtra.tel_mul, transpose_mul_self_of_mem hR]; simp
      rw [← h1, h, map_smul]; rfl
  have h := not_pass_of_nopert hv (o := sh R σ) (mul_mem hR hQ) hR
  simp only [Pass] at h
  push Not at h
  obtain ⟨m, hm, i, hi⟩ := h
  obtain ⟨y, hy⟩ : ∃ y : ℝ³, y = Rᵀ.toEuclideanLin !₂[m 0, m 1, 0] := ⟨_, rfl⟩
  have hy0 : y ≠ 0 := by rw [hy]; exact lift_ne_zero hR hm
  have hyR : ∀ x, ⟪y, x⟫ = ⟪m, sh R x⟫ := fun x => by rw [hy, inner_lift]
  refine ⟨‖y‖⁻¹ • y, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)], ?_, i, fun j => ?_⟩
  · rw [hu, real_inner_smul_left, inner_smul_right, hy, lift_orthogonal hR]; simp
  · rw [real_inner_smul_left, real_inner_smul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hyR, hyR, sh_add_right, ← sh_mul, add_comm]
    exact hi j

/-- A passage in the coordinates of the outer copy. -/
theorem Pass.row {w : Fin n → ℝ³} {Ri Ro : M₃} {o : ℝ²} (h : Pass w Ri o Ro) (hRo : Ro ∈ SO3) {y : ℝ³} (hy0 : y ≠ 0)
    (hy : ⟪y, viewOf Ro⟫ = 0) (i : Fin n) :
    ∃ j, ⟪y, (Roᵀ * Ri).toEuclideanLin (w i) + Roᵀ.toEuclideanLin !₂[o 0, o 1, 0]⟫ < ⟪y, w j⟫ := by
  obtain ⟨m, hm, hym⟩ := exists_screen hRo hy
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hy0
    rw [hym]
    have : (!₂[(0 : ℝ²) 0, (0 : ℝ²) 1, 0] : ℝ³) = 0 := by ext i; fin_cases i <;> simp
    rw [this, map_zero]
  obtain ⟨j, hj⟩ := h m hm0 i
  refine ⟨j, ?_⟩
  have e : Ro * (Roᵀ * Ri) = Ri := by rw [← Matrix.mul_assoc, mul_transpose_self_of_mem hRo, Matrix.one_mul]
  have e2 : sh Ro (Roᵀ.toEuclideanLin !₂[o 0, o 1, 0]) = o := by
    rw [sh, ← MinimalityExtra.tel_mul, mul_transpose_self_of_mem hRo]
    ext k; fin_cases k <;> simp [proj_xy]
  rw [← hm, ← hm, sh_add_right, ← sh_mul, e, e2, add_comm]
  exact hj

/-- The rotations `rotCurve ω (-t)`, divided by `t`. -/
theorem tendsto_turn_quotient (ω : ℝ³) {t : ℕ → ℝ} (ht : ∀ k, 0 < t k) (lt : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun k => (t k)⁻¹ • ((1 : M₃) - rotCurve ω (-t k))) atTop (𝓝 (crossMatrix ω)) := by
  have ln : Tendsto (fun k => -t k) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using lt.neg, Eventually.of_forall fun k => by simpa using (ht k).ne'⟩
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h := ((Hinge.hasDerivAt_rotCurve' ω i j).tendsto_slope_zero).comp ln
  refine h.congr fun k => ?_
  simp only [Function.comp_apply, zero_add, Hinge.rotCurve_zero', smul_eq_mul, Matrix.smul_apply, Matrix.sub_apply]
  rw [inv_neg]; ring

/-! ## Comparison of the two solids -/

/-- The gain of the inner copy, compared with the old solid at a nearby pose and direction, divided by `t s`. -/
theorem compare_rows {t s : ℕ → ℝ} (ht : ∀ k, 0 < t k) (hs : ∀ k, 0 < s k) (lt : Tendsto t atTop (𝓝 0))
    {F : ℕ → M₃} {F₀ : M₃} (lF : Tendsto F atTop (𝓝 F₀)) {σ K y y' : ℕ → ℝ³} {τ κ y₀ ψ x e : ℝ³}
    (lσ : Tendsto σ atTop (𝓝 τ)) (lK : Tendsto K atTop (𝓝 κ)) (ly : Tendsto y atTop (𝓝 y₀))
    (lψ : Tendsto (fun k => (t k)⁻¹ • (y' k - y k)) atTop (𝓝 ψ)) (M : ℝ)
    (h : ∀ᶠ k in atTop, (1 + M * t k) * (s k * ⟪y' k, (F k).toEuclideanLin (x + t k • e) + σ k⟫) ≤
      s k * ⟪y k, (F k).toEuclideanLin x + σ k - t k • K k⟫) :
    ⟪ψ, F₀.toEuclideanLin x + τ⟫ + ⟪y₀, F₀.toEuclideanLin e + κ⟫ + M * ⟪y₀, F₀.toEuclideanLin x + τ⟫ ≤ 0 := by
  have lx : Tendsto (fun k => x + t k • e) atTop (𝓝 x) := by simpa using (tendsto_const_nhds (x := x)).add (lt.smul_const e)
  have ly' : Tendsto y' atTop (𝓝 y₀) := by
    have := ly.add (lt.smul lψ)
    rw [zero_smul, add_zero] at this
    refine this.congr fun k => ?_
    rw [smul_smul, mul_inv_cancel₀ (ht k).ne', one_smul]; abel
  have l1 := (tendsto_tel lF lx).add lσ
  have L := ((lψ.inner (𝕜 := ℝ) l1).add (ly.inner (𝕜 := ℝ) ((tendsto_tel lF (tendsto_const_nhds (x := e))).add lK))).add
    ((ly'.inner (𝕜 := ℝ) l1).const_mul M)
  refine le_of_tendsto L (h.mono fun k hk => ?_)
  obtain ⟨T, hT⟩ : ∃ T, T = t k := ⟨_, rfl⟩
  have tk : 0 < T := hT ▸ ht k
  rw [← hT] at hk ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = T⁻¹ • (y' k - y k) := ⟨_, rfl⟩
  have hy' : y' k = y k + T • z := by rw [hz, smul_smul, mul_inv_cancel₀ tk.ne', one_smul]; abel
  rw [← hz]
  have h2 : (1 + M * T) * ⟪y' k, (F k).toEuclideanLin (x + T • e) + σ k⟫ ≤ ⟪y k, (F k).toEuclideanLin x + σ k - T • K k⟫ := by
    refine le_of_mul_le_mul_left (a := s k) ?_ (hs k)
    linarith
  refine le_of_mul_le_mul_left (a := T) ?_ tk
  rw [hy'] at h2 ⊢
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left, inner_smul_right] at h2 ⊢
  linarith

/-- The data of a sequence of passages of `v + t d` with coincident limit, in the coordinates of the outer copy: `t` is the
time, `s` the size of the difference of the two copies, `(F, σ)` this difference divided by `s`, and `u'` the view. -/
structure Approach (v d : Fin n → ℝ³) (t s : ℕ → ℝ) (F : ℕ → M₃) (F₀ : M₃) (σ : ℕ → ℝ³) (τ : ℝ³) (u' : ℕ → ℝ³) (u : ℝ³) :
    Prop where
  ht : ∀ k, 0 < t k
  hs : ∀ k, 0 < s k
  lt : Tendsto t atTop (𝓝 0)
  ls : Tendsto s atTop (𝓝 0)
  lF : Tendsto F atTop (𝓝 F₀)
  lσ : Tendsto σ atTop (𝓝 τ)
  lu : Tendsto u' atTop (𝓝 u)
  hu : u ≠ 0
  pass : ∀ k (y : ℝ³), y ≠ 0 → ⟪y, u' k⟫ = 0 → ∀ i, ∃ j,
    ⟪y, v i + t k • d i⟫ + s k * ⟪y, (F k).toEuclideanLin (v i + t k • d i) + σ k⟫ < ⟪y, v j + t k • d j⟫

theorem Approach.comp {v d : Fin n → ℝ³} {t s : ℕ → ℝ} {F : ℕ → M₃} {F₀ : M₃} {σ u' : ℕ → ℝ³} {τ u : ℝ³}
    (A : Approach v d t s F F₀ σ τ u' u) {φ : ℕ → ℕ} (h : Tendsto φ atTop atTop) :
    Approach v d (t ∘ φ) (s ∘ φ) (F ∘ φ) F₀ (σ ∘ φ) τ (u' ∘ φ) u :=
  ⟨fun _ => A.ht _, fun _ => A.hs _, A.lt.comp h, A.ls.comp h, A.lF.comp h, A.lσ.comp h, A.lu.comp h, A.hu, fun _ => A.pass _⟩

variable {v d : Fin n → ℝ³} {t s : ℕ → ℝ} {F : ℕ → M₃} {F₀ : M₃} {σ u' : ℕ → ℝ³} {τ u : ℝ³}

theorem Approach.lw (A : Approach v d t s F F₀ σ τ u' u) (i : Fin n) : Tendsto (fun k => v i + t k • d i) atTop (𝓝 (v i)) := by
  simpa using (tendsto_const_nhds (x := v i)).add (A.lt.smul_const (d i))

theorem Approach.lrow (A : Approach v d t s F F₀ σ τ u' u) {y : ℕ → ℝ³} {y₀ : ℝ³} (ly : Tendsto y atTop (𝓝 y₀)) (i : Fin n) :
    Tendsto (fun k => ⟪y k, (F k).toEuclideanLin (v i + t k • d i) + σ k⟫) atTop (𝓝 ⟪y₀, F₀.toEuclideanLin (v i) + τ⟫) :=
  ly.inner ((tendsto_tel A.lF (A.lw i)).add A.lσ)

/-- Directions close to an admissible one: the points that are not extreme play no role. -/
theorem Approach.not_far (A : Approach v d t s F F₀ σ τ u' u) {y : ℕ → ℝ³} {y₀ : ℝ³} (ly : Tendsto y atTop (𝓝 y₀)) {i j : Fin n}
    (hij : ⟪y₀, v j⟫ < ⟪y₀, v i⟫) : ∀ᶠ k in atTop, ¬
      ⟪y k, v i + t k • d i⟫ + s k * ⟪y k, (F k).toEuclideanLin (v i + t k • d i) + σ k⟫ < ⟪y k, v j + t k • d j⟫ := by
  have l1 := (ly.inner (𝕜 := ℝ) (A.lw i)).add (A.ls.mul (A.lrow ly i))
  rw [zero_mul, add_zero] at l1
  exact ((ly.inner (𝕜 := ℝ) (A.lw j)).eventually_lt l1 hij).mono fun k hk => not_lt.2 hk.le

/-- A corner that is extreme in the direction `y₀` does not move outward. -/
theorem Approach.corner_nonpos (A : Approach v d t s F F₀ σ τ u' u) {i : Fin n} (hi : IsCorner v u i) {y₀ : ℝ³}
    (hyu : ⟪y₀, u⟫ = 0) (hmax : ∀ j, ⟪y₀, v j⟫ ≤ ⟪y₀, v i⟫) : ⟪y₀, F₀.toEuclideanLin (v i) + τ⟫ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨m, hmu, hm⟩ := hi
  obtain ⟨η, hη, hr⟩ : ∃ η : ℝ, 0 < η ∧ 0 < ⟪y₀ + η • m, F₀.toEuclideanLin (v i) + τ⟫ := by
    obtain ⟨r, hr⟩ : ∃ r, r = ⟪y₀, F₀.toEuclideanLin (v i) + τ⟫ := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = ⟪m, F₀.toEuclideanLin (v i) + τ⟫ := ⟨_, rfl⟩
    rw [← hr] at hpos
    refine ⟨r / (|q| + 1), by positivity, ?_⟩
    rw [inner_add_left, real_inner_smul_left, ← hr, ← hq]
    have h1 : r / (|q| + 1) * (|q| + 1) = r := by field_simp
    have h2 : 0 < r / (|q| + 1) := by positivity
    nlinarith only [h1, h2, neg_abs_le q]
  obtain ⟨z, hz⟩ : ∃ z, z = y₀ + η • m := ⟨_, rfl⟩
  rw [← hz] at hr
  have hzu : ⟪z, u⟫ = 0 := by rw [hz, inner_add_left, real_inner_smul_left, hyu, hmu]; ring
  have hz0 : z ≠ 0 := by rintro rfl; simp at hr
  have huu : (⟪u, u⟫ : ℝ) ≠ 0 := (real_inner_self_pos.2 A.hu).ne'
  have lz : Tendsto (fun k => z - (⟪z, u' k⟫ / ⟪u, u' k⟫) • u) atTop (𝓝 z) := by
    have := (tendsto_const_nhds (x := z)).sub ((((tendsto_const_nhds (x := z)).inner (𝕜 := ℝ) A.lu).div
      ((tendsto_const_nhds (x := u)).inner (𝕜 := ℝ) A.lu) huu).smul_const u)
    simpa [hzu] using this
  have e1 : ∀ᶠ k in atTop, ∀ j, ¬ ⟪z - (⟪z, u' k⟫ / ⟪u, u' k⟫) • u, v i + t k • d i⟫ +
      s k * ⟪z - (⟪z, u' k⟫ / ⟪u, u' k⟫) • u, (F k).toEuclideanLin (v i + t k • d i) + σ k⟫ <
      ⟪z - (⟪z, u' k⟫ / ⟪u, u' k⟫) • u, v j + t k • d j⟫ := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · subst hj
      filter_upwards [(A.lrow lz j).eventually_const_lt hr] with k hk h
      linarith [mul_pos (A.hs k) hk]
    · refine A.not_far lz ?_
      rw [hz, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith only [hη, hmax j, hm j hj]
  obtain ⟨k, h1, h2, h3⟩ := (e1.and ((lz.eventually_ne hz0).and
    (((tendsto_const_nhds (x := u)).inner (𝕜 := ℝ) A.lu).eventually_ne huu))).exists
  obtain ⟨j, hj⟩ := A.pass k _ h2 (by rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ h3, sub_self]) i
  exact h1 j hj

/-- A row with value `0` at a corner that gains to first order. -/
theorem Approach.corner (A : Approach v d t s F F₀ σ τ u' u) {i : Fin n} (hi : IsCorner v u i) {y uo K : ℕ → ℝ³} {y₀ w κ ψ : ℝ³}
    (ly : Tendsto y atTop (𝓝 y₀)) (hy0 : y₀ ≠ 0) (lK : Tendsto K atTop (𝓝 κ))
    (hyu : ∀ k, ⟪y k, uo k⟫ = 0) (lw : Tendsto (fun k => (t k)⁻¹ • (u' k - uo k)) atTop (𝓝 w))
    (old : ∀ k j, ⟪y k, v j⟫ ≤ ⟪y k, v i⟫ + s k * ⟪y k, (F k).toEuclideanLin (v i) + σ k - t k • K k⟫)
    (hψu : ⟪ψ, u⟫ + ⟪y₀, w⟫ = 0)
    (hψ : ∀ j, ⟪y₀, v j⟫ = ⟪y₀, v i⟫ → ⟪ψ, v j - v i⟫ + ⟪y₀, d j - d i⟫ ≤ 0)
    (hpos : 0 < ⟪ψ, F₀.toEuclideanLin (v i) + τ⟫ + ⟪y₀, F₀.toEuclideanLin (d i) + κ⟫) : False := by
  obtain ⟨m, hmu, hm⟩ := hi
  have huu : (⟪u, u⟫ : ℝ) ≠ 0 := (real_inner_self_pos.2 A.hu).ne'
  -- a small turn towards the corner
  obtain ⟨ε, hε, hr⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < ⟪ψ + ε • m, F₀.toEuclideanLin (v i) + τ⟫ + ⟪y₀, F₀.toEuclideanLin (d i) + κ⟫ := by
    obtain ⟨r, hr⟩ : ∃ r, r = ⟪ψ, F₀.toEuclideanLin (v i) + τ⟫ + ⟪y₀, F₀.toEuclideanLin (d i) + κ⟫ := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = ⟪m, F₀.toEuclideanLin (v i) + τ⟫ := ⟨_, rfl⟩
    rw [← hr] at hpos
    refine ⟨r / (|q| + 1), by positivity, ?_⟩
    rw [inner_add_left, real_inner_smul_left, add_right_comm, ← hr, ← hq]
    have h1 : r / (|q| + 1) * (|q| + 1) = r := by field_simp
    have h2 : 0 < r / (|q| + 1) := by positivity
    nlinarith only [h1, h2, neg_abs_le q]
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = ψ + ε • m := ⟨_, rfl⟩
  rw [← hχ] at hr
  have hχu : ⟪χ, u⟫ + ⟪y₀, w⟫ = 0 := by rw [hχ, inner_add_left, real_inner_smul_left, hmu, mul_zero, add_zero, hψu]
  -- the direction for the new solid
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun k => (-⟪y k, (t k)⁻¹ • (u' k - uo k)⟫ - ⟪χ, u' k⟫) / ⟪u, u' k⟫ := ⟨_, rfl⟩
  have lden := (tendsto_const_nhds (x := u)).inner (𝕜 := ℝ) A.lu
  have lc : Tendsto c atTop (𝓝 0) := by
    have := (((ly.inner (𝕜 := ℝ) lw).neg).sub ((tendsto_const_nhds (x := χ)).inner (𝕜 := ℝ) A.lu)).div lden huu
    rw [show -⟪y₀, w⟫ - ⟪χ, u⟫ = (0 : ℝ) by linarith, zero_div] at this
    rw [hc]; exact this
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ³, z = fun k => χ + c k • u := ⟨_, rfl⟩
  have lz : Tendsto z atTop (𝓝 χ) := by
    have := (tendsto_const_nhds (x := χ)).add (lc.smul_const u)
    rw [zero_smul, add_zero] at this
    rw [hz]; exact this
  have ly' : Tendsto (fun k => y k + t k • z k) atTop (𝓝 y₀) := by
    have := ly.add (A.lt.smul lz); rwa [zero_smul, add_zero] at this
  have hy' : ∀ k, (⟪u, u' k⟫ : ℝ) ≠ 0 → ⟪y k + t k • z k, u' k⟫ = 0 := by
    intro k hk
    have h1 : c k * ⟪u, u' k⟫ = -⟪y k, (t k)⁻¹ • (u' k - uo k)⟫ - ⟪χ, u' k⟫ := by rw [hc]; exact div_mul_cancel₀ _ hk
    have h2 : t k * ⟪y k, (t k)⁻¹ • (u' k - uo k)⟫ = ⟪y k, u' k⟫ := by
      rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (A.ht k).ne', one_mul, inner_sub_right, hyu, sub_zero]
    rw [hz]
    simp only [inner_add_left, real_inner_smul_left]
    rw [h1, ← h2]; ring
  have lim : ∀ j, ⟪y₀, v j⟫ ≤ ⟪y₀, v i⟫ := fun j => by
    have l0 := (ly.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v i))).add
      (A.ls.mul (ly.inner (𝕜 := ℝ) (((tendsto_tel A.lF (tendsto_const_nhds (x := v i))).add A.lσ).sub (A.lt.smul lK))))
    rw [zero_mul, add_zero] at l0
    exact le_of_tendsto_of_tendsto' (ly.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v j))) l0 fun k => old k j
  have key : ∀ᶠ k in atTop, ∀ j, ⟪y k + t k • z k, v i + t k • d i⟫ +
      s k * ⟪y k + t k • z k, (F k).toEuclideanLin (v i + t k • d i) + σ k⟫ < ⟪y k + t k • z k, v j + t k • d j⟫ →
      s k * ⟪y k + t k • z k, (F k).toEuclideanLin (v i + t k • d i) + σ k⟫ ≤
        s k * ⟪y k, (F k).toEuclideanLin (v i) + σ k - t k • K k⟫ := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · subst hj
      refine Eventually.of_forall fun k h => ?_
      have := old k j
      linarith
    · rcases (lim j).lt_or_eq with h | h
      · exact (A.not_far ly' h).mono fun k h1 h2 => absurd h2 h1
      · have lb := (lz.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v j - v i))).add (ly'.inner (𝕜 := ℝ) (tendsto_const_nhds (x := d j - d i)))
        have hneg : ⟪χ, v j - v i⟫ + ⟪y₀, d j - d i⟫ < 0 := by
          have h1 := hψ j h
          have h2 := mul_pos hε (sub_pos.2 (hm j hj))
          rw [hχ, inner_add_left, real_inner_smul_left, inner_sub_right m]
          linarith
        filter_upwards [lb.eventually_lt_const hneg] with k hk h3
        have h4 := old k j
        have h5 := mul_neg_of_pos_of_neg (A.ht k) hk
        have h6 : ⟪y k + t k • z k, v j + t k • d j⟫ - ⟪y k + t k • z k, v i + t k • d i⟫ =
            ⟪y k, v j⟫ - ⟪y k, v i⟫ + t k * (⟪z k, v j - v i⟫ + ⟪y k + t k • z k, d j - d i⟫) := by
          simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left, inner_smul_right]; ring
        linarith
  have fin := compare_rows A.ht A.hs A.lt A.lF (y' := fun k => y k + t k • z k) (ψ := χ) (x := v i) (e := d i) A.lσ lK ly
    (lz.congr fun k => by rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (A.ht k).ne', one_smul]) 0 (by
      filter_upwards [key, ly'.eventually_ne hy0, lden.eventually_ne huu] with k h1 h2 h3
      obtain ⟨j, hj⟩ := A.pass k _ h2 (hy' k h3) i
      have := h1 j hj
      simpa using this)
  linarith

/-- A vertex hidden behind a side, with a row that is not `0`. -/
theorem Approach.hidden (A : Approach v d t s F F₀ σ τ u' u) {a b c : Fin n} (hc : IsBehindSide v u a b c)
    {y uo K : ℕ → ℝ³} {y₀ w κ : ℝ³} (ly : Tendsto y atTop (𝓝 y₀)) (hy0 : y₀ ≠ 0) (lK : Tendsto K atTop (𝓝 κ))
    (hyu : ∀ k, ⟪y k, uo k⟫ = 0) (luo : Tendsto uo atTop (𝓝 u)) (lw : Tendsto (fun k => (t k)⁻¹ • (u' k - uo k)) atTop (𝓝 w))
    (old : ∀ k j, ⟪y k, v j⟫ ≤ ⟪y k, v c⟫ + s k * ⟪y k, (F k).toEuclideanLin (v c) + σ k - t k • K k⟫)
    (hN : cr u (v b - v a) ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (hdet : ∀ k, ⟪uo k, cr (v b - v a) (v c - v a)⟫ = (1 + M * t k) *
      ⟪u' k, cr ((v b + t k • d b) - (v a + t k • d a)) ((v c + t k • d c) - (v a + t k • d a))⟫)
    (hrow : ⟪y₀, F₀.toEuclideanLin (v c) + τ⟫ ≠ 0)
    (hMc : |⟪cr w (v b - v a) + cr u (d b - d a), F₀.toEuclideanLin (v c) + τ⟫ + ⟪cr u (v b - v a), F₀.toEuclideanLin (d c) + κ⟫| <
      M * |⟪cr u (v b - v a), F₀.toEuclideanLin (v c) + τ⟫|) : False := by
  obtain ⟨-, ⟨μ, q, hμ0, hμ1, hq⟩, honly⟩ := hc
  obtain ⟨e, he⟩ : ∃ e, e = v b - v a := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = d b - d a := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N, N = cr u e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ³, D = fun k => (F k).toEuclideanLin (v c) + σ k - t k • K k := ⟨_, rfl⟩
  have lD : Tendsto D atTop (𝓝 (F₀.toEuclideanLin (v c) + τ)) := by
    have := ((tendsto_tel A.lF (tendsto_const_nhds (x := v c))).add A.lσ).sub (A.lt.smul lK)
    rw [zero_smul, sub_zero] at this
    rw [hD]; exact this
  have hD' : ∀ k, (F k).toEuclideanLin (v c) + σ k - t k • K k = D k := fun k => by rw [hD]
  simp only [hD'] at old
  rw [← he, ← hNd] at hN
  rw [← he, ← hf, ← hNd] at hMc
  have hNN : (0 : ℝ) < ⟪N, N⟫ := real_inner_self_pos.2 hN
  -- the limit direction is normal to the side
  have lim : ∀ j, ⟪y₀, v j⟫ ≤ ⟪y₀, v c⟫ := fun j => by
    have l0 := (ly.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v c))).add (A.ls.mul (ly.inner (𝕜 := ℝ) lD))
    rw [zero_mul, add_zero] at l0
    exact le_of_tendsto_of_tendsto' (ly.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v j))) l0 fun k => old k j
  have hy0u : ⟪y₀, u⟫ = 0 := tendsto_nhds_unique (ly.inner (𝕜 := ℝ) luo) (by simp only [hyu]; exact tendsto_const_nhds)
  have hy0e : ⟪y₀, e⟫ = 0 := by
    have h1 := congrArg (fun x => ⟪y₀, x⟫) hq
    simp only [inner_add_right, inner_smul_right, hy0u] at h1
    have ha := lim a
    have hb := lim b
    rw [he, inner_sub_right]
    have h2 : ⟪y₀, v c⟫ - ⟪y₀, v a⟫ = 0 := by nlinarith only [hμ0, hμ1, h1, ha, hb]
    have h3 : ⟪y₀, v c⟫ - ⟪y₀, v b⟫ = 0 := by nlinarith only [hμ0, h1, ha, hb, h2]
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, y₀ = ρ • N := by
    refine ⟨⟪N, N⟫⁻¹ * ⟪y₀, N⟫, ?_⟩
    have := frame_identity (e := e) hy0u
    rw [← hNd, hy0e, zero_smul, add_zero] at this
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ hNN.ne', one_smul]
  have hρ0 : ρ ≠ 0 := by rintro rfl; exact hy0 (by rw [hρ, zero_smul])
  -- the row is positive
  have hr : 0 < ⟪y₀, F₀.toEuclideanLin (v c) + τ⟫ := by
    refine lt_of_le_of_ne (ge_of_tendsto' (ly.inner (𝕜 := ℝ) lD) fun k => ?_) hrow.symm
    have := old k c
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ s k * ⟪y k, D k⟫) (A.hs k)
  -- the normals of the side in the old and in the new shadow
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ³, z = fun k => ρ • cr (uo k) e := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : ℕ → ℝ³, z' = fun k => ρ • cr (u' k) (e + t k • f) := ⟨_, rfl⟩
  have lz : Tendsto z atTop (𝓝 y₀) := by
    rw [hz, hρ, hNd]; exact (tendsto_cross luo tendsto_const_nhds).const_smul ρ
  have let' : Tendsto (fun k => e + t k • f) atTop (𝓝 e) := by simpa using (tendsto_const_nhds (x := e)).add (A.lt.smul_const f)
  have lz' : Tendsto z' atTop (𝓝 y₀) := by
    rw [hz', hρ, hNd]; exact (tendsto_cross A.lu let').const_smul ρ
  have lψ : Tendsto (fun k => (t k)⁻¹ • (z' k - z k)) atTop (𝓝 (ρ • (cr w e + cr u f))) := by
    refine (((tendsto_cross lw (tendsto_const_nhds (x := e))).add (tendsto_cross A.lu (tendsto_const_nhds (x := f)))).const_smul ρ).congr fun k => ?_
    have h0 := (A.ht k).ne'
    rw [hz, hz']
    ext i; fin_cases i <;> simp [MinimalityExtra.cross] <;> field_simp <;> ring
  -- depths of the hidden vertex behind the side
  have hzu : ∀ k, ⟪z k, uo k⟫ = 0 := fun k => by rw [hz]; simp only [real_inner_smul_left, inner_cross_left_self, mul_zero]
  have hze : ∀ k, ⟪z k, e⟫ = 0 := fun k => by rw [hz]; simp only [real_inner_smul_left, inner_cross_right_self, mul_zero]
  have hz'u : ∀ k, ⟪z' k, u' k⟫ = 0 := fun k => by rw [hz']; simp only [real_inner_smul_left, inner_cross_left_self, mul_zero]
  have hz'e : ∀ k, ⟪z' k, e + t k • f⟫ = 0 := fun k => by rw [hz']; simp only [real_inner_smul_left, inner_cross_right_self, mul_zero]
  have het : ∀ k, e + t k • f = (v b + t k • d b) - (v a + t k • d a) := fun k => by rw [he, hf]; module
  have depth : ∀ k, ⟪z k, v a - v c⟫ = (1 + M * t k) * ⟪z' k, (v a + t k • d a) - (v c + t k • d c)⟫ := fun k => by
    rw [hz, hz']
    simp only [real_inner_smul_left]
    rw [het, depth_eq, he, depth_eq, hdet k]; ring
  -- new solid
  have new : ∀ᶠ k in atTop, s k * ⟪z' k, (F k).toEuclideanLin (v c + t k • d c) + σ k⟫ ≤
      ⟪z' k, (v a + t k • d a) - (v c + t k • d c)⟫ := by
    have h1 : ∀ᶠ k in atTop, ∀ j, j ≠ a → j ≠ b → ¬
        ⟪z' k, v c + t k • d c⟫ + s k * ⟪z' k, (F k).toEuclideanLin (v c + t k • d c) + σ k⟫ < ⟪z' k, v j + t k • d j⟫ := by
      rw [eventually_all]
      intro j
      by_cases hjc : j = c
      · subst hjc
        filter_upwards [(A.lrow lz' j).eventually_const_lt hr] with k hk _ _ h
        linarith only [h, mul_pos (A.hs k) hk]
      · rcases (lim j).lt_or_eq with h | h
        · exact (A.not_far lz' h).mono fun k h1 _ _ => h1
        · refine Eventually.of_forall fun k ha hb => ?_
          rcases honly y₀ hy0 hy0u lim j h with h | h | h
          exacts [absurd h ha, absurd h hb, absurd h hjc]
    filter_upwards [h1, lz'.eventually_ne hy0] with k hk hk0
    obtain ⟨j, hj⟩ := A.pass k _ hk0 (hz'u k) c
    have h2 := hz'e k
    rw [het, inner_sub_right] at h2
    rw [inner_sub_right]
    by_cases ha : j = a
    · rw [ha] at hj; linarith
    · by_cases hb : j = b
      · rw [hb] at hj; linarith
      · exact absurd hj (hk j ha hb)
  -- old solid
  have oldz : ∀ᶠ k in atTop, ⟪z k, v a - v c⟫ ≤ s k * ⟪z k, D k⟫ := by
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ³, g = fun k => ⟪uo k, uo k⟫ • e - ⟪uo k, e⟫ • uo k := ⟨_, rfl⟩
    have lg : Tendsto g atTop (𝓝 (⟪u, u⟫ • e - ⟪u, e⟫ • u)) := by
      rw [hg]
      exact ((luo.inner (𝕜 := ℝ) luo).smul_const e).sub ((luo.inner (𝕜 := ℝ) (tendsto_const_nhds (x := e))).smul luo)
    have g1 : ⟪⟪u, u⟫ • e - ⟪u, e⟫ • u, e⟫ = ⟪N, N⟫ := by
      rw [hNd]; simp only [inner3]; simp [MinimalityExtra.cross]; ring
    have g2 : ⟪⟪u, u⟫ • e - ⟪u, e⟫ • u, u⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm u e]; ring
    have ea : v a - v c = q • u - μ • e := by
      have : v c = (1 - μ) • v a + μ • v b - q • u := by rw [← hq]; abel
      rw [this, he]; module
    have eb : v b - v c = v a - v c + e := by rw [he]; abel
    have la := (lg.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v a - v c))).sub (A.ls.mul (lg.inner (𝕜 := ℝ) lD))
    have lb := (lg.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v b - v c))).sub (A.ls.mul (lg.inner (𝕜 := ℝ) lD))
    have ha : ⟪⟪u, u⟫ • e - ⟪u, e⟫ • u, v a - v c⟫ - 0 * ⟪⟪u, u⟫ • e - ⟪u, e⟫ • u, F₀.toEuclideanLin (v c) + τ⟫ < 0 := by
      rw [ea, inner_sub_right, inner_smul_right, inner_smul_right, g1, g2]
      linarith [mul_pos hμ0 hNN]
    have hb : 0 < ⟪⟪u, u⟫ • e - ⟪u, e⟫ • u, v b - v c⟫ - 0 * ⟪⟪u, u⟫ • e - ⟪u, e⟫ • u, F₀.toEuclideanLin (v c) + τ⟫ := by
      rw [eb, ea, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, g1, g2]
      linarith [mul_pos (sub_pos.2 hμ1) hNN]
    have lA : Tendsto (fun k => ρ⁻¹ * ⟪y k, cr (uo k) e⟫) atTop (𝓝 (ρ⁻¹ * ⟪y₀, N⟫)) := by
      rw [hNd]; exact (ly.inner (𝕜 := ℝ) (tendsto_cross luo (tendsto_const_nhds (x := e)))).const_mul _
    have hA : 0 < ρ⁻¹ * ⟪y₀, N⟫ := by
      rw [hρ, real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hρ0, one_mul]; exact hNN
    filter_upwards [la.eventually_lt_const ha, lb.eventually_const_lt hb, lA.eventually_const_lt hA] with k h1 h2 h3
    obtain ⟨α, hα⟩ : ∃ α, α = ρ⁻¹ * ⟪y k, cr (uo k) e⟫ := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = ⟪y k, e⟫ := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L, L = ⟪cr (uo k) e, cr (uo k) e⟫ := ⟨_, rfl⟩
    have hL0 : 0 ≤ L := by rw [hL]; exact real_inner_self_nonneg
    rw [← hα] at h3
    have dec : L • y k = α • z k + β • g k := by
      rw [hL, frame_identity (hyu k), ← hβ, hz, hg]
      simp only
      rw [smul_smul, hα, mul_right_comm, inv_mul_cancel₀ hρ0, one_mul]
    have pull : ∀ x, L * ⟪y k, x⟫ = α * ⟪z k, x⟫ + β * ⟪g k, x⟫ := fun x => by
      rw [← real_inner_smul_left, dec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have oa : ⟪y k, v a - v c⟫ ≤ s k * ⟪y k, D k⟫ := by rw [inner_sub_right]; linarith [old k a]
    have ob : ⟪y k, v b - v c⟫ ≤ s k * ⟪y k, D k⟫ := by rw [inner_sub_right]; linarith [old k b]
    have oa' := mul_le_mul_of_nonneg_left oa hL0
    have ob' := mul_le_mul_of_nonneg_left ob hL0
    rw [mul_left_comm, pull, pull] at oa' ob'
    have hzb : ⟪z k, v b - v c⟫ = ⟪z k, v a - v c⟫ := by rw [eb, inner_add_right, hze, add_zero]
    rw [hzb] at ob'
    refine le_of_mul_le_mul_left (a := α) ?_ h3
    rcases le_total 0 β with hb0 | hb0
    · have := mul_nonneg hb0 h2.le
      linarith
    · have := mul_nonneg_of_nonpos_of_nonpos hb0 h1.le
      linarith
  have fin := compare_rows A.ht A.hs A.lt A.lF (x := v c) (e := d c) A.lσ lK lz lψ M (by
    filter_upwards [new, oldz] with k h1 h2
    rw [hD', ← sub_nonneg] at *
    have h3 : 0 ≤ 1 + M * t k := by have := mul_nonneg hM (A.ht k).le; linarith
    have := mul_le_mul_of_nonneg_left (sub_nonneg.1 h1) h3
    rw [← depth] at this
    linarith)
  rw [hρ, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left] at fin
  rw [hρ, real_inner_smul_left] at hr
  obtain ⟨X, hX⟩ : ∃ X, X = ⟪cr w e + cr u f, F₀.toEuclideanLin (v c) + τ⟫ + ⟪N, F₀.toEuclideanLin (d c) + κ⟫ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ⟪N, F₀.toEuclideanLin (v c) + τ⟫ := ⟨_, rfl⟩
  rw [← hX, ← hY] at hMc
  rw [← hY] at hr fin
  have h1 : ρ * X + M * (ρ * Y) ≤ 0 := by rw [hX]; linarith
  have h2 : |ρ| * |X| < |ρ| * (M * |Y|) := mul_lt_mul_of_pos_left hMc (abs_pos.2 hρ0)
  have h3 : |ρ| * |Y| = ρ * Y := by rw [← abs_mul, abs_of_pos hr]
  have h4 := neg_abs_le (ρ * X)
  rw [abs_mul] at h4
  nlinarith only [hM, h1, h2, h3, h4]

/-- If the two copies coincide in the limit, the difference of the poses has a limit direction `E₀`, and this gives a free
motion of the limit solid. This is `exists_free_motion` with the limit of the offsets. -/
theorem exists_free_motion_offset {n : ℕ} [Nonempty (Fin n)] {v : Fin n → ℝ³} {w : ℕ → Fin n → ℝ³}
    {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} {R : M₃} (hR : R ∈ SO3) (lw : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (v i)))
    (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3) (lRi : Tendsto Ri atTop (𝓝 R)) (lRo : Tendsto Ro atTop (𝓝 R))
    (hp : ∀ k, Pass (w k) (Ri k) (o k) (Ro k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (s : ℕ → ℝ) (E : ℕ → M₃) (E₀ : M₃) (ω τ : ℝ³), (∀ k, 0 < s k) ∧
      Tendsto E atTop (𝓝 E₀) ∧ (∀ k, Ri (φ k) = Ro (φ k) + s k • E k) ∧
      (∀ x, E₀.toEuclideanLin x = R.toEuclideanLin (MinimalityExtra.cross ω x)) ∧ E₀ ≠ 0 ∧
      (∃ p : ℝ², Tendsto (fun k => (s k)⁻¹ • o (φ k)) atTop (𝓝 p) ∧ τ = Rᵀ.toEuclideanLin !₂[p 0, p 1, 0]) ∧ IsFreeMotion v (viewOf R) ω τ := by
  have hd : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0) := by simpa using lRi.sub lRo
  let D : ℕ → M₃ × ℝ² := fun k => (Ri k - Ro k, o k)
  have hD : ∀ k, 0 < ‖D k‖ := by
    intro k
    rw [norm_pos_iff]
    intro h0
    have h1 : Ri k - Ro k = 0 := congrArg Prod.fst h0
    have h2 := hp k
    rw [sub_eq_zero.1 h1] at h2
    exact h2.rotations_ne
  let E : ℕ → M₃ × ℝ² := fun k => ‖D k‖⁻¹ • D k
  have hE : ∀ k, E k ∈ Metric.sphere (0 : M₃ × ℝ²) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hD k).ne']
  have hEin : ∀ k (m : ℝ²), m ≠ 0 → ∃ i, (∀ j, ⟪m, sh (Ro k) (w k j)⟫ ≤ ⟪m, sh (Ro k) (w k i)⟫) ∧
      ⟪m, (E k).2 + sh (E k).1 (w k i)⟫ < 0 := by
    intro k m hm
    obtain ⟨i, hi, hlt⟩ := (hp k).exists_extreme_inward hm
    refine ⟨i, hi, ?_⟩
    have : (E k).2 + sh (E k).1 (w k i) = ‖D k‖⁻¹ • (o k + sh (Ri k - Ro k) (w k i)) := by
      rw [smul_add, ← sh_smul]; rfl
    rw [this, inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (hD k)) hlt
  have hanti : ∀ k, (E k).1ᵀ * Ro k + (Ro k)ᵀ * (E k).1 = -((E k).1ᵀ * (Ri k - Ro k)) := by
    intro k
    have e1 : (E k).1 = ‖D k‖⁻¹ • (Ri k - Ro k) := rfl
    have e2 : (Ri k - Ro k)ᵀ * Ro k + (Ro k)ᵀ * (Ri k - Ro k)
        = -((Ri k - Ro k)ᵀ * (Ri k - Ro k)) := by
      simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
        transpose_mul_self_of_mem (hRi k), transpose_mul_self_of_mem (hRo k)]
      abel
    rw [e1, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, e2,
      smul_neg]
  obtain ⟨⟨B, τ⟩, hBτ, φ, hφ, lE⟩ := (isCompact_sphere (0 : M₃ × ℝ²) 1).tendsto_subseq hE
  have hφ' := hφ.tendsto_atTop
  have lB : Tendsto (fun k => (E (φ k)).1) atTop (𝓝 B) := (continuous_fst.tendsto _).comp lE
  have lτ : Tendsto (fun k => (E (φ k)).2) atTop (𝓝 τ) := (continuous_snd.tendsto _).comp lE
  have lR : Tendsto (fun k => Ro (φ k)) atTop (𝓝 R) := lRo.comp hφ'
  have lw' : ∀ i, Tendsto (fun k => w (φ k) i) atTop (𝓝 (v i)) := fun i => (lw i).comp hφ'
  have lBt : Tendsto (fun k => (E (φ k)).1ᵀ) atTop (𝓝 Bᵀ) := ((continuous_id.matrix_transpose).tendsto B).comp lB
  have lRt : Tendsto (fun k => (Ro (φ k))ᵀ) atTop (𝓝 Rᵀ) := ((continuous_id.matrix_transpose).tendsto R).comp lR
  have hB : Bᵀ * R + Rᵀ * B = 0 := by
    have l1 := (lBt.mul lR).add (lRt.mul lB)
    have l2 := (lBt.mul (hd.comp hφ')).neg
    rw [mul_zero, neg_zero] at l2
    exact tendsto_nhds_unique l1 (l2.congr fun k => (hanti (φ k)).symm)
  -- some extreme point does not move outward in the limit
  have hin : ∀ m : ℝ², ∃ i, (∀ j, ⟪m, sh R (v j)⟫ ≤ ⟪m, sh R (v i)⟫) ∧ ⟪m, τ + sh B (v i)⟫ ≤ 0 := by
    intro m
    by_cases hm0 : m = 0
    · exact ⟨Classical.arbitrary _, by simp [hm0]⟩
    by_contra hm
    push Not at hm
    have hev : ∀ᶠ k in atTop, ∀ i, ¬ ((∀ j, ⟪m, sh (Ro (φ k)) (w (φ k) j)⟫ ≤
        ⟪m, sh (Ro (φ k)) (w (φ k) i)⟫) ∧ ⟪m, (E (φ k)).2 + sh (E (φ k)).1 (w (φ k) i)⟫ < 0) := by
      rw [eventually_all]
      intro i
      by_cases hi : ∀ j, ⟪m, sh R (v j)⟫ ≤ ⟪m, sh R (v i)⟫
      · have l : Tendsto (fun k => ⟪m, (E (φ k)).2 + sh (E (φ k)).1 (w (φ k) i)⟫) atTop
            (𝓝 ⟪m, τ + sh B (v i)⟫) := tendsto_const_nhds.inner (lτ.add (tendsto_sh lB (lw' i)))
        filter_upwards [l.eventually (lt_mem_nhds (hm i hi))] with k hk h2
        exact lt_asymm hk h2.2
      · push Not at hi
        obtain ⟨j, hj⟩ := hi
        have l : ∀ i, Tendsto (fun k => ⟪m, sh (Ro (φ k)) (w (φ k) i)⟫) atTop (𝓝 ⟪m, sh R (v i)⟫) :=
          fun i => tendsto_const_nhds.inner (tendsto_sh lR (lw' i))
        filter_upwards [(l i).eventually_lt (l j) hj] with k hk h2
        exact absurd (h2.1 j) (not_le.mpr hk)
    obtain ⟨k, hk⟩ := hev.exists
    obtain ⟨i, hi⟩ := hEin (φ k) m hm0
    exact hk i hi
  have hB0 : B ≠ 0 := by
    rintro rfl
    obtain ⟨i, -, hi⟩ := hin τ
    have h3 : sh 0 (v i) = 0 := by ext j; fin_cases j <;> simp [sh_eq]
    rw [h3, add_zero] at hi
    have hτ : τ = 0 := by
      rw [real_inner_self_eq_norm_sq] at hi
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hi (sq_nonneg _)))
    rw [hτ, mem_sphere_zero_iff_norm] at hBτ
    simp at hBτ
  have hRR' : R * Rᵀ = 1 := mul_transpose_self_of_mem hR
  have hBA : R * (Rᵀ * B) = B := by rw [← Matrix.mul_assoc, hRR', Matrix.one_mul]
  obtain ⟨ω, hω⟩ := exists_cross (A := Rᵀ * B) (by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]; exact hB)
  have hBω : ∀ x, B.toEuclideanLin x = R.toEuclideanLin (MinimalityExtra.cross ω x) := fun x => by
    rw [← hω, ← MinimalityExtra.tel_mul, hBA]
  refine ⟨φ, hφ, fun k => ‖D (φ k)‖, fun k => (E (φ k)).1, B, ω, Rᵀ.toEuclideanLin !₂[τ 0, τ 1, 0], fun k => hD _, lB,
    fun k => ?_, hBω, hB0, ⟨τ, lτ, rfl⟩, viewOf_ne_zero hR, ?_, fun n hn => ?_⟩
  · change Ri (φ k) = Ro (φ k) + ‖D (φ k)‖ • (‖D (φ k)‖⁻¹ • (Ri (φ k) - Ro (φ k)))
    rw [smul_smul, mul_inv_cancel₀ (hD _).ne', one_smul, add_sub_cancel]
  · rintro rfl
    apply hB0
    have h0 : ∀ x, B.toEuclideanLin x = 0 := fun x => by
      rw [hBω]
      have : MinimalityExtra.cross 0 x = 0 := by ext i; fin_cases i <;> simp [MinimalityExtra.cross]
      rw [this, map_zero]
    exact Matrix.toEuclideanLin.injective (by ext1 x; rw [h0, map_zero]; rfl)
  · obtain ⟨m, hm, hnm⟩ := exists_screen hR hn
    obtain ⟨i, hi, hle⟩ := hin m
    refine ⟨i, fun j => by rw [← hm, ← hm]; exact hi j, ?_⟩
    have e1 : ⟪n, MinimalityExtra.cross ω (v i)⟫ = ⟪m, sh B (v i)⟫ := by
      rw [← hm, sh, sh, hBω]
    have e2 : ⟪n, Rᵀ.toEuclideanLin !₂[τ 0, τ 1, 0]⟫ = ⟪m, τ⟫ := by
      rw [← hm, sh, ← MinimalityExtra.tel_mul, hRR']
      congr 1
      ext k; fin_cases k <;> simp [proj_xy]
    rw [inner_add_right, e1, e2, add_comm, ← inner_add_right]
    exact hle

theorem crossMatrix_tel (ω x : ℝ³) : (crossMatrix ω).toEuclideanLin x = cr ω x := by
  ext i; fin_cases i <;> simp [crossMatrix, MinimalityExtra.cross, tel_apply] <;> ring

theorem exists_dominating {H : Type*} [Finite H] (X Y : H → ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ c, Y c ≠ 0 → |X c| < M * |Y c| := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun c => (|X c| + 1) / |Y c|
  refine ⟨|M|, abs_nonneg _, fun c hc => ?_⟩
  have h1 := abs_pos.2 hc
  have h2 := (div_le_iff₀ h1).1 ((hM c).trans (le_abs_self M))
  linarith

/-- **No passages of `v + t d` tend to a free motion that `d` closes.** -/
theorem Approach.false {v d : Fin n → ℝ³} {t s : ℕ → ℝ} {F : ℕ → M₃} {F₀ : M₃} {σ u' : ℕ → ℝ³} {τ u ω : ℝ³}
    (A : Approach v d t s F F₀ σ τ u' u) (hv : SpansNopert v) (hF₀ : ∀ x, F₀.toEuclideanLin x = cr ω x)
    {Q : ℕ → M₃} (hQ : ∀ k, Q k ∈ SO3) (hQF : ∀ k x, (Q k).toEuclideanLin x = x + s k • (F k).toEuclideanLin x)
    (hrim : HasSimpleRim v u) (hc : ClosesFreeMotion v d u ω τ) : False := by
  classical
  obtain ⟨w, ω', τ', H1, H2⟩ := hc
  obtain ⟨a, b, hside, hind⟩ := hrim
  let H := {c // IsOnRim v u c ∧ ¬ IsCorner v u c}
  obtain ⟨p, hp⟩ := exists_dual hind
  obtain ⟨M, hM, hMc⟩ := exists_dominating
    (fun c : H => ⟪cr w (v (b c) - v (a c)) + cr u (d (b c) - d (a c)), F₀.toEuclideanLin (v c) + τ⟫ +
      ⟪cr u (v (b c) - v (a c)), F₀.toEuclideanLin (d c) + (cr ω' (v c) + τ')⟫)
    (fun c : H => ⟪cr u (v (b c) - v (a c)), F₀.toEuclideanLin (v c) + τ⟫)
  -- the old view
  obtain ⟨S, hS⟩ : ∃ S : ℕ → H → ℝ, S = fun k (c : H) => (1 + M * t k) * ⟪u' k, cr ((v (b c) + t k • d (b c)) - (v (a c) + t k • d (a c)))
      ((v c + t k • d c) - (v (a c) + t k • d (a c)))⟫ - ⟪u' k - t k • w, cr (v (b c) - v (a c)) (v c - v (a c))⟫ := ⟨_, rfl⟩
  have lS : ∀ c, Tendsto (fun k => (t k)⁻¹ * S k c) atTop (𝓝 0) := by
    intro c
    have x0 := fun x : ℝ³ => tendsto_const_nhds (x := x) (f := (atTop : Filter ℕ))
    have l1 := A.lu.inner (𝕜 := ℝ) (((tendsto_cross (x0 (d (b c) - d (a c))) (x0 (v c - v (a c)))).add
      (tendsto_cross (x0 (v (b c) - v (a c))) (x0 (d c - d (a c))))).add
        (A.lt.smul (tendsto_cross (x0 (d (b c) - d (a c))) (x0 (d c - d (a c))))))
    have l2 := (A.lu.inner (𝕜 := ℝ) (tendsto_cross ((A.lw (b c)).sub (A.lw (a c))) ((A.lw c).sub (A.lw (a c))))).const_mul M
    have l3 := (l1.add l2).add ((x0 w).inner (𝕜 := ℝ) (x0 (cr (v (b c) - v (a c)) (v c - v (a c)))))
    have hu0 : ⟪u, cr (v (b c) - v (a c)) (v c - v (a c))⟫ = 0 := by
      obtain ⟨-, ⟨μ, q, -, -, hq⟩, -⟩ := hside c c.2.1 c.2.2
      rw [normal_eq_smul hq, inner_smul_right, real_inner_comm, inner_cross_left_self, mul_zero]
    have e := H1 _ _ _ (hside c c.2.1 c.2.2)
    rw [zero_smul, add_zero, hu0, mul_zero, add_zero, show ∀ x y z : ℝ³, ⟪u, x + y⟫ + ⟪w, z⟫ = ⟪w, z⟫ + ⟪u, x + y⟫ from fun _ _ _ => add_comm _ _, e] at l3
    refine l3.congr fun k => ?_
    have h0 := (A.ht k).ne'
    rw [hS]
    simp only [inner3]
    simp [MinimalityExtra.cross]
    field_simp
    ring
  obtain ⟨uo, huo⟩ : ∃ uo : ℕ → ℝ³, uo = fun k => u' k - t k • w + ∑ c, S k c • p c := ⟨_, rfl⟩
  have hdet : ∀ k (c : H), ⟪uo k, cr (v (b c) - v (a c)) (v c - v (a c))⟫ = (1 + M * t k) *
      ⟪u' k, cr ((v (b c) + t k • d (b c)) - (v (a c) + t k • d (a c))) ((v c + t k • d c) - (v (a c) + t k • d (a c)))⟫ := by
    intro k c
    rw [huo]
    simp only [inner_add_left, sum_inner, real_inner_smul_left, hp]
    simp [hS]
  have lwo : Tendsto (fun k => (t k)⁻¹ • (u' k - uo k)) atTop (𝓝 w) := by
    have h := (tendsto_const_nhds (x := w)).sub (tendsto_finsetSum Finset.univ fun c (_ : c ∈ Finset.univ) => (lS c).smul_const (p c))
    simp only [zero_smul, Finset.sum_const_zero, sub_zero] at h
    refine h.congr fun k => ?_
    have h0 := (A.ht k).ne'
    have e : u' k - uo k = t k • w - ∑ c, S k c • p c := by rw [huo]; simp only; abel
    rw [e, smul_sub, smul_smul, inv_mul_cancel₀ h0, one_smul, Finset.smul_sum]
    simp only [smul_smul]
  have luo : Tendsto uo atTop (𝓝 u) := by
    have h := A.lu.sub (A.lt.smul lwo)
    rw [zero_smul, sub_zero] at h
    refine h.congr fun k => ?_
    rw [smul_smul, mul_inv_cancel₀ (A.ht k).ne', one_smul]; abel
  -- the old pose
  have hts : ∀ k, 0 < t k * s k := fun k => mul_pos (A.ht k) (A.hs k)
  have lts : Tendsto (fun k => t k * s k) atTop (𝓝 0) := by simpa using A.lt.mul A.ls
  obtain ⟨P, hP⟩ : ∃ P : ℕ → M₃, P = fun k => (t k * s k)⁻¹ • ((1 : M₃) - rotCurve ω' (-(t k * s k))) := ⟨_, rfl⟩
  have lP : Tendsto P atTop (𝓝 (crossMatrix ω')) := by rw [hP]; exact tendsto_turn_quotient ω' hts lts
  obtain ⟨K, hK⟩ : ∃ K : Fin n → ℕ → ℝ³, K = fun i k => (P k).toEuclideanLin ((Q k).toEuclideanLin (v i)) + τ' := ⟨_, rfl⟩
  have lK : ∀ i, Tendsto (K i) atTop (𝓝 (cr ω' (v i) + τ')) := by
    intro i
    have l1 : Tendsto (fun k => (Q k).toEuclideanLin (v i)) atTop (𝓝 (v i)) := by
      have := (tendsto_const_nhds (x := v i)).add (A.ls.smul (tendsto_tel A.lF (tendsto_const_nhds (x := v i))))
      rw [zero_smul, add_zero] at this
      exact this.congr fun k => (hQF k _).symm
    rw [hK, ← crossMatrix_tel]
    exact (tendsto_tel lP l1).add_const τ'
  have bad : ∀ k, ∃ y : ℝ³, ‖y‖ = 1 ∧ ⟪y, uo k⟫ = 0 ∧ ∃ i, ∀ j, ⟪y, v j⟫ ≤
      ⟪y, v i⟫ + s k * ⟪y, (F k).toEuclideanLin (v i) + σ k - t k • K i k⟫ := by
    intro k
    obtain ⟨y, hy, hyu, i, hi⟩ := exists_bad_row hv (uo k) (mul_mem (Hinge.rotCurve_mem ω' (-(t k * s k))) (hQ k))
      (s k • σ k - (t k * s k) • τ')
    refine ⟨y, hy, hyu, i, fun j => (hi j).trans (le_of_eq ?_)⟩
    have e1 : (rotCurve ω' (-(t k * s k))).toEuclideanLin ((Q k).toEuclideanLin (v i)) =
        (Q k).toEuclideanLin (v i) - (t k * s k) • (P k).toEuclideanLin ((Q k).toEuclideanLin (v i)) := by
      rw [hP]
      simp only [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply]
      rw [smul_smul, mul_inv_cancel₀ (hts k).ne', one_smul]
      simp
    rw [MinimalityExtra.tel_mul, e1, hK]
    simp only
    generalize (P k).toEuclideanLin ((Q k).toEuclideanLin (v i)) = z
    rw [hQF]
    simp only [inner_add_right, inner_sub_right, inner_smul_right]
    ring
  choose y hy hyu i hi using bad
  obtain ⟨i₀, φ, hφ, hiφ⟩ := exists_const_subseq i
  obtain ⟨y₀, hy₀, χ, hχ, ly⟩ := (isCompact_sphere (0 : ℝ³) 1).tendsto_subseq (x := fun k => y (φ k)) (fun k => by simp [hy])
  have hy0 : y₀ ≠ 0 := by rintro rfl; simp at hy₀
  have lκ := hφ.tendsto_atTop.comp hχ.tendsto_atTop
  have A' := A.comp lκ
  have old : ∀ k j, ⟪y (φ (χ k)), v j⟫ ≤ ⟪y (φ (χ k)), v i₀⟫ + (s ∘ φ ∘ χ) k *
      ⟪y (φ (χ k)), ((F ∘ φ ∘ χ) k).toEuclideanLin (v i₀) + (σ ∘ φ ∘ χ) k - (t ∘ φ ∘ χ) k • (K i₀ ∘ φ ∘ χ) k⟫ := by
    intro k j
    have := hi (φ (χ k)) j
    rwa [hiφ] at this
  have ly' : Tendsto (fun k => y (φ (χ k))) atTop (𝓝 y₀) := ly
  have hy0u : ⟪y₀, u⟫ = 0 := by
    refine tendsto_nhds_unique (ly'.inner (𝕜 := ℝ) (luo.comp lκ)) ?_
    simp only [Function.comp_apply, hyu]
    exact tendsto_const_nhds
  have lD := ((tendsto_tel A'.lF (tendsto_const_nhds (x := v i₀))).add A'.lσ).sub (A'.lt.smul ((lK i₀).comp lκ))
  have lim : ∀ j, ⟪y₀, v j⟫ ≤ ⟪y₀, v i₀⟫ := fun j => by
    have l0 := (ly'.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v i₀))).add (A'.ls.mul (ly'.inner (𝕜 := ℝ) lD))
    rw [zero_mul, add_zero] at l0
    exact le_of_tendsto_of_tendsto' (ly'.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v j))) l0 fun k => old k j
  have hr : 0 ≤ ⟪y₀, F₀.toEuclideanLin (v i₀) + τ⟫ := by
    have l0 := ly'.inner (𝕜 := ℝ) lD
    rw [zero_smul, sub_zero] at l0
    refine ge_of_tendsto' l0 fun k => ?_
    have := old k i₀
    exact nonneg_of_mul_nonneg_right (by linarith) (A'.hs k)
  by_cases hrow : ⟪y₀, F₀.toEuclideanLin (v i₀) + τ⟫ = 0
  · obtain ⟨hcor, ψ, h1, h2, h3⟩ := H2 i₀ y₀ hy0 hy0u lim (by rw [← hF₀]; exact hrow)
    exact A'.corner hcor ly' hy0 ((lK i₀).comp lκ) (fun k => hyu _) (lwo.comp lκ) old h1 h2 (by rw [hF₀, hF₀]; exact h3)
  · by_cases hcor : IsCorner v u i₀
    · exact hrow (le_antisymm (A'.corner_nonpos hcor hy0u lim) hr)
    · have hrimc : IsOnRim v u i₀ := ⟨y₀, hy0, hy0u, lim⟩
      have hb := hside i₀ hrimc hcor
      have hN : cr u (v (b i₀) - v (a i₀)) ≠ 0 := by
        intro h0
        obtain ⟨-, ⟨μ, q, -, -, hq⟩, -⟩ := hb
        have := hind.ne_zero ⟨i₀, hrimc, hcor⟩
        exact this (by simp only; rw [normal_eq_smul hq, h0, smul_zero])
      have hN' : ⟪cr u (v (b i₀) - v (a i₀)), F₀.toEuclideanLin (v i₀) + τ⟫ ≠ 0 := by
        intro h0
        obtain ⟨-, ⟨μ, q, hμ0, hμ1, hq⟩, -⟩ := hb
        have h1 := congrArg (fun x => ⟪y₀, x⟫) hq
        simp only [inner_add_right, inner_smul_right, hy0u] at h1
        have ha := lim (a i₀)
        have hb := lim (b i₀)
        have hy0e : ⟪y₀, v (b i₀) - v (a i₀)⟫ = 0 := by
          rw [inner_sub_right]
          have h2 : ⟪y₀, v i₀⟫ - ⟪y₀, v (a i₀)⟫ = 0 := by nlinarith only [hμ0, hμ1, h1, ha, hb]
          have h3 : ⟪y₀, v i₀⟫ - ⟪y₀, v (b i₀)⟫ = 0 := by nlinarith only [hμ0, h1, ha, hb, h2]
          linarith
        have h2 := congrArg (fun x => ⟪x, F₀.toEuclideanLin (v i₀) + τ⟫) (frame_identity (e := v (b i₀) - v (a i₀)) hy0u)
        simp only [hy0e, zero_smul, add_zero, real_inner_smul_left, h0, mul_zero] at h2
        exact (mul_ne_zero (real_inner_self_pos.2 hN).ne' hrow) h2
      exact A'.hidden hb ly' hy0 ((lK i₀).comp lκ) (fun k => hyu _) (luo.comp lκ) (lwo.comp lκ) old hN hM
        (fun k => hdet _ ⟨i₀, hrimc, hcor⟩) hrow (hMc ⟨i₀, hrimc, hcor⟩ hN')

/-- No passages of `v + t d` with coincident limit, if `d` closes the free motions. -/
theorem no_limit_of_closesFreeMotion {v d : Fin n → ℝ³} (hv : SpansNopert v) {t : ℕ → ℝ} (ht : ∀ k, 0 < t k)
    (lt : Tendsto t atTop (𝓝 0)) {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3)
    (hp : ∀ k, Pass (fun i => v i + t k • d i) (Ri k) (o k) (Ro k)) {R : M₃} (hR : R ∈ SO3)
    (lRi : Tendsto Ri atTop (𝓝 R)) (lRo : Tendsto Ro atTop (𝓝 R))
    (hc : ∀ u ω τ, IsFreeMotion v u ω τ → HasSimpleRim v u ∧ ClosesFreeMotion v d u ω τ) : False := by
  have := nonempty_of_spans hv.interior_nonempty
  have lw : ∀ i, Tendsto (fun k => v i + t k • d i) atTop (𝓝 (v i)) := fun i => by
    simpa using (tendsto_const_nhds (x := v i)).add (lt.smul_const (d i))
  obtain ⟨φ, hφ, s, E, E₀, ω, τ, hs, lE, hE, hE₀, hE0, ⟨p, lp, hτ⟩, hfree⟩ := exists_free_motion_offset hR lw hRi hRo lRi lRo hp
  have tφ := hφ.tendsto_atTop
  have trT : ∀ {T : ℕ → M₃} {T₀ : M₃}, Tendsto T atTop (𝓝 T₀) → Tendsto (fun k => (T k)ᵀ) atTop (𝓝 T₀ᵀ) := fun h =>
    ((continuous_id.matrix_transpose).tendsto _).comp h
  have lRt := trT (lRo.comp tφ)
  have ls : Tendsto s atTop (𝓝 0) := by
    have l1 : Tendsto (fun k => s k • E k) atTop (𝓝 0) := by
      have := (lRi.comp tφ).sub (lRo.comp tφ)
      rw [sub_self] at this
      exact this.congr fun k => by simp only [Function.comp_apply]; rw [hE k, add_sub_cancel_left]
    have l2 := l1.norm.div lE.norm (norm_ne_zero_iff.2 hE0)
    rw [norm_zero, zero_div] at l2
    refine l2.congr' ((lE.eventually_ne hE0).mono fun k hk => ?_)
    simp only [Pi.div_apply]
    rw [norm_smul, Real.norm_of_nonneg (hs k).le, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hk)]
  have hQF : ∀ k x, ((Ro (φ k))ᵀ * Ri (φ k)).toEuclideanLin x = x + s k • ((Ro (φ k))ᵀ * E k).toEuclideanLin x := by
    intro k x
    rw [hE k, Matrix.mul_add, transpose_mul_self_of_mem (hRo _), Matrix.mul_smul, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply]
    simp
  have llift : ∀ {q : ℕ → ℝ²} {q₀ : ℝ²}, Tendsto q atTop (𝓝 q₀) → Tendsto (fun k => (!₂[q k 0, q k 1, 0] : ℝ³)) atTop (𝓝 !₂[q₀ 0, q₀ 1, 0]) := by
    intro q q₀ h
    have c : Continuous fun q : ℝ² => (!₂[q 0, q 1, 0] : ℝ³) := by fun_prop
    exact (c.tendsto q₀).comp h
  have A : Approach v d (t ∘ φ) s (fun k => (Ro (φ k))ᵀ * E k) (Rᵀ * E₀)
      (fun k => (Ro (φ k))ᵀ.toEuclideanLin !₂[((s k)⁻¹ • o (φ k)) 0, ((s k)⁻¹ • o (φ k)) 1, 0]) τ
      (fun k => viewOf (Ro (φ k))) (viewOf R) := by
    refine ⟨fun k => ht _, hs, lt.comp tφ, ls, lRt.mul lE, ?_, tendsto_tel lRt tendsto_const_nhds, viewOf_ne_zero hR, ?_⟩
    · rw [hτ]; exact tendsto_tel lRt (llift lp)
    · intro k y hy0 hyu i
      obtain ⟨j, hj⟩ := (hp (φ k)).row (hRo _) hy0 hyu i
      refine ⟨j, lt_of_eq_of_lt ?_ hj⟩
      rw [hQF, ← inner_smul_right, ← inner_add_right]
      congr 1
      have e : (!₂[((s k)⁻¹ • o (φ k)) 0, ((s k)⁻¹ • o (φ k)) 1, 0] : ℝ³) = (s k)⁻¹ • !₂[o (φ k) 0, o (φ k) 1, 0] := by
        ext l; fin_cases l <;> simp
      rw [e, map_smul, smul_add, smul_smul, mul_inv_cancel₀ (hs k).ne', one_smul]
      simp only [Function.comp_apply]
      abel
  obtain ⟨hrim, hcl⟩ := hc _ _ _ hfree
  refine A.false hv (fun x => ?_) (fun k => mul_mem (transpose_mem (hRo _)) (hRi (φ k))) hQF hrim hcl
  rw [MinimalityExtra.tel_mul, hE₀, ← MinimalityExtra.tel_mul, transpose_mul_self_of_mem hR]; simp

theorem _root_.MinimalityExtra.closingMoveKeepsNopertWithFreeMotions : ClosingMoveKeepsNopertWithFreeMotions := by
  intro n v d hv hc
  have := nonempty_of_spans hv.interior_nonempty
  obtain ⟨r, hr0, hint⟩ := VertexSplitting.exists_interior_nonempty hv.interior_nonempty
  have lim : ∀ {t : ℕ → ℝ}, Tendsto t atTop (𝓝 0) → ∀ i, Tendsto (fun k => v i + t k • d i) atTop (𝓝 (v i)) := fun lt i => by
    simpa using (tendsto_const_nhds (x := v i)).add (lt.smul_const (d i))
  by_contra hcon
  have key : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧ ¬ SpansNopert fun i => v i + t • d i := by
    intro k
    by_contra hk
    push Not at hk
    exact hcon ⟨1 / ((k : ℝ) + 1), by positivity, fun t ht => hk t ht.1 ht.2⟩
  choose t ht0 ht1 hbad using key
  have lt : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun k => (ht0 k).le) (fun k => (ht1 k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => Metric.tendsto_nhds.1 (lim lt i) r hr0)
  have pass : ∀ k, ∃ Ri ∈ SO3, ∃ Ro ∈ SO3, ∃ o, Pass (fun i => v i + t (k + N) • d i) Ri o Ro := by
    intro k
    by_contra hk
    refine hbad (k + N) ⟨not_coplanar_of_interior_range (hint _ fun i => ?_), fun hR => hk (exists_pass_of_isRupert hR)⟩
    rw [← dist_eq_norm]; exact hN _ (Nat.le_add_left _ _) i
  choose Ri hRi Ro hRo o hp using pass
  have lt' : Tendsto (fun k => t (k + N)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat N).2 lt
  obtain ⟨φ, hφ, A, hA, R, hR, o₀, lA, lR, lo, hfit⟩ := exists_limit_pose (lim lt') hRi hRo hp
  have t1 := hφ.tendsto_atTop
  by_cases hAR : A = R
  · subst hAR
    exact no_limit_of_closesFreeMotion hv (fun k => ht0 (φ k + N)) (lt'.comp t1) (fun k => hRi (φ k)) (fun k => hRo (φ k))
      (fun k => hp (φ k)) hA lA lR hc.2
  · exact no_limit_of_closesFit hv (fun k => ht0 (φ k + N)) (lt'.comp t1) (fun k => hRi (φ k)) (fun k => hRo (φ k))
      (fun k => hp (φ k)) lA lR lo (hc.1 A hA R hR o₀ hfit hAR)

/-! ## Not isolated -/

theorem _root_.MinimalityExtra.closableNopertIsNotIsolated : ClosableNopertIsNotIsolated := by
  rintro n v d hc hd ⟨hv, ε, hε, hi⟩
  obtain ⟨ε₁, hε₁, H₁⟩ := eventually_similar hv
  obtain ⟨ε₂, hε₂, H₂⟩ := closingMoveKeepsNopertWithFreeMotions n v d hv hc
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + ∑ i, ‖d i‖ := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = min (min ε ε₁ / C) ε₂ := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (div_pos (lt_min hε hε₁) hC0) hε₂
  have key : ∀ t ∈ Set.Ioo 0 η, ∃ r : ℝ, ∀ i j, 2 * ⟪v i - v j, d i - d j⟫ + t * ‖d i - d j‖ ^ 2 = r * ‖v i - v j‖ ^ 2 := by
    intro t ht
    have hdist : ∀ i, dist (v i + t • d i) (v i) < min ε ε₁ := fun i => by
      have h1 := Finset.single_le_sum (f := fun j => ‖d j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      refine (mul_le_mul_of_nonneg_left (by linarith : ‖d i‖ ≤ C) ht.1.le).trans_lt ((lt_div_iff₀ hC0).mp ?_)
      exact ht.2.trans_le (by rw [hη]; exact min_le_left _ _)
    have h1 := H₂ t ⟨ht.1, ht.2.trans_le (by rw [hη]; exact min_le_right _ _)⟩
    obtain ⟨π, hπ⟩ := hi _ h1 fun i => (hdist i).trans_le (min_le_left _ _)
    obtain ⟨r, -, hr⟩ := similar_iff_exists_pos_dist_eq.1 (H₁ _ (fun i => (hdist i).trans_le (min_le_right _ _)) h1 π hπ)
    refine ⟨(r ^ 2 - 1) / t, fun i j => ?_⟩
    have h2 := congrArg (· ^ 2) (hr i j)
    simp only [dist_eq_norm, mul_pow] at h2
    have h3 : v i + t • d i - (v j + t • d j) = (v i - v j) + t • (d i - d j) := by module
    rw [h3, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_of_nonneg ht.1.le] at h2
    have h4 := ht.1.ne'
    field_simp
    linarith
  apply hd
  by_cases h0 : ∀ i j, v i - v j = 0
  · exact ⟨0, fun i j => by rw [h0 i j]; simp⟩
  · push Not at h0
    obtain ⟨p, q, hpq⟩ := h0
    have hp : (0 : ℝ) < ‖v p - v q‖ ^ 2 := pow_pos (norm_pos_iff.2 hpq) 2
    obtain ⟨r₁, h₁⟩ := key (η / 2) ⟨by linarith, by linarith⟩
    obtain ⟨r₂, h₂⟩ := key (η / 4) ⟨by linarith, by linarith⟩
    exact ⟨r₂ - r₁ / 2, fun i j => by linarith [h₁ i j, h₂ i j]⟩

/-- Independent functionals take the value `1` together. -/
theorem exists_all_one {W ι : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] [Fintype ι]
    {L : ι → Module.Dual ℝ W} (h : LinearIndependent ℝ L) : ∃ d, ∀ g, L g d = 1 := by
  classical
  obtain ⟨g, hg⟩ := h.repr.exists_extend
  refine ⟨(Module.evalEquiv ℝ W).symm (∑ c, (FunLike.evalLinearMap ℝ (ι →₀ ℝ) c) ∘ₗ g), fun c' => ?_⟩
  rw [Module.apply_evalEquiv_symm_apply]
  have h1 : g (L c') = Finsupp.single c' 1 := by
    have := LinearMap.congr_fun hg ⟨L c', Submodule.subset_span ⟨c', rfl⟩⟩
    rw [LinearMap.comp_apply] at this
    exact this.trans (h.repr_eq_single c' _ rfl)
  simp [LinearMap.sum_apply, h1, Finsupp.single_apply]

theorem _root_.MinimalityExtra.independentWallsDoNotIsolate : IndependentWallsDoNotIsolate := by
  intro n m v L hL h0 hc
  obtain ⟨d, hd⟩ := exists_all_one hL
  refine closableNopertIsNotIsolated n v d (hc d fun g => by rw [hd]; exact one_pos) fun hs => ?_
  have := h0 0 d hs
  rw [hd] at this
  exact one_ne_zero this

/-! ## The special case of a stretching -/

/-- The stretching `d = B v` closes a free motion under the condition of `StretchedNopertIsNopert`, if the rows with value
`0` are at corners. -/
theorem closesFreeMotion_of_stretch {v : Fin n → ℝ³} (hv : (interior (convexHull ℝ (Set.range v))).Nonempty) {B : M₃} (hB : Bᵀ = B)
    {u ω τ : ℝ³} (hu : u ≠ 0) {c : ℝ} (hc : 0 < c)
    (hform : ∀ x : ℝ³, ⟪x, u⟫ = 0 → ⟪cr ω x, B.toEuclideanLin x⟫ = -(c * ‖x‖ ^ 2))
    (hcor : ∀ i y, y ≠ 0 → ⟪y, u⟫ = 0 → (∀ j, ⟪y, v j⟫ ≤ ⟪y, v i⟫) → ⟪y, cr ω (v i) + τ⟫ = 0 → IsCorner v u i) :
    ClosesFreeMotion v (fun i => B.toEuclideanLin (v i)) u ω τ := by
  obtain ⟨z, e, he, hz⟩ := exists_inner_ball hv
  have huu : (⟪u, u⟫ : ℝ) ≠ 0 := (real_inner_self_pos.2 hu).ne'
  -- the symmetric form `S = Ω B - B Ω`
  obtain ⟨S, hS⟩ : ∃ S : ℝ³ → ℝ³, S = fun x => cr ω (B.toEuclideanLin x) - B.toEuclideanLin (cr ω x) := ⟨_, rfl⟩
  have cadd : ∀ x y, cr ω (x + y) = cr ω x + cr ω y := fun x y => by
    ext i; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring
  have csmul : ∀ (r : ℝ) x, cr ω (r • x) = r • cr ω x := fun r x => by
    ext i; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring
  have hadd : ∀ x y, S (x + y) = S x + S y := fun x y => by
    rw [hS]; simp only [map_add, cadd]; abel
  have hsmul : ∀ (r : ℝ) x, S (r • x) = r • S x := fun r x => by
    rw [hS]; simp only [map_smul, csmul, smul_sub]
  have form : ∀ x y, ⟪x, S y⟫ = -⟪cr ω x, B.toEuclideanLin y⟫ - ⟪cr ω y, B.toEuclideanLin x⟫ := fun x y => by
    have anti : ⟪x, cr ω (B.toEuclideanLin y)⟫ = -⟪cr ω x, B.toEuclideanLin y⟫ := by
      generalize B.toEuclideanLin y = z
      simp only [inner3]; simp [MinimalityExtra.cross]; ring
    rw [hS]
    simp only [inner_sub_right]
    rw [anti, ← inner_tel_symm hB x, real_inner_comm (cr ω y)]
  have hsymm : ∀ x y, ⟪x, S y⟫ = ⟪y, S x⟫ := fun x y => by rw [form, form]; ring
  have hdiag : ∀ x, ⟪x, u⟫ = 0 → ⟪x, S x⟫ = 2 * c * ‖x‖ ^ 2 := fun x hx => by
    rw [form, hform x hx]; ring
  have hpolar : ∀ x y, ⟪x, u⟫ = 0 → ⟪y, u⟫ = 0 → ⟪y, S x⟫ = 2 * c * ⟪y, x⟫ := fun x y hx hy => by
    have h1 := hdiag (x + y) (by rw [inner_add_left, hx, hy, add_zero])
    rw [hadd, inner_add_left, inner_add_right, inner_add_right, hdiag x hx, hdiag y hy, hsymm x y, norm_add_sq_real,
      real_inner_comm y x] at h1
    linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ³, α = ⟪u, u⟫⁻¹ • S u := ⟨_, rfl⟩
  have hgen : ∀ x y, ⟪y, u⟫ = 0 → ⟪y, S x⟫ = 2 * c * ⟪y, x⟫ + ⟪y, α⟫ * ⟪u, x⟫ := fun x y hy => by
    obtain ⟨x', hx'⟩ : ∃ x' : ℝ³, x' = x - (⟪u, u⟫⁻¹ * ⟪u, x⟫) • u := ⟨_, rfl⟩
    have h1 : ⟪x', u⟫ = 0 := by
      rw [hx', inner_sub_left, real_inner_smul_left, real_inner_comm x u]; field_simp; ring
    have h2 : x = x' + (⟪u, u⟫⁻¹ * ⟪u, x⟫) • u := by rw [hx']; abel
    have h3 : ⟪y, x'⟫ = ⟪y, x⟫ := by rw [hx', inner_sub_right, inner_smul_right, hy]; ring
    conv_lhs => rw [h2, hadd, hsmul, inner_add_right, inner_smul_right, hpolar x' y h1 hy, h3]
    rw [hα, inner_smul_right]; ring
  have hB' : ∀ i j, B i j = B j i := fun i j => congrFun (congrFun hB j) i
  refine ⟨B.toEuclideanLin u, cr α u, B.toEuclideanLin τ - (2 * c) • z, fun a b k hk => ?_, fun i y hy0 hyu hmax hrow =>
    ⟨hcor i y hy0 hyu hmax hrow, -B.toEuclideanLin y, ?_, fun j hj => ?_, ?_⟩⟩
  · obtain ⟨-, ⟨μ, q, -, -, hq⟩, -⟩ := hk
    have h1 : ⟪u, cr (v b - v a) (v k - v a)⟫ = 0 := by
      rw [normal_eq_smul hq, inner_smul_right, real_inner_comm, inner_cross_left_self, mul_zero]
    have h2 : ∀ x y : ℝ³, ⟪B.toEuclideanLin u, cr x y⟫ + ⟪u, cr (B.toEuclideanLin x) y + cr x (B.toEuclideanLin y)⟫ =
        (B 0 0 + B 1 1 + B 2 2) * ⟪u, cr x y⟫ := fun x y => by
      simp only [inner3]
      simp [MinimalityExtra.cross, tel_apply]
      rw [hB' 1 0, hB' 2 0, hB' 2 1]; ring
    rw [← map_sub, ← map_sub, h2, h1, mul_zero]
  · rw [inner_neg_left, inner_tel_symm hB]; ring
  · rw [inner_neg_left, inner_tel_symm hB, ← map_sub]; linarith
  · obtain ⟨j, hj⟩ := hz y
    have h1 : 0 < ⟪y, v i⟫ - ⟪y, z⟫ := by
      rw [inner_sub_right] at hj
      have := mul_pos he (norm_pos_iff.2 hy0)
      linarith [hmax j]
    have h2 := hgen (v i) y hyu
    rw [hS] at h2
    simp only [inner_sub_right] at h2
    have h3 : ⟪y, cr (cr α u) (v i)⟫ = ⟪y, u⟫ * ⟪α, v i⟫ - ⟪y, α⟫ * ⟪u, v i⟫ := by
      simp only [inner3]; simp [MinimalityExtra.cross]; ring
    simp only [inner_neg_left, inner_add_right, inner_sub_right, inner_smul_right, inner_tel_symm hB]
    rw [h3, hyu]
    linarith [mul_pos hc h1]

end Robust
