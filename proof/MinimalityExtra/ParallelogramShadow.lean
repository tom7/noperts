module

public import MinimalityExtra
public import Nopert
public import MinimalityExtra.SymmetricOpening
public import MinimalityExtra.AcuteCorner

/-!
# Passages near a pose with the same shadow, and parallelogram shadows

Proof of `ParallelogramShadowIsRupert`.

- `isRupert_of_move`: Rupert, if a moved copy of each vertex is seen inside a triangle of the solid or over an inner point.
- `isRupert_of_sides`: The first-order step. The inner copy starts at any orthogonal map `L` and translation for which its shadow is in the
  shadow of the solid. It then turns and moves with the velocities `ω`, `τ`, and the view tilts with the velocity `u'`. At each
  side that an inner vertex touches there is one strict linear inequality.
- `isRupert_of_corners`: The same for a shadow that fits corner on corner, with any number of corners.
- `isRupert_of_signs`: The parallelogram, with an explicit solution `r`, `α`, `β` of the inequalities.
- `nopert_parallelogramShadow`: Each parallelogram shadow of a nopert has the double normal.
- `parallelogramShadow_example`: A solid with 7 vertices that satisfies all hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace SameShadow

open Minimality SymOpen

/-! ### A finite move -/

theorem rot_surjective {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) :
    Function.Surjective (projL ∘ₗ R.toEuclideanLin) := by
  intro p
  refine ⟨R.transpose.toEuclideanLin !₂[p 0, p 1, 0], ?_⟩
  have h1 : R * R.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR.1
  have h2 : R.toEuclideanLin (R.transpose.toEuclideanLin !₂[p 0, p 1, 0]) = !₂[p 0, p 1, 0] := by
    rw [← MinimalityExtra.tel_mul, h1]; simp
  change proj_xy (R.toEuclideanLin (R.transpose.toEuclideanLin !₂[p 0, p 1, 0])) = p
  rw [h2]
  ext i; fin_cases i <;> simp [proj_xy]

/-- If each vertex, moved by `v ↦ L v + t` with `L` orthogonal, is seen along `w` strictly inside a triangle of the solid or over an
inner point of the solid, then the solid is Rupert. -/
theorem isRupert_of_move {V : Finset ℝ³} {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : L ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (t : ℝ³) {w : ℝ³} (hw : w ≠ 0)
    (h : ∀ v ∈ V, (∃ s : ℝ, L.toEuclideanLin v + t + s • w ∈ interior (convexHull ℝ (V : Set ℝ³))) ∨
      ∃ a ∈ convexHull ℝ (V : Set ℝ³), ∃ b ∈ convexHull ℝ (V : Set ℝ³), ∃ c ∈ convexHull ℝ (V : Set ℝ³),
        InTri w a b c (L.toEuclideanLin v + t)) :
    IsRupert V := by
  obtain ⟨R, hR, r, hr, hRw⟩ := exists_rotation_to_ez_pos w hw
  obtain ⟨R₁, hR₁, hR₁L⟩ := exists_rotation_same_shadow hR hL
  rw [isRupert_iff_shadows]
  refine ⟨R₁, hR₁, proj_xy (R.toEuclideanLin t), R, hR, ?_⟩
  set P : ℝ³ →ₗ[ℝ] ℝ² := projL ∘ₗ R.toEuclideanLin with hP
  have hPa : ∀ q, P q = proj_xy (R.toEuclideanLin q) := fun q => rfl
  set S := outerShadow R (convexHull ℝ (V : Set ℝ³)) with hS
  have hSe : S = P '' convexHull ℝ (V : Set ℝ³) := rfl
  have hSc : Convex ℝ S := by rw [hSe]; exact (convex_convexHull ℝ _).linear_image P
  have hPw : P w = 0 := by
    rw [hPa, hRw]; ext i; fin_cases i <;> simp [proj_xy, ez]
  have hpos : ∀ {a b : ℝ³}, 0 < det3 a b w → 0 < cross2 (P a) (P b) :=
    fun h => cross2_proj_rot_pos hR hr hRw h
  have key : ∀ v ∈ V, P (L.toEuclideanLin v + t) ∈ interior S := by
    intro v hv
    rcases h v hv with ⟨s, hs⟩ | ⟨a, ha, b, hb, c, hc, h0, h1, h2, h3⟩
    · have := (P.isOpenMap_of_finiteDimensional (rot_surjective hR)).image_interior_subset _ ⟨_, hs, rfl⟩
      rwa [map_add P _ (s • w), map_smul, hPw, smul_zero, add_zero] at this
    · have hm : P (L.toEuclideanLin v + t) ∈ interior (convexHull ℝ (Set.range (tri (P a) (P b) (P c)))) := by
        refine mem_interior_tri ?_ ?_ ?_ ?_ <;> rw [← map_sub, ← map_sub]
        exacts [hpos h0, hpos h1, hpos h2, hpos h3]
      refine interior_mono (convexHull_min ?_ hSc) hm
      rintro _ ⟨j, rfl⟩
      have hcase : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases hcase j with rfl | rfl | rfl
      exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩]
  let f : ℝ³ →ᵃ[ℝ] ℝ² := (projL ∘ₗ R₁.toEuclideanLin).toAffineMap +
    AffineMap.const ℝ ℝ³ (proj_xy (R.toEuclideanLin t))
  have hf : ∀ q, f q = proj_xy (R.toEuclideanLin t) + proj_xy (R₁.toEuclideanLin q) := by
    intro q; rw [add_comm]; rfl
  have hsub : convexHull ℝ (V : Set ℝ³) ⊆ f ⁻¹' interior S := by
    refine convexHull_min (fun q hq => ?_) (hSc.interior.affine_preimage f)
    have := key q hq
    rw [map_add, hPa, hPa, ← hR₁L, add_comm] at this
    rw [Set.mem_preimage, hf]
    exact this
  rintro _ ⟨q, hq, rfl⟩
  have := hsub hq
  rwa [Set.mem_preimage, hf] at this

/-! ### The first-order step -/

/-- The point `q` with the velocity `v` gets strictly to the left of the side from `a` to `b`, seen along the view `u` with the
velocity `u'`: It is there already, or it is seen on the line of the side and the velocities bring it to the left. -/
def Enters (u u' q v a b : ℝ³) : Prop :=
  0 < det3 (b - a) (q - a) u ∨
    (det3 (b - a) (q - a) u = 0 ∧ 0 < det3 (b - a) v u + det3 (b - a) (q - a) u')

theorem det3_step (s q v u u' : ℝ³) (ε : ℝ) : det3 s (q + ε • v) (u + ε • u') =
    det3 s q u + ε * (det3 s v (u + ε • u') + det3 s q u') := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem Enters.eventually {u u' q a b : ℝ³} {v : ℝ → ℝ³} (hv : Continuous v) (h : Enters u u' q (v 0) a b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det3 (b - a) (q + ε • v ε - a) (u + ε • u') := by
  have hu : Continuous fun ε : ℝ => u + ε • u' := by fun_prop
  have e : ∀ ε : ℝ, q + ε • v ε - a = (q - a) + ε • v ε := fun ε => by abel
  rcases h with h | ⟨h0, h⟩
  · have hc : Continuous fun ε => det3 (b - a) (q + ε • v ε - a) (u + ε • u') :=
      continuous_const.det3 (by fun_prop) hu
    refine (hc.continuousAt.eventually (lt_mem_nhds (a := 0) ?_)).filter_mono nhdsWithin_le_nhds
    simpa using h
  · have hc : Continuous fun ε => det3 (b - a) (v ε) (u + ε • u') + det3 (b - a) (q - a) u' :=
      (continuous_const.det3 hv hu).add continuous_const
    have h1 := ((hc.continuousAt (x := (0 : ℝ))).eventually (lt_mem_nhds (a := 0) (by simpa using h))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    filter_upwards [h1, self_mem_nhdsWithin] with ε h2 h3
    rw [e, det3_step, h0, zero_add]
    exact mul_pos h3 h2

/-- **The first-order step.** Let `L` be orthogonal. The inner copy `v ↦ L v + t` turns with the velocity `ω` and moves with the
velocity `τ`. The solid stays where it is, and the view `u` moves with the velocity `u'`. Suppose that each inner vertex is over an inner point of
the solid, or enters a triangle of points of the solid. Then the solid is Rupert. -/
theorem isRupert_of_sides {V : Finset ℝ³} {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : L ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (t ω τ u' : ℝ³) {u : ℝ³} (hu : u ≠ 0)
    (h : ∀ v ∈ V, (∃ s : ℝ, L.toEuclideanLin v + t + s • u ∈ interior (convexHull ℝ (V : Set ℝ³))) ∨
      ∃ a ∈ convexHull ℝ (V : Set ℝ³), ∃ b ∈ convexHull ℝ (V : Set ℝ³), ∃ c ∈ convexHull ℝ (V : Set ℝ³),
        0 < det3 (b - a) (c - a) u ∧
        Enters u u' (L.toEuclideanLin v + t) (cross ω (L.toEuclideanLin v + t) + τ) a b ∧
        Enters u u' (L.toEuclideanLin v + t) (cross ω (L.toEuclideanLin v + t) + τ) b c ∧
        Enters u u' (L.toEuclideanLin v + t) (cross ω (L.toEuclideanLin v + t) + τ) c a) :
    IsRupert V := by
  have hv : ∀ q : ℝ³, Continuous fun ε : ℝ => turn ω ε q + τ := fun q =>
    (Continuous.turn ω continuous_id continuous_const).add continuous_const
  have hw : Continuous fun ε : ℝ => u + ε • u' := by fun_prop
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u + ε • u' ≠ 0 :=
    (hw.continuousAt.eventually_ne (by simpa using hu)).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ V,
      (∃ s : ℝ, L.toEuclideanLin v + t + ε • (turn ω ε (L.toEuclideanLin v + t) + τ) + s • (u + ε • u') ∈
        interior (convexHull ℝ (V : Set ℝ³))) ∨
      ∃ a ∈ convexHull ℝ (V : Set ℝ³), ∃ b ∈ convexHull ℝ (V : Set ℝ³), ∃ c ∈ convexHull ℝ (V : Set ℝ³),
        InTri (u + ε • u') a b c (L.toEuclideanLin v + t + ε • (turn ω ε (L.toEuclideanLin v + t) + τ)) := by
    refine (Finset.eventually_all V).2 fun v hvV => ?_
    set q := L.toEuclideanLin v + t with hq
    have h0 : cross ω q + τ = turn ω 0 q + τ := by rw [turn_zero]
    rcases h v hvV with ⟨s, hs⟩ | ⟨a, ha, b, hb, c, hc, h3, h4, h5, h6⟩
    · have hc : Continuous fun ε : ℝ => q + ε • (turn ω ε q + τ) + s • (u + ε • u') :=
        (continuous_const.add (continuous_id.smul (hv q))).add (hw.const_smul s)
      have := (hc.continuousAt (x := 0)).eventually (isOpen_interior.mem_nhds (by simpa using hs))
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun ε h => Or.inl ⟨s, h⟩
    · rw [h0] at h4 h5 h6
      have hc' : Continuous fun ε : ℝ => det3 (b - a) (c - a) (u + ε • u') := continuous_const.det3 continuous_const hw
      have h3' := ((hc'.continuousAt (x := (0 : ℝ))).eventually (lt_mem_nhds (a := 0) (by simpa using h3))).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      filter_upwards [h3', h4.eventually (hv q), h5.eventually (hv q), h6.eventually (hv q)] with ε i0 i1 i2 i3
      exact Or.inr ⟨a, ha, b, hb, c, hc, i0, i1, i2, i3⟩
  obtain ⟨ε, h3, h4⟩ := (h1.and h2).exists
  obtain ⟨C, hC, hCz⟩ := exists_turn ω ε
  refine isRupert_of_move (L := C * L) (mul_mem hC hL) (C.toEuclideanLin t + ε • τ) h3 fun v hvV => ?_
  have e : (C * L).toEuclideanLin v + (C.toEuclideanLin t + ε • τ) =
      L.toEuclideanLin v + t + ε • (turn ω ε (L.toEuclideanLin v + t) + τ) := by
    rw [MinimalityExtra.tel_mul, ← add_assoc, ← map_add, hCz, smul_add, add_assoc]
  rw [e]
  exact h4 v hvV

/-- **The first-order step, corner on corner.** The shadow may have any number of corners. Each inner vertex is over an inner point of the
solid, or over a corner `b` of the shadow, at the depth `δ` relative to `b`. The corners before and after `b` are `a` and `c`. There is one
linear inequality for each of the two sides at `b`. -/
theorem isRupert_of_corners {V : Finset ℝ³} {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : L ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (t ω τ u' : ℝ³) {u : ℝ³} (hu : u ≠ 0)
    (h : ∀ v ∈ V, (∃ s : ℝ, L.toEuclideanLin v + t + s • u ∈ interior (convexHull ℝ (V : Set ℝ³))) ∨
      ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, ∃ δ : ℝ, L.toEuclideanLin v + t = b + δ • u ∧ 0 < det3 (b - a) (c - b) u ∧
        0 < det3 (b - a) (cross ω (b + δ • u) + τ) u + δ * det3 (b - a) u u' ∧
        0 < det3 (c - b) (cross ω (b + δ • u) + τ) u + δ * det3 (c - b) u u') :
    IsRupert V := by
  refine isRupert_of_sides hL t ω τ u' hu fun v hv => (h v hv).imp id ?_
  rintro ⟨a, ha, b, hb, c, hc, δ, hq, h0, h1, h2⟩
  refine ⟨a, subset_convexHull ℝ _ ha, b, subset_convexHull ℝ _ hb, c, subset_convexHull ℝ _ hc, ?_, ?_, ?_, ?_⟩
  · convert h0 using 1
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  · rw [hq]
    refine Or.inr ⟨?_, ?_⟩
    · simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    · convert h1 using 2
      simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  · rw [hq]
    refine Or.inr ⟨?_, ?_⟩
    · simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    · convert h2 using 2
      simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  · rw [hq]
    refine Or.inl ?_
    convert h0 using 1
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-! ### The half-turn about a line -/

theorem inner_eq_coords (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem exists_halfTurn {u : ℝ³} (hu : u ≠ 0) : ∃ L ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
    ∀ v, L.toEuclideanLin v = (2 * ⟪v, u⟫ / ⟪u, u⟫) • u - v := by
  have hU : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr hu
  have e : ⟪u, u⟫ = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by rw [inner_eq_coords]; ring
  have hU' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≠ 0 := e ▸ hU
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)⁻¹ := ⟨_, rfl⟩
  have hk1 : k * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) = 2 := by rw [hk, mul_assoc, inv_mul_cancel₀ hU', mul_one]
  refine ⟨!![k * u 0 * u 0 - 1, k * u 0 * u 1, k * u 0 * u 2; k * u 1 * u 0, k * u 1 * u 1 - 1, k * u 1 * u 2;
    k * u 2 * u 0, k * u 2 * u 1, k * u 2 * u 2 - 1], ?_, fun v => ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination k * u 0 * u 0 * hk1
    · linear_combination k * u 0 * u 1 * hk1
    · linear_combination k * u 0 * u 2 * hk1
    · linear_combination k * u 1 * u 0 * hk1
    · linear_combination k * u 1 * u 1 * hk1
    · linear_combination k * u 1 * u 2 * hk1
    · linear_combination k * u 2 * u 0 * hk1
    · linear_combination k * u 2 * u 1 * hk1
    · linear_combination k * u 2 * u 2 * hk1
  · rw [e, mul_div_right_comm, div_eq_mul_inv, ← hk]
    ext i
    fin_cases i <;>
      simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, PiLp.inner_apply] <;> ring

/-! ### The parallelogram -/

/-- The product of the projections of `a` and `b` along `u`, times `‖u‖²`. -/
noncomputable def sc (u a b : ℝ³) : ℝ := ⟪u, u⟫ * ⟪a, b⟫ - ⟪a, u⟫ * ⟪b, u⟫

theorem det3_roll (u s q M : ℝ³) (r : ℝ) :
    det3 s (cross (r • u) q + -cross (r • u) M) u = r * sc u s (q - M) := by
  simp only [sc, det3, inner_eq_coords]; simp [cross]; ring

theorem sc_expand (u P Q : ℝ³) (μ ν κ a b k : ℝ) :
    sc u ((μ / 2) • P + (ν / 2) • Q + κ • u) ((a / 2) • P + (b / 2) • Q + k • u) =
      (μ * a * sc u P P + (μ * b + ν * a) * sc u P Q + ν * b * sc u Q Q) / 4 := by
  simp only [sc, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm P Q,
    real_inner_comm P u, real_inner_comm Q u]
  ring

theorem det3_tilted (u P Q : ℝ³) (μ ν κ A B : ℝ) :
    det3 ((μ / 2) • P + (ν / 2) • Q + κ • u) u (A • P + B • Q) = (ν * A - μ * B) / 2 * det3 P Q u := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem det3_corner (u P Q : ℝ³) (μ ν κ μ' ν' κ' : ℝ) :
    det3 ((μ / 2) • P + (ν / 2) • Q + κ • u) ((μ' / 2) • P + (ν' / 2) • Q + κ' • u) u =
      (μ * ν' - ν * μ') / 4 * det3 P Q u := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- One side at one corner. -/
theorem side_eq {u P Q s q M : ℝ³} {μ ν κ a b k r δ D α β : ℝ} (hD : det3 P Q u = D) (hD0 : D ≠ 0)
    (hs : s = (μ / 2) • P + (ν / 2) • Q + κ • u) (hq : q - M = (a / 2) • P + (b / 2) • Q + k • u) :
    det3 s (cross ((2 * r) • u) q + -cross ((2 * r) • u) M) u +
      δ * det3 s u ((-⟪u, u⟫ * (α + β) / (2 * D)) • P + (⟪u, u⟫ * (β - α) / (2 * D)) • Q) =
    (r * (μ * a * sc u P P + (μ * b + ν * a) * sc u P Q + ν * b * sc u Q Q) -
      δ * ⟪u, u⟫ * (ν * (α + β) + μ * (β - α)) / 2) / 2 := by
  rw [det3_roll, hq, hs, sc_expand, det3_tilted, hD]
  field_simp
  ring

/-- All vertices except the four are seen inside the parallelogram. -/
def Inside (V : Finset ℝ³) (x y z w : ℝ³) : Prop :=
  ∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → v ≠ w → ∃ t a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a + b + c + d = 1 ∧
    v + t • (x + y - (z + w)) = a • x + b • y + c • z + d • w

/-- The points with positive weights are the inner points of a tetrahedron. -/
theorem mem_interior_tetra {x y z w : ℝ³} (h : AffineIndependent ℝ ![x, y, z, w]) (p : ℝ³) :
    p ∈ interior (convexHull ℝ {x, y, z, w}) ↔ ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a + b + c + d = 1 ∧
      p = a • x + b • y + c • z + d • w := by
  have ht : affineSpan ℝ (Set.range ![x, y, z, w]) = ⊤ :=
    h.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
  let B : AffineBasis (Fin 4) ℝ ℝ³ := ⟨![x, y, z, w], h, ht⟩
  have hr : ({x, y, z, w} : Set ℝ³) = Set.range B := by
    ext p
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    · rintro ⟨i, rfl⟩
      fin_cases i
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))]
  have hB : ∀ c : Fin 4 → ℝ, ∑ i, c i = 1 → Finset.univ.affineCombination ℝ B c =
      c 0 • x + c 1 • y + c 2 • z + c 3 • w := by
    intro c hc
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hc, Fin.sum_univ_four]
    rfl
  rw [hr, B.interior_convexHull]
  constructor
  · intro hp
    have h1 := B.sum_coord_apply_eq_one p
    refine ⟨B.coord 0 p, B.coord 1 p, B.coord 2 p, B.coord 3 p, hp 0, hp 1, hp 2, hp 3, ?_, ?_⟩
    · rw [← h1, Fin.sum_univ_four]
    · rw [← hB (fun i => B.coord i p) h1, B.affineCombination_coord_eq_self]
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, h1, rfl⟩ i
    have h2 : ∑ i, (![a, b, c, d] : Fin 4 → ℝ) i = 1 := by rw [Fin.sum_univ_four]; exact h1
    have h3 := hB _ h2
    change _ = a • x + b • y + c • z + d • w at h3
    rw [← h3, B.coord_apply_combination_of_mem (Finset.mem_univ i) h2]
    fin_cases i <;> assumption

/-- **The parallelogram, with an explicit solution.** The corners `x`, `z`, `y`, `w` turn counterclockwise. The inner copy
starts at the half-turn about the line through the midpoints and turns with the velocity `2 r`. The numbers `α`, `β` give the tilt of the
view. -/
theorem isRupert_of_signs {V : Finset ℝ³} {x y z w u : ℝ³} (hu : u = x + y - (z + w)) (hx : x ∈ V) (hy : y ∈ V)
    (hz : z ∈ V) (hw : w ∈ V) (hi : AffineIndependent ℝ ![x, y, z, w]) (hD : 0 < det3 (x - y) (z - w) u)
    (hV : Inside V x y z w) {r α β : ℝ}
    (h1 : 0 < r * (sc u (x - y) (x - y) + sc u (x - y) (z - w)) + ⟪x - y, u⟫ * β)
    (h2 : 0 < r * (sc u (x - y) (z - w) - sc u (x - y) (x - y)) + ⟪x - y, u⟫ * α)
    (h3 : 0 < r * (sc u (z - w) (z - w) - sc u (x - y) (z - w)) + ⟪z - w, u⟫ * α)
    (h4 : r * (sc u (x - y) (z - w) + sc u (z - w) (z - w)) + ⟪z - w, u⟫ * β < 0) :
    IsRupert V := by
  have hu0 : u ≠ 0 := by
    rintro h0
    rw [h0] at hD
    simp [det3] at hD
  have hU : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr hu0
  obtain ⟨L, hL, hLv⟩ := exists_halfTurn hu0
  have hUe : ⟪u, u⟫ = ⟪x, u⟫ + ⟪y, u⟫ - (⟪z, u⟫ + ⟪w, u⟫) := by
    have e : ⟪x + y - (z + w), u⟫ = ⟪x, u⟫ + ⟪y, u⟫ - (⟪z, u⟫ + ⟪w, u⟫) := by
      rw [inner_sub_left, inner_add_left, inner_add_left]
    rwa [← hu] at e
  have s1 : x - w = ((1 : ℝ) / 2) • (x - y) + ((1 : ℝ) / 2) • (z - w) + (1 / 2 : ℝ) • u := by rw [hu]; module
  have s2 : z - x = ((-1 : ℝ) / 2) • (x - y) + ((1 : ℝ) / 2) • (z - w) + (-1 / 2 : ℝ) • u := by rw [hu]; module
  have s3 : y - z = ((-1 : ℝ) / 2) • (x - y) + ((-1 : ℝ) / 2) • (z - w) + (1 / 2 : ℝ) • u := by rw [hu]; module
  have s4 : w - y = ((1 : ℝ) / 2) • (x - y) + ((-1 : ℝ) / 2) • (z - w) + (-1 / 2 : ℝ) • u := by rw [hu]; module
  have qx : ∀ δ : ℝ, x + δ • u - (1 / 2 : ℝ) • (x + y) =
      ((1 : ℝ) / 2) • (x - y) + ((0 : ℝ) / 2) • (z - w) + δ • u := fun δ => by module
  have qy : ∀ δ : ℝ, y + δ • u - (1 / 2 : ℝ) • (x + y) =
      ((-1 : ℝ) / 2) • (x - y) + ((0 : ℝ) / 2) • (z - w) + δ • u := fun δ => by module
  have qz : ∀ δ : ℝ, z + δ • u - (1 / 2 : ℝ) • (x + y) =
      ((0 : ℝ) / 2) • (x - y) + ((1 : ℝ) / 2) • (z - w) + (δ - 1 / 2) • u := fun δ => by rw [hu]; module
  have qw : ∀ δ : ℝ, w + δ • u - (1 / 2 : ℝ) • (x + y) =
      ((0 : ℝ) / 2) • (x - y) + ((-1 : ℝ) / 2) • (z - w) + (δ - 1 / 2) • u := fun δ => by rw [hu]; module
  have hd : ⟪x - y, u⟫ = ⟪x, u⟫ - ⟪y, u⟫ := inner_sub_left _ _ _
  have he : ⟪z - w, u⟫ = ⟪z, u⟫ - ⟪w, u⟫ := inner_sub_left _ _ _
  refine isRupert_of_corners hL (x + y - (⟪x + y, u⟫ / ⟪u, u⟫) • u) ((2 * r) • u)
    (-cross ((2 * r) • u) ((1 / 2 : ℝ) • (x + y)))
    ((-⟪u, u⟫ * (α + β) / (2 * det3 (x - y) (z - w) u)) • (x - y) +
      (⟪u, u⟫ * (β - α) / (2 * det3 (x - y) (z - w) u)) • (z - w)) hu0 fun v hv => ?_
  by_cases vx : v = x
  · refine Or.inr ⟨z, hz, y, hy, w, hw, ⟪x - y, u⟫ / ⟪u, u⟫, ?_, ?_, ?_, ?_⟩
    · rw [hLv, vx, hd, inner_add_left]
      match_scalars <;> field_simp <;> ring
    · rw [s3, s4, det3_corner]; linarith only [hD]
    · rw [side_eq rfl hD.ne' s3 (qy _), div_mul_cancel₀ _ hU]; linarith only [h1]
    · rw [side_eq rfl hD.ne' s4 (qy _), div_mul_cancel₀ _ hU]; linarith only [h2]
  by_cases vy : v = y
  · refine Or.inr ⟨w, hw, x, hx, z, hz, -⟪x - y, u⟫ / ⟪u, u⟫, ?_, ?_, ?_, ?_⟩
    · rw [hLv, vy, hd, inner_add_left]
      match_scalars <;> field_simp <;> ring
    · rw [s1, s2, det3_corner]; linarith only [hD]
    · rw [side_eq rfl hD.ne' s1 (qx _), div_mul_cancel₀ _ hU]; linarith
    · rw [side_eq rfl hD.ne' s2 (qx _), div_mul_cancel₀ _ hU]; linarith
  by_cases vz : v = z
  · refine Or.inr ⟨y, hy, w, hw, x, hx, ⟪z - w, u⟫ / ⟪u, u⟫, ?_, ?_, ?_, ?_⟩
    · have e : (2 * ⟪z, u⟫ / ⟪u, u⟫) • u - z + (x + y - (⟪x + y, u⟫ / ⟪u, u⟫) • u) =
          w + (2 * ⟪z, u⟫ / ⟪u, u⟫ - ⟪x + y, u⟫ / ⟪u, u⟫ + 1) • u := by
        have : x + y = z + w + u := by rw [hu]; abel
        rw [this]; module
      rw [hLv, vz, e]
      congr 2
      rw [he, inner_add_left]
      field_simp
      linarith only [hUe]
    · rw [s4, s1, det3_corner]; linarith only [hD]
    · rw [side_eq rfl hD.ne' s4 (qw _), div_mul_cancel₀ _ hU]; linarith
    · rw [side_eq rfl hD.ne' s1 (qw _), div_mul_cancel₀ _ hU]; linarith only [h4]
  by_cases vw : v = w
  · refine Or.inr ⟨x, hx, z, hz, y, hy, -⟪z - w, u⟫ / ⟪u, u⟫, ?_, ?_, ?_, ?_⟩
    · have e : (2 * ⟪w, u⟫ / ⟪u, u⟫) • u - w + (x + y - (⟪x + y, u⟫ / ⟪u, u⟫) • u) =
          z + (2 * ⟪w, u⟫ / ⟪u, u⟫ - ⟪x + y, u⟫ / ⟪u, u⟫ + 1) • u := by
        have : x + y = z + w + u := by rw [hu]; abel
        rw [this]; module
      rw [hLv, vw, e]
      congr 2
      rw [he, inner_add_left]
      field_simp
      linarith only [hUe]
    · rw [s2, s3, det3_corner]; linarith
    · rw [side_eq rfl hD.ne' s2 (qz _), div_mul_cancel₀ _ hU]; linarith
    · rw [side_eq rfl hD.ne' s3 (qz _), div_mul_cancel₀ _ hU]; linarith only [h4]
  · obtain ⟨t, a, b, c, d, ha, hb, hc, hd', h5, h6⟩ := hV v hv vx vy vz vw
    rw [← hu] at h6
    refine Or.inl ⟨⟪x + y, u⟫ / ⟪u, u⟫ - 2 * ⟪v, u⟫ / ⟪u, u⟫ - (c + d) - t, ?_⟩
    have hsub : ({x, y, z, w} : Set ℝ³) ⊆ V := by
      rintro p (rfl | rfl | rfl | rfl) <;> assumption
    refine interior_mono (convexHull_mono hsub)
      ((mem_interior_tetra hi _).2 ⟨b, a, d, c, hb, ha, hd', hc, by linarith only [h5], ?_⟩)
    have e : v = a • x + b • y + c • z + d • w - t • u := by rw [← h6]; abel
    have e2 : a = 1 - b - c - d := by linarith only [h5]
    rw [hLv]
    generalize 2 * ⟪v, u⟫ / ⟪u, u⟫ = k1
    generalize ⟪x + y, u⟫ / ⟪u, u⟫ = k2
    rw [e, e2, hu]
    module

/-! ### The double normal -/

/-- The exception in `ParallelogramShadowIsRupert`. -/
def CentralNormal (V : Finset ℝ³) (x y z w : ℝ³) : Prop :=
  ∃ a ∈ convexHull ℝ {x, y, z, w}, ∃ b ∈ convexHull ℝ {x, y, z, w}, a ≠ b ∧ ⟪a - b, x + y - (z + w)⟫ = 0 ∧
    (∃ t : ℝ, midpoint ℝ a b = midpoint ℝ x y + t • (x + y - (z + w))) ∧
    ∀ v ∈ V, ⟪a - b, b⟫ ≤ ⟪a - b, v⟫ ∧ ⟪a - b, v⟫ ≤ ⟪a - b, a⟫

variable {V : Finset ℝ³} {x y z w : ℝ³}

theorem CentralNormal.swap (h : CentralNormal V x y w z) : CentralNormal V x y z w := by
  have e : ({x, y, w, z} : Set ℝ³) = {x, y, z, w} := by rw [Set.pair_comm w z]
  unfold CentralNormal at h ⊢
  rwa [e, add_comm w z] at h

theorem CentralNormal.exchange (h : CentralNormal V z w x y) : CentralNormal V x y z w := by
  have e : ({z, w, x, y} : Set ℝ³) = {x, y, z, w} := by ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have e2 : z + w - (x + y) = -(x + y - (z + w)) := by abel
  unfold CentralNormal at h
  rw [e, e2] at h
  obtain ⟨a, ha, b, hb, h1, h2, ⟨t, h3⟩, h4⟩ := h
  refine ⟨a, ha, b, hb, h1, by rwa [inner_neg_right, neg_eq_zero] at h2, ⟨-1 / 2 - t, ?_⟩, h4⟩
  rw [h3, midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]
  module

theorem Inside.swap (h : Inside V x y z w) : Inside V x y w z := by
  intro v hv h1 h2 h3 h4
  obtain ⟨t, a, b, c, d, ha, hb, hc, hd, h5, h6⟩ := h v hv h1 h2 h4 h3
  exact ⟨t, a, b, d, c, ha, hb, hd, hc, by linarith, by rw [add_comm w z, h6]; abel⟩

theorem Inside.exchange (h : Inside V x y z w) : Inside V z w x y := by
  intro v hv h1 h2 h3 h4
  obtain ⟨t, a, b, c, d, ha, hb, hc, hd, h5, h6⟩ := h v hv h3 h4 h1 h2
  refine ⟨-t, c, d, a, b, hc, hd, ha, hb, by linarith, ?_⟩
  have e : v + (-t) • (z + w - (x + y)) = v + t • (x + y - (z + w)) := by module
  rw [e, h6]; abel

/-- A direction perpendicular to the view takes its extreme values at the four vertices. -/
theorem Inside.bound (h : Inside V x y z w) {N : ℝ³} (hN : ⟪N, x + y - (z + w)⟫ = 0) {l m : ℝ}
    (hx : l ≤ ⟪N, x⟫ ∧ ⟪N, x⟫ ≤ m) (hy : l ≤ ⟪N, y⟫ ∧ ⟪N, y⟫ ≤ m) (hz : l ≤ ⟪N, z⟫ ∧ ⟪N, z⟫ ≤ m)
    (hw : l ≤ ⟪N, w⟫ ∧ ⟪N, w⟫ ≤ m) : ∀ v ∈ V, l ≤ ⟪N, v⟫ ∧ ⟪N, v⟫ ≤ m := by
  intro v hv
  by_cases h1 : v = x
  · rwa [h1]
  by_cases h2 : v = y
  · rwa [h2]
  by_cases h3 : v = z
  · rwa [h3]
  by_cases h4 : v = w
  · rwa [h4]
  obtain ⟨t, a, b, c, d, ha, hb, hc, hd, h5, h6⟩ := h v hv h1 h2 h3 h4
  have h7 := congrArg (fun p => ⟪N, p⟫) h6
  simp only [inner_add_right, real_inner_smul_right] at h7
  rw [hN, mul_zero, add_zero] at h7
  have e : ∀ s : ℝ, a * s + b * s + c * s + d * s = s := fun s => by rw [← add_mul, ← add_mul, ← add_mul, h5, one_mul]
  rw [h7]
  constructor
  · linarith [e l, mul_le_mul_of_nonneg_left hx.1 ha.le, mul_le_mul_of_nonneg_left hy.1 hb.le,
      mul_le_mul_of_nonneg_left hz.1 hc.le, mul_le_mul_of_nonneg_left hw.1 hd.le]
  · linarith [e m, mul_le_mul_of_nonneg_left hx.2 ha.le, mul_le_mul_of_nonneg_left hy.2 hb.le,
      mul_le_mul_of_nonneg_left hz.2 hc.le, mul_le_mul_of_nonneg_left hw.2 hd.le]

/-- The double normal over a diagonal. -/
theorem centralNormal_diagonal (h : Inside V x y z w) (hxy : x ≠ y) (hd : ⟪x - y, x + y - (z + w)⟫ = 0)
    (hb : |⟪x - y, z - w⟫| ≤ ⟪x - y, x - y⟫) : CentralNormal V x y z w := by
  have hc : ∀ p ∈ ({x, y, z, w} : Set ℝ³), p ∈ convexHull ℝ ({x, y, z, w} : Set ℝ³) := fun p hp => subset_convexHull ℝ _ hp
  refine ⟨x, hc x (by simp), y, hc y (by simp), hxy, hd, ⟨0, by simp⟩, ?_⟩
  obtain ⟨h1, h2⟩ := abs_le.1 hb
  have h3 : 0 ≤ ⟪x - y, x - y⟫ := real_inner_self_nonneg
  have h4 := hd
  rw [inner_sub_right (x - y) x y] at h1 h2 h3
  rw [inner_sub_right (x - y) z w] at h1 h2
  rw [inner_sub_right, inner_add_right, inner_add_right] at h4
  refine h.bound hd ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> linarith

/-- The double normal over a pair of opposite sides. -/
theorem centralNormal_side (h : Inside V x y z w) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1)
    (hN : l • (z - w) - (1 - l) • (x - y) ≠ 0)
    (hu : ⟪l • (z - w) - (1 - l) • (x - y), x + y - (z + w)⟫ = 0)
    (hs : ⟪l • (z - w) - (1 - l) • (x - y), x - y + (z - w)⟫ = 0) : CentralNormal V x y z w := by
  have hc : ∀ p ∈ ({x, y, z, w} : Set ℝ³), p ∈ convexHull ℝ ({x, y, z, w} : Set ℝ³) := fun p hp => subset_convexHull ℝ _ hp
  have hco := convex_convexHull ℝ ({x, y, z, w} : Set ℝ³)
  have e : l • z + (1 - l) • y - (l • w + (1 - l) • x) = l • (z - w) - (1 - l) • (x - y) := by module
  set N := l • (z - w) - (1 - l) • (x - y) with hNd
  have h2 : 0 < ⟪N, N⟫ := real_inner_self_pos.2 hN
  have h3 : ⟪N, N⟫ = l * (⟪N, z⟫ - ⟪N, w⟫) - (1 - l) * (⟪N, x⟫ - ⟪N, y⟫) := by
    conv_lhs => rw [hNd, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right, inner_sub_right]
  have h4 := hu
  have h5 := hs
  simp only [inner_sub_right, inner_add_right] at h4 h5
  have h6 : ⟪N, x⟫ < ⟪N, y⟫ := by nlinarith only [h0, h2, h3, h5]
  have h7 : ⟪N, z⟫ = ⟪N, y⟫ := by linarith
  have h8 : ⟪N, w⟫ = ⟪N, x⟫ := by linarith
  refine ⟨l • z + (1 - l) • y, hco (hc z (by simp)) (hc y (by simp)) h0 (by linarith) (by ring),
    l • w + (1 - l) • x, hco (hc w (by simp)) (hc x (by simp)) h0 (by linarith) (by ring), ?_, ?_, ⟨-l / 2, ?_⟩, ?_⟩
  · rw [← sub_ne_zero, e]; exact hN
  · rw [e]; exact hu
  · rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]
    module
  · rw [e]
    have h9 : ⟪N, l • z + (1 - l) • y⟫ = ⟪N, y⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h7]; ring
    have h10 : ⟪N, l • w + (1 - l) • x⟫ = ⟪N, x⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h8]; ring
    rw [h9, h10]
    exact h.bound hu ⟨le_rfl, h6.le⟩ ⟨h6.le, le_rfl⟩ ⟨by rw [h7]; exact h6.le, h7.le⟩ ⟨h8.ge, by rw [h8]; exact h6.le⟩

/-! ### Two inequalities with one unknown -/

theorem solve_same {a b d e : ℝ} (h : 0 < d * e) : ∃ t : ℝ, 0 < a + d * t ∧ 0 < b + e * t := by
  have hd : d ≠ 0 := left_ne_zero_of_mul h.ne'
  refine ⟨((|a| + 1) / d ^ 2 + (|b| + 1) / (d * e)) * d, ?_, ?_⟩
  · have e1 : a + d * (((|a| + 1) / d ^ 2 + (|b| + 1) / (d * e)) * d) = a + (|a| + 1) + d ^ 2 * ((|b| + 1) / (d * e)) := by
      field_simp; ring
    have : 0 ≤ d ^ 2 * ((|b| + 1) / (d * e)) := by positivity
    rw [e1]; linarith only [this, neg_abs_le a]
  · have e1 : b + e * (((|a| + 1) / d ^ 2 + (|b| + 1) / (d * e)) * d) =
        b + (|b| + 1) * ((d * e) / (d * e)) + (d * e) * ((|a| + 1) / d ^ 2) := by ring
    have : 0 ≤ (d * e) * ((|a| + 1) / d ^ 2) := by positivity
    rw [e1, div_self h.ne']; linarith [neg_abs_le b]

theorem solve_opposite {a b d e : ℝ} (h : d * e < 0) (hab : 0 < (b * d - a * e) * d) :
    ∃ t : ℝ, 0 < a + d * t ∧ 0 < b + e * t := by
  have hd : d ≠ 0 := left_ne_zero_of_mul h.ne
  have he : e ≠ 0 := right_ne_zero_of_mul h.ne
  have hd2 : 0 < d ^ 2 := by positivity
  refine ⟨-(a / d + b / e) / 2, ?_, ?_⟩
  · have e1 : a + d * (-(a / d + b / e) / 2) = ((b * d - a * e) * d) / (2 * -(d * e)) := by field_simp; ring
    rw [e1]; exact div_pos hab (by linarith only [h])
  · have e1 : b + e * (-(a / d + b / e) / 2) = ((b * d - a * e) * d) / (2 * d ^ 2) := by field_simp; ring
    rw [e1]; exact div_pos hab (by linarith)

theorem solve_left {a b e : ℝ} (ha : 0 < a) (he : e ≠ 0) : ∃ t : ℝ, 0 < a + 0 * t ∧ 0 < b + e * t :=
  ⟨(1 - b) / e, by linarith, by rw [mul_div_cancel₀ _ he]; linarith⟩

theorem solve_right {a b d : ℝ} (hb : 0 < b) (hd : d ≠ 0) : ∃ t : ℝ, 0 < a + d * t ∧ 0 < b + 0 * t :=
  ⟨(1 - a) / d, by rw [mul_div_cancel₀ _ hd]; linarith, by linarith only [hb]⟩

/-- The turn has the sign that a number asks for. -/
theorem exists_turn_sign {c : ℝ} (hc : c ≠ 0) : ∃ r : ℝ, 0 < r * c := ⟨c, mul_self_pos.2 hc⟩

theorem exists_turn_two {a b : ℝ} (h : 0 < a * b) : ∃ r : ℝ, 0 < r * a ∧ 0 < r * b :=
  ⟨a, mul_self_pos.2 (left_ne_zero_of_mul h.ne'), h⟩

/-- The inequalities have a solution, except in the listed cases. -/
theorem exists_solution {pp pq qq d e : ℝ} (hpos : 0 < d * e → e * (pp + pq) - d * (pq + qq) ≠ 0)
    (hneg : d * e < 0 → e * (pq - pp) - d * (qq - pq) ≠ 0) (hd : d = 0 → e ≠ 0 ∧ 0 < (pp + pq) * (pq - pp))
    (he : e = 0 → d ≠ 0 ∧ 0 < (-(pq + qq)) * (qq - pq)) :
    ∃ r α β : ℝ, 0 < r * (pp + pq) + d * β ∧ 0 < r * (pq - pp) + d * α ∧ 0 < r * (qq - pq) + e * α ∧
      r * (pq + qq) + e * β < 0 := by
  rcases lt_trichotomy (d * e) 0 with h | h | h
  · have hd0 : d ≠ 0 := left_ne_zero_of_mul h.ne
    obtain ⟨r, hr⟩ := exists_turn_sign (mul_ne_zero (neg_ne_zero.2 (hneg h)) hd0)
    obtain ⟨α, h1, h2⟩ := solve_opposite (a := r * (pq - pp)) (b := r * (qq - pq)) h (by linarith)
    obtain ⟨β, h3, h4⟩ := solve_same (a := r * (pp + pq)) (b := -(r * (pq + qq))) (d := d) (e := -e) (by linarith)
    exact ⟨r, α, β, h3, h1, h2, by linarith⟩
  · rcases mul_eq_zero.1 h with h0 | h0
    · obtain ⟨h1, h2⟩ := hd h0
      obtain ⟨r, h3, h4⟩ := exists_turn_two h2
      obtain ⟨α, h5, h6⟩ := solve_left (b := r * (qq - pq)) h4 h1
      obtain ⟨β, h7, h8⟩ := solve_left (b := -(r * (pq + qq))) h3 (neg_ne_zero.2 h1)
      subst h0
      exact ⟨r, α, β, h7, h5, h6, by linarith⟩
    · obtain ⟨h1, h2⟩ := he h0
      obtain ⟨r, h3, h4⟩ := exists_turn_two h2
      obtain ⟨α, h5, h6⟩ := solve_right (a := r * (pq - pp)) h4 h1
      obtain ⟨β, h7, h8⟩ := solve_right (a := r * (pp + pq)) h3 h1
      subst h0
      exact ⟨r, α, β, h7, h5, h6, by linarith⟩
  · have hd0 : d ≠ 0 := left_ne_zero_of_mul h.ne'
    obtain ⟨r, hr⟩ := exists_turn_sign (mul_ne_zero (hpos h) hd0)
    obtain ⟨α, h1, h2⟩ := solve_same (a := r * (pq - pp)) (b := r * (qq - pq)) h
    obtain ⟨β, h3, h4⟩ := solve_opposite (a := r * (pp + pq)) (b := -(r * (pq + qq))) (d := d) (e := -e)
      (by linarith) (by linarith)
    exact ⟨r, α, β, h3, h1, h2, by linarith⟩

/-! ### The exceptions -/

theorem ratio {d e : ℝ} (h : 0 < d * e) : d + e ≠ 0 ∧ 0 ≤ d / (d + e) ∧ d / (d + e) ≤ 1 := by
  have h1 : 0 < d ^ 2 + d * e := by positivity
  have hd : d ≠ 0 := left_ne_zero_of_mul h.ne'
  have h2 : d + e ≠ 0 := by
    intro h0
    rw [show d ^ 2 + d * e = d * (d + e) by ring, h0, mul_zero] at h1
    exact lt_irrefl _ h1
  have h3 : d / (d + e) = d ^ 2 / (d ^ 2 + d * e) := by
    have : d ^ 2 + d * e = d * (d + e) := by ring
    rw [this]; field_simp
  refine ⟨h2, ?_, ?_⟩
  · rw [h3]; positivity
  · rw [h3, div_le_one h1]; linarith

/-- The exception with `d`, `e` of the same sign. -/
theorem centralNormal_of_ratio (h : Inside V x y z w) {u : ℝ³} (hu : u = x + y - (z + w))
    (hD : det3 (x - y) (z - w) u ≠ 0) (hde : 0 < ⟪x - y, u⟫ * ⟪z - w, u⟫)
    (hs : ⟪z - w, u⟫ * ⟪x - y, x - y + (z - w)⟫ = ⟪x - y, u⟫ * ⟪z - w, x - y + (z - w)⟫) : CentralNormal V x y z w := by
  obtain ⟨h1, h2, h3⟩ := ratio hde
  set d := ⟪x - y, u⟫ with hd
  set e := ⟪z - w, u⟫ with he
  have h4 : 1 - d / (d + e) = e / (d + e) := by field_simp; ring
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hde.ne'
  refine centralNormal_side h h2 h3 ?_ ?_ ?_
  · intro h0
    have h5 := congrArg (fun p => det3 (x - y) p u) h0
    have h6 : det3 (x - y) ((d / (d + e)) • (z - w) - (1 - d / (d + e)) • (x - y)) u =
        d / (d + e) * det3 (x - y) (z - w) u := by
      simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    have h7 : det3 (x - y) 0 u = 0 := by simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [h6, h7] at h5
    exact mul_ne_zero (div_ne_zero hd0 h1) hD h5
  · rw [← hu, inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← hd, ← he, h4]; ring
  · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, h4]
    linear_combination (-1 / (d + e)) * hs

theorem sc_comb (u P Q R : ℝ³) :
    ⟪Q, u⟫ * sc u P R - ⟪P, u⟫ * sc u Q R = ⟪u, u⟫ * (⟪Q, u⟫ * ⟪P, R⟫ - ⟪P, u⟫ * ⟪Q, R⟫) := by
  simp only [sc]; ring

theorem sc_add_right (u P Q R : ℝ³) : sc u P (Q + R) = sc u P Q + sc u P R := by
  simp only [sc, inner_add_left, inner_add_right]; ring

theorem sc_sub_right (u P Q R : ℝ³) : sc u P (Q - R) = sc u P Q - sc u P R := by
  simp only [sc, inner_sub_left, inner_sub_right]; ring

theorem sc_comm (u P Q : ℝ³) : sc u P Q = sc u Q P := by
  simp only [sc, real_inner_comm P Q]; ring

/-- A level diagonal: either the angles at its ends are acute, or the double normal exists. -/
theorem diagonal_cases (h : Inside V x y z w) (hxy : x ≠ y) {u : ℝ³} (hu : u = x + y - (z + w))
    (h0 : u ≠ 0) (hN : ¬ CentralNormal V x y z w) (hd : ⟪x - y, u⟫ = 0) :
    0 < (sc u (x - y) (x - y) + sc u (x - y) (z - w)) * (sc u (x - y) (z - w) - sc u (x - y) (x - y)) := by
  by_contra hc
  refine hN (centralNormal_diagonal h hxy (hu ▸ hd) ?_)
  have h1 : 0 ≤ ⟪x - y, x - y⟫ := real_inner_self_nonneg
  have hU : 0 < ⟪u, u⟫ := real_inner_self_pos.2 h0
  simp only [sc, hd] at hc
  have h2 : ⟪x - y, z - w⟫ ^ 2 ≤ ⟪x - y, x - y⟫ ^ 2 := by
    by_contra h3
    push Not at h3
    apply hc
    have : 0 < ⟪u, u⟫ ^ 2 * (⟪x - y, z - w⟫ ^ 2 - ⟪x - y, x - y⟫ ^ 2) := mul_pos (by positivity) (by linarith)
    linarith
  rw [← abs_of_nonneg h1]
  exact sq_le_sq.1 h2

/-- The theorem for corners that turn counterclockwise. -/
theorem isRupert_of_orientation (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (hw : w ∈ V)
    (hi : AffineIndependent ℝ ![x, y, z, w]) (h : Inside V x y z w) (hD : 0 < det3 (x - y) (z - w) (x + y - (z + w)))
    (hN : ¬ CentralNormal V x y z w) : IsRupert V := by
  obtain ⟨u, hu⟩ : ∃ u, u = x + y - (z + w) := ⟨_, rfl⟩
  rw [← hu] at hD
  have hxy : x ≠ y := fun h0 => by simpa using hi.injective.ne (show (0 : Fin 4) ≠ 1 by decide) h0
  have hzw : z ≠ w := fun h0 => by simpa using hi.injective.ne (show (2 : Fin 4) ≠ 3 by decide) h0
  have hu0 : u ≠ 0 := by
    rintro h0
    rw [h0] at hD
    simp [det3] at hD
  have hU : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr hu0
  have hu' : -u = z + w - (x + y) := by rw [hu]; abel
  have hd := fun h0 => diagonal_cases h hxy hu hu0 hN h0
  have he := fun h0 : ⟪z - w, u⟫ = 0 => diagonal_cases h.exchange hzw hu' (neg_ne_zero.2 hu0)
    (fun h1 => hN h1.exchange) (by rw [inner_neg_right, h0, neg_zero])
  have hsc : ∀ a b, sc (-u) a b = sc u a b := fun a b => by simp [sc]
  simp only [hsc, sc_comm u (z - w) (x - y)] at he
  have hboth : ⟪x - y, u⟫ = 0 → ⟪z - w, u⟫ ≠ 0 := by
    intro h1 h2
    have h3 := hd h1
    have h4 := he h2
    have h5 := real_inner_mul_inner_self_le (x - y) (z - w)
    have h6 : 0 ≤ ⟪u, u⟫ ^ 2 := sq_nonneg _
    have h7 : sc u (x - y) (z - w) * sc u (x - y) (z - w) ≤ sc u (x - y) (x - y) * sc u (z - w) (z - w) := by
      simp only [sc, h1, h2]
      linarith only [mul_le_mul_of_nonneg_left h5 h6]
    have h8 : 0 ≤ sc u (x - y) (x - y) := by
      simp only [sc, h1]; linarith only [mul_nonneg (real_inner_self_nonneg (x := u)) (real_inner_self_nonneg (x := x - y))]
    have h9 : 0 ≤ sc u (z - w) (z - w) := by
      simp only [sc, h2]; linarith only [mul_nonneg (real_inner_self_nonneg (x := u)) (real_inner_self_nonneg (x := z - w))]
    rcases le_total (sc u (x - y) (x - y)) (sc u (z - w) (z - w)) with h10 | h10
    · linarith only [h4, h7, mul_le_mul_of_nonneg_right h10 h9]
    · linarith only [h3, h7, mul_le_mul_of_nonneg_left h10 h8]
  have hpos : 0 < ⟪x - y, u⟫ * ⟪z - w, u⟫ → ⟪z - w, u⟫ * (sc u (x - y) (x - y) + sc u (x - y) (z - w)) -
      ⟪x - y, u⟫ * (sc u (x - y) (z - w) + sc u (z - w) (z - w)) ≠ 0 := by
    intro h1 h2
    refine hN (centralNormal_of_ratio h hu hD.ne' h1 ?_)
    have h3 := sc_comb u (x - y) (z - w) (x - y + (z - w))
    rw [sc_add_right, sc_add_right, sc_comm u (z - w) (x - y), h2] at h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_left hU)
  have hneg : ⟪x - y, u⟫ * ⟪z - w, u⟫ < 0 → ⟪z - w, u⟫ * (sc u (x - y) (z - w) - sc u (x - y) (x - y)) -
      ⟪x - y, u⟫ * (sc u (z - w) (z - w) - sc u (x - y) (z - w)) ≠ 0 := by
    intro h1 h2
    have e0 : w - z = -(z - w) := by abel
    refine hN (centralNormal_of_ratio (u := u) h.swap (by rw [hu, add_comm z w]) ?_ ?_ ?_).swap
    · have : det3 (x - y) (w - z) u = -det3 (x - y) (z - w) u := by
        simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
      rw [this]; exact neg_ne_zero.2 hD.ne'
    · rw [e0, inner_neg_left]; linarith
    · have h3 := sc_comb u (x - y) (z - w) (z - w - (x - y))
      rw [sc_sub_right u (x - y) (z - w) (x - y), sc_sub_right u (z - w) (z - w) (x - y), sc_comm u (z - w) (x - y), h2] at h3
      have h4 := sub_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_left hU)
      have e1 : x - y + -(z - w) = -(z - w - (x - y)) := by abel
      rw [e0, e1, inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right]
      linarith
  obtain ⟨r, α, β, h1, h2, h3, h4⟩ := exists_solution hpos hneg (fun h0 => ⟨hboth h0, hd h0⟩)
    (fun h0 => ⟨fun h1 => hboth h1 h0, by linarith [he h0]⟩)
  exact isRupert_of_signs hu hx hy hz hw hi hD h h1 h2 h3 h4

theorem inside_of_interior (hi : AffineIndependent ℝ ![x, y, z, w])
    (h : ∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → v ≠ w →
      ∃ t : ℝ, v + t • (x + y - (z + w)) ∈ interior (convexHull ℝ {x, y, z, w})) : Inside V x y z w := by
  intro v hv h1 h2 h3 h4
  obtain ⟨t, ht⟩ := h v hv h1 h2 h3 h4
  exact ⟨t, (mem_interior_tetra hi _).1 ht⟩

theorem det3_ne_zero (hi : AffineIndependent ℝ ![x, y, z, w]) : det3 (x - y) (z - w) (x + y - (z + w)) ≠ 0 := by
  have h := AcuteCorner.det3_ne_zero_of_affineIndependent hi
  intro h0
  apply h
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three] at h0 ⊢
  linarith

end SameShadow

namespace MinimalityExtra

open SameShadow in
theorem parallelogramShadowIsRupert : ParallelogramShadowIsRupert := by
  intro V x y z w hx hy hz hw hi h hN
  have hI := inside_of_interior hi h
  rcases lt_or_gt_of_ne (det3_ne_zero hi) with hD | hD
  · have hi' : AffineIndependent ℝ ![x, y, w, z] := by
      have h1 := (affineIndependent_equiv (Equiv.swap (2 : Fin 4) 3)).2 hi
      convert h1 using 1
      ext i; fin_cases i <;> rfl
    refine isRupert_of_orientation hx hy hw hz hi' hI.swap ?_ fun h1 => hN h1.swap
    have : Minimality.det3 (x - y) (w - z) (x + y - (w + z)) = -Minimality.det3 (x - y) (z - w) (x + y - (z + w)) := by
      simp [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [this]; linarith
  · exact isRupert_of_orientation hx hy hz hw hi hI hD hN

/-- **Each parallelogram shadow of a nopert has a double normal through its axis.** -/
theorem nopert_parallelogramShadow {V : Finset ℝ³} (hV : IsNopert V) {x y z w : ℝ³} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (hw : w ∈ V) (hi : AffineIndependent ℝ ![x, y, z, w])
    (h : ∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → v ≠ w →
      ∃ t : ℝ, v + t • (x + y - (z + w)) ∈ interior (convexHull ℝ {x, y, z, w})) :
    ∃ a ∈ convexHull ℝ {x, y, z, w}, ∃ b ∈ convexHull ℝ {x, y, z, w}, a ≠ b ∧ ⟪a - b, x + y - (z + w)⟫ = 0 ∧
      (∃ t : ℝ, midpoint ℝ a b = midpoint ℝ x y + t • (x + y - (z + w))) ∧
      ∀ v ∈ V, ⟪a - b, b⟫ ≤ ⟪a - b, v⟫ ∧ ⟪a - b, v⟫ ≤ ⟪a - b, a⟫ := by
  by_contra hN
  exact hV.2 (parallelogramShadowIsRupert V x y z w hx hy hz hw hi h hN)

end MinimalityExtra

namespace SameShadow

/-! ### An example -/

/-- Four corners over the parallelogram, and three vertices inside. -/
noncomputable def exV : Finset ℝ³ :=
  {!₂[3, 0, 2], !₂[-3, 0, 0], !₂[1, 3, 0], !₂[-1, -3, -2], !₂[0, 0, 5], !₂[1, 0, 5], !₂[0, 1, -5]}

theorem ex_card : exV.card = 7 := by
  have h : ∀ a b c a' b' c' : ℝ, (!₂[a, b, c] : ℝ³) = !₂[a', b', c'] ↔ a = a' ∧ b = b' ∧ c = c' := by
    intro a b c a' b' c'
    refine ⟨fun h => ⟨congrArg (· 0) h, congrArg (· 1) h, congrArg (· 2) h⟩, ?_⟩
    rintro ⟨rfl, rfl, rfl⟩; rfl
  unfold exV
  repeat rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, h]; norm_num)]
  rfl

theorem ex_indep : AffineIndependent ℝ ![(!₂[3, 0, 2] : ℝ³), !₂[-3, 0, 0], !₂[1, 3, 0], !₂[-1, -3, -2]] := by
  apply Noperts.affineIndependent_of_det3_ne_zero
  simp [Noperts.det3, Matrix.det_fin_three]
  norm_num

theorem ex_inside : ∀ v ∈ exV, v ≠ !₂[3, 0, 2] → v ≠ !₂[-3, 0, 0] → v ≠ !₂[1, 3, 0] → v ≠ !₂[-1, -3, -2] →
    ∃ t : ℝ, v + t • ((!₂[3, 0, 2] : ℝ³) + !₂[-3, 0, 0] - (!₂[1, 3, 0] + !₂[-1, -3, -2])) ∈
      interior (convexHull ℝ {!₂[3, 0, 2], !₂[-3, 0, 0], !₂[1, 3, 0], !₂[-1, -3, -2]}) := by
  intro v hv h1 h2 h3 h4
  simp only [exV, Finset.mem_insert, Finset.mem_singleton, h1, h2, h3, h4, false_or] at hv
  rcases hv with rfl | rfl | rfl
  · refine ⟨-5 / 4, (mem_interior_tetra ex_indep _).2 ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, ?_⟩⟩
    ext i; fin_cases i <;> simp; norm_num
  · refine ⟨-9 / 8, (mem_interior_tetra ex_indep _).2 ⟨11 / 24, 1 / 8, 5 / 24, 5 / 24, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, ?_⟩⟩
    ext i; fin_cases i <;> simp <;> norm_num
  · refine ⟨5 / 4, (mem_interior_tetra ex_indep _).2 ⟨5 / 36, 1 / 4, 17 / 36, 5 / 36, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, ?_⟩⟩
    ext i; fin_cases i <;> simp <;> norm_num

/-- The four faces of the tetrahedron. -/
theorem ex_faces {a : ℝ³} (ha : a ∈ convexHull ℝ {(!₂[3, 0, 2] : ℝ³), !₂[-3, 0, 0], !₂[1, 3, 0], !₂[-1, -3, -2]}) :
    0 ≤ 9 + 9 * a 2 + 3 * a 0 - 4 * a 1 ∧ 0 ≤ 9 + 9 * a 2 - 9 * a 0 ∧ 0 ≤ 9 - 9 * a 2 + 3 * a 0 + 8 * a 1 ∧
      0 ≤ 9 - 9 * a 2 + 3 * a 0 - 4 * a 1 := by
  have key : ∀ l : ℝ³, ∀ m : ℝ, (∀ p ∈ ({!₂[3, 0, 2], !₂[-3, 0, 0], !₂[1, 3, 0], !₂[-1, -3, -2]} : Set ℝ³), 0 ≤ m + ⟪l, p⟫) →
      0 ≤ m + ⟪l, a⟫ := by
    intro l m h
    have hc : Convex ℝ {p : ℝ³ | -m ≤ ⟪l, p⟫} := convex_halfSpace_ge (innerSL ℝ l).isLinear _
    have := convexHull_min (fun p hp => by have := h p hp; change -m ≤ ⟪l, p⟫; linarith) hc ha
    change -m ≤ ⟪l, a⟫ at this
    linarith
  have k1 := key !₂[3, -4, 9] 9 (by rintro p (rfl | rfl | rfl | rfl) <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)
  have k2 := key !₂[-9, 0, 9] 9 (by rintro p (rfl | rfl | rfl | rfl) <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)
  have k3 := key !₂[3, 8, -9] 9 (by rintro p (rfl | rfl | rfl | rfl) <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)
  have k4 := key !₂[3, -4, -9] 9 (by rintro p (rfl | rfl | rfl | rfl) <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)
  simp [PiLp.inner_apply, Fin.sum_univ_three] at k1 k2 k3 k4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- With `X = 3 g + k`, `Y = 3 k` for the end of the segment in the shadow: `|g|` and `|k|` are at most `1/2`, and only
the midpoints of the sides are left. There the segment is not perpendicular to the side. -/
theorem ex_arith {g k s : ℝ} (hs : s = (3 * g + k) ^ 2 + 9 * k ^ 2) (hs0 : 0 < s) (g1 : g ≤ 1 / 2) (g2 : -(1 / 2) ≤ g)
    (k1 : k ≤ 1 / 2) (k2 : -(1 / 2) ≤ k) (h1 : 9 * g + 3 * k ≤ s) (h2 : -s ≤ 9 * g + 3 * k) (h3 : 3 * g + 10 * k ≤ s)
    (h4 : -s ≤ 3 * g + 10 * k) : False := by
  have a1 : 0 ≤ (1 / 2 - g) * (s + (9 * g + 3 * k)) := mul_nonneg (by linarith only [g1]) (by linarith only [h2])
  have a2 : 0 ≤ (1 / 2 + g) * (s - (9 * g + 3 * k)) := mul_nonneg (by linarith only [g2]) (by linarith only [h1])
  have a3 : 0 ≤ (1 / 2 - k) * (s + (3 * g + 10 * k)) := mul_nonneg (by linarith only [k1]) (by linarith only [h4])
  have a4 : 0 ≤ (1 / 2 + k) * (s - (3 * g + 10 * k)) := mul_nonneg (by linarith only [k2]) (by linarith only [h3])
  have b : (1 / 2 - g) * (s + (9 * g + 3 * k)) + (1 / 2 + g) * (s - (9 * g + 3 * k)) +
      ((1 / 2 - k) * (s + (3 * g + 10 * k)) + (1 / 2 + k) * (s - (3 * g + 10 * k))) = 0 := by rw [hs]; ring
  have b1 := mul_eq_zero.1 (show (1 / 2 - g) * (s + (9 * g + 3 * k)) = 0 by linarith only [hs, a1, a2, a3, a4])
  have b2 := mul_eq_zero.1 (show (1 / 2 + g) * (s - (9 * g + 3 * k)) = 0 by linarith only [hs, a1, a2, a3, a4])
  have b3 := mul_eq_zero.1 (show (1 / 2 - k) * (s + (3 * g + 10 * k)) = 0 by linarith only [hs, a1, a2, a3, a4])
  have b4 := mul_eq_zero.1 (show (1 / 2 + k) * (s - (3 * g + 10 * k)) = 0 by linarith only [hs, a1, a2, a3, a4])
  rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;> rcases b3 with b3 | b3 <;> rcases b4 with b4 | b4 <;> linarith only [b1, b2, g1,
    h3, b3, h4, b4, h1, g2, hs0]

theorem ex_no_normal : ¬ CentralNormal exV !₂[3, 0, 2] !₂[-3, 0, 0] !₂[1, 3, 0] !₂[-1, -3, -2] := by
  rintro ⟨a, ha, b, hb, hab, h1, ⟨t, h2⟩, h3⟩
  obtain ⟨a1, a2, a3, a4⟩ := ex_faces ha
  obtain ⟨b1, b2, b3, b4⟩ := ex_faces hb
  have e2 : a 2 = b 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three] at h1
    linarith
  have m0 := congrArg (· 0) h2
  have m1 := congrArg (· 1) h2
  simp [midpoint_eq_smul_add] at m0 m1
  have e0 : b 0 = -a 0 := by linarith only [m0]
  have e1 : b 1 = -a 1 := by linarith only [m1]
  have c1 := h3 !₂[3, 0, 2] (by simp [exV])
  have c2 := h3 !₂[1, 3, 0] (by simp [exV])
  simp [PiLp.inner_apply, Fin.sum_univ_three, e0, e1, e2] at c1 c2
  simp only [e0, e1, ← e2] at b1 b2 b3 b4
  have hs0 : 0 < a 0 ^ 2 + a 1 ^ 2 := by
    by_contra h0
    have z0 : a 0 = 0 := by linarith only [c1, h0]
    have z1 : a 1 = 0 := by linarith only [c1, c2, h0]
    apply hab
    ext i
    fin_cases i
    · simp [e0, z0]
    · simp [e1, z1]
    · exact e2
  exact ex_arith (g := (a 0 - a 1 / 3) / 3) (k := a 1 / 3) (s := a 0 ^ 2 + a 1 ^ 2) (by ring) hs0 (by linarith only [a2, b4])
    (by linarith only [a4, b2]) (by linarith only [a1, b3]) (by linarith only [a3, b1]) (by linarith only [c1]) (by linarith only [c1])
      (by linarith only [c2]) (by linarith only [c2])

/-- **An integer solid with 7 vertices to which the theorem applies.** -/
theorem parallelogramShadow_example : exV.card = 7 ∧ IsRupert exV :=
  ⟨ex_card, MinimalityExtra.parallelogramShadowIsRupert exV !₂[3, 0, 2] !₂[-3, 0, 0] !₂[1, 3, 0] !₂[-1, -3, -2] (by simp [exV])
    (by simp [exV]) (by simp [exV]) (by simp [exV]) ex_indep ex_inside ex_no_normal⟩

end SameShadow
