module

public import MathlibSubset
public import MinimalityExtra
public import Minimality.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import MinimalityExtra.PassageSymmetry
import Mathlib.GroupTheory.Perm.Cycle.Type
import Nopert

/-!
# A symmetric solid is a limit of Rupert solids

Let the finite point family `v` span a solid, and let `g` be an isometry of space that maps the points
to points of the family, neither the identity nor a point reflection.  Then there is a direction `d`
such that `v + e d` is Rupert for all small `e > 0`.

Write `g x = G x + b`.  The inner copy is posed so that, at `e = 0`, its shadow is the outer shadow
again, with the point `v j` over `v (σ j) = g (v j)`.  To first order in `e` the inner point over
`v i`, `i = σ j`, moves relative to the outer one by the shadow of
`G (d j) - d i + ρ (e₃ × v i) + t`, where the rate `ρ` of a spin about the axis `e₃` of `G` and the
translation `t` are free.  If all these velocities point to interior points of the shadow, `v + e d`
is Rupert for small `e` (`eventually_isRupert`).  `± G` is a rotation about `e₃`.

* The angle is not `0` or `π`.  Look along `u = (1, 0, 1)`.  There is a matrix `D` with
  `G D G⁻¹ - D = -1 + u aᵀ`, `a = (2, 0, 1)`.  With `d i = D (v i)` the inner shadow shrinks uniformly.
* The angle is `π` (a half-turn or a mirror).  Take a horizontal unit vector `k`, the view
  `u = e₃ + e₃ × k`, and `f = e₃ - e₃ × k`.  Then `f` and `k` span the screen and `G f = ± u`, so moves
  along `f` change the outer shadow and not the inner one: the velocities along `f` are arbitrary.
  Along `k` only the extreme points matter.  The spin moves them inward if the highest points have
  the same horizontal position, the lowest points too, and these two positions differ.  A direction
  `k` close to a diameter of the horizontal projection does this.
-/

@[expose] public section

open Filter Topology Minimality
open scoped RealInnerProductSpace Matrix

namespace SymLim

/-! ## Convexity -/

/-- If a ball lies in the hull of `A` and `A` is within `δ` of the hull of `B`, the ball with radius
smaller by `δ` lies in the hull of `B`. -/
theorem ball_subset_hull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A B : Set E}
    (hB : B.Finite) (hBne : B.Nonempty) {z : E} {r δ : ℝ} (hδ : 0 ≤ δ)
    (hb : Metric.ball z r ⊆ convexHull ℝ A) (hAB : ∀ a ∈ A, ∃ q ∈ convexHull ℝ B, dist a q ≤ δ) :
    Metric.ball z (r - δ) ⊆ convexHull ℝ B := by
  intro p hp
  by_contra hpK
  have hK := convex_convexHull ℝ B
  have hKc : IsCompact (convexHull ℝ B) := hB.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨q, hq, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hBne.convexHull
    hKc.isComplete hK p
  have hort := (norm_eq_iInf_iff_real_inner_le_zero hK hq).mp hmin
  have hn : p - q ≠ 0 := fun h => hpK (by rwa [sub_eq_zero.mp h])
  have hN : 0 < ‖p - q‖ := norm_pos_iff.mpr hn
  have hx : p + (δ / ‖p - q‖) • (p - q) ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm] at hp ⊢
    have h1 : ‖(δ / ‖p - q‖) • (p - q)‖ = δ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
    calc _ = ‖(p - z) + (δ / ‖p - q‖) • (p - q)‖ := by congr 1; abel
      _ ≤ ‖p - z‖ + ‖(δ / ‖p - q‖) • (p - q)‖ := norm_add_le _ _
      _ < r := by rw [h1]; linarith
  obtain ⟨q', hq', hd⟩ : ∃ q' ∈ convexHull ℝ B, dist (p + (δ / ‖p - q‖) • (p - q)) q' ≤ δ := by
    have h1 : convexHull ℝ A ⊆ Metric.cthickening δ (convexHull ℝ B) :=
      convexHull_min (fun a ha => by
        obtain ⟨q', hq', hd⟩ := hAB a ha
        exact Metric.mem_cthickening_of_dist_le _ q' _ _ hq' hd) (hK.cthickening δ)
    have h2 := h1 (hb hx)
    rw [hKc.cthickening_eq_biUnion_closedBall hδ] at h2
    simpa using h2
  have h2 := hort q' hq'
  have h3 := (real_inner_le_norm (p - q) (p + (δ / ‖p - q‖) • (p - q) - q'))
  rw [dist_eq_norm] at hd
  have h4 : ⟪p - q, p + (δ / ‖p - q‖) • (p - q) - q'⟫ =
      ‖p - q‖ ^ 2 + δ * ‖p - q‖ - ⟪p - q, q' - q⟫ := by
    rw [show p + (δ / ‖p - q‖) • (p - q) - q' = (p - q) + (δ / ‖p - q‖) • (p - q) - (q' - q) by abel,
      inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have h5 := mul_le_mul_of_nonneg_left hd hN.le
  linarith only [h2, h3, h4, h5, pow_pos hN 2]

/-- The points `y i` move with velocities `dy i`.  A point that starts at `y k` with velocity
`dy k + l (z - y k)`, `z` inside the hull, is inside the moving hull for all small positive times. -/
theorem eventually_mem_interior_hull {ι E : Type*} [Finite ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y dy : ι → E) (k : ι) (z : E) (l : ℝ) (hl : 0 < l)
    (hz : z ∈ interior (convexHull ℝ (Set.range y))) (h : ℝ → E)
    (hh : Tendsto h (𝓝[>] 0) (𝓝 (dy k + l • (z - y k)))) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
      y k + e • h e ∈ interior (convexHull ℝ (Set.range fun i => y i + e • dy i)) := by
  have := Fintype.ofFinite ι
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hid : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsum : Tendsto (fun e : ℝ => e * ∑ i, ‖dy i‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul_const (∑ i, ‖dy i‖)
  have hel : Tendsto (fun e : ℝ => e * l) (𝓝[>] 0) (𝓝 0) := by simpa using hid.mul_const l
  have hζ : Tendsto (fun e : ℝ => l⁻¹ • (h e - dy k) + (y k + e • dy k)) (𝓝[>] 0) (𝓝 z) := by
    have h1 := ((hh.sub_const (dy k)).const_smul l⁻¹).add ((hid.smul_const (dy k)).const_add (y k))
    have h2 : l⁻¹ • (dy k + l • (z - y k) - dy k) + (y k + (0 : ℝ) • dy k) = z := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hl.ne']; simp
    rwa [h2] at h1
  filter_upwards [self_mem_nhdsWithin, hsum.eventually (gt_mem_nhds (half_pos hr)),
    hel.eventually (gt_mem_nhds one_pos), hζ.eventually (Metric.ball_mem_nhds z (half_pos hr))]
    with e he0 he1 he2 he3
  have he0 : 0 < e := he0
  have hsub : Metric.ball z (r - r / 2) ⊆ convexHull ℝ (Set.range fun i => y i + e • dy i) := by
    refine ball_subset_hull (Set.finite_range _) ⟨_, k, rfl⟩ (half_pos hr).le
      (hball.trans interior_subset) ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨_, subset_convexHull ℝ _ ⟨i, rfl⟩, ?_⟩
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg he0.le]
    have := Finset.single_le_sum (f := fun i => ‖dy i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
    have := mul_le_mul_of_nonneg_left this he0.le
    linarith
  rw [sub_half] at hsub
  have hin := interior_maximal hsub Metric.isOpen_ball he3
  have hcomb := (convex_convexHull ℝ (Set.range fun i => y i + e • dy i)).combo_self_interior_mem_interior
    (subset_convexHull ℝ _ ⟨k, rfl⟩) hin (a := 1 - e * l) (b := e * l) (by linarith) (by positivity)
    (by ring)
  convert hcomb using 1
  have h1 : (e * l) • l⁻¹ • (h e - dy k) = e • (h e - dy k) := by
    rw [smul_smul]; congr 1; field_simp
  rw [smul_add (e * l), h1]
  module

/-- At an interior point of a set, a linear functional is less than any upper bound on the set. -/
theorem lt_of_mem_interior {S : Set ℝ³} {p : ℝ³} (hp : p ∈ interior S) (φ : ℝ³ →L[ℝ] ℝ) (x : ℝ³)
    (hx : 0 < φ x) {m : ℝ} (hm : ∀ q ∈ S, φ q ≤ m) : φ p < m := by
  have hc : Tendsto (fun e : ℝ => p + e • x) (𝓝[>] 0) (𝓝 p) := by
    have : Continuous fun e : ℝ => p + e • x := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨e, he, he0⟩ := ((hc.eventually (isOpen_interior.mem_nhds hp)).and
    self_mem_nhdsWithin).exists
  have h1 := hm _ (interior_subset he)
  have h2 : 0 < e * φ x := mul_pos he0 hx
  simp only [map_add, map_smul, smul_eq_mul] at h1
  linarith

theorem hull_le {ι : Type*} {v : ι → ℝ³} (φ : ℝ³ →L[ℝ] ℝ) {m : ℝ} (h : ∀ i, φ (v i) ≤ m) :
    ∀ q ∈ convexHull ℝ (Set.range v), φ q ≤ m :=
  convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) (convex_halfSpace_le φ.isLinear m)

/-- Interior points of a hull take every value strictly between the values at two points. -/
theorem exists_interior_value {S : Set ℝ³} (hS : Convex ℝ S) {p a b : ℝ³} (hp : p ∈ interior S)
    (ha : a ∈ S) (hb : b ∈ S) (φ : ℝ³ →L[ℝ] ℝ) (hpa : φ p < φ a) (hpb : φ b < φ p) {c : ℝ}
    (hca : c < φ a) (hcb : φ b < c) : ∃ z ∈ interior S, φ z = c := by
  have key : ∀ q ∈ S, ∀ s : ℝ, 0 < s → s ≤ 1 → (1 - s) • q + s • p ∈ interior S :=
    fun q hq s h0 h1 => hS.combo_self_interior_mem_interior hq hp (by linarith) h0 (by ring)
  rcases le_total (φ p) c with h | h
  · have h1 : 0 < φ a - φ p := by linarith
    refine ⟨_, key a ha ((φ a - c) / (φ a - φ p)) (div_pos (by linarith) h1)
      ((div_le_one h1).mpr (by linarith)), ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  · have h1 : 0 < φ p - φ b := by linarith
    refine ⟨_, key b hb ((c - φ b) / (φ p - φ b)) (div_pos (by linarith) h1)
      ((div_le_one h1).mpr (by linarith)), ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    field_simp
    ring

/-! ## The first-order criterion -/

/-- The shadow map at the view matrix `O`. -/
noncomputable def shad (O : Matrix (Fin 3) (Fin 3) ℝ) : ℝ³ →ₗ[ℝ] ℝ² := projL ∘ₗ O.toEuclideanLin

theorem shad_apply (O : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ³) :
    shad O x = proj_xy (O.toEuclideanLin x) := rfl

theorem shad_surjective {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O ∈ SO3) :
    Function.Surjective (shad O) := by
  intro y
  refine ⟨Oᵀ.toEuclideanLin !₂[y 0, y 1, 0], ?_⟩
  have h : O * Oᵀ = 1 := MinimalityExtra.orth_iff.mp hO.1
  rw [shad_apply, ← MinimalityExtra.tel_mul, h]
  ext i; fin_cases i <;> simp [proj_xy]

theorem innerShadow_hull (R : Matrix (Fin 3) (Fin 3) ℝ) (o : ℝ²) (V : Set ℝ³) :
    innerShadow R o (convexHull ℝ V) =
      convexHull ℝ ((fun p => o + proj_xy (R.toEuclideanLin p)) '' V) := by
  let f : ℝ³ →ᵃ[ℝ] ℝ² := (AffineEquiv.constVAdd ℝ ℝ² o).toAffineMap.comp (shad R).toAffineMap
  have hfe : (f : ℝ³ → ℝ²) = fun p => o + proj_xy (R.toEuclideanLin p) := by
    funext p; simp [f, shad_apply, vadd_eq_add]
  rw [← hfe, ← f.image_convexHull, hfe]
  rfl

/-- The difference quotient at `e` of the rotation by the angle `2 arctan (e ρ / 2)` about `e₃`. -/
noncomputable def spin (ρ e : ℝ) (x : ℝ³) : ℝ³ :=
  (e * ρ ^ 2 / 2 / (1 + (e * ρ / 2) ^ 2)) • !₂[-x 0, -x 1, 0] +
    (ρ / (1 + (e * ρ / 2) ^ 2)) • !₂[-x 1, x 0, 0]

theorem spin_zero (ρ : ℝ) (x : ℝ³) : spin ρ 0 x = ρ • !₂[-x 1, x 0, 0] := by simp [spin]

theorem continuous_spin (ρ : ℝ) (x : ℝ³) : Continuous fun e => spin ρ e x := by
  have h : ∀ e : ℝ, 1 + (e * ρ / 2) ^ 2 ≠ 0 := fun e => by positivity
  have h1 : Continuous fun e : ℝ => e * ρ ^ 2 / 2 / (1 + (e * ρ / 2) ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) h
  have h2 : Continuous fun e : ℝ => ρ / (1 + (e * ρ / 2) ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) h
  exact (h1.smul continuous_const).add (h2.smul continuous_const)

theorem exists_spin (ρ e : ℝ) : ∃ C ∈ SO3, ∀ x : ℝ³, C.toEuclideanLin x = x + e • spin ρ e x := by
  have h : 1 + (e * ρ / 2) ^ 2 ≠ 0 := by positivity
  refine ⟨rotZ ((1 - (e * ρ / 2) ^ 2) / (1 + (e * ρ / 2) ^ 2)) (e * ρ / (1 + (e * ρ / 2) ^ 2)),
    rotZ_mem_SO3 (by field_simp; ring), fun x => ?_⟩
  ext i
  fin_cases i <;> simp [rotZ, spin, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

theorem mul_mem_SO3 {O C G : Matrix (Fin 3) (Fin 3) ℝ} (hO : O ∈ SO3) (hC : C ∈ SO3)
    (hG : G ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    Matrix.diagonal ![1, 1, G.det] * (O * C * G) ∈ SO3 := by
  have hd := MinimalityExtra.orth_det hG
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨mul_mem (MinimalityExtra.diag_orth hd) (mul_mem (mul_mem hO.1 hC.1) hG), ?_⟩
  have h1 : O.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hO).2
  have h2 : C.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hC).2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, MinimalityExtra.diag_det, h1, h2]
  linarith

/-- **First-order criterion.**  If every velocity of the inner points relative to the outer ones
points to an interior point of the shadow, small moves along `d` give Rupert solids. -/
theorem eventually_isRupert {ι : Type*} [Fintype ι] (v d : ι → ℝ³) (σ : ι → ι)
    (G O : Matrix (Fin 3) (Fin 3) ℝ) (hG : G ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hO : O ∈ SO3)
    (b t : ℝ³) (ρ : ℝ) (hσ : ∀ j, v (σ j) = G.toEuclideanLin (v j) + b)
    (H : ∀ j, ∃ l > (0 : ℝ), ∃ z ∈ interior (convexHull ℝ (Set.range v)),
      shad O (G.toEuclideanLin (d j) - d (σ j) + spin ρ 0 (v (σ j)) + t) =
        l • shad O (z - v (σ j))) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), IsRupert (Finset.univ.image fun i => v i + e • d i) := by
  have hcont : Continuous (shad O) := LinearMap.continuous_of_finiteDimensional _
  have hopen : IsOpenMap (shad O) := LinearMap.isOpenMap_of_finiteDimensional _ (shad_surjective hO)
  have key : ∀ j, ∀ᶠ e in 𝓝[>] (0 : ℝ),
      shad O (v (σ j)) + e • shad O (spin ρ e (v (σ j)) + (G.toEuclideanLin (d j) +
        e • spin ρ e (G.toEuclideanLin (d j))) + t) ∈
      interior (convexHull ℝ (Set.range fun i => shad O (v i) + e • shad O (d i))) := by
    intro j
    obtain ⟨l, hl, z, hz, hzl⟩ := H j
    refine eventually_mem_interior_hull (fun i => shad O (v i)) (fun i => shad O (d i)) (σ j) (shad O z)
      l hl ?_ _ ?_
    · have h1 := hopen.image_interior_subset (convexHull ℝ (Set.range v)) ⟨z, hz, rfl⟩
      rwa [LinearMap.image_convexHull, ← Set.range_comp] at h1
    · have hc : Continuous fun e : ℝ => shad O (spin ρ e (v (σ j)) + (G.toEuclideanLin (d j) +
          e • spin ρ e (G.toEuclideanLin (d j))) + t) :=
        hcont.comp (((continuous_spin ρ _).add (continuous_const.add
          (continuous_id.smul (continuous_spin ρ _)))).add continuous_const)
      have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      convert h1 using 2
      rw [← map_sub, ← hzl, ← map_add]
      congr 1
      rw [zero_smul]; abel
  filter_upwards [eventually_all.mpr key] with e he
  obtain ⟨C, hC, hCx⟩ := exists_spin ρ e
  rw [isRupert_iff_shadows]
  refine ⟨_, mul_mem_SO3 hO hC hG, shad O (C.toEuclideanLin b) + e • shad O t, O, hO, ?_⟩
  have hout : outerShadow O (convexHull ℝ
      ((Finset.univ.image fun i => v i + e • d i : Finset ℝ³) : Set ℝ³)) =
      convexHull ℝ (Set.range fun i => shad O (v i) + e • shad O (d i)) := by
    change shad O '' _ = _
    rw [LinearMap.image_convexHull, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      ← Set.range_comp]
    congr 2; funext i; simp
  rw [hout, innerShadow_hull]
  refine convexHull_min ?_ (convex_convexHull ℝ _).interior
  rintro _ ⟨_, hp, rfl⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  convert he j using 1
  have h2 : C.toEuclideanLin (v (σ j)) = v (σ j) + e • spin ρ e (v (σ j)) := hCx _
  have h3 : C.toEuclideanLin (G.toEuclideanLin (v j)) =
      v (σ j) + e • spin ρ e (v (σ j)) - C.toEuclideanLin b := by
    rw [← h2, hσ j, map_add]; abel
  beta_reduce
  rw [MinimalityExtra.proj_diag, MinimalityExtra.tel_mul, MinimalityExtra.tel_mul, ← shad_apply,
    map_add, map_add, h3, map_smul, map_smul, hCx (G.toEuclideanLin (d j))]
  simp only [map_add, map_sub, map_smul, smul_add]
  abel

/-! ## Normal form of the symmetry -/

/-- `± G` is a rotation about `e₃` by the angle with cosine `c` and sine `s`. -/
def stdG (ε c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![ε * c, -(ε * s), 0; ε * s, ε * c, 0; 0, 0, ε]

theorem stdG_orth {ε c s : ℝ} (hε : ε * ε = 1) (h : c ^ 2 + s ^ 2 = 1) :
    stdG ε c s ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [MinimalityExtra.orth_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stdG, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination hε | linear_combination ε * ε * h + hε

theorem rot_det_sub_one {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO3) : (A - 1).det = 0 := by
  have h1 : A * Aᵀ = 1 := MinimalityExtra.orth_iff.mp hA.1
  have h2 : A.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hA).2
  have h3 : A - 1 = A * (-(A - 1))ᵀ := by
    rw [Matrix.transpose_neg, Matrix.transpose_sub, Matrix.transpose_one, mul_neg, mul_sub, h1,
      mul_one, neg_sub]
  have h4 := congrArg Matrix.det h3
  rw [Matrix.det_mul, h2, Matrix.det_transpose, Matrix.det_neg] at h4
  norm_num at h4
  linarith

theorem exists_std (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : G ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∃ Q ∈ SO3, ∃ ε c s : ℝ, ε * ε = 1 ∧ c ^ 2 + s ^ 2 = 1 ∧ Q * G = stdG ε c s * Q := by
  have hd := MinimalityExtra.orth_det hG
  have hA : G.det • G ∈ SO3 := by
    refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
    · rw [MinimalityExtra.orth_iff, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hd, one_smul, MinimalityExtra.orth_iff.mp hG]
    · rw [Matrix.det_smul, Fintype.card_fin]; linear_combination (G.det * G.det + 1) * hd
  obtain ⟨a, ha0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (rot_det_sub_one hA)
  have ha' : (G.det • G).toEuclideanLin (WithLp.toLp 2 a) = WithLp.toLp 2 a := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at ha
    ext i; simpa [Matrix.toLpLin_apply, Matrix.smul_mulVec] using congrFun ha i
  obtain ⟨Q, hQ, r, hr, hQa⟩ := exists_rotation_to_ez (WithLp.toLp 2 a) (by
    intro h; apply ha0; funext i; simpa using congrArg (fun x : ℝ³ => x i) h)
  have hQt : Qᵀ * Q = 1 := MinimalityExtra.orth_iff' hQ.1
  have hQt' : Q * Qᵀ = 1 := MinimalityExtra.orth_iff.mp hQ.1
  obtain ⟨B, hBdef⟩ : ∃ B, B = Q * (G.det • G) * Qᵀ := ⟨_, rfl⟩
  have hB : B ∈ SO3 := by
    refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
    · rw [hBdef]
      refine mul_mem (mul_mem hQ.1 hA.1) ?_
      rw [MinimalityExtra.orth_iff, Matrix.transpose_transpose, hQt]
    · have h1 : Q.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2
      have h2 := (Matrix.mem_specialOrthogonalGroup_iff.mp hA).2
      rw [hBdef, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h1, h2]; norm_num
  have hBQ : B * Q = Q * (G.det • G) := by rw [hBdef, Matrix.mul_assoc, hQt, Matrix.mul_one]
  have hBe : B.toEuclideanLin ez = ez := by
    have h1 : B.toEuclideanLin (r • ez) = r • ez := by
      rw [← hQa, ← MinimalityExtra.tel_mul, hBQ, MinimalityExtra.tel_mul, ha']
    rw [map_smul] at h1
    exact smul_right_injective _ hr h1
  have e2 : ∀ i, B i 2 = ez i := fun i => by
    have := congrArg (fun x : ℝ³ => x i) hBe
    simpa [ez, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have h02 : B 0 2 = 0 := by simpa [ez] using e2 0
  have h12 : B 1 2 = 0 := by simpa [ez] using e2 1
  have h22 : B 2 2 = 1 := by simpa [ez] using e2 2
  have ho : ∀ i j, B 0 i * B 0 j + B 1 i * B 1 j + B 2 i * B 2 j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by
    have := congrFun (congrFun (MinimalityExtra.orth_iff' hB.1) i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have h20 : B 2 0 = 0 := by have := ho 0 2; simpa [h02, h12, h22] using this
  have h21 : B 2 1 = 0 := by have := ho 1 2; simpa [h02, h12, h22] using this
  have o00 := ho 0 0
  have o01 := ho 0 1
  have hdet : B.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hB).2
  rw [Matrix.det_fin_three] at hdet
  simp only [h02, h12, h22, h20, h21, Matrix.one_apply_eq, Matrix.one_apply_ne (zero_ne_one),
    mul_zero, mul_one, zero_mul, add_zero, sub_zero] at o00 o01 hdet
  have h11 : B 1 1 = B 0 0 := by
    linear_combination (-B 1 1) * o00 + B 1 0 * o01 + B 0 0 * hdet
  have h01 : B 0 1 = -B 1 0 := by
    linear_combination (-B 0 1) * o00 + B 0 0 * o01 - B 1 0 * hdet
  refine ⟨Q, hQ, G.det, B 0 0, B 1 0, hd, by linear_combination o00, ?_⟩
  have hstd : stdG G.det (B 0 0) (B 1 0) = G.det • B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stdG, h02, h12, h22, h20, h21, h11, h01]
  rw [hstd, Matrix.smul_mul, hBQ, Matrix.mul_smul, smul_smul, hd, one_smul]

/-! ## The angle is not `0` or `π` -/

/-- The view along `(1, 0, 1)`; `r = √2 / 2`. -/
def viewA (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![r, 0, -r; 0, 1, 0; r, 0, r]

theorem viewA_mem {r : ℝ} (hr : r * r = 1 / 2) : viewA r ∈ SO3 := by
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
  · rw [MinimalityExtra.orth_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [viewA, Matrix.mul_apply, Fin.sum_univ_three] <;>
      linear_combination 2 * hr
  · simp [viewA, Matrix.det_fin_three]; linear_combination 2 * hr

/-- The matrix `D` with `G D G⁻¹ - D = -1 + u aᵀ`, `u = (1, 0, 1)`, `a = (2, 0, 1)`. -/
noncomputable def matD (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1 / 2, -c / (2 * s), -1 / 2; -c / (2 * s), 1 / 2, -(1 + c) / (2 * s); -1, -(1 + c) / s, 0]

theorem matD_comm {ε c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) (x : ℝ³) :
    (stdG ε c s).toEuclideanLin ((matD c s).toEuclideanLin x) -
      (matD c s).toEuclideanLin ((stdG ε c s).toEuclideanLin x) =
    -(stdG ε c s).toEuclideanLin x + (2 * (stdG ε c s).toEuclideanLin x 0 +
      (stdG ε c s).toEuclideanLin x 2) • !₂[1, 0, 1] := by
  have hc : c ^ 2 = 1 - s ^ 2 := by linarith
  ext i
  fin_cases i <;> simp [stdG, matD, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring_nf <;> simp only [hc] <;> ring

theorem shad_viewA (r : ℝ) : shad (viewA r) !₂[1, 0, 1] = 0 := by
  ext i; fin_cases i <;> simp [shad_apply, proj_xy, viewA]

theorem exists_direction_generic {ι : Type*} [Fintype ι] (v : ι → ℝ³) (σ : ι → ι)
    {ε c s : ℝ} (hε : ε * ε = 1) (h : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) (b : ℝ³)
    (hσ : ∀ j, v (σ j) = (stdG ε c s).toEuclideanLin (v j) + b)
    (hv : (interior (convexHull ℝ (Set.range v))).Nonempty) :
    ∃ d : ι → ℝ³, ∀ᶠ e in 𝓝[>] (0 : ℝ),
      IsRupert (Finset.univ.image fun i => v i + e • d i) := by
  obtain ⟨z, hz⟩ := hv
  have hr : √2 / 2 * (√2 / 2) = 1 / 2 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linarith
  refine ⟨fun i => (matD c s).toEuclideanLin (v i), eventually_isRupert v _ σ (stdG ε c s)
    (viewA (√2 / 2)) (stdG_orth hε h) (viewA_mem hr) b (z - b + (matD c s).toEuclideanLin b) 0 hσ
    fun j => ⟨1, one_pos, z, hz, ?_⟩⟩
  have h1 := matD_comm (ε := ε) h hs (v j)
  have h2 : (stdG ε c s).toEuclideanLin ((matD c s).toEuclideanLin (v j)) -
      (matD c s).toEuclideanLin (v (σ j)) + spin 0 0 (v (σ j)) +
        (z - b + (matD c s).toEuclideanLin b) =
      (z - v (σ j)) + (2 * (stdG ε c s).toEuclideanLin (v j) 0 +
      (stdG ε c s).toEuclideanLin (v j) 2) • !₂[1, 0, 1] := by
    rw [spin_zero, zero_smul, hσ j, map_add]
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    abel
  rw [h2, map_add, map_smul, shad_viewA, smul_zero, add_zero, one_smul]

/-! ## The angle is `π` -/

/-- The view along `u = e₃ + e₃ × k`; the screen is spanned by `f = e₃ - e₃ × k` and `k`. -/
def viewB (r p q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![r * q, -(r * p), r; p, q, 0; -(r * q), r * p, r]

theorem viewB_mem {r p q : ℝ} (hr : r * r = 1 / 2) (hk : p ^ 2 + q ^ 2 = 1) : viewB r p q ∈ SO3 := by
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
  · rw [MinimalityExtra.orth_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [viewB, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
        | ring1
        | linear_combination hk
        | linear_combination r * r * hk + 2 * hr
        | linear_combination -r * r * hk
  · simp [viewB, Matrix.det_fin_three]
    linear_combination 2 * r * r * hk + 2 * hr

theorem shad_viewB_eq_zero {r p q : ℝ} {x : ℝ³} (h1 : q * x 0 - p * x 1 + x 2 = 0)
    (h2 : p * x 0 + q * x 1 = 0) : shad (viewB r p q) x = 0 := by
  ext i; fin_cases i <;> simp [shad_apply, proj_xy, viewB, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  · linear_combination r * h1
  · linear_combination h2

/-- The functional `x ↦ p x₀ + q x₁`. -/
noncomputable def hor (p q : ℝ) : ℝ³ →L[ℝ] ℝ :=
  p • EuclideanSpace.proj (0 : Fin 3) + q • EuclideanSpace.proj (1 : Fin 3)

theorem hor_apply (p q : ℝ) (x : ℝ³) : hor p q x = p * x 0 + q * x 1 := by simp [hor]

/-- A direction close to a diameter of the horizontal projection: one highest and one lowest
position, at different places across. -/
theorem exists_tilted_diameter {ι : Type*} [Finite ι] (v : ι → ℝ³) (i₁ i₂ : ι)
    (hne : ¬(v i₁ 0 = v i₂ 0 ∧ v i₁ 1 = v i₂ 1)) :
    ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧ ∃ a b : ι,
      (∀ i, (v i 0 = v a 0 ∧ v i 1 = v a 1) ∨ hor p q (v i) < hor p q (v a)) ∧
      (∀ i, (v i 0 = v b 0 ∧ v i 1 = v b 1) ∨ hor p q (v b) < hor p q (v i)) ∧
      hor p q (v b) < hor p q (v a) ∧ hor (-q) p (v a) ≠ hor (-q) p (v b) := by
  have : Nonempty (ι × ι) := ⟨(i₁, i₂)⟩
  obtain ⟨⟨a, b⟩, hab⟩ := Finite.exists_max
    fun m : ι × ι => (v m.1 0 - v m.2 0) ^ 2 + (v m.1 1 - v m.2 1) ^ 2
  simp only [Prod.forall] at hab
  obtain ⟨X, hX⟩ : ∃ X, X = v a 0 - v b 0 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = v a 1 - v b 1 := ⟨_, rfl⟩
  have hpos : 0 < X ^ 2 + Y ^ 2 := by
    refine lt_of_lt_of_le ?_ (hX ▸ hY ▸ hab i₁ i₂)
    by_contra hle
    apply hne
    constructor <;> nlinarith only [hle, sq_nonneg (v i₁ 0 - v i₂ 0), sq_nonneg (v i₁ 1 - v i₂ 1)]
  -- a positive number stays positive after a small change
  have small : ∀ A B : ℝ, 0 < A → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < A + δ * B := fun A B hA => by
    have hc : Continuous fun δ : ℝ => A + δ * B := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [zero_mul, add_zero] at this
    exact this.eventually (lt_mem_nhds hA)
  have ha : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), (v i 0 = v a 0 ∧ v i 1 = v a 1) ∨
      0 < X * (v a 0 - v i 0) + Y * (v a 1 - v i 1) +
        δ * (-Y * (v a 0 - v i 0) + X * (v a 1 - v i 1)) := fun i => by
    by_cases h : v i 0 = v a 0 ∧ v i 1 = v a 1
    · exact Eventually.of_forall fun _ => Or.inl h
    · refine (small _ _ ?_).mono fun _ => Or.inr
      have h1 := hab i b
      have h2 : 0 < (v a 0 - v i 0) ^ 2 + (v a 1 - v i 1) ^ 2 := by
        by_contra hle
        apply h
        constructor <;> nlinarith only [hle, sq_nonneg (v a 0 - v i 0), sq_nonneg (v a 1 - v i 1)]
      rw [hX, hY]; linarith only [h1, h2]
  have hb : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), (v i 0 = v b 0 ∧ v i 1 = v b 1) ∨
      0 < X * (v i 0 - v b 0) + Y * (v i 1 - v b 1) +
        δ * (-Y * (v i 0 - v b 0) + X * (v i 1 - v b 1)) := fun i => by
    by_cases h : v i 0 = v b 0 ∧ v i 1 = v b 1
    · exact Eventually.of_forall fun _ => Or.inl h
    · refine (small _ _ ?_).mono fun _ => Or.inr
      have h1 := hab a i
      have h2 : 0 < (v i 0 - v b 0) ^ 2 + (v i 1 - v b 1) ^ 2 := by
        by_contra hle
        apply h
        constructor <;> nlinarith only [hle, sq_nonneg (v i 0 - v b 0), sq_nonneg (v i 1 - v b 1)]
      rw [hX, hY]; linarith only [h1, h2]
  obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ := (((eventually_all.mpr ha).and (eventually_all.mpr hb)).and
    self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  -- normalize `(X, Y) + δ (-Y, X)`
  have hL : 0 < (X - δ * Y) ^ 2 + (Y + δ * X) ^ 2 := by
    have : (X - δ * Y) ^ 2 + (Y + δ * X) ^ 2 = (1 + δ ^ 2) * (X ^ 2 + Y ^ 2) := by ring
    rw [this]; positivity
  obtain ⟨m, hm⟩ : ∃ m, m = (√((X - δ * Y) ^ 2 + (Y + δ * X) ^ 2))⁻¹ := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hm2 : m ^ 2 * ((X - δ * Y) ^ 2 + (Y + δ * X) ^ 2) = 1 := by
    rw [hm, inv_pow, Real.sq_sqrt hL.le, inv_mul_cancel₀ hL.ne']
  refine ⟨m * (X - δ * Y), m * (Y + δ * X), by linear_combination hm2, a, b, fun i => ?_,
    fun i => ?_, ?_, ?_⟩
  · refine (h1 i).imp_right fun h => ?_
    simp only [hor_apply]
    linarith [mul_pos hm0 h]
  · refine (h2 i).imp_right fun h => ?_
    simp only [hor_apply]
    linarith [mul_pos hm0 h]
  · simp only [hor_apply]
    have : 0 < m * (X ^ 2 + Y ^ 2) := by positivity
    rw [hX, hY] at this ⊢
    linarith
  · simp only [hor_apply]
    intro h
    have h3 : m * δ * (X ^ 2 + Y ^ 2) = 0 := by rw [hX, hY] at h ⊢; linear_combination -h
    have : 0 < m * δ * (X ^ 2 + Y ^ 2) := by positivity
    linarith

theorem exists_horizontal_ne {ι : Type*} (v : ι → ℝ³)
    (hv : (interior (convexHull ℝ (Set.range v))).Nonempty) : ∃ i j, v i 0 ≠ v j 0 := by
  by_contra! h
  obtain ⟨p, hp⟩ := hv
  obtain ⟨_, i, rfl⟩ := convexHull_nonempty_iff.mp ⟨p, interior_subset hp⟩
  have h1 := lt_of_mem_interior hp (hor 1 0) !₂[1, 0, 0] (by simp [hor_apply]) (m := v i 0)
    (hull_le _ fun j => by simp [hor_apply, h j i])
  have h2 := lt_of_mem_interior hp (hor (-1) 0) !₂[-1, 0, 0] (by simp [hor_apply]) (m := -v i 0)
    (hull_le _ fun j => by simp [hor_apply, h j i])
  simp only [hor_apply] at h1 h2
  linarith

theorem exists_direction_half_turn {ι : Type*} [Fintype ι] (v : ι → ℝ³) (σ : ι → ι)
    {ε : ℝ} (hε : ε * ε = 1) (b : ℝ³)
    (hσ : ∀ j, v (σ j) = (stdG ε (-1) 0).toEuclideanLin (v j) + b)
    (hv : (interior (convexHull ℝ (Set.range v))).Nonempty) :
    ∃ d : ι → ℝ³, ∀ᶠ e in 𝓝[>] (0 : ℝ),
      IsRupert (Finset.univ.image fun i => v i + e • d i) := by
  obtain ⟨i₁, i₂, h12⟩ := exists_horizontal_ne v hv
  obtain ⟨p, q, hpq, a, c, ha, hc, hca, hne⟩ := exists_tilted_diameter v i₁ i₂ fun h => h12 h.1
  obtain ⟨w, hw⟩ := hv
  have hr : √2 / 2 * (√2 / 2) = 1 / 2 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linarith
  have hle : ∀ i, hor p q (v i) ≤ hor p q (v a) := fun i => by
    rcases ha i with h | h
    · simp [hor_apply, h.1, h.2]
    · exact h.le
  have hge : ∀ i, hor p q (v c) ≤ hor p q (v i) := fun i => by
    rcases hc i with h | h
    · simp [hor_apply, h.1, h.2]
    · exact h.le
  have hwa : hor p q w < hor p q (v a) :=
    lt_of_mem_interior hw _ !₂[p, q, 0] (by simp [hor_apply]; linarith only [hpq]) (hull_le _ hle)
  have hwc : hor p q (v c) < hor p q w := by
    have := lt_of_mem_interior hw (hor (-p) (-q)) !₂[-p, -q, 0] (by simp [hor_apply]; linarith only [hpq])
      (m := -hor p q (v c)) (hull_le _ fun i => by have := hge i; simp only [hor_apply] at this ⊢; linarith)
    simp only [hor_apply] at this ⊢
    linarith
  -- the vertical velocity `m + ρ' (across)` is `-1` at the top and `1` at the bottom
  obtain ⟨ρ, τ, hta, htc⟩ : ∃ ρ τ : ℝ, -ρ * hor (-q) p (v a) + τ = -1 ∧
      -ρ * hor (-q) p (v c) + τ = 1 := by
    have h0 : hor (-q) p (v a) - hor (-q) p (v c) ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨2 / (hor (-q) p (v a) - hor (-q) p (v c)),
      -1 + 2 / (hor (-q) p (v a) - hor (-q) p (v c)) * hor (-q) p (v a), by ring, ?_⟩
    field_simp; ring
  have hz : ∀ i, ∃ l > (0 : ℝ), ∃ z ∈ interior (convexHull ℝ (Set.range v)),
      -ρ * hor (-q) p (v i) + τ = l * (hor p q z - hor p q (v i)) := by
    intro i
    have fin : ∀ l > (0 : ℝ), hor p q (v i) + (-ρ * hor (-q) p (v i) + τ) / l < hor p q (v a) →
        hor p q (v c) < hor p q (v i) + (-ρ * hor (-q) p (v i) + τ) / l →
        ∃ l > (0 : ℝ), ∃ z ∈ interior (convexHull ℝ (Set.range v)),
          -ρ * hor (-q) p (v i) + τ = l * (hor p q z - hor p q (v i)) := by
      intro l hl h1 h2
      obtain ⟨z, hz, hzv⟩ := exists_interior_value (convex_convexHull ℝ _) hw
        (subset_convexHull ℝ _ ⟨a, rfl⟩) (subset_convexHull ℝ _ ⟨c, rfl⟩) _ hwa hwc h1 h2
      exact ⟨l, hl, z, hz, by rw [hzv]; field_simp; ring⟩
    have hg : 0 < hor p q (v a) - hor p q (v c) := by linarith
    have two : (1 : ℝ) / (2 / (hor p q (v a) - hor p q (v c))) =
        (hor p q (v a) - hor p q (v c)) / 2 := by field_simp
    rcases ha i with h | h
    · have e1 : hor p q (v i) = hor p q (v a) := by simp [hor_apply, h.1, h.2]
      have e2 : hor (-q) p (v i) = hor (-q) p (v a) := by simp [hor_apply, h.1, h.2]
      refine fin (2 / (hor p q (v a) - hor p q (v c))) (by positivity) ?_ ?_ <;>
        rw [e1, e2, hta, neg_div, two] <;> linarith only [hwa, hwc]
    rcases hc i with h' | h'
    · have e1 : hor p q (v i) = hor p q (v c) := by simp [hor_apply, h'.1, h'.2]
      have e2 : hor (-q) p (v i) = hor (-q) p (v c) := by simp [hor_apply, h'.1, h'.2]
      refine fin (2 / (hor p q (v a) - hor p q (v c))) (by positivity) ?_ ?_ <;>
        rw [e1, e2, htc, two] <;> linarith only [hwa, hwc]
    · generalize -ρ * hor (-q) p (v i) + τ = m at fin ⊢
      obtain ⟨g, hg0, hg1, hg2⟩ : ∃ g > 0, g ≤ hor p q (v a) - hor p q (v i) ∧
          g ≤ hor p q (v i) - hor p q (v c) :=
        ⟨min _ _, lt_min (by linarith) (by linarith only [h']), min_le_left _ _, min_le_right _ _⟩
      have hm : |m / ((|m| + 1) / g)| < g := by
        rw [abs_div, abs_of_pos (show 0 < (|m| + 1) / g by positivity), div_div_eq_mul_div,
          div_lt_iff₀ (by positivity)]
        linarith only [hg0]
      obtain ⟨h1, h2⟩ := abs_lt.mp hm
      exact fin ((|m| + 1) / g) (by positivity) (by linarith) (by linarith only [hg2, h1])
  choose l hl z hz hzv using hz
  let η : ι → ℝ := fun i => (hor q (-p) (spin ρ 0 (v i) + !₂[τ * p, τ * q, 0] - l i • (z i - v i)) +
    (spin ρ 0 (v i) + !₂[τ * p, τ * q, 0] - l i • (z i - v i)) 2) / 2
  refine ⟨fun i => η i • !₂[q, -p, 1], eventually_isRupert v _ σ (stdG ε (-1) 0)
    (viewB (√2 / 2) p q) (stdG_orth hε (by norm_num)) (viewB_mem hr hpq) b !₂[τ * p, τ * q, 0] ρ hσ
    fun j => ⟨l (σ j), hl _, z (σ j), hz _, ?_⟩⟩
  rw [← map_smul, ← sub_eq_zero, ← map_sub]
  have hG : (stdG ε (-1) 0).toEuclideanLin (η j • !₂[q, -p, 1]) = (η j * ε) • !₂[-q, p, 1] := by
    ext i; fin_cases i <;> simp [stdG] <;> ring
  rw [hG]
  have hη : 2 * η (σ j) = hor q (-p) (spin ρ 0 (v (σ j)) + !₂[τ * p, τ * q, 0] -
      l (σ j) • (z (σ j) - v (σ j))) + (spin ρ 0 (v (σ j)) + !₂[τ * p, τ * q, 0] -
      l (σ j) • (z (σ j) - v (σ j))) 2 := by simp only [η]; ring
  have hk := hzv (σ j)
  generalize η (σ j) = x at hη ⊢
  apply shad_viewB_eq_zero
  · simp [hor_apply, spin_zero] at hη ⊢
    linear_combination -hη + (-η j * ε - x) * hpq
  · simp [hor_apply, spin_zero] at hk ⊢
    linear_combination hk + τ * hpq

/-! ## The theorem -/

theorem exists_direction_matrix {ι : Type*} [Fintype ι] (v : ι → ℝ³) (σ : ι → ι)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : G ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (h1 : G ≠ 1)
    (h2 : G ≠ -1) (b : ℝ³) (hσ : ∀ j, v (σ j) = G.toEuclideanLin (v j) + b)
    (hv : (interior (convexHull ℝ (Set.range v))).Nonempty) :
    ∃ d : ι → ℝ³, ∀ᶠ e in 𝓝[>] (0 : ℝ),
      IsRupert (Finset.univ.image fun i => v i + e • d i) := by
  obtain ⟨Q, hQ, ε, c, s, hε, hcs, hQG⟩ := exists_std G hG
  have hQt : Qᵀ * Q = 1 := MinimalityExtra.orth_iff' hQ.1
  have hQt' : Q * Qᵀ = 1 := MinimalityExtra.orth_iff.mp hQ.1
  have hσ' : ∀ j, Q.toEuclideanLin (v (σ j)) =
      (stdG ε c s).toEuclideanLin (Q.toEuclideanLin (v j)) + Q.toEuclideanLin b := fun j => by
    rw [hσ, map_add, ← MinimalityExtra.tel_mul, hQG, MinimalityExtra.tel_mul]
  have hv' : (interior (convexHull ℝ (Set.range fun i => Q.toEuclideanLin (v i)))).Nonempty := by
    have h3 : (so3Isometry hQ) '' interior (convexHull ℝ (Set.range v)) =
        interior (convexHull ℝ (Set.range fun i => Q.toEuclideanLin (v i))) := by
      rw [show ⇑(so3Isometry hQ) = ⇑(so3Isometry hQ).toHomeomorph from rfl, Homeomorph.image_interior]
      change interior (Q.toEuclideanLin '' _) = _
      rw [LinearMap.image_convexHull, ← Set.range_comp]; rfl
    exact h3 ▸ hv.image _
  have main : ∃ d : ι → ℝ³, ∀ᶠ e in 𝓝[>] (0 : ℝ),
      IsRupert (Finset.univ.image fun i => Q.toEuclideanLin (v i) + e • d i) := by
    by_cases hs : s = 0
    · subst hs
      have hc : (c - 1) * (c + 1) = 0 := by linear_combination hcs
      rcases mul_eq_zero.mp hc with hc | hc
      · exfalso
        have hG' : G = ε • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
          have h3 : stdG ε c 0 = ε • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
            rw [sub_eq_zero.mp hc]
            ext i j; fin_cases i <;> fin_cases j <;> simp [stdG]
          rw [h3, Matrix.smul_mul, Matrix.one_mul] at hQG
          have := congrArg (Qᵀ * ·) hQG
          simpa only [← Matrix.mul_assoc, Matrix.mul_smul, hQt, Matrix.one_mul] using this
        rcases mul_self_eq_one_iff.mp hε with h | h
        · exact h1 (by rw [hG', h, one_smul])
        · exact h2 (by rw [hG', h, neg_one_smul])
      · obtain rfl : c = -1 := by linarith
        exact exists_direction_half_turn _ σ hε _ hσ' hv'
    · exact exists_direction_generic _ σ hε hcs hs _ hσ' hv'
  obtain ⟨d, hd⟩ := main
  refine ⟨fun i => Qᵀ.toEuclideanLin (d i), hd.mono fun e he => ?_⟩
  apply isRupert_of_isRupert_image_rotation Q hQ
  rw [Finset.image_image]
  convert he using 2
  funext i
  simp only [Function.comp_apply, map_add, map_smul]
  rw [← MinimalityExtra.tel_mul, hQt', Matrix.toLpLin_one, LinearMap.id_apply]

/-- **A symmetric solid is Rupert after small moves of its points along one direction.** -/
theorem exists_direction {ι : Type*} [Fintype ι] (v : ι → ℝ³)
    (hv : (interior (convexHull ℝ (Set.range v))).Nonempty) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³)
    (hg : Set.MapsTo g (Set.range v) (Set.range v)) (h1 : g ≠ AffineIsometry.id)
    (h2 : ∀ c, ⇑g ≠ AffineEquiv.pointReflection ℝ c) :
    ∃ d : ι → ℝ³, ∀ᶠ e in 𝓝[>] (0 : ℝ),
      IsRupert (Finset.univ.image fun i => v i + e • d i) := by
  have hσ : ∀ j, ∃ i, v i = g (v j) := fun j => hg ⟨j, rfl⟩
  choose σ hσ using hσ
  obtain ⟨G, hGdef⟩ : ∃ G : Matrix (Fin 3) (Fin 3) ℝ,
      G.toEuclideanLin = g.linearIsometry.toLinearMap :=
    ⟨Matrix.toEuclideanLin.symm g.linearIsometry.toLinearMap, by simp⟩
  have hGx : ∀ x, G.toEuclideanLin x = g.linearIsometry x := fun x => by rw [hGdef]; rfl
  have hgx : ∀ x, g x = G.toEuclideanLin x + g 0 := fun x => by
    have := g.map_vadd 0 x
    simpa [hGx] using this
  have hG : G ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    have h3 : ∀ x y : ℝ³, G.toEuclideanLin x 0 * G.toEuclideanLin y 0 +
        G.toEuclideanLin x 1 * G.toEuclideanLin y 1 + G.toEuclideanLin x 2 * G.toEuclideanLin y 2 =
        x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := fun x y => by
      have := g.linearIsometry.inner_map_map x y
      rw [← hGx, ← hGx] at this
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at this
      linear_combination this
    ext i j
    have h4 := h3 (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    fin_cases i <;> fin_cases j <;>
      simpa [Fin.sum_univ_three, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h4
  -- `g` moves some point, so if its linear part is `1` it is a translation of a finite set
  refine exists_direction_matrix v σ G hG ?_ ?_ (g 0) (fun j => by rw [hσ, hgx]) hv
  · rintro rfl
    have hgt : ∀ x, g x = x + g 0 := fun x => by rw [hgx x]; simp
    have hb : g 0 ≠ 0 := fun h => h1 (AffineIsometry.ext fun x => by rw [hgt, h]; simp)
    obtain ⟨p, hp⟩ := hv
    obtain ⟨_, i, rfl⟩ := convexHull_nonempty_iff.mp ⟨p, interior_subset hp⟩
    have : Nonempty ι := ⟨i⟩
    obtain ⟨m, hm⟩ := Finite.exists_max fun i => ⟪g 0, v i⟫
    have h3 := hm (σ m)
    rw [hσ m, hgt (v m), inner_add_right] at h3
    linarith [real_inner_self_pos.mpr hb]
  · rintro rfl
    refine h2 ((1 / 2 : ℝ) • g 0) (funext fun x => ?_)
    rw [hgx x, AffineEquiv.pointReflection_apply]
    simp only [map_neg, LinearMap.neg_apply, Matrix.toLpLin_one, LinearMap.id_apply, vsub_eq_sub,
      vadd_eq_add]
    module

end SymLim

namespace MinimalityExtra

theorem symmetricIsLimitOfRupert : SymmetricIsLimitOfRupert := by
  intro n v hv g hg h1 h2 ε hε
  obtain ⟨d, hd⟩ := SymLim.exists_direction v hv g hg h1 h2
  have hs : ∀ i, ∀ᶠ e in 𝓝[>] (0 : ℝ), ‖e • d i‖ < ε := fun i => by
    have hc : Continuous fun e : ℝ => ‖e • d i‖ := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [zero_smul, norm_zero] at this
    exact this.eventually (gt_mem_nhds hε)
  obtain ⟨e, he, hes⟩ := (hd.and (eventually_all.mpr hs)).exists
  exact ⟨fun i => v i + e • d i, fun i => by simpa using hes i, he⟩

theorem robustNopertSymmetry : RobustNopertSymmetry := by
  rintro n v hv ⟨ε, hε, h⟩ g hg
  by_contra! hcon
  obtain ⟨w, hw, hR⟩ := symmetricIsLimitOfRupert n v hv g hg hcon.1 hcon.2 ε hε
  exact h w hw hR

theorem robustOddNopertHasNoSymmetry : RobustOddNopertHasNoSymmetry := by
  intro n v hn hconv hv hrob g hg
  refine (robustNopertSymmetry n v hv hrob g hg).resolve_right ?_
  rintro ⟨c, hc⟩
  have hinj : Function.Injective v := fun i j hij => by
    by_contra hne
    exact hconv i (subset_convexHull ℝ _ ⟨j, Ne.symm hne, hij.symm⟩)
  have hσ : ∀ j, ∃ i, v i = g (v j) := fun j => hg ⟨j, rfl⟩
  choose σ hσ using hσ
  have hinv : Function.Involutive σ := fun j => hinj (by
    rw [hσ, hσ, hc, AffineEquiv.pointReflection_involutive ℝ c])
  obtain ⟨i, hi⟩ : ∃ i, Function.Involutive.toPerm σ hinv i = i := by
    refine Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) ?_ (Equiv.ext fun x => ?_)
    · simpa [← even_iff_two_dvd] using hn
    · simpa [pow_two] using hinv x
  have hi : σ i = i := hi
  have hci : v i = c := by
    have h1 := hσ i
    rw [hi, hc] at h1
    exact (AffineEquiv.pointReflection_fixed_iff_of_module ℝ).mp h1.symm
  -- every other point `v j` has the center `v i` between it and its image
  have hall : ∀ j, j = i := by
    intro j
    by_contra hj
    have hσj : σ j ≠ i := fun h => hj (by rw [← hinv j, h, hi])
    refine hconv i ?_
    have h2 : v i = (1 / 2 : ℝ) • v j + (1 / 2 : ℝ) • v (σ j) := by
      rw [hσ j, hc, hci, AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
      module
    have m1 : v j ∈ convexHull ℝ (v '' {j | j ≠ i}) := subset_convexHull ℝ _ ⟨j, hj, rfl⟩
    have m2 : v (σ j) ∈ convexHull ℝ (v '' {j | j ≠ i}) := subset_convexHull ℝ _ ⟨σ j, hσj, rfl⟩
    rw [h2]
    exact convex_convexHull ℝ _ m1 m2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a, b, hab⟩ := SymLim.exists_horizontal_ne v hv
  exact hab (by rw [hall a, hall b])

/-- The cyclic permutation of the coordinates. -/
noncomputable def cyc : ℝ³ →ᵃⁱ[ℝ] ℝ³ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)).toLinearIsometry.toAffineIsometry

theorem cyc_apply (x : ℝ³) : cyc x = !₂[x 2, x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

theorem septopertIsLimitOfRupert : SeptopertIsLimitOfRupert := by
  refine symmetricIsLimitOfRupert 7 _ ?_ cyc ?_ ?_ ?_
  · rw [← not_coplanar_iff_interior_convexHull_nonempty]
    refine Noperts.not_coplanar_set_of_det3_ne_zero ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨6, rfl⟩ ?_
    simp [Noperts.det3, Matrix.det_fin_three]
    norm_num
  · rintro _ ⟨i, rfl⟩
    refine ⟨(![1, 2, 0, 4, 5, 3, 6] : Fin 7 → Fin 7) i, ?_⟩
    rw [cyc_apply]
    fin_cases i <;> simp
  · intro h
    have := congrArg (fun f : ℝ³ →ᵃⁱ[ℝ] ℝ³ => f !₂[1, 0, 0] 0) h
    simp [cyc_apply] at this
  · intro c h
    have h0 := congrArg (fun x : ℝ³ => x 1) (congrFun h 0)
    have h1 := congrArg (fun x : ℝ³ => x 1) (congrFun h !₂[1, 0, 0])
    simp [cyc_apply, Equiv.pointReflection_apply] at h0 h1
    linarith

end MinimalityExtra
