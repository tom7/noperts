module

public import NopertND

/-!
# The triangular duopyramid

The free sum of two equilateral triangles of radius 2 in orthogonal planes.
This file reduces the passage problem to a bound on the second moments
of six points in a single shadow. DuopyramidNypert proves that bound.
-/

@[expose] public section

namespace TriangularDuopyramid

open scoped RealInnerProductSpace Matrix Topology
open NopertND Filter

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Rot" => Matrix (Fin 4) (Fin 4) ℝ

noncomputable def vertex : Fin 6 → E4 :=
  ![WithLp.toLp 2 ![2, 0, 0, 0],
    WithLp.toLp 2 ![-1, Real.sqrt 3, 0, 0],
    WithLp.toLp 2 ![-1, -Real.sqrt 3, 0, 0],
    WithLp.toLp 2 ![0, 0, 2, 0],
    WithLp.toLp 2 ![0, 0, -1, Real.sqrt 3],
    WithLp.toLp 2 ![0, 0, -1, -Real.sqrt 3]]

open Classical in
noncomputable def vertices : Finset E4 := Finset.univ.image vertex

theorem card_vertices : vertices.card = 6 := by
  classical
  have inj : Function.Injective vertex := by
    have h : Real.sqrt 3 ≠ 0 := by positivity
    intro i j he
    have he' := congrArg WithLp.ofLp he
    fin_cases i <;> fin_cases j <;>
      norm_num [vertex, funext_iff, Fin.forall_fin_succ, h] at he' <;> first | rfl | grind
  rw [vertices, Finset.card_image_of_injective _ inj]
  simp

/-- The triangular duopyramid admits no strict passage. -/
def IsNypert : Prop := ¬ IsRupertND (n := 4) vertices

theorem centers :
    vertex 0 + vertex 1 + vertex 2 = 0 ∧ vertex 3 + vertex 4 + vertex 5 = 0 := by
  constructor <;> ext i <;> fin_cases i <;> norm_num [vertex]

/-- The frame operator is six times the identity. -/
theorem frame (x : E4) : ∑ i, ⟪x, vertex i⟫ ^ 2 = 6 * ⟪x, x⟫ := by
  rw [PiLp.inner_apply x x]
  simp [vertex, Fin.sum_univ_six, PiLp.inner_apply, Fin.sum_univ_four]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

noncomputable def view (R : Rot) : E4 →ₗ[ℝ] E3 :=
  (proj (n := 4)).comp R.toEuclideanLin

noncomputable def shadow (R : Rot) : Set E3 := view R '' convexHull ℝ (vertices : Set E4)

private theorem transpose_inner (R : Rot) (x y : E4) :
    ⟪Rᵀ.toEuclideanLin x, y⟫ = ⟪x, R.toEuclideanLin y⟫ := by
  have dot (a b : E4) : ⟪a, b⟫ = a.ofLp ⬝ᵥ b.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [dot, dot, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
  simp only [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

theorem shadow_frame (R : Rot) (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (x : E3) : ∑ i, ⟪x, view R (vertex i)⟫ ^ 2 = 6 * ⟪x, x⟫ := by
  let y : E4 := WithLp.toLp 2 ![x 0, x 1, x 2, 0]
  have lift (z : E4) : ⟪x, proj (n := 4) z⟫ = ⟪y, z⟫ := by
    simp [proj, y, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    rfl
  have h : R * Rᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have undo : R.toEuclideanLin (Rᵀ.toEuclideanLin y) = y := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, h]
  have norm : ⟪y, y⟫ = ⟪x, x⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp [y, Fin.sum_univ_three, Fin.sum_univ_four]
  simp only [view, LinearMap.comp_apply, lift, ← transpose_inner R y, frame]
  rw [transpose_inner, undo, norm]

/-- A balanced configuration with isotropic second moment in an outer shadow. -/
def Configuration (R : Rot) (s : ℝ) (t : E3) (p : Fin 6 → E3) : Prop :=
  (∀ i, t + p i ∈ shadow R) ∧
  p 0 + p 1 + p 2 = 0 ∧ p 3 + p 4 + p 5 = 0 ∧
  ∀ x : E3, ∑ i, ⟪x, p i⟫ ^ 2 = 6 * s ^ 2 * ⟪x, x⟫

/-- A single common enlargement is possible because all six inclusions are strict. -/
theorem configuration_of_passage (hp : IsRupertND (n := 4) vertices) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∃ s : ℝ, 1 < s ∧
      ∃ t p, Configuration R s t p := by
  obtain ⟨I, hI, t, R, hR, pass⟩ := hp
  have near : ∀ᶠ s : ℝ in 𝓝[>] 1, ∀ i, t + s • view I (vertex i) ∈ shadow R := by
    refine eventually_all.mpr fun i => ?_
    have hv : vertex i ∈ vertices := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have mem : t + view I (vertex i) ∈ interior (shadow R) :=
      pass ⟨_, subset_convexHull ℝ _ hv, rfl⟩
    have hc : Continuous (fun s : ℝ => t + s • view I (vertex i)) := by fun_prop
    exact (hc.continuousAt.mono_left nhdsWithin_le_nhds) (mem_interior_iff_mem_nhds.mp
      (by simpa using mem))
  obtain ⟨s, hs, hin⟩ := (near.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  refine ⟨R, hR, s, hin, t, fun i => s • view I (vertex i), hs, ?_, ?_, ?_⟩
  · rw [← smul_add, ← smul_add, ← map_add, ← map_add, centers.1, map_zero, smul_zero]
  · rw [← smul_add, ← smul_add, ← map_add, ← map_add, centers.2, map_zero, smul_zero]
  · intro x
    simp only [real_inner_smul_right, mul_pow, ← Finset.mul_sum, shadow_frame I hI]
    ring

/-- The proposed analytic inequality. No inner rotation occurs here. -/
def MomentBound : Prop :=
  ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ s : ℝ, ∀ t p,
    Configuration R s t p → s ≤ 1

theorem isNypert_of_momentBound (h : MomentBound) : IsNypert := by
  intro hp
  obtain ⟨R, hR, s, hs, t, p, hc⟩ := configuration_of_passage hp
  exact hs.not_ge (h R hR s t p hc)

/-- A centered triple in any interval of length six has energy at most 24.
The two cubic products cancel in degree three. -/
private theorem triple (a b c t : ℝ) (hs : a + b + c = 0)
    (ha : -2 ≤ t + a ∧ t + a ≤ 4) (hb : -2 ≤ t + b ∧ t + b ≤ 4)
    (hc : -2 ≤ t + c ∧ t + c ≤ 4) : a ^ 2 + b ^ 2 + c ^ 2 ≤ 24 := by
  have plus := mul_nonneg (mul_nonneg (show 0 ≤ 6 + a - b by linarith)
    (show 0 ≤ 6 + b - c by linarith)) (show 0 ≤ 6 + c - a by linarith)
  have minus := mul_nonneg (mul_nonneg (show 0 ≤ 6 - a + b by linarith)
    (show 0 ≤ 6 - b + c by linarith)) (show 0 ≤ 6 - c + a by linarith)
  linarith only [plus, minus, congrArg (fun x : ℝ => x ^ 2) hs]

/-- A parallel facet gives this slab, with normal the sum of the two
omitted vertices transported to the screen. -/
def Narrow (R : Rot) : Prop :=
  ∃ x : E3, ⟪x, x⟫ = 8 ∧ ∀ i, -2 ≤ ⟪x, view R (vertex i)⟫ ∧ ⟪x, view R (vertex i)⟫ ≤ 4

private theorem slab {R : Rot} {x : E3}
    (hx : ∀ i, -2 ≤ ⟪x, view R (vertex i)⟫ ∧ ⟪x, view R (vertex i)⟫ ≤ 4)
    (z : E3) (hz : z ∈ shadow R) : -2 ≤ ⟪x, z⟫ ∧ ⟪x, z⟫ ≤ 4 := by
  obtain ⟨y, hy, rfl⟩ := hz
  change y ∈ {w : E4 | -2 ≤ ⟪x, view R w⟫ ∧ ⟪x, view R w⟫ ≤ 4}
  refine convexHull_min ?_ ?_ hy
  · intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact hx i
  · intro a ha b hb α β hα hβ hab
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    constructor
    · linarith [mul_le_mul_of_nonneg_left ha.1 hα, mul_le_mul_of_nonneg_left hb.1 hβ]
    · linarith [mul_le_mul_of_nonneg_left ha.2 hα, mul_le_mul_of_nonneg_left hb.2 hβ]

theorem bound_of_narrow {R : Rot} {s : ℝ} {t : E3} {p : Fin 6 → E3}
    (hn : Narrow R) (hc : Configuration R s t p) : s ≤ 1 := by
  obtain ⟨x, hxx, hx⟩ := hn
  obtain ⟨hp, ha, hb, hm⟩ := hc
  have h i := slab hx _ (hp i)
  simp only [inner_add_right] at h
  have a := triple _ _ _ _ (by rw [← inner_add_right, ← inner_add_right, ha, inner_zero_right])
    (h 0) (h 1) (h 2)
  have b := triple _ _ _ _ (by rw [← inner_add_right, ← inner_add_right, hb, inner_zero_right])
    (h 3) (h 4) (h 5)
  specialize hm x
  rw [Fin.sum_univ_six, hxx] at hm
  nlinarith [sq_nonneg (s - 1)]

/-- Indices 0 to 2 label A, and 3 to 5 label B. -/
noncomputable def normal (i j : Fin 3) := vertex (![0, 1, 2] i) + vertex (![3, 4, 5] j)

private theorem scores (i j : Fin 3) (k : Fin 6) :
    ⟪normal i j, vertex k⟫ = if k = ![0, 1, 2] i ∨ k = ![3, 4, 5] j then 4 else -2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [normal, vertex, PiLp.inner_apply, Fin.sum_univ_four, ← sq,
      Real.sq_sqrt, Fin.ext_iff]

/-- The viewing line lies in the direction space of at least one facet. -/
def ParallelFacet (R : Rot) : Prop := ∃ i j, R.toEuclideanLin (normal i j) 3 = 0

theorem narrow_of_parallel {R : Rot} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hp : ParallelFacet R) : Narrow R := by
  obtain ⟨i, j, hij⟩ := hp
  have h : Rᵀ * R = 1 := mul_eq_one_comm.mp
    ((Matrix.mem_orthogonalGroup_iff _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1)
  have preserved (z : E4) : ⟪view R (normal i j), view R z⟫ = ⟪normal i j, z⟫ := by
    have undo : Rᵀ.toEuclideanLin (R.toEuclideanLin (normal i j)) = normal i j := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, h]
    have e := transpose_inner R (R.toEuclideanLin (normal i j)) z
    rw [undo] at e
    rw [e]
    simp only [view, LinearMap.comp_apply, PiLp.inner_apply,
      Fin.sum_univ_four, hij, inner_zero_left, add_zero]
    exact Fin.sum_univ_three _
  refine ⟨view R (normal i j), ?_, ?_⟩
  · rw [preserved]
    conv_lhs => rhs; unfold normal
    rw [inner_add_right, scores, scores]
    norm_num
  · intro k
    rw [preserved, scores]
    split <;> norm_num

/-- Only outer views transverse to all nine facets remain. -/
theorem isNypert_of_transverse
    (bound : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ¬ ParallelFacet R →
      ∀ s t p, Configuration R s t p → s ≤ 1) : IsNypert := by
  apply isNypert_of_momentBound
  intro R hR s t p hc
  by_cases h : ParallelFacet R
  · exact bound_of_narrow (narrow_of_parallel hR h) hc
  · exact bound R hR h s t p hc

end TriangularDuopyramid
