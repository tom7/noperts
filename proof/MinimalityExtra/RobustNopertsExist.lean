module

public import MinimalityExtra
public import MinimalityExtra.RobustCriterion
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import MinimalityExtra.RobustMargin
public import MinimalityExtra.Revolution
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Robust Noperts exist

There is a strictly convex body with a positive margin (`exists_body_with_margin`).  With
`robustNopertsFromMargin` this gives solids with any large number of vertices that stay Noperts under all
small moves of their vertices.

The support function of the body is `1 + a f` on the unit sphere, for a small `a > 0` and an odd function `f`.
So the body has constant width.  For orthonormal pairs `P = (p₁, p₂)` let `vw P m = m₀ p₁ + m₁ p₂`, where `m`
runs over the unit circle.

* `exists_poly`: some odd homogeneous polynomial `f` has the following property.  If `P ≠ Q`, then
  `f (vw P m) - f (vw Q m)` is not a linear function of `m`, and the same holds for the derivative of
  `f (vw P m)` along an infinitesimal motion of `P`.  The proof counts dimensions.
  The pairs `(P, Q)` and the linear function are given by 14 real numbers.  For each `P ≠ Q` there are 15 points
  `m` at which the values of `f (vw P m) - f (vw Q m)` can be prescribed (`surj_diff`): take a product of
  squares of linear forms that vanish at the points chosen before, times the form `⟪vw P m - vw Q m, ·⟫`.
  So the polynomials without the property form a set of smaller dimension (`dimH_bad`).  The degree is 57 for
  all `P`, `Q`, hence no compactness is needed here.
* `exists_in_band`: such an `m` exists also under the condition that the third coordinate of `vw P m` is less
  than `β > 0` in absolute value.  For these `m` form an open part of the circle, not empty, and the functions are
  analytic in the angle of `m`.
* `exists_const`: by compactness, `f (vw P m) - f (vw Q m) + ⟪o, m⟫` is at least `c ‖P - Q‖` for some `m`, and
  the third coordinate of `vw P m` is at most `β` in absolute value.  Here `c > 0` depends on `β`.
* `exists_body`: `1 + a f` is a support function if `a` is small.
* `margin_of_support`: a set in this body has a margin, if it reaches the support function in the directions whose
  third coordinate is at most `β` in absolute value.
* `eventually_vertex`, `eventually_interior`: being a vertex and having interior points survive small moves.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix
open Filter Topology

namespace RobustExist

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The point `m 0 • a + m 1 • b` of the plane with the frame `P = (a, b)`. -/
noncomputable def vw (P : E3 × E3) (m : E2) : E3 := m 0 • P.1 + m 1 • P.2

/-- The two vectors are orthonormal. -/
def Orth (P : E3 × E3) : Prop := ⟪P.1, P.1⟫ = 1 ∧ ⟪P.2, P.2⟫ = 1 ∧ ⟪P.1, P.2⟫ = 0

theorem inner_vw (b : E3) (P : E3 × E3) (m : E2) :
    ⟪b, vw P m⟫ = m 0 * ⟪b, P.1⟫ + m 1 * ⟪b, P.2⟫ := by
  rw [vw, inner_add_right, inner_smul_right, inner_smul_right]

theorem sq_of_unit {m : E2} (hm : ‖m‖ = 1) : m 0 ^ 2 + m 1 ^ 2 = 1 := by
  have := EuclideanSpace.real_norm_sq_eq m
  rw [hm, Fin.sum_univ_two] at this
  linarith

theorem Orth.inner_self {P : E3 × E3} (hP : Orth P) {m : E2} (hm : ‖m‖ = 1) :
    ⟪vw P m, vw P m⟫ = 1 := by
  obtain ⟨h1, h2, h3⟩ := hP
  have h4 : ⟪P.2, P.1⟫ = 0 := by rw [real_inner_comm]; exact h3
  rw [inner_vw, real_inner_comm P.1, real_inner_comm P.2, inner_vw, inner_vw, h1, h2, h3, h4]
  linear_combination sq_of_unit hm

theorem Orth.norm {P : E3 × E3} (hP : Orth P) {m : E2} (hm : ‖m‖ = 1) : ‖vw P m‖ = 1 := by
  have h := hP.inner_self hm
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (vw P m)]

/-! ## A dimension count -/

/-- If near each parameter `x` the bad `c` satisfy `n > dim E` independent linear equations that depend
differentiably on the parameter, then the bad set has smaller dimension than `V`. -/
theorem dimH_bad {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
    (hn : Module.finrank ℝ E < n) (hV : 0 < Module.finrank ℝ V) (S : Set E) (Bad : E → V → Prop)
    (h : ∀ x₀ ∈ S, ∃ (L : E → V →ₗ[ℝ] (Fin n → ℝ)) (β : E → Fin n → ℝ),
      (∀ c, ContDiff ℝ 1 fun x => L x c) ∧ ContDiff ℝ 1 β ∧ Function.Surjective (L x₀) ∧
      ∀ x ∈ S, ∀ c, Bad x c → L x c + β x = 0) :
    dimH {c | ∃ x ∈ S, Bad x c} < Module.finrank ℝ V := by
  have key : ∀ x₀ ∈ S, ∃ U ∈ 𝓝 x₀, dimH {c | ∃ x ∈ S ∩ U, Bad x c} ≤ (Module.finrank ℝ V - 1 : ℕ) := by
    intro x₀ hx₀
    obtain ⟨L, β, hL, hβ, hsurj, hbad⟩ := h x₀ hx₀
    obtain ⟨s, hs⟩ := (L x₀).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
    have hs' : ∀ y, L x₀ (s y) = y := fun y => LinearMap.congr_fun hs y
    let Λ : E → V →L[ℝ] (Fin n → ℝ) := fun x => LinearMap.toContinuousLinearMap (L x)
    let s' : (Fin n → ℝ) →L[ℝ] V := LinearMap.toContinuousLinearMap s
    have hΛ : ContDiff ℝ 1 Λ := contDiff_clm_apply_iff.mpr hL
    let M : E → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun x => (Λ x).comp s'
    have hM : ContDiff ℝ 1 M := hΛ.clm_comp contDiff_const
    have hM0 : M x₀ = 1 := by ext1 y; exact hs' y
    let U : Set E := {x | IsUnit (M x)}
    have hU : U ∈ 𝓝 x₀ :=
      (Units.isOpen.preimage hM.continuous).mem_nhds (by
        change IsUnit (M x₀); rw [hM0]; exact isUnit_one)
    let ψ : LinearMap.ker (L x₀) × E → V := fun p =>
      (p.1 : V) - s' (Ring.inverse (M p.2) (Λ p.2 (p.1 : V) + β p.2))
    have hψ : DifferentiableOn ℝ ψ (Set.univ ×ˢ U) := by
      rintro ⟨k, x⟩ ⟨-, hx⟩
      obtain ⟨u, hu⟩ : IsUnit (M x) := hx
      have h1 : DifferentiableAt ℝ (fun p : LinearMap.ker (L x₀) × E => Ring.inverse (M p.2)) (k, x) := by
        have h2 : DifferentiableAt ℝ Ring.inverse (M x) := by
          rw [← hu]; exact (contDiffAt_ringInverse ℝ (n := 1) u).differentiableAt one_ne_zero
        exact DifferentiableAt.comp (k, x) (g := Ring.inverse) (f := fun p : LinearMap.ker (L x₀) × E => M p.2)
          h2 ((hM.differentiable one_ne_zero).comp differentiable_snd (k, x))
      have h3 : DifferentiableAt ℝ (fun p : LinearMap.ker (L x₀) × E => (p.1 : V)) (k, x) :=
        ((LinearMap.ker (L x₀)).subtypeL.differentiable.comp differentiable_fst) (k, x)
      have h4 : DifferentiableAt ℝ (fun p : LinearMap.ker (L x₀) × E => Λ p.2) (k, x) :=
        ((hΛ.differentiable one_ne_zero).comp differentiable_snd) (k, x)
      have h5 : DifferentiableAt ℝ (fun p : LinearMap.ker (L x₀) × E => β p.2) (k, x) :=
        ((hβ.differentiable one_ne_zero).comp differentiable_snd) (k, x)
      exact (h3.sub (s'.differentiableAt.comp (k, x)
        (h1.clm_apply ((h4.clm_apply h3).add h5)))).differentiableWithinAt
    refine ⟨U, hU, ?_⟩
    have hsub : {c | ∃ x ∈ S ∩ U, Bad x c} ⊆ ψ '' (Set.univ ×ˢ U) := by
      rintro c ⟨x, ⟨hxS, hxU⟩, hc⟩
      have hk : c - s (L x₀ c) ∈ LinearMap.ker (L x₀) := by
        rw [LinearMap.mem_ker, map_sub, hs', sub_self]
      refine ⟨(⟨_, hk⟩, x), ⟨Set.mem_univ _, hxU⟩, ?_⟩
      have h1 : L x (c - s (L x₀ c)) + β x = - M x (L x₀ c) := by
        have h2 := hbad x hxS c hc
        have h3 : M x (L x₀ c) = L x (s (L x₀ c)) := rfl
        rw [h3, map_sub, ← sub_eq_zero, ← h2]; abel
      have h4 : Ring.inverse (M x) (M x (L x₀ c)) = L x₀ c := by
        have := Ring.inverse_mul_cancel (M x) hxU
        exact congrArg (fun T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => T (L x₀ c)) this
      change c - s (L x₀ c) - s (Ring.inverse (M x) (L x (c - s (L x₀ c)) + β x)) = c
      rw [h1, map_neg, h4, map_neg]; abel
    have hr : Module.finrank ℝ (LinearMap.ker (L x₀)) + n = Module.finrank ℝ V := by
      have := (L x₀).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at this
      omega
    calc dimH {c | ∃ x ∈ S ∩ U, Bad x c} ≤ dimH (ψ '' (Set.univ ×ˢ U)) := dimH_mono hsub
      _ ≤ dimH (Set.univ ×ˢ U : Set (LinearMap.ker (L x₀) × E)) := hψ.dimH_image_le
      _ ≤ dimH (Set.univ : Set (LinearMap.ker (L x₀) × E)) := dimH_mono (Set.subset_univ _)
      _ = Module.finrank ℝ (LinearMap.ker (L x₀) × E) := Real.dimH_univ_eq_finrank _
      _ ≤ (Module.finrank ℝ V - 1 : ℕ) := by
        rw [Module.finrank_prod]; exact_mod_cast (by omega)
  choose! U hU hd using key
  obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := S) (f := U)
    fun x hx => mem_nhdsWithin_of_mem_nhds (hU x hx)
  have hsub : {c | ∃ x ∈ S, Bad x c} ⊆ ⋃ x₀ ∈ t, {c | ∃ x ∈ S ∩ U x₀, Bad x c} := by
    rintro c ⟨x, hx, hc⟩
    obtain ⟨x₀, h1, h2⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact Set.mem_iUnion₂.mpr ⟨x₀, h1, x, ⟨hx, h2⟩, hc⟩
  refine ((dimH_mono hsub).trans ?_).trans_lt
    (b := ((Module.finrank ℝ V - 1 : ℕ) : ENNReal)) (by exact_mod_cast (by omega))
  rw [dimH_bUnion htc]
  exact iSup₂_le fun x hx => hd x (htS hx)

/-! ## Choosing independent functionals -/

theorem exists_surjective {T V : Type*} [Nonempty T] [AddCommGroup V] [Module ℝ V] (L : T → V →ₗ[ℝ] ℝ)
    (N : ℕ) (h : ∀ t : Fin N → T, ∃ s c, (∀ i, L (t i) c = 0) ∧ L s c ≠ 0) :
    ∃ t : Fin (N + 1) → T, Function.Surjective (LinearMap.pi fun i => L (t i)) := by
  suffices H : ∀ k ≤ N + 1, ∃ t : Fin k → T, Function.Surjective (LinearMap.pi fun i => L (t i)) from
    H _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨Fin.elim0, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨t, ht⟩ := ih (by omega)
    obtain ⟨s, c, hc, hs⟩ := h fun i => if hi : (i : ℕ) < k then t ⟨i, hi⟩ else Classical.arbitrary T
    have hc' : ∀ i : Fin k, L (t i) c = 0 := fun i => by
      have := hc ⟨i, by omega⟩
      simpa using this
    refine ⟨Fin.cons s t, fun y => ?_⟩
    obtain ⟨c₀, hc₀⟩ := ht fun i => y i.succ
    refine ⟨c₀ + ((y 0 - L s c₀) / L s c) • c, funext fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [LinearMap.pi_apply, Fin.cons_zero, map_add, map_smul, smul_eq_mul]
      field_simp; ring
    · have := congrFun hc₀ i
      simp only [LinearMap.pi_apply] at this
      simp only [LinearMap.pi_apply, Fin.cons_succ, map_add, map_smul, smul_eq_mul, hc' i, this]
      ring

/-! ## Homogeneous polynomials as tensors -/

section Tensor
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The homogeneous polynomial with the coefficients `c`. -/
noncomputable def F (c : (J → Fin 3) → ℝ) (y : E3) : ℝ := ∑ σ, c σ * ∏ j, y (σ j)

theorem contDiff_F_top (c : (J → Fin 3) → ℝ) : ContDiff ℝ (⊤ : WithTop ℕ∞) (F c) := by
  have h : ∀ i, ContDiff ℝ (⊤ : WithTop ℕ∞) fun y : E3 => y i := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff
  unfold F
  fun_prop

theorem contDiff_F (c : (J → Fin 3) → ℝ) : ContDiff ℝ 2 (F c) := (contDiff_F_top c).of_le le_top

theorem F_add (c c' : (J → Fin 3) → ℝ) : F (c + c') = F c + F c' := by
  ext y; simp [F, add_mul, Finset.sum_add_distrib]

theorem F_smul (r : ℝ) (c : (J → Fin 3) → ℝ) : F (r • c) = r • F c := by
  ext y; simp [F, Finset.mul_sum, mul_assoc]

theorem F_neg (hJ : Odd (Fintype.card J)) (c : (J → Fin 3) → ℝ) (y : E3) : F c (-y) = -F c y := by
  have h : ∀ σ : J → Fin 3, ∏ j, (-y) (σ j) = -∏ j, y (σ j) := fun σ => by
    have : ∀ j, (-y) (σ j) = (-1) * y (σ j) := fun j => by simp
    simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hJ.neg_one_pow]
    ring
  simp only [F, h, mul_neg, Finset.sum_neg_distrib]

/-- The product of the linear forms `⟪a j, ·⟫`. -/
theorem F_form (a : J → E3) (y : E3) : F (fun σ => ∏ j, a j (σ j)) y = ∏ j, ⟪a j, y⟫ := by
  have h : ∀ j, ⟪a j, y⟫ = ∑ i : Fin 3, a j i * y i := fun j => by
    simp [PiLp.inner_apply, mul_comm]
  simp only [h, F, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]

/-- Evaluation at `y`. -/
noncomputable def ev (y : E3) : ((J → Fin 3) → ℝ) →ₗ[ℝ] ℝ where
  toFun c := F c y
  map_add' c c' := by rw [F_add]; rfl
  map_smul' r c := by rw [F_smul]; rfl

/-- Derivative at `y` along `v`. -/
noncomputable def dv (y v : E3) : ((J → Fin 3) → ℝ) →ₗ[ℝ] ℝ where
  toFun c := fderiv ℝ (F c) y v
  map_add' c c' := by
    rw [F_add, fderiv_add ((contDiff_F c).differentiable two_ne_zero y)
      ((contDiff_F c').differentiable two_ne_zero y)]; rfl
  map_smul' r c := by
    rw [F_smul, fderiv_const_smul ((contDiff_F c).differentiable two_ne_zero y)]; rfl

end Tensor

section Squares
variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The coefficients of `⟪e, ·⟫` times the product of the `⟪b k, ·⟫ ^ 2`. -/
noncomputable def tens (b : K → E3) (e : E3) : ((K × Fin 2) ⊕ Unit → Fin 3) → ℝ := fun σ =>
  ∏ j, (Sum.elim (fun k : K × Fin 2 => b k.1) (fun _ => e) j) (σ j)

theorem F_tens (b : K → E3) (e y : E3) : F (tens b e) y = (∏ k, ⟪b k, y⟫ ^ 2) * ⟪e, y⟫ := by
  unfold tens
  rw [F_form]
  simp [Fintype.prod_sum_type, Fintype.prod_prod_type, pow_two]

omit [DecidableEq K] in
theorem odd_card : Odd (Fintype.card ((K × Fin 2) ⊕ Unit)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  exact ⟨Fintype.card K, by ring⟩

theorem F_tens_zero (b : K → E3) (e y : E3) (k : K) (h : ⟪b k, y⟫ = 0) : F (tens b e) y = 0 := by
  rw [F_tens, Finset.prod_eq_zero (Finset.mem_univ k) (by rw [h]; ring), zero_mul]

theorem contDiff_form (e : E3) : ContDiff ℝ 1 fun y : E3 => ⟪e, y⟫ := (innerSL ℝ e).contDiff

theorem differentiable_form (e : E3) : Differentiable ℝ fun y : E3 => ⟪e, y⟫ :=
  (contDiff_form e).differentiable one_ne_zero

omit [Fintype K] [DecidableEq K] in
theorem differentiableAt_prod (b : K → E3) (s : Finset K) (y : E3) :
    DifferentiableAt ℝ (fun y : E3 => ∏ i ∈ s, ⟪b i, y⟫ ^ 2) y := by
  have h := fun i => contDiff_form (b i)
  have h1 : ContDiff ℝ 1 fun y : E3 => ∏ i ∈ s, ⟪b i, y⟫ ^ 2 := by fun_prop
  exact h1.differentiable one_ne_zero y

theorem dv_tens_zero (b : K → E3) (e y v : E3) (k : K) (h : ⟪b k, y⟫ = 0) : dv y v (tens b e) = 0 := by
  have h1 : F (tens b e) = fun y =>
      ⟪b k, y⟫ * (⟪b k, y⟫ * ((∏ i ∈ Finset.univ.erase k, ⟪b i, y⟫ ^ 2) * ⟪e, y⟫)) := by
    ext y
    rw [F_tens, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]; ring
  have hR : DifferentiableAt ℝ
      (fun y : E3 => ⟪b k, y⟫ * ((∏ i ∈ Finset.univ.erase k, ⟪b i, y⟫ ^ 2) * ⟪e, y⟫)) y := by
    have : DifferentiableAt ℝ (fun y : E3 => ∏ i ∈ Finset.univ.erase k, ⟪b i, y⟫ ^ 2) y :=
      differentiableAt_prod _ _ _
    exact ((differentiable_form _) y).mul (this.mul ((differentiable_form _) y))
  change fderiv ℝ (F (tens b e)) y v = 0
  rw [h1, fderiv_fun_mul ((differentiable_form _) y) hR]
  simp [h]

theorem dv_tens (b : K → E3) (e y : E3) (h : ⟪e, y⟫ = 0) :
    dv y e (tens b e) = (∏ k, ⟪b k, y⟫ ^ 2) * ⟪e, e⟫ := by
  have h1 : F (tens b e) = fun y => (∏ i, ⟪b i, y⟫ ^ 2) * ⟪e, y⟫ := by ext y; rw [F_tens]
  have h2 : DifferentiableAt ℝ (fun y : E3 => ∏ i, ⟪b i, y⟫ ^ 2) y :=
    differentiableAt_prod _ _ _
  have h3 : fderiv ℝ (fun y : E3 => ⟪e, y⟫) y e = ⟪e, e⟫ := by
    have : (fun y : E3 => ⟪e, y⟫) = innerSL ℝ e := rfl
    rw [this, ContinuousLinearMap.fderiv]; rfl
  change fderiv ℝ (F (tens b e)) y e = _
  rw [h1, fderiv_fun_mul h2 ((differentiable_form _) y)]
  simp [h, h3]

end Squares

/-! ## Avoiding finitely many points -/

theorem exists_dir {ι : Type*} [Finite ι] [Nonempty ι] (w : ι → E2) (h : ∀ i, w i ≠ 0) :
    ∃ m : E2, ‖m‖ = 1 ∧ ∀ i, ⟪w i, m⟫ ≠ 0 := by
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i => ((innerSL ℝ (w i) : E2 →L[ℝ] ℝ) : E2 →ₗ[ℝ] ℝ)) fun i =>
      ⟨w i, by simpa using h i⟩
  have hx' : ∀ i, ⟪w i, x⟫ ≠ 0 := hx
  have h0 : x ≠ 0 := by
    rintro rfl; exact hx' (Classical.arbitrary ι) (inner_zero_right _)
  have hn := norm_ne_zero_iff.mpr h0
  refine ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn], fun i => ?_⟩
  rw [inner_smul_right]
  exact mul_ne_zero (inv_ne_zero hn) (hx' i)

theorem exists_perp {P : E3 × E3} (hP : Orth P) (z : E3) :
    ∃ b : E3, ⟪b, z⟫ = 0 ∧ (⟪b, P.1⟫ ≠ 0 ∨ ⟪b, P.2⟫ ≠ 0) := by
  obtain ⟨h1, h2, h3⟩ := hP
  have h3' : ⟪P.2, P.1⟫ = 0 := by rw [real_inner_comm]; exact h3
  by_cases hz : z = 0
  · exact ⟨P.1, by rw [hz, inner_zero_right], Or.inl (by rw [h1]; exact one_ne_zero)⟩
  have hz' : 0 < ⟪z, z⟫ := real_inner_self_pos.mpr hz
  have hB : 0 ≤ ⟪z, z⟫ - ⟪z, P.1⟫ ^ 2 - ⟪z, P.2⟫ ^ 2 := by
    have := real_inner_self_nonneg (x := z - ⟪z, P.1⟫ • P.1 - ⟪z, P.2⟫ • P.2)
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h1, h2, h3, h3',
      real_inner_comm z, conj_trivial] at this
    linarith only [this]
  by_contra hcon
  push Not at hcon
  have a1 := (hcon (⟪z, z⟫ • P.1 - ⟪z, P.1⟫ • z) (by
    rw [inner_sub_left, inner_smul_left, inner_smul_left, real_inner_comm z P.1]; simp; ring)).1
  have a2 := (hcon (⟪z, z⟫ • P.2 - ⟪z, P.2⟫ • z) (by
    rw [inner_sub_left, inner_smul_left, inner_smul_left, real_inner_comm z P.2]; simp; ring)).2
  simp only [inner_sub_left, inner_smul_left, h1, h2, conj_trivial] at a1 a2
  linarith only [hz', hB, a1, a2]

theorem avoid {K : Type*} [Finite K] {P D : E3 × E3} (hP : Orth P) (hD : D ≠ 0) (z : K → E3) :
    ∃ m : E2, ‖m‖ = 1 ∧ vw D m ≠ 0 ∧ ∃ b : K → E3, ∀ k, ⟪b k, z k⟫ = 0 ∧ ⟪b k, vw P m⟫ ≠ 0 := by
  choose b hb hb' using fun k => exists_perp hP (z k)
  obtain ⟨e, he⟩ : ∃ e : E3, ⟪e, D.1⟫ ≠ 0 ∨ ⟪e, D.2⟫ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hD (Prod.ext (inner_self_eq_zero.mp (hcon D.1).1) (inner_self_eq_zero.mp (hcon D.2).2))
  have hw : ∀ (e : E3) (P : E3 × E3) (m : E2), ⟪(!₂[⟪e, P.1⟫, ⟪e, P.2⟫] : E2), m⟫ = ⟪e, vw P m⟫ := by
    intro e P m
    rw [inner_vw]; simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hw0 : ∀ (e : E3) (P : E3 × E3), (⟪e, P.1⟫ ≠ 0 ∨ ⟪e, P.2⟫ ≠ 0) →
      (!₂[⟪e, P.1⟫, ⟪e, P.2⟫] : E2) ≠ 0 := by
    intro e P h h0
    have a0 := congrArg (fun x : E2 => x 0) h0
    have a1 := congrArg (fun x : E2 => x 1) h0
    simp at a0 a1
    tauto
  obtain ⟨m, hm, h⟩ := exists_dir (ι := Option K)
    (fun i => i.elim !₂[⟪e, D.1⟫, ⟪e, D.2⟫] fun k => !₂[⟪b k, P.1⟫, ⟪b k, P.2⟫]) (by
      rintro (_ | k)
      · exact hw0 e D he
      · exact hw0 (b k) P (hb' k))
  refine ⟨m, hm, fun h0 => ?_, b, fun k => ⟨hb k, ?_⟩⟩
  · have := h none
    simp only [Option.elim, hw, h0, inner_zero_right] at this
    exact this rfl
  · have := h (some k)
    simpa only [Option.elim, hw] using this

/-! ## The two families of functionals -/

abbrev T := {m : E2 // ‖m‖ = 1}
instance : Nonempty T := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩

abbrev J (N : ℕ) := ((Fin N ⊕ Fin N) × Fin 2) ⊕ Unit

theorem surj_diff (N : ℕ) {P Q : E3 × E3} (hP : Orth P) (hQ : Orth Q) (hne : P ≠ Q) :
    ∃ t : Fin (N + 1) → T, Function.Surjective
      (LinearMap.pi fun i => ev (J := J N) (vw P (t i)) - ev (vw Q (t i))) := by
  refine exists_surjective (fun m : T => ev (J := J N) (vw P m) - ev (vw Q m)) N fun t => ?_
  obtain ⟨m, hm, hD, b, hb⟩ := avoid hP (sub_ne_zero.mpr hne)
    (Sum.elim (fun i => vw P (t i)) fun i => vw Q (t i))
  refine ⟨⟨m, hm⟩, tens b (vw P m - vw Q m), fun i => ?_, ?_⟩
  · change F _ _ - F _ _ = 0
    have h1 := F_tens_zero b (vw P m - vw Q m) _ (Sum.inl i) (hb (Sum.inl i)).1
    have h2 := F_tens_zero b (vw P m - vw Q m) _ (Sum.inr i) (hb (Sum.inr i)).1
    simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    rw [h1, h2, sub_zero]
  · change F _ _ - F _ _ ≠ 0
    have hD' : vw P m - vw Q m ≠ 0 := by
      convert hD using 1
      simp only [vw, Prod.fst_sub, Prod.snd_sub, smul_sub]; abel
    have h0 := real_inner_self_pos.mpr hD'
    rw [F_tens, F_tens]
    have h1 : 0 < ∏ k, ⟪b k, vw P m⟫ ^ 2 := Finset.prod_pos fun k _ => by
      have := (hb k).2; positivity
    have h2 : 0 ≤ ∏ k, ⟪b k, vw Q m⟫ ^ 2 := Finset.prod_nonneg fun k _ => sq_nonneg _
    have h3 := hP.inner_self hm
    have h4 := hQ.inner_self hm
    have h5 := real_inner_comm (vw P m) (vw Q m)
    simp only [inner_sub_left, inner_sub_right] at h0 ⊢
    have h6 : 0 < 1 - ⟪vw P m, vw Q m⟫ := by linarith
    rw [h3, h4]
    have := mul_pos h1 h6
    have := mul_nonneg h2 h6.le
    rw [h5] at *
    apply ne_of_gt
    nlinarith

theorem surj_deriv (N : ℕ) {P B : E3 × E3} (hP : Orth P) (hB : B ≠ 0)
    (hPB : ∀ m, ⟪vw P m, vw B m⟫ = 0) :
    ∃ t : Fin (N + 1) → T, Function.Surjective
      (LinearMap.pi fun i => dv (J := J N) (vw P (t i)) (vw B (t i))) := by
  refine exists_surjective (fun m : T => dv (J := J N) (vw P m) (vw B m)) N fun t => ?_
  obtain ⟨m, hm, hD, b, hb⟩ := avoid hP hB
    (Sum.elim (fun i => vw P (t i)) fun i => vw P (t i))
  refine ⟨⟨m, hm⟩, tens b (vw B m), fun i => ?_, ?_⟩
  · exact dv_tens_zero _ _ _ _ (Sum.inl i) (hb (Sum.inl i)).1
  · change dv (vw P m) (vw B m) _ ≠ 0
    rw [dv_tens _ _ _ (by rw [real_inner_comm]; exact hPB m)]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero 2 (hb k).2) ?_
    exact (real_inner_self_pos.mpr hD).ne'

/-! ## The function -/

/-- There is an odd polynomial that takes different values, up to a linear function, on any two different
framed great circles, also to first order. The first property says that `f` is analytic. -/
theorem exists_poly : ∃ f : E3 → ℝ, ContDiff ℝ (⊤ : WithTop ℕ∞) f ∧ (∀ y, f (-y) = -f y) ∧
    (∀ P Q, Orth P → Orth Q → P ≠ Q → ∀ o : E2,
      ∃ m : E2, ‖m‖ = 1 ∧ f (vw P m) - f (vw Q m) + ⟪o, m⟫ ≠ 0) ∧
    (∀ P B, Orth P → B ≠ 0 → (∀ m, ⟪vw P m, vw B m⟫ = 0) → ∀ o : E2,
      ∃ m : E2, ‖m‖ = 1 ∧ fderiv ℝ f (vw P m) (vw B m) + ⟪o, m⟫ ≠ 0) := by
  let X := (E3 × E3) × (E3 × E3) × E2
  obtain ⟨N, hN⟩ : ∃ N, N = 14 := ⟨_, rfl⟩
  have hX : Module.finrank ℝ X < N + 1 := by rw [hN]; simp [X, Module.finrank_prod]
  have hV : 0 < Module.finrank ℝ ((J N → Fin 3) → ℝ) := Module.finrank_pos
  have c1 : ∀ m : E2, ContDiff ℝ 1 fun x : X => vw x.1 m := fun m => by unfold vw; fun_prop
  have c2 : ∀ m : E2, ContDiff ℝ 1 fun x : X => vw x.2.1 m := fun m => by unfold vw; fun_prop
  have cβ : ∀ t : Fin (N + 1) → T, ContDiff ℝ 1 fun (x : X) i => ⟪x.2.2, (t i : E2)⟫ := fun t => by
    rw [contDiff_pi]; intro i
    exact (contDiff_snd.comp contDiff_snd).inner ℝ contDiff_const
  have d1 := dimH_bad hX hV {x : X | Orth x.1 ∧ Orth x.2.1 ∧ x.1 ≠ x.2.1}
    (fun x c => ∀ m : E2, ‖m‖ = 1 → F c (vw x.1 m) - F c (vw x.2.1 m) + ⟪x.2.2, m⟫ = 0) (by
      rintro x₀ ⟨h1, h2, h3⟩
      obtain ⟨t, ht⟩ := surj_diff N h1 h2 h3
      refine ⟨fun x => LinearMap.pi fun i => ev (vw x.1 (t i)) - ev (vw x.2.1 (t i)),
        fun x i => ⟪x.2.2, (t i : E2)⟫, fun c => ?_, cβ t, ht, fun x _ c hc => funext fun i => hc _ (t i).2⟩
      rw [contDiff_pi]
      intro i
      have hF := (contDiff_F c).of_le (m := 1) (by norm_num)
      exact (hF.comp (c1 (t i))).sub (hF.comp (c2 (t i))))
  have d2 := dimH_bad hX hV {x : X | Orth x.1 ∧ x.2.1 ≠ 0 ∧ ∀ m, ⟪vw x.1 m, vw x.2.1 m⟫ = 0}
    (fun x c => ∀ m : E2, ‖m‖ = 1 → fderiv ℝ (F c) (vw x.1 m) (vw x.2.1 m) + ⟪x.2.2, m⟫ = 0) (by
      rintro x₀ ⟨h1, h2, h3⟩
      obtain ⟨t, ht⟩ := surj_deriv N h1 h2 h3
      refine ⟨fun x => LinearMap.pi fun i => dv (vw x.1 (t i)) (vw x.2.1 (t i)),
        fun x i => ⟪x.2.2, (t i : E2)⟫, fun c => ?_, cβ t, ht, fun x _ c hc => funext fun i => hc _ (t i).2⟩
      rw [contDiff_pi]
      intro i
      have hF : ContDiff ℝ 1 (fderiv ℝ (F c)) := (contDiff_F c).fderiv_right (by norm_num)
      exact (hF.comp (c1 (t i))).clm_apply (c2 (t i)))
  obtain ⟨c, hc⟩ := (dense_compl_of_dimH_lt_finrank
    ((dimH_union _ _).trans_lt (max_lt d1 d2))).nonempty
  rw [Set.mem_compl_iff, Set.mem_union, not_or] at hc
  refine ⟨F c, contDiff_F_top c, F_neg odd_card c, fun P Q hP hQ hne o => ?_, fun P B hP hB hPB o => ?_⟩
  · by_contra hcon
    push Not at hcon
    exact hc.1 ⟨(P, Q, o), ⟨hP, hQ, hne⟩, hcon⟩
  · by_contra hcon
    push Not at hcon
    exact hc.2 ⟨(P, B, o), ⟨hP, hB, hPB⟩, hcon⟩

/-! ## Directions near the horizontal plane -/

theorem vw_two (P : E3 × E3) (m : E2) : vw P m 2 = m 0 * P.1 2 + m 1 * P.2 2 := by simp [vw]

theorem contDiff_vw (P : E3 × E3) : ContDiff ℝ (⊤ : WithTop ℕ∞) (vw P) := by
  have h : ∀ i, ContDiff ℝ (⊤ : WithTop ℕ∞) fun m : E2 => m i := fun i =>
    (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).contDiff
  exact ((h 0).smul contDiff_const).add ((h 1).smul contDiff_const)

/-- The vector turned by a right angle. -/
noncomputable def quarter (y : E2) : E2 := !₂[-y 1, y 0]

theorem norm_quarter (y : E2) : ‖quarter y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [quarter, Fin.sum_univ_two, add_comm]

theorem inner_two (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem exists_unit_perp (y : E2) : ∃ m : E2, ‖m‖ = 1 ∧ ⟪m, y⟫ = 0 := by
  by_cases hy : y = 0
  · exact ⟨EuclideanSpace.single 0 1, by simp, by rw [hy, inner_zero_right]⟩
  refine ⟨‖y‖⁻¹ • quarter y, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, norm_quarter, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  · rw [real_inner_smul_left, inner_two]; simp [quarter]; right; ring

/-- Every great circle meets the horizontal plane. -/
theorem exists_horizontal (P : E3 × E3) : ∃ m : E2, ‖m‖ = 1 ∧ vw P m 2 = 0 := by
  obtain ⟨m, hm, h⟩ := exists_unit_perp !₂[P.1 2, P.2 2]
  refine ⟨m, hm, ?_⟩
  rw [inner_two] at h
  rw [vw_two]; simpa using h

theorem exists_angle {m : E2} (hm : ‖m‖ = 1) : ∃ θ, Revolution.dir θ = m := by
  have h1 : ‖(⟨m 0, m 1⟩ : ℂ)‖ = 1 := by
    have h := Complex.sq_norm (⟨m 0, m 1⟩ : ℂ)
    rw [Complex.normSq_mk] at h
    have h2 := sq_of_unit hm
    have h3 := norm_nonneg (⟨m 0, m 1⟩ : ℂ)
    nlinarith
  have h0 : (⟨m 0, m 1⟩ : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)
  refine ⟨Complex.arg ⟨m 0, m 1⟩, ?_⟩
  ext i
  fin_cases i
  · simp [Revolution.dir, Complex.cos_arg h0, h1]
  · simp [Revolution.dir, Complex.sin_arg, h1]

theorem contDiff_dir : ContDiff ℝ (⊤ : WithTop ℕ∞) Revolution.dir := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [Revolution.dir] using Real.contDiff_cos
  · simpa [Revolution.dir] using Real.contDiff_sin

/-- An analytic function that is not zero on the whole circle is not zero on the part of the circle near the
horizontal plane. -/
theorem exists_in_band (P : E3 × E3) {φ : E2 → ℝ} (hφ : ContDiff ℝ (⊤ : WithTop ℕ∞) φ) {β : ℝ} (hβ : 0 < β)
    (h : ∃ m : E2, ‖m‖ = 1 ∧ φ m ≠ 0) : ∃ m : E2, ‖m‖ = 1 ∧ |vw P m 2| < β ∧ φ m ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨m₀, hm₀, hz⟩ := exists_horizontal P
  obtain ⟨θ₀, rfl⟩ := exists_angle hm₀
  have ha : AnalyticOnNhd ℝ (φ ∘ Revolution.dir) Set.univ := (hφ.comp contDiff_dir).analyticOnNhd
  have hc : Continuous fun θ => |vw P (Revolution.dir θ) 2| := by
    simp only [vw_two, Revolution.dir]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  have hev : φ ∘ Revolution.dir =ᶠ[𝓝 θ₀] fun _ => 0 := by
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (by rw [hz, abs_zero]; exact hβ : |vw P (Revolution.dir θ₀) 2| < β)] with θ hθ
    exact hcon _ (Revolution.norm_dir θ) hθ
  have h0 := ha.eq_of_eventuallyEq analyticOnNhd_const hev
  obtain ⟨m, hm, hne⟩ := h
  obtain ⟨θ, rfl⟩ := exists_angle hm
  exact hne (congrFun h0 θ)

/-- A linear form of the plane is bounded by its values at the directions near the horizontal plane. -/
theorem norm_le_of_band {P : E3 × E3} (hP : Orth P) {β : ℝ} (hβ : 0 < β) {η : E2} {M : ℝ}
    (h : ∀ m : E2, ‖m‖ = 1 → |vw P m 2| ≤ β → |⟪η, m⟫| ≤ M) : ‖η‖ ≤ (1 + 2 / min β 1) * M := by
  obtain ⟨s, hs⟩ : ∃ s, s = min β 1 := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min hβ one_pos
  have hs1 : s ≤ 1 := hs ▸ min_le_right _ _
  have hsβ : s ≤ β := hs ▸ min_le_left _ _
  obtain ⟨c, hc⟩ : ∃ c, c = √(1 - s ^ 2) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 1 - s ^ 2 := by rw [hc, Real.sq_sqrt (by nlinarith only [hs0, hs1])]
  have hc1 : c ≤ 1 := by nlinarith only [hs0, hc0, hc2]
  obtain ⟨m, hm, hz⟩ := exists_horizontal P
  have hm2 := sq_of_unit hm
  have h1 := h m hm (by rw [hz, abs_zero]; exact hβ.le)
  have hu : ‖c • m + s • quarter m‖ = 1 := by
    have h2 : ‖c • m + s • quarter m‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [quarter]
      linear_combination (c ^ 2 + s ^ 2) * hm2 + hc2
    nlinarith only [h2, norm_nonneg (c • m + s • quarter m)]
  have hq : |vw P (quarter m) 2| ≤ 1 := by
    have h2 := PiLp.norm_apply_le (vw P (quarter m)) 2
    rwa [hP.norm (by rw [norm_quarter, hm]), Real.norm_eq_abs] at h2
  have hband : vw P (c • m + s • quarter m) 2 = s * vw P (quarter m) 2 := by
    rw [vw_two] at hz
    simp only [vw_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination c * hz
  have h3 := h _ hu (by
    rw [hband, abs_mul, abs_of_pos hs0]
    exact (mul_le_of_le_one_right hs0.le hq).trans hsβ)
  rw [inner_add_right, inner_smul_right, inner_smul_right] at h3
  have hη : ‖η‖ ^ 2 = ⟪η, m⟫ ^ 2 + ⟪η, quarter m⟫ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, inner_two, inner_two]
    simp [quarter]
    linear_combination -(η 0 ^ 2 + η 1 ^ 2) * hm2
  obtain ⟨A, hA⟩ : ∃ A, A = ⟪η, m⟫ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ⟪η, quarter m⟫ := ⟨_, rfl⟩
  rw [← hA] at h1 h3 hη
  rw [← hB] at h3 hη
  have h4 : s * |B| ≤ 2 * M := by
    have h5 : |c * A| ≤ M := by
      rw [abs_mul, abs_of_nonneg hc0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans h1
    have h6 := abs_sub (c * A + s * B) (c * A)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hs0] at h6
    linarith
  have h7 : |B| ≤ 2 / s * M := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs0]; linarith
  have h8 : ‖η‖ ≤ |A| + |B| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hη]
    linarith only [sq_abs A, sq_abs B, mul_nonneg (abs_nonneg A) (abs_nonneg B)]
  rw [← hs]
  linarith

/-! ## A uniform constant -/

theorem continuous_vw : Continuous fun p : (E3 × E3) × E2 => vw p.1 p.2 := by unfold vw; fun_prop

theorem vw_add_smul (P B : E3 × E3) (d : ℝ) (m : E2) : vw (P + d • B) m = vw P m + d • vw B m := by
  simp only [vw, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul,
    mul_comm d]
  abel

theorem vw_neg (P : E3 × E3) (m : E2) : vw P (-m) = -vw P m := by
  simp [vw]; abel

theorem abs_coord_le {m : E2} (hm : ‖m‖ = 1) (i : Fin 2) : |m i| ≤ 1 := by
  have := PiLp.norm_apply_le m i
  rwa [hm, Real.norm_eq_abs] at this

theorem norm_vw_le (B : E3 × E3) {m : E2} (hm : ‖m‖ = 1) : ‖vw B m‖ ≤ 2 * ‖B‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := mul_le_mul (abs_coord_le hm 0) (norm_fst_le B) (norm_nonneg _) zero_le_one
  have h2 := mul_le_mul (abs_coord_le hm 1) (norm_snd_le B) (norm_nonneg _) zero_le_one
  linarith

theorem isCompact_orth : IsCompact {P : E3 × E3 | Orth P} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : E3 × E3)) (r := 1)).subset fun P hP => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    obtain ⟨h1, h2, -⟩ := hP
    rw [real_inner_self_eq_norm_sq] at h1 h2
    constructor <;> nlinarith [norm_nonneg P.1, norm_nonneg P.2]

theorem exists_lipschitz {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u w, ‖u‖ = 1 → ‖w‖ = 1 → |f u - f w| ≤ L * ‖u - w‖ := by
  obtain ⟨L, hL⟩ := (hf.of_le (m := 1) (by norm_num)).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E3) 1) (isCompact_closedBall 0 1)
  refine ⟨L, L.2, fun u w hu hw => ?_⟩
  exact hL.norm_sub_le (by simp [hu]) (by simp [hw])

/-- The bound holds with a direction `vw P m` near the horizontal plane, for every `β > 0`. -/
theorem exists_const {f : E3 → ℝ} (hfa : ContDiff ℝ (⊤ : WithTop ℕ∞) f) (hodd : ∀ y, f (-y) = -f y)
    (H1 : ∀ P Q, Orth P → Orth Q → P ≠ Q → ∀ o : E2,
      ∃ m : E2, ‖m‖ = 1 ∧ f (vw P m) - f (vw Q m) + ⟪o, m⟫ ≠ 0)
    (H2 : ∀ P B, Orth P → B ≠ 0 → (∀ m, ⟪vw P m, vw B m⟫ = 0) → ∀ o : E2,
      ∃ m : E2, ‖m‖ = 1 ∧ fderiv ℝ f (vw P m) (vw B m) + ⟪o, m⟫ ≠ 0) {β : ℝ} (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ P Q, Orth P → Orth Q → ∀ o : E2,
      ∃ m : E2, ‖m‖ = 1 ∧ |vw P m 2| ≤ β ∧ c * ‖P - Q‖ ≤ f (vw P m) - f (vw Q m) + ⟪o, m⟫ := by
  have hf : ContDiff ℝ 2 f := hfa.of_le le_top
  have hin : ∀ o : E2, ContDiff ℝ (⊤ : WithTop ℕ∞) fun m : E2 => ⟪o, m⟫ := fun o => (innerSL ℝ o).contDiff
  by_contra hcon
  push Not at hcon
  choose P Q hP hQ o hlt using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, d = fun k => ‖P k - Q k‖ := ⟨_, rfl⟩
  have habs : ∀ k (m : E2), ‖m‖ = 1 → |vw (P k) m 2| ≤ β →
      |f (vw (P k) m) - f (vw (Q k) m) + ⟪o k, m⟫| < 1 / ((k : ℝ) + 1) * d k := fun k m hm hb => by
    have h1 := hlt k m hm hb
    have h2 := hlt k (-m) (by rw [norm_neg, hm]) (by rw [vw_neg, PiLp.neg_apply, abs_neg]; exact hb)
    rw [vw_neg, vw_neg, hodd, hodd, inner_neg_right] at h2
    rw [abs_lt, hd]
    constructor <;> linarith
  have hdpos : ∀ k, 0 < d k := fun k => by
    obtain ⟨m, hm, hz⟩ := exists_horizontal (P k)
    have := (abs_nonneg _).trans_lt (habs k m hm (by rw [hz, abs_zero]; exact hβ.le))
    exact pos_of_mul_pos_right this (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℕ → E3 × E3, B = fun k => (d k)⁻¹ • (P k - Q k) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℕ → E2, η = fun k => (d k)⁻¹ • o k := ⟨_, rfl⟩
  have hB1 : ∀ k, ‖B k‖ = 1 := fun k => by
    rw [hB]; simp only
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hdpos k).le, ← congrFun hd k,
      inv_mul_cancel₀ (hdpos k).ne']
  have hPQ : ∀ k, P k = Q k + d k • B k := fun k => by
    rw [hB]; simp only
    rw [smul_inv_smul₀ (hdpos k).ne']; abel
  have hq : ∀ k (m : E2), ‖m‖ = 1 → |vw (P k) m 2| ≤ β →
      |(f (vw (P k) m) - f (vw (Q k) m)) / d k + ⟪η k, m⟫| < 1 / ((k : ℝ) + 1) := fun k m hm hb => by
    have : (f (vw (P k) m) - f (vw (Q k) m)) / d k + ⟪η k, m⟫ =
        (f (vw (P k) m) - f (vw (Q k) m) + ⟪o k, m⟫) / d k := by
      rw [hη]; simp only
      rw [inner_smul_left, conj_trivial]; ring
    rw [this, abs_div, abs_of_pos (hdpos k), div_lt_iff₀ (hdpos k)]
    exact habs k m hm hb
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz hf
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + 2 / min β 1) * (2 * L + 1) := ⟨_, rfl⟩
  have hηb : ∀ k, ‖η k‖ ≤ D := fun k => by
    rw [hD]
    refine norm_le_of_band (hP k) hβ fun m hm1 hb => ?_
    have h2 := (hq k m hm1 hb).le.trans (div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)])
      (by positivity))
    have h3 : |(f (vw (P k) m) - f (vw (Q k) m)) / d k| ≤ 2 * L := by
      rw [abs_div, abs_of_pos (hdpos k), div_le_iff₀ (hdpos k)]
      refine (hL _ _ ((hP k).norm hm1) ((hQ k).norm hm1)).trans ?_
      have h4 : vw (P k) m - vw (Q k) m = d k • vw (B k) m := by rw [hPQ k, vw_add_smul]; abel
      rw [h4, norm_smul, Real.norm_of_nonneg (hdpos k).le]
      have h5 := norm_vw_le (B k) hm1
      rw [hB1 k] at h5
      nlinarith only [h5, mul_nonneg hL0 (hdpos k).le]
    have := abs_le.mp h2
    have := abs_le.mp h3
    rw [abs_le]
    constructor <;> linarith
  have hd2 : ∀ k, d k ≤ 2 := fun k => by
    have h : ∀ R : E3 × E3, Orth R → ‖R‖ ≤ 1 := fun R hR => by
      rw [Prod.norm_def, max_le_iff]
      obtain ⟨h1, h2, -⟩ := hR
      rw [real_inner_self_eq_norm_sq] at h1 h2
      constructor <;> nlinarith only [h1, h2]
    rw [hd]
    exact (norm_sub_le _ _).trans (by linarith [h _ (hP k), h _ (hQ k)])
  -- a convergent subsequence
  have hcomp := isCompact_orth.prod (isCompact_orth.prod ((isCompact_sphere (0 : E3 × E3) 1).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2)).prod (isCompact_closedBall (0 : E2) D))))
  obtain ⟨⟨P₀, Q₀, B₀, d₀, η₀⟩, ⟨hP₀, hQ₀, hB₀, hd₀, -⟩, φ, hφ, hlim⟩ :=
    hcomp.tendsto_subseq (x := fun k => (P k, Q k, B k, d k, η k)) fun k =>
      ⟨hP k, hQ k, by simp [hB1 k], ⟨(hdpos k).le, hd2 k⟩, by simpa using hηb k⟩
  have lP : Tendsto (fun k => P (φ k)) atTop (𝓝 P₀) := (continuous_fst.tendsto _).comp hlim
  have hlim2 := (continuous_snd.tendsto _).comp hlim
  have lQ : Tendsto (fun k => Q (φ k)) atTop (𝓝 Q₀) := (continuous_fst.tendsto _).comp hlim2
  have hlim3 := (continuous_snd.tendsto _).comp hlim2
  have lB : Tendsto (fun k => B (φ k)) atTop (𝓝 B₀) := (continuous_fst.tendsto _).comp hlim3
  have hlim4 := (continuous_snd.tendsto _).comp hlim3
  have ld : Tendsto (fun k => d (φ k)) atTop (𝓝 d₀) := (continuous_fst.tendsto _).comp hlim4
  have lη : Tendsto (fun k => η (φ k)) atTop (𝓝 η₀) := (continuous_snd.tendsto _).comp hlim4
  have lv : ∀ {R : ℕ → E3 × E3} {R₀}, Tendsto R atTop (𝓝 R₀) → ∀ m,
      Tendsto (fun k => vw (R k) m) atTop (𝓝 (vw R₀ m)) := fun hR m =>
    (continuous_vw.tendsto (_, m)).comp (hR.prodMk_nhds tendsto_const_nhds)
  have hB0 : B₀ ≠ 0 := by
    rintro rfl; simp at hB₀
  have l0 : ∀ m : E2, ‖m‖ = 1 → |vw P₀ m 2| < β → Tendsto (fun k => (f (vw (P (φ k)) m) - f (vw (Q (φ k)) m)) / d (φ k) +
      ⟪η (φ k), m⟫) atTop (𝓝 0) := fun m hm hb =>
    squeeze_zero_norm' (((((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous.abs.tendsto _).comp
      (lv lP m)).eventually_lt_const hb).mono fun k hk => (hq (φ k) m hm hk.le).le)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  have lηm : ∀ m : E2, Tendsto (fun k => ⟪η (φ k), m⟫) atTop (𝓝 ⟪η₀, m⟫) := fun m =>
    lη.inner tendsto_const_nhds
  by_cases h0 : d₀ = 0
  · -- the two frames approach each other
    rw [h0] at ld
    have hQB : ∀ m, ⟪vw Q₀ m, vw B₀ m⟫ = 0 := by
      have hu : ∀ m : E2, ‖m‖ = 1 → ⟪vw Q₀ m, vw B₀ m⟫ = 0 := fun m hm => by
        have h1 : ∀ k, 2 * ⟪vw (Q (φ k)) m, vw (B (φ k)) m⟫ +
            d (φ k) * ⟪vw (B (φ k)) m, vw (B (φ k)) m⟫ = 0 := fun k => by
          have h2 := (hP (φ k)).inner_self hm
          rw [hPQ, vw_add_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
            inner_smul_left, inner_smul_right, inner_smul_right, (hQ (φ k)).inner_self hm,
            real_inner_comm (vw (Q (φ k)) m), conj_trivial] at h2
          have h3 := real_inner_comm (vw (Q (φ k)) m) (vw (B (φ k)) m)
          refine mul_left_cancel₀ (hdpos (φ k)).ne' ?_
          linear_combination h2
        have h4 := ((((lv lQ m).inner (lv lB m)).const_mul 2).add
          (ld.mul ((lv lB m).inner (lv lB m)))).congr h1
        have := tendsto_nhds_unique h4 tendsto_const_nhds
        linarith
      intro m
      by_cases hm : m = 0
      · simp [hm, vw]
      have hn := norm_ne_zero_iff.mpr hm
      have h1 := hu (‖m‖⁻¹ • m) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
      have h2 : ∀ R, vw R (‖m‖⁻¹ • m) = ‖m‖⁻¹ • vw R m := fun R => by
        simp [vw, smul_add, smul_smul]
      rw [h2, h2, inner_smul_left, inner_smul_right, conj_trivial] at h1
      simpa [hn] using h1
    obtain ⟨m, hm, hb, hne⟩ := exists_in_band Q₀ (((hfa.fderiv_right (m := ⊤) le_top).comp
      (contDiff_vw Q₀)).clm_apply (contDiff_vw B₀) |>.add (hin η₀)) hβ (H2 Q₀ B₀ hQ₀ hB0 hQB η₀)
    apply hne
    have hs := ((hf.contDiffAt (x := vw Q₀ m)).hasStrictFDerivAt
      ((hf.differentiable two_ne_zero _).hasFDerivAt) two_ne_zero).isLittleO
    have hPQ0 : P₀ = Q₀ := by
      refine tendsto_nhds_unique lP ?_
      have := lQ.add (ld.smul lB)
      rw [zero_smul, add_zero] at this
      exact this.congr fun k => (hPQ (φ k)).symm
    rw [hPQ0] at lP
    have ho := hs.comp_tendsto ((lv lP m).prodMk_nhds (lv lQ m))
    have hdiff : ∀ k, vw (P (φ k)) m - vw (Q (φ k)) m = d (φ k) • vw (B (φ k)) m := fun k => by
      rw [hPQ (φ k), vw_add_smul]; abel
    have hO : (fun k => vw (P (φ k)) m - vw (Q (φ k)) m) =O[atTop] fun k => d (φ k) := by
      refine Asymptotics.IsBigO.of_bound 2 (Eventually.of_forall fun k => ?_)
      rw [hdiff, norm_smul, mul_comm]
      have := norm_vw_le (B (φ k)) hm
      rw [hB1, mul_one] at this
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have h5 := (ho.trans_isBigO hO).tendsto_div_nhds_zero
    have h6 : Tendsto (fun k => fderiv ℝ f (vw Q₀ m) (vw (B (φ k)) m)) atTop
        (𝓝 (fderiv ℝ f (vw Q₀ m) (vw B₀ m))) := ((fderiv ℝ f (vw Q₀ m)).continuous.tendsto _).comp (lv lB m)
    have h7 := (h5.add h6).add (lηm m)
    rw [zero_add] at h7
    refine tendsto_nhds_unique (h7.congr fun k => ?_) (l0 m hm (by rw [hPQ0]; exact hb))
    simp only [Function.comp, hdiff, map_smul, smul_eq_mul]
    have := (hdpos (φ k)).ne'
    field_simp; ring
  · have hne : P₀ ≠ Q₀ := by
      intro h
      have h1 := lQ.add (ld.smul lB)
      have h2 := tendsto_nhds_unique lP (h1.congr fun k => (hPQ (φ k)).symm)
      rw [h, left_eq_add, smul_eq_zero] at h2
      exact h2.elim h0 hB0
    obtain ⟨m, hm, hb, hne'⟩ := exists_in_band P₀ (((hfa.comp (contDiff_vw P₀)).sub
      (hfa.comp (contDiff_vw Q₀))).add (hin (d₀ • η₀))) hβ (H1 P₀ Q₀ hP₀ hQ₀ hne (d₀ • η₀))
    apply hne'
    have h1 := (((hf.continuous.tendsto _).comp (lv lP m)).sub
      ((hf.continuous.tendsto _).comp (lv lQ m))).div ld h0
    have h2 := tendsto_nhds_unique (h1.add (lηm m)) (l0 m hm hb)
    rw [inner_smul_left, conj_trivial]
    field_simp at h2
    change f (vw P₀ m) - f (vw Q₀ m) + d₀ * ⟪η₀, m⟫ = 0
    linarith

/-! ## The body -/

/-- Second-order Taylor formula on the sphere, with the linear part normalized. -/
theorem exists_grad {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ (G : E3 → E3) (C : ℝ), 0 < C ∧ (∀ u, ‖u‖ = 1 → ⟪u, G u⟫ = f u) ∧
      ∀ u w, ‖u‖ = 1 → ‖w‖ = 1 → |f w - ⟪w, G u⟫| ≤ C * ‖w - u‖ ^ 2 := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨L, hL⟩ := hf1.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E3) 1) (isCompact_closedBall 0 1)
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E3) 1).exists_bound_of_continuousOn
    (f := fun u => f u - fderiv ℝ f u u) (by
      exact (hf.continuous.sub (hf1.continuous.clm_apply continuous_id)).continuousOn)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (EuclideanSpace.single 0 1) (by simp))
  have hg : ∀ u v : E3, ⟪v, (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f u)⟫ = fderiv ℝ f u v :=
    fun u v => by rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  refine ⟨fun u => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f u) +
    (f u - fderiv ℝ f u u) • u, L + M + 1, by positivity, fun u hu => ?_, fun u w hu hw => ?_⟩
  · rw [inner_add_right, hg, inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring
  · have h1 : ‖f w - f u - fderiv ℝ f u (w - u)‖ ≤ L * ‖w - u‖ * ‖w - u‖ := by
      refine (convex_segment u w).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := fderiv ℝ f)
        (fun x _ => ((hf.differentiable two_ne_zero) x).hasFDerivAt.hasFDerivWithinAt) (fun x hx => ?_)
        (left_mem_segment ℝ u w) (right_mem_segment ℝ u w)
      have hx1 : x ∈ Metric.closedBall (0 : E3) 1 :=
        (convex_closedBall (0 : E3) 1).segment_subset (by simp [hu]) (by simp [hw]) hx
      refine (hL.norm_sub_le hx1 (by simp [hu])).trans (mul_le_mul_of_nonneg_left ?_ L.2)
      exact norm_sub_le_of_mem_segment hx
    have h2 : ‖w - u‖ ^ 2 = 2 - 2 * ⟪w, u⟫ := by
      rw [norm_sub_sq_real, hu, hw]; ring
    have h3 : f w - ⟪w, (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f u) +
        (f u - fderiv ℝ f u u) • u⟫ =
        (f w - f u - fderiv ℝ f u (w - u)) + (f u - fderiv ℝ f u u) * (‖w - u‖ ^ 2 / 2) := by
      rw [inner_add_right, hg, inner_smul_right, map_sub, h2]; ring
    have h4 := hM u (by simp [hu])
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖w - u‖ ^ 2 / 2)]
    rw [Real.norm_eq_abs] at h1 h4
    nlinarith [sq_nonneg ‖w - u‖, mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ ‖w - u‖ ^ 2 / 2),
      mul_nonneg hM0 (sq_nonneg ‖w - u‖)]

/-- A function on the sphere that is quadratically close to linear functions is, up to a small factor `a` and the
constant 1, the support function of a strictly convex body. -/
theorem exists_body {f : E3 → ℝ} (hf : Continuous f) {G : E3 → E3} {C a : ℝ} (ha0 : 0 < a) (haC : a * C ≤ 1 / 2)
    (hG : ∀ u, ‖u‖ = 1 → ⟪u, G u⟫ = f u)
    (hT : ∀ u w, ‖u‖ = 1 → ‖w‖ = 1 → |f w - ⟪w, G u⟫| ≤ C * ‖w - u‖ ^ 2) :
    ∃ K : Set E3, IsCompact K ∧ StrictConvex ℝ K ∧
      (∀ p ∈ K, ∀ u, ‖u‖ = 1 → ⟪u, p⟫ ≤ 1 + a * f u) ∧
      ∀ u, ‖u‖ = 1 → ∃ x ∈ K, ⟪u, x⟫ = 1 + a * f u := by
  obtain ⟨X, hX⟩ : ∃ X : E3 → E3, X = fun u => u + a • G u := ⟨_, rfl⟩
  have hsq : ∀ u w : E3, ‖u‖ = 1 → ‖w‖ = 1 → ‖w - u‖ ^ 2 = 2 - 2 * ⟪w, u⟫ := fun u w hu hw => by
    rw [norm_sub_sq_real, hu, hw]; ring
  have hXi : ∀ u w, ⟪w, X u⟫ = ⟪w, u⟫ + a * ⟪w, G u⟫ := fun u w => by
    rw [hX, inner_add_right, inner_smul_right]
  have hbd : ∀ u w, ‖u‖ = 1 → ‖w‖ = 1 → ⟪w, X u⟫ ≤ 1 + a * f w ∧
      1 + a * f w ≤ ⟪w, X u⟫ + ‖w - u‖ ^ 2 := fun u w hu hw => by
    have h1 := abs_le.mp (hT u w hu hw)
    have h2 := hsq u w hu hw
    have h3 := mul_le_mul_of_nonneg_left h1.1 ha0.le
    have h4 := mul_le_mul_of_nonneg_left h1.2 ha0.le
    have h5 : a * (C * ‖w - u‖ ^ 2) ≤ 1 / 2 * ‖w - u‖ ^ 2 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right haC (sq_nonneg _)
    rw [hXi]
    constructor <;> linarith only [h2, h3, h5, h4]
  have htop : ∀ u, ‖u‖ = 1 → ⟪u, X u⟫ = 1 + a * f u := fun u hu => by
    rw [hXi, hG u hu, real_inner_self_eq_norm_sq, hu]; ring
  let K : Set E3 := {p | ∀ u, ‖u‖ = 1 → ⟪u, p⟫ ≤ 1 + a * f u}
  have huniq : ∀ p ∈ K, ∀ u, ‖u‖ = 1 → ⟪u, p⟫ = 1 + a * f u → p = X u := by
    intro p hp u hu h
    by_contra hne
    obtain ⟨d, hd⟩ : ∃ d, d = p - X u := ⟨_, rfl⟩
    have hd0 : d ≠ 0 := by rw [hd]; exact sub_ne_zero.mpr hne
    have hud : ⟪u, d⟫ = 0 := by rw [hd, inner_sub_right, h, htop u hu, sub_self]
    have hD : 0 < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.mpr hd0) 2
    obtain ⟨y, hy⟩ : ∃ y, y = u + (1 / 2 : ℝ) • d := ⟨_, rfl⟩
    have hy2 : ‖y‖ ^ 2 = 1 + ‖d‖ ^ 2 / 4 := by
      rw [hy, norm_add_sq_real, inner_smul_right, hud, hu, norm_smul]; norm_num; ring
    have hy1 : 1 ≤ ‖y‖ := by nlinarith only [hD, hy2, norm_nonneg y]
    have hy0 : ‖y‖ ≠ 0 := by linarith
    have hw : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0]
    have h1 := (hp _ hw).trans (hbd u _ hu hw).2
    rw [hsq u _ hu hw] at h1
    have h2 : ⟪‖y‖⁻¹ • y, d⟫ ≤ 2 - 2 * ⟪‖y‖⁻¹ • y, u⟫ := by
      conv_lhs => rw [hd, inner_sub_right]
      linarith only [h1]
    have h3 : ⟪y, d⟫ = ‖d‖ ^ 2 / 2 := by
      rw [hy, inner_add_left, hud, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]; ring
    have h4 : ⟪y, u⟫ = 1 := by
      rw [hy, inner_add_left, inner_smul_left, real_inner_comm, real_inner_comm u d, hud,
        real_inner_self_eq_norm_sq, hu]; simp
    rw [inner_smul_left, inner_smul_left, conj_trivial, h3, h4] at h2
    have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg y)
    have h6 : ‖y‖ * (‖y‖⁻¹ * (‖d‖ ^ 2 / 2)) = ‖d‖ ^ 2 / 2 := by field_simp
    have h7 : ‖y‖ * (2 - 2 * (‖y‖⁻¹ * 1)) = 2 * ‖y‖ - 2 := by field_simp
    rw [h6, h7] at h5
    linarith only [hD, hy2, h5, sq_nonneg (‖y‖ - 1)]
  have hc : Continuous fun u => 1 + a * f u := by fun_prop
  refine ⟨K, ?_, ?_, fun p hp => hp, fun u hu => ⟨X u, fun w hw => (hbd u w hu hw).1, htop u hu⟩⟩
  · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : K = ⋂ u : E3, ⋂ _ : ‖u‖ = 1, {p | ⟪u, p⟫ ≤ 1 + a * f u} := by
        ext p; simp [K]
      rw [this]
      exact isClosed_iInter fun u => isClosed_iInter fun _ =>
        isClosed_le (continuous_const.inner continuous_id) continuous_const
    · obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E3) 1).exists_bound_of_continuousOn hc.continuousOn
      refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := max M 0)).subset fun p hp => ?_
      rw [mem_closedBall_zero_iff]
      by_cases h0 : p = 0
      · rw [h0, norm_zero]; exact le_max_right _ _
      have hn := norm_ne_zero_iff.mpr h0
      have hu : ‖‖p‖⁻¹ • p‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      have h1 := hp _ hu
      have h2 := (le_abs_self _).trans (hM (‖p‖⁻¹ • p) (by simpa using hu))
      rw [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial] at h1
      have h3 : ‖p‖⁻¹ * ‖p‖ ^ 2 = ‖p‖ := by field_simp
      rw [h3] at h1
      exact (h1.trans h2).trans (le_max_left _ _)
  · intro p hp q hq hne s t hs ht hst
    obtain ⟨z, hz⟩ : ∃ z, z = s • p + t • q := ⟨_, rfl⟩
    have hzi : ∀ u, ⟪u, z⟫ = s * ⟪u, p⟫ + t * ⟪u, q⟫ := fun u => by
      rw [hz, inner_add_right, inner_smul_right, inner_smul_right]
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E3) 1).exists_isMinOn
      ⟨EuclideanSpace.single 0 1, by simp⟩
      (f := fun u => 1 + a * f u - ⟪u, z⟫) (hc.sub (by fun_prop)).continuousOn
    have hu1 : ‖u‖ = 1 := by simpa using hu
    have hpos : 0 < 1 + a * f u - ⟪u, z⟫ := by
      by_contra hcon
      have h1 := hp u hu1
      have h2 := hq u hu1
      have h3 := hzi u
      have h4 := mul_le_mul_of_nonneg_left h1 hs.le
      have h5 := mul_le_mul_of_nonneg_left h2 ht.le
      have h6 : s * (1 + a * f u) + t * (1 + a * f u) = 1 + a * f u := by rw [← add_mul, hst, one_mul]
      have e1 : ⟪u, p⟫ = 1 + a * f u := mul_left_cancel₀ hs.ne' (by linarith only [hcon, h3, h4, h5, h6])
      have e2 : ⟪u, q⟫ = 1 + a * f u := mul_left_cancel₀ ht.ne' (by linarith)
      exact hne ((huniq p hp u hu1 e1).trans (huniq q hq u hu1 e2).symm)
    rw [← hz, mem_interior]
    refine ⟨Metric.ball z (1 + a * f u - ⟪u, z⟫), fun y hy w hw => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hpos⟩
    have h1 : 1 + a * f u - ⟪u, z⟫ ≤ 1 + a * f w - ⟪w, z⟫ := hmin (by simpa using hw)
    have h2 := real_inner_le_norm w (y - z)
    rw [hw, one_mul, inner_sub_right] at h2
    rw [mem_ball_iff_norm] at hy
    linarith

/-! ## Rotations and their first two rows -/

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The first two rows of `R`: they span the plane that `R` turns into the screen. -/
noncomputable def frame (R : M₃) : E3 × E3 := (!₂[R 0 0, R 0 1, R 0 2], !₂[R 1 0, R 1 1, R 1 2])

theorem inner_frame (R : M₃) (m : E2) (p : E3) :
    ⟪vw (frame R) m, p⟫ = ⟪m, proj_xy (R.toEuclideanLin p)⟫ := by
  rw [real_inner_comm, inner_vw]
  rw [Robust.inner3, Robust.inner3, PiLp.inner_apply]
  simp [frame, Fin.sum_univ_two, proj_xy, Robust.tel_apply]
  ring

theorem orth_frame {R : M₃} (hR : R ∈ SO3) : Orth (frame R) := by
  have h := Robust.mul_transpose_self_of_mem hR
  have e : ∀ i j, R i 0 * R j 0 + R i 1 * R j 1 + R i 2 * R j 2 = (1 : M₃) i j := fun i j => by
    rw [← h]; simp [Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [frame, Robust.inner3]
  · simpa using e 0 0
  · simpa using e 1 1
  · simpa using e 0 1

theorem row_two {R : M₃} (hR : R ∈ SO3) : R 2 0 = R 0 1 * R 1 2 - R 0 2 * R 1 1 ∧
    R 2 1 = R 0 2 * R 1 0 - R 0 0 * R 1 2 ∧ R 2 2 = R 0 0 * R 1 1 - R 0 1 * R 1 0 := by
  have h1 := Robust.transpose_mul_self_of_mem hR
  have h2 := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2
  have h : R.adjugate = Rᵀ := by
    calc R.adjugate = (Rᵀ * R) * R.adjugate := by rw [h1, Matrix.one_mul]
      _ = Rᵀ := by rw [Matrix.mul_assoc, Matrix.mul_adjugate, h2, one_smul, Matrix.mul_one]
  rw [Matrix.adjugate_fin_three] at h
  have a0 := congrFun (congrFun h 0) 2
  have a1 := congrFun (congrFun h 1) 2
  have a2 := congrFun (congrFun h 2) 2
  simp [Matrix.transpose_apply] at a0 a1 a2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem dist_le {A B : M₃} (hA : A ∈ SO3) (hB : B ∈ SO3) {x : E3} (hx : ‖x‖ = 1) :
    ‖A.toEuclideanLin x - B.toEuclideanLin x‖ ≤ 36 * ‖frame A - frame B‖ := by
  obtain ⟨e, he⟩ : ∃ e, e = ‖frame A - frame B‖ := ⟨_, rfl⟩
  have he0 : 0 ≤ e := he ▸ norm_nonneg _
  have b : ∀ R ∈ SO3, ∀ i j, |R i j| ≤ 1 := fun R hR i j =>
    entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1 i j
  have d0 : ∀ j, |A 0 j - B 0 j| ≤ e := fun j => by
    have h := (PiLp.norm_apply_le (frame A - frame B).1 j).trans (norm_fst_le _)
    rw [← he, Real.norm_eq_abs] at h
    refine le_of_eq_of_le ?_ h
    fin_cases j <;> simp [frame]
  have d1 : ∀ j, |A 1 j - B 1 j| ≤ e := fun j => by
    have h := (PiLp.norm_apply_le (frame A - frame B).2 j).trans (norm_snd_le _)
    rw [← he, Real.norm_eq_abs] at h
    refine le_of_eq_of_le ?_ h
    fin_cases j <;> simp [frame]
  have pr : ∀ i j, |A 0 i * A 1 j - B 0 i * B 1 j| ≤ 2 * e := fun i j => by
    have : A 0 i * A 1 j - B 0 i * B 1 j = (A 0 i - B 0 i) * A 1 j + B 0 i * (A 1 j - B 1 j) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (d0 i) (b A hA 1 j) (abs_nonneg _) he0
    have h2 := mul_le_mul (b B hB 0 i) (d1 j) (abs_nonneg _) zero_le_one
    linarith
  have d2 : ∀ j, |A 2 j - B 2 j| ≤ 4 * e := by
    obtain ⟨a0, a1, a2⟩ := row_two hA
    obtain ⟨b0, b1, b2⟩ := row_two hB
    have key : ∀ i j, |(A 0 i * A 1 j - A 0 j * A 1 i) - (B 0 i * B 1 j - B 0 j * B 1 i)| ≤ 4 * e :=
      fun i j => by
        have h1 := abs_le.mp (pr i j)
        have h2 := abs_le.mp (pr j i)
        rw [abs_le]; constructor <;> linarith
    intro j
    fin_cases j
    · simpa [a0, b0] using key 1 2
    · simpa [a1, b1] using key 2 0
    · simpa [a2, b2] using key 0 1
  have d : ∀ i j, |A i j - B i j| ≤ 4 * e := fun i j => by
    fin_cases i
    · exact (d0 j).trans (by linarith)
    · exact (d1 j).trans (by linarith)
    · exact d2 j
  have hxi : ∀ j, |x j| ≤ 1 := fun j => by
    have := PiLp.norm_apply_le x j
    rwa [hx, Real.norm_eq_abs] at this
  have hc : ∀ i, |(A.toEuclideanLin x - B.toEuclideanLin x) i| ≤ 12 * e := fun i => by
    have : (A.toEuclideanLin x - B.toEuclideanLin x) i =
        (A i 0 - B i 0) * x 0 + (A i 1 - B i 1) * x 1 + (A i 2 - B i 2) * x 2 := by
      rw [PiLp.sub_apply, Robust.tel_apply, Robust.tel_apply]; ring
    rw [this]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have h : ∀ j, |A i j - B i j| * |x j| ≤ 4 * e * 1 := fun j =>
      mul_le_mul (d i j) (hxi j) (abs_nonneg _) (by linarith)
    linarith [h 0, h 1, h 2]
  rw [← he, ← abs_of_nonneg (by linarith : 0 ≤ 36 * e), ← abs_norm, ← sq_le_sq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h : ∀ i, (A.toEuclideanLin x - B.toEuclideanLin x) i ^ 2 ≤ (12 * e) ^ 2 := fun i =>
    sq_le_sq' (abs_le.mp (hc i)).1 (abs_le.mp (hc i)).2
  linarith only [h 0, h 1, h 2, sq_nonneg e]

/-- Let `1 + a f` be an upper bound for the support function of `K`, with equality in the directions whose third
coordinate is at most `β` in absolute value. Then `K` has a margin, if `f` has the property in `exists_const`. -/
theorem margin_of_support {f : E3 → ℝ} {a c β : ℝ} {K : Set E3} (ha : 0 < a) (hc : 0 < c)
    (hm : ∀ P Q, Orth P → Orth Q → ∀ o : E2,
      ∃ m : E2, ‖m‖ = 1 ∧ |vw P m 2| ≤ β ∧ c * ‖P - Q‖ ≤ f (vw P m) - f (vw Q m) + ⟪o, m⟫)
    (hle : ∀ p ∈ K, ∀ u, ‖u‖ = 1 → ⟪u, p⟫ ≤ 1 + a * f u)
    (htop : ∀ u, ‖u‖ = 1 → |u 2| ≤ β → ∃ x ∈ K, ⟪u, x⟫ = 1 + a * f u) :
    MinimalityExtra.HasMargin K (a * c / 36) := by
  intro Ri hRi Ro hRo o
  obtain ⟨m, hm1, hb, h⟩ := hm _ _ (orth_frame hRi) (orth_frame hRo) (a⁻¹ • o)
  obtain ⟨p, hp, hpt⟩ := htop _ ((orth_frame hRi).norm hm1) hb
  refine ⟨m, hm1, p, hp, fun q hq x hx => ?_⟩
  have h1 := hle q hq _ ((orth_frame hRo).norm hm1)
  rw [inner_sub_right, inner_add_right, ← inner_frame, ← inner_frame, hpt]
  have h2 := mul_le_mul_of_nonneg_left (dist_le hRi hRo hx) (by positivity : 0 ≤ a * c / 36)
  have h3 := mul_le_mul_of_nonneg_left h ha.le
  have h4 : a * ⟪a⁻¹ • o, m⟫ = ⟪m, o⟫ := by
    rw [inner_smul_left, conj_trivial, real_inner_comm]; field_simp
  rw [mul_add, h4] at h3
  linarith

/-- **A strictly convex body with a margin exists.** -/
theorem exists_body_with_margin :
    ∃ (K : Set E3) (c : ℝ), IsCompact K ∧ StrictConvex ℝ K ∧ 0 < c ∧ MinimalityExtra.HasMargin K c := by
  obtain ⟨f, hf, hodd, H1, H2⟩ := exists_poly
  obtain ⟨c, hc, hm⟩ := exists_const hf hodd H1 H2 one_pos
  obtain ⟨G, C, hC, hG, hT⟩ := exists_grad (hf.of_le le_top)
  have ha : 0 < 1 / (2 * C) := by positivity
  obtain ⟨K, hK, hs, hle, htop⟩ := exists_body hf.continuous ha (by field_simp; rfl) hG hT
  exact ⟨K, _, hK, hs, by positivity, margin_of_support ha hc hm hle fun u hu _ => htop u hu⟩

/-! ## Vertices and interior points survive small moves -/

theorem eventually_vertex {n : ℕ} {v : Fin n → E3} (i : Fin n)
    (h : v i ∉ convexHull ℝ (v '' {j | j ≠ i})) :
    ∀ᶠ w in 𝓝 v, w i ∉ convexHull ℝ (w '' {j | j ≠ i}) := by
  obtain ⟨g, s, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Set.toFinite (v '' {j | j ≠ i})).isCompact_convexHull (𝕜 := ℝ)).isClosed h
  have hev : ∀ j, j ≠ i → ∀ᶠ w in 𝓝 v, g (w j) < g (w i) := fun j hj =>
    ((g.continuous.comp (continuous_apply j)).tendsto v).eventually_lt
      ((g.continuous.comp (continuous_apply i)).tendsto v)
      ((h1 _ (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)).trans h2)
  have hall : ∀ᶠ w in 𝓝 v, ∀ j, j ≠ i → g (w j) < g (w i) :=
    eventually_all.mpr fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun w h => absurd hj h
      · exact (hev j hj).mono fun w h _ => h
  filter_upwards [hall] with w hw hmem
  have := convexHull_min (t := {y | g y < g (w i)}) (by rintro _ ⟨j, hj, rfl⟩; exact hw j hj)
    (convex_halfSpace_lt g.toLinearMap.isLinear _) hmem
  exact lt_irrefl _ (Set.mem_ofPred_eq ▸ this)

theorem eventually_interior {n : ℕ} {v : Fin n → E3} {z : E3}
    (hz : z ∈ interior (convexHull ℝ (Set.range v))) :
    ∀ᶠ w in 𝓝 v, (interior (convexHull ℝ (Set.range w))).Nonempty := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  filter_upwards [Metric.ball_mem_nhds v (half_pos hr)] with w hw
  refine ⟨z, mem_interior.mpr ⟨Metric.ball z (r / 2), fun y hy => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos hr)⟩⟩
  by_contra hcon
  obtain ⟨g, s, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Set.finite_range w).isCompact_convexHull (𝕜 := ℝ)).isClosed hcon
  obtain ⟨u, hu⟩ : ∃ u, u = (InnerProductSpace.toDual ℝ E3).symm g := ⟨_, rfl⟩
  have hg : ∀ x, g x = ⟪u, x⟫ := fun x => by rw [hu, InnerProductSpace.toDual_symm_apply]
  have hlt : ∀ i, ⟪u, w i⟫ < ⟪u, y⟫ := fun i => by
    rw [← hg, ← hg]; exact (h1 _ (subset_convexHull ℝ _ ⟨i, rfl⟩)).trans h2
  have hu0 : 0 < ‖u‖ := by
    rw [norm_pos_iff]; rintro h0
    obtain ⟨_, i, rfl⟩ := convexHull_nonempty_iff.mp ⟨z, interior_subset hz⟩
    have := hlt i
    simp [h0] at this
  have hmem : y + (r / 2 / ‖u‖) • u ∈ convexHull ℝ (Set.range v) := by
    refine interior_subset (hball ?_)
    rw [mem_ball_iff_norm] at hy ⊢
    have h3 : ‖(r / 2 / ‖u‖) • u‖ = r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
    calc ‖y + (r / 2 / ‖u‖) • u - z‖ = ‖(y - z) + (r / 2 / ‖u‖) • u‖ := by congr 1; abel
      _ ≤ ‖y - z‖ + ‖(r / 2 / ‖u‖) • u‖ := norm_add_le _ _
      _ < r := by rw [h3]; linarith
  have h4 := convexHull_min (t := {x | ⟪u, x⟫ < ⟪u, y⟫ + r / 2 * ‖u‖}) (by
    rintro _ ⟨i, rfl⟩
    have h5 : ‖v i - w i‖ < r / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact (dist_le_pi_dist w v i).trans_lt hw
    have h6 := real_inner_le_norm u (v i - w i)
    have h7 := mul_lt_mul_of_pos_left h5 hu0
    rw [inner_sub_right] at h6
    have := hlt i
    change ⟪u, v i⟫ < _
    linarith) (convex_halfSpace_lt (innerₗ E3 u).isLinear _) hmem
  have h5 : ⟪u, y + (r / 2 / ‖u‖) • u⟫ < ⟪u, y⟫ + r / 2 * ‖u‖ := h4
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h5
  have h6 : r / 2 / ‖u‖ * ‖u‖ ^ 2 = r / 2 * ‖u‖ := by field_simp
  linarith

end RobustExist

namespace MinimalityExtra
open RobustExist

theorem bodyWithMarginExists : BodyWithMarginExists := exists_body_with_margin

theorem robustNopertsExist : RobustNopertsExist := by
  obtain ⟨K, c, hK, hs, hc, hm⟩ := bodyWithMarginExists
  obtain ⟨N, hN⟩ := robustNopertsFromMargin K c hK hs hc hm
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, -, hv, ⟨z, hz⟩, ε, hε, hR⟩ := hN n hn
  have h1 : ∀ᶠ w in 𝓝 v, (∀ i, w i ∉ convexHull ℝ (w '' {j | j ≠ i})) ∧
      (interior (convexHull ℝ (Set.range w))).Nonempty :=
    (eventually_all.mpr fun i => eventually_vertex i (hv i)).and
      (eventually_interior hz)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨v, min ε δ, lt_min hε hδ, fun w hw => ?_⟩
  have hwd : dist w v < δ := (dist_pi_lt_iff hδ).mpr fun i => by
    rw [dist_eq_norm]; exact (hw i).trans_le (min_le_right _ _)
  exact ⟨(hball hwd).1, (hball hwd).2, hR w fun i => (hw i).trans_le (min_le_left _ _)⟩

end MinimalityExtra
