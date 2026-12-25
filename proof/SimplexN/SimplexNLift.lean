module

public import SimplexN.SimplexNVertices
public import Mathlib.Analysis.Convex.Combination

/-!
# A passage in coordinates

A passage puts the shadow of each inner vertex into the interior of the outer
shadow, so it is a convex combination of the outer shadow vertices with
positive weights. The same combination of the vertices themselves is the *lift*.
A shadow loses the square of the height, the dot product with the last row of
the rotation. For the six old inner vertices only the old entries `p` of this row
matter. We have `|p| ≤ 1`, so the heights along a unit vector `u` of ℝ⁵ parallel to `p`
are at least as large (`exists_unit`).
-/

@[expose] public section

namespace SimplexN

open scoped Matrix
open NopertND
open Simplex5 (height)

local notation "E" n => EuclideanSpace ℝ (Fin n)
local notation "M" n => Matrix (Fin n) (Fin n) ℝ

variable {m k : ℕ}

/-! ## Shadows -/

/-- The shadow of a point under `R`. -/
noncomputable def view (R : M (m + 1)) : (E (m + 1)) →ₗ[ℝ] E m :=
  (proj (n := m + 1)).comp R.toEuclideanLin

theorem view_apply (R : M (m + 1)) (x : E (m + 1)) (i : Fin m) :
    view R x i = R i.castSucc ⬝ᵥ x.ofLp := rfl

/-- The shadow of a vector loses the square of its height. -/
theorem norm_view {R : M (m + 1)} (h : Rᵀ * R = 1) (x : E (m + 1)) :
    ‖view R x‖ ^ 2 = ‖x‖ ^ 2 - (R (Fin.last m) ⬝ᵥ x.ofLp) ^ 2 := by
  have e : (R *ᵥ x.ofLp) ⬝ᵥ (R *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h, Matrix.vecMul_one]
  have f : ∑ i, (R i ⬝ᵥ x.ofLp) ^ 2 = ∑ i, x i ^ 2 := by
    simpa only [dotProduct, Matrix.mulVec, ← sq] using e
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← f,
    Fin.sum_univ_castSucc]
  simp only [view_apply]
  ring

/-- A vector is no longer than another one with the same shadow, up to its height. -/
theorem norm_le_of_view_eq {R S : M (m + 1)} (hR : Rᵀ * R = 1) (hS : Sᵀ * S = 1)
    {x y : E (m + 1)} (e : view R x = view S y) :
    ‖x‖ ^ 2 - (R (Fin.last m) ⬝ᵥ x.ofLp) ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [← norm_view hR, e, norm_view hS]
  linarith [sq_nonneg (S (Fin.last m) ⬝ᵥ y.ofLp)]

/-! ## Weights -/

/-- An interior point of the hull of finitely many points is a combination of
them with positive weights. -/
theorem exists_pos_weights {ι : Type*} [Fintype ι] [Nonempty ι] (q : ι → E m) {y : E m}
    (hy : y ∈ interior (convexHull ℝ (Set.range q))) :
    ∃ w : ι → ℝ, (∀ a, 0 < w a) ∧ ∑ a, w a = 1 ∧ y = ∑ a, w a • q a := by
  classical
  -- A point `z` of the hull, slightly farther away from the mean `b` than `y`.
  let c : ℝ := (Fintype.card ι : ℝ)⁻¹
  have c0 : 0 < c := by positivity
  have c1 : ∑ _a : ι, c = 1 := by simp [c]
  let b : E m := ∑ a, c • q a
  have near : ∀ᶠ t : ℝ in nhds 0, y + t • (y - b) ∈ convexHull ℝ (Set.range q) := by
    have c : Filter.Tendsto (fun t : ℝ => y + t • (y - b)) (nhds 0) (nhds y) :=
      (by fun_prop : Continuous fun t : ℝ => y + t • (y - b)).tendsto' 0 y (by simp)
    exact c.eventually (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp near
  obtain ⟨t, t0, tr⟩ := exists_between r0
  have hz := hr (y := t) (by rwa [Real.dist_eq, sub_zero, abs_of_pos t0])
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨s, u, hu, tot, eq⟩ := hz
  rw [s.affineCombination_eq_linear_combination q u tot] at eq
  let v : ι → ℝ := fun a => if a ∈ s then u a else 0
  have v0 (a) : 0 ≤ v a := by
    simp only [v]
    split_ifs with h
    exacts [hu a h, le_rfl]
  have vtot : ∑ a, v a = 1 := by simpa [v, Finset.sum_ite_mem] using tot
  have veq : ∑ a, v a • q a = y + t • (y - b) := by
    simpa [v, ite_smul, Finset.sum_ite_mem] using eq
  have p : 0 < 1 + t := by linarith
  refine ⟨fun a => (v a + t * c) / (1 + t), fun a => ?_, ?_, ?_⟩
  · have := v0 a
    positivity
  · rw [← Finset.sum_div, Finset.sum_add_distrib, vtot, ← Finset.mul_sum, c1, mul_one,
      div_self p.ne']
  · have e (a) : ((v a + t * c) / (1 + t)) • q a =
        (1 + t)⁻¹ • (v a • q a + t • c • q a) := by module
    simp only [e]
    rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum, veq,
      show y + t • (y - b) + t • ∑ a, c • q a = (1 + t) • y by simp only [b]; module,
      inv_smul_smul₀ p.ne']

/-! ## The unit vector -/

/-- Lengthening a vector to a unit vector does not decrease dot products. If the
vector is zero, then any unit vector will do. -/
theorem exists_unit (p : Fin 5 → ℝ) (h : p ⬝ᵥ p ≤ 1) :
    ∃ u : Fin 5 → ℝ, u ⬝ᵥ u = 1 ∧ ∀ x : Fin 5 → ℝ, (p ⬝ᵥ x) ^ 2 ≤ (u ⬝ᵥ x) ^ 2 := by
  by_cases z : p ⬝ᵥ p = 0
  · refine ⟨Pi.single 0 1, by simp, fun x => ?_⟩
    rw [dotProduct_self_eq_zero.mp z, zero_dotProduct, zero_pow two_ne_zero]
    exact sq_nonneg _
  · have pos : 0 < p ⬝ᵥ p := lt_of_le_of_ne (by
      rw [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm z)
    have s : (√(p ⬝ᵥ p))⁻¹ ^ 2 = (p ⬝ᵥ p)⁻¹ := by rw [inv_pow, Real.sq_sqrt pos.le]
    refine ⟨(√(p ⬝ᵥ p))⁻¹ • p, ?_, fun x => ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_smul, ← sq, s, smul_eq_mul, inv_mul_cancel₀ z]
    · rw [smul_dotProduct, smul_eq_mul, mul_pow, s]
      exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv₀ pos).mpr h)

theorem dot_pt (r : Fin (k + 5) → ℝ) (x : E 5) :
    r ⬝ᵥ (pt 0 x).ofLp = (fun i => r (Fin.natAdd k i)) ⬝ᵥ x.ofLp := by
  simp only [dotProduct, Fin.sum_univ_add]
  simp [pt]

/-! ## The coupling -/

/-- The shadow of the simplex is the hull of the shadows of the vertices. -/
theorem shadow_eq (S : M (k + 5)) :
    {x | ∃ p ∈ convexHull ℝ (solid k : Set (E (k + 5))),
      proj (n := k + 5) (S.toEuclideanLin p) = x} =
      convexHull ℝ (Set.range fun i => view (m := k + 4) S (vertex i)) := by
  have h := (view (m := k + 4) S).image_convexHull (Set.range (vertex (k := k)))
  rw [← Set.range_comp, ← coe_solid] at h
  exact h

theorem exists_coupling (h : IsRupertND (n := k + 5) (solid k)) : Nonempty (Coupling k) := by
  obtain ⟨R, hR, (offset : E (k + 4)), S, hS, sub⟩ := h
  have orth {U : M (k + 5)} (h : U ∈ Matrix.specialOrthogonalGroup (Fin (k + 5)) ℝ) :
      Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp h).1
  have int (i : Fin 6) : offset + view (m := k + 4) R (pt 0 (Simplex5.vertex i)) ∈
      interior (convexHull ℝ (Set.range fun j : Label k => view (m := k + 4) S (vertex j))) := by
    rw [← shadow_eq]
    refine sub ⟨vertex (.inl i), subset_convexHull ℝ _ ?_, rfl⟩
    rw [coe_solid]
    exact ⟨_, rfl⟩
  choose w pos tot eq using fun i => exists_pos_weights _ (int i)
  -- The old entries of the last row of `R`.
  let r := R (Fin.last (k + 4))
  have one : r ⬝ᵥ r = 1 := by
    have e : R * Rᵀ = 1 := mul_eq_one_comm.mp (orth hR)
    simpa [Matrix.mul_apply, dotProduct, r] using
      congrArg (fun A : M (k + 5) => A (Fin.last (k + 4)) (Fin.last (k + 4))) e
  obtain ⟨u, unit, hu⟩ := exists_unit (fun i => r (Fin.natAdd k i)) (by
    rw [← one]
    simp only [dotProduct, Fin.sum_univ_add]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
  have lift (i) : view (m := k + 4) S (mean (w i)) =
      offset + view (m := k + 4) R (ptL (0, Simplex5.vertex i)) := by
    refine Eq.trans ?_ (eq i).symm
    rw [mean]
    simp only [map_sum, map_smul]
  have le {x : E 5} {y : E (k + 5)}
      (e : view (m := k + 4) R (ptL (0, x)) = view (m := k + 4) S y) :
      ‖x‖ ^ 2 - (u ⬝ᵥ x.ofLp) ^ 2 ≤ ‖y‖ ^ 2 := by
    have a := norm_le_of_view_eq (orth hR) (orth hS) e
    change ‖pt 0 x‖ ^ 2 - (r ⬝ᵥ (pt 0 x).ofLp) ^ 2 ≤ _ at a
    rw [dot_pt, norm_pt] at a
    simp only [Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero, zero_add] at a
    linarith [hu x.ofLp]
  refine ⟨⟨w, u, unit, pos, tot, fun i j => ?_, fun i j l t h => ?_⟩⟩
  · have a := le (x := Simplex5.vertex i - Simplex5.vertex j) (y := mean (w i) - mean (w j)) (by
      rw [show ((0 : Fin k → ℝ), Simplex5.vertex i - Simplex5.vertex j) =
        (0, Simplex5.vertex i) - (0, Simplex5.vertex j) by simp]
      simp only [map_sub, lift]
      abel)
    rwa [WithLp.ofLp_sub, dotProduct_sub] at a
  · have a := le (x := Simplex5.vertex i - (1 - t) • Simplex5.vertex j - t • Simplex5.vertex l)
      (y := mean (w i) - (1 - t) • mean (w j) - t • mean (w l)) (by
        rw [show ((0 : Fin k → ℝ), Simplex5.vertex i - (1 - t) • Simplex5.vertex j -
          t • Simplex5.vertex l) = (0, Simplex5.vertex i) - (1 - t) • (0, Simplex5.vertex j) -
            t • (0, Simplex5.vertex l) by simp]
        simp only [map_sub, map_smul, lift]
        module)
    have flat : u ⬝ᵥ (Simplex5.vertex i - (1 - t) • Simplex5.vertex j -
        t • Simplex5.vertex l).ofLp = 0 := by
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      unfold height at h
      linarith
    rwa [flat, zero_pow two_ne_zero, sub_zero] at a

end SimplexN
