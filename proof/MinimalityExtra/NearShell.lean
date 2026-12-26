module

public import MinimalityExtra
public import MinimalityExtra.SymmetryDistance
public import MinimalityExtra.RobustCriterion
public import MinimalityExtra.SymmetryLimit
import MinimalityExtra.CayleyNear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A robust Nopert from a far part and a near part

A proof that a solid is a robust Nopert has three parts. The far part shows that shadows fit into shadows only if the two copies have nearly
the same orientation (`FitsOnlyWithin`). The near part shows that then they have the same orientation. The solid is also rigid to first order
at every view. `robust_of_far_near` puts them together.

A far part may end in the Cayley vector of the relative rotation (`FitsOnlyWithin.of_cayley`), or in a pose near a linear symmetry of the
solid (`FitsOnlyWithin.of_nearTrivial`). For the second form the solid must have no symmetry; `linearSymmetry_eq_one` proves this if three
independent vertices have lengths that no other vertex has.
-/

@[expose] public section

namespace MinimalityExtra
open Matrix Noperts
open scoped RealInnerProductSpace

/-- Shadows of `v` fit into shadows, even with contact, only if the relative rotation `Roᵀ Ri` has a Cayley vector of length at most `1 / R`.
The length is the tangent of half the angle `θ`, and the trace is `1 + 2 cos θ`. -/
def FitsOnlyWithin {n : ℕ} (v : Fin n → ℝ³) (R : ℕ) : Prop :=
  ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o, ShadowFits v Ri o Ro →
    (3 * (R : ℝ) ^ 2 - 1) / ((R : ℝ) ^ 2 + 1) ≤ (Roᵀ * Ri).trace

variable {n : ℕ} {v : Fin n → ℝ³}

/-- A smaller ball is a stronger statement. -/
theorem FitsOnlyWithin.mono {R R' : ℕ} (h : FitsOnlyWithin v R') (hR : R ≤ R') : FitsOnlyWithin v R := by
  intro Ri hRi Ro hRo o hf
  refine le_trans ?_ (h Ri hRi Ro hRo o hf)
  have : (R : ℝ) ^ 2 ≤ (R' : ℝ) ^ 2 := by gcongr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The size of the solid does not matter. -/
theorem FitsOnlyWithin.of_smul {R : ℕ} {c : ℝ} (h : FitsOnlyWithin (fun i => c • v i) R) : FitsOnlyWithin v R := by
  intro Ri hRi Ro hRo o hf
  refine h Ri hRi Ro hRo (c • o) fun i => ?_
  have p : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ³), proj_xy (M.toEuclideanLin (c • x)) = c • proj_xy (M.toEuclideanLin x) := by
    intro M x
    rw [map_smul]
    ext j
    fin_cases j <;> simp [proj_xy]
  have e : (Set.range fun j => proj_xy (Ro.toEuclideanLin (c • v j))) =
      LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin 2)) c '' Set.range fun j => proj_xy (Ro.toEuclideanLin (v j)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun j => p Ro (v j))
  rw [e, ← LinearMap.image_convexHull, p, ← smul_add]
  exact ⟨_, hf i, rfl⟩

theorem FitsOnlyWithin.of_cayley {R : ℕ}
    (h : ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o, ShadowFits v Ri o Ro →
      ∃ x y z : ℝ, Ri = Ro * cayleyMatrix x y z ∧ (R : ℝ) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ 1) : FitsOnlyWithin v R := by
  intro Ri hRi Ro hRo o hf
  obtain ⟨x, y, z, e, hx⟩ := h Ri hRi Ro hRo o hf
  rw [e, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hRo.1, Matrix.one_mul, trace_cayleyMatrix]
  have hd := cayleyDenom_pos x y z
  rw [div_le_div_iff₀ (by positivity) hd]
  unfold cayleyDenom
  nlinarith

/-- A rotation that moves unit vectors by at most `√κ` has a trace of at least `3 - κ`. -/
theorem trace_ge_of_sqNormLe {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ specialOrthogonalGroup (Fin 3) ℝ) {κ : ℝ} (h : SqNormLe κ (A - 1)) :
    3 - κ ≤ A.trace := by
  obtain ⟨e, he, hAe⟩ := exists_mulVec_eq_zero_iff.mpr (SymLim.rot_det_sub_one hA)
  have hAe : A *ᵥ e = e := by rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hAe
  -- a vector and its image
  have key : ∀ w : Fin 3 → ℝ, (2 - κ) * (w ⬝ᵥ w) ≤ 2 * (w ⬝ᵥ (A *ᵥ w)) := by
    intro w
    have h1 := h w
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_mulVec_orthogonal hA.1,
      dotProduct_comm (A *ᵥ w) w] at h1
    linarith
  -- three vectors orthogonal to the axis
  have k1 := key ![0, e 2, -e 1]
  have k2 := key ![-e 2, 0, e 0]
  have k3 := key ![e 1, -e 0, 0]
  have e0 := congrFun hAe 0
  have e1 := congrFun hAe 1
  have e2 := congrFun hAe 2
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val] at k1 k2 k3 e0 e1 e2
  have hpos : 0 < e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 := by
    rcases (by positivity : 0 ≤ e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2).eq_or_lt with h0 | h0
    · refine absurd ?_ he
      ext i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2)]
    · exact h0
  refine le_of_mul_le_mul_left ?_ hpos
  rw [Matrix.trace_fin_three]
  linear_combination (k1 + k2 + k3) / 2 - e 0 * e0 - e 1 * e1 - e 2 * e2

/-- The far part in the form that is natural for solids with symmetries. -/
theorem FitsOnlyWithin.of_nearTrivial {R : ℕ} {κ : ℝ} (hκ : κ * ((R : ℝ) ^ 2 + 1) ≤ 4)
    (hsym : ∀ g, IsLinearSymmetry (Set.range v) g → g = 1)
    (h : ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o, ShadowFits v Ri o Ro →
      NearTrivial (Set.range v) κ Ri Ro) : FitsOnlyWithin v R := by
  intro Ri hRi Ro hRo o hf
  obtain ⟨g, hg, hn⟩ := h Ri hRi Ro hRo o hf
  rw [hsym g hg, det_one, screenSign_one, Matrix.one_mul, Matrix.mul_one] at hn
  have hO := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hRo.1
  have hT : Roᵀ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
    refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by simpa using hO), ?_⟩
    rw [det_transpose, (mem_specialOrthogonalGroup_iff.mp hRo).2]
  have hn' := hn.mul_mul hT.1 (one_mem _)
  rw [Matrix.mul_one, Matrix.mul_sub, show Roᵀ * Ro = 1 from hO] at hn'
  refine le_trans ?_ (trace_ge_of_sqNormLe (mul_mem hT hRi) hn')
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- If three independent points of `V` have lengths that no other point of `V` has, then `1` is the only linear symmetry of `V`. -/
theorem linearSymmetry_eq_one {V : Set ℝ³} {p : Fin 3 → ℝ³} (hp : ∀ k, p k ∈ V)
    (hu : ∀ k, ∀ q ∈ V, ⟪q, q⟫ = ⟪p k, p k⟫ → q = p k) (hd : (Matrix.of fun k j => p k j).det ≠ 0) (g : Matrix (Fin 3) (Fin 3) ℝ)
    (hg : IsLinearSymmetry V g) : g = 1 := by
  have fix : ∀ k, g *ᵥ (p k).ofLp = (p k).ofLp := by
    intro k
    have h1 := hu k _ (hg.2 (hp k)) (by
      have := dotProduct_mulVec_orthogonal hg.1 (p k).ofLp
      simpa [-inner_self_eq_norm_sq_to_K, PiLp.inner_apply, dotProduct, toLpLin_apply] using this)
    simpa [toLpLin_apply] using congrArg (fun x : ℝ³ => x.ofLp) h1
  have h2 : (Matrix.of fun k j => p k j) * gᵀ = Matrix.of fun k j => p k j := by
    ext k j
    have := congrFun (fix k) j
    simp only [mulVec, dotProduct] at this
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h3 : gᵀ = 1 := by
    have hU := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
    exact hU.mul_left_cancel (by rw [h2, Matrix.mul_one])
  simpa using congrArg Matrix.transpose h3

/-- **A robust Nopert from its parts.** -/
theorem robust_of_far_near {R : ℕ} (hr : RigidToFirstOrder v) (far : FitsOnlyWithin v R)
    (near : ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o,
      (3 * (R : ℝ) ^ 2 - 1) / ((R : ℝ) ^ 2 + 1) ≤ (Roᵀ * Ri).trace → ShadowFits v Ri o Ro → Ri = Ro) :
    ¬ IsRupert (Finset.univ.image v) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w) := by
  obtain ⟨ε, hε, h⟩ := rigidNopertIsRobust n v hr fun Ri hRi Ro hRo o hf => near Ri hRi Ro hRo o (far Ri hRi Ro hRo o hf) hf
  exact ⟨h v fun i => by simpa using hε, ε, hε, h⟩

end MinimalityExtra
