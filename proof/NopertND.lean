module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix

/-!
# The Rupert property in any dimension: first order suffices

* `IsRupertND`: the Rupert property for the convex hull of a finite set in ℝⁿ.
* `isRupert_of_inward`: if, in some view `R`, an infinitesimal rotation `A`
  and shift `τ` move every vertex strictly into the shadow, then the polytope
  is Rupert. (The analogue of Lemma 1 in `Minimality/FirstOrder.lean`.)
-/

@[expose] public section

namespace NopertND

open scoped Matrix Topology
open Filter

variable {n : ℕ}

local notation "E" k => EuclideanSpace ℝ (Fin k)

/-- Drop the last coordinate, projecting ℝⁿ to ℝⁿ⁻¹. -/
def proj : (E n) →ₗ[ℝ] (E (n - 1)) where
  toFun v := WithLp.toLp 2 fun i => v (i.castLE (Nat.sub_le n 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Rupert property for the convex hull of `V ⊆ ℝⁿ`, whose shadows are in
ℝⁿ⁻¹. For `n = 3` this is the shape of `IsRupert` in `MainTheorem.lean`.
(For `n ≤ 1` the shadows are in ℝ⁰, so the property holds trivially.) -/
def IsRupertND (V : Finset (E n)) : Prop :=
  ∃ inner ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
  ∃ offset : E (n - 1),
  ∃ outer ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
    {x | ∃ p ∈ convexHull ℝ (V : Set (E n)),
        offset + proj (inner.toEuclideanLin p) = x} ⊆
      interior {x | ∃ p ∈ convexHull ℝ (V : Set (E n)),
        proj (outer.toEuclideanLin p) = x}

/-- An N-dimensional nopert (sometimes "nypert" for "not-hyper-rupert"
    when 4+ dimensional) is a convex polytope which is a proper
    N-dimensional solid, and is not N-dimensional Rupert. --/
def IsNopertND (V : Finset (E n)) : Prop :=
   affineSpan ℝ (V : Set (E n)) = ⊤ ∧ ¬IsRupertND V

/-- Points of a convex set moving with a velocity that points strictly inward
at time `0` are in the interior for all small positive times. -/
theorem eventually_mem_interior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set F} (hS : Convex ℝ S) {φ : ℝ → F} {d : F} (h0 : φ 0 ∈ closure S)
    (hderiv : HasDerivAt φ d 0) (hin : ∃ ε > (0 : ℝ), φ 0 + ε • d ∈ interior S) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t ∈ interior S := by
  obtain ⟨ε, hε, hεin⟩ := hin
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hεin
  have hlo := (hasDerivAt_iff_isLittleO.mp hderiv).def (show 0 < r / (2 * ε) by positivity)
  filter_upwards [nhdsWithin_le_nhds hlo, Ioo_mem_nhdsGT hε] with t ht htε
  obtain ⟨ht0, htε⟩ := htε
  simp only [sub_zero, Real.norm_eq_abs, abs_of_pos ht0] at ht
  set e := φ t - φ 0 - t • d with he
  set y := φ 0 + ε • d + (ε / t) • e with hy
  have hyin : y ∈ interior S := hball (by
    rw [Metric.mem_ball, dist_eq_norm, hy, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    calc ε / t * ‖e‖ ≤ ε / t * (r / (2 * ε) * t) := by gcongr
      _ = r / 2 := by field_simp
      _ < r := by linarith)
  have hcomb : (1 - t / ε) • φ 0 + (t / ε) • y = φ t := by
    have h1 : t / ε * (ε / t) = 1 := by field_simp
    rw [hy, he, smul_add, smul_add, smul_smul, smul_smul, h1, div_mul_cancel₀ _ hε.ne', one_smul]
    module
  rw [← hcomb]
  exact hS.combo_closure_interior_mem_interior h0 hyin
    (by rw [sub_nonneg, div_le_one hε]; exact htε.le) (div_pos ht0 hε) (by ring)

/-! ### The Cayley rotation curve in any dimension -/

section Cayley

variable {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)

/-- `(1 - B)⁻¹ (1 + B)`, a rotation when `B` is skew-symmetric. -/
noncomputable def cayley : Matrix (Fin m) (Fin m) ℝ := (1 - B)⁻¹ * (1 + B)

theorem det_one_sub_ne_zero (hB : Bᵀ = -B) : (1 - B).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
  have hskew : x ⬝ᵥ (B *ᵥ x) = -(x ⬝ᵥ (B *ᵥ x)) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB,
      Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  rw [← h0] at hskew
  exact hx (dotProduct_self_eq_zero.mp (by linarith))

theorem one_sub_mul_cayley (hB : Bᵀ = -B) : (1 - B) * cayley B = 1 + B := by
  rw [cayley, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_one_sub_ne_zero B hB)), Matrix.one_mul]

theorem cayley_mem (hB : Bᵀ = -B) : cayley B ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ := by
  have hP : IsUnit (1 - B).det := isUnit_iff_ne_zero.mpr (det_one_sub_ne_zero B hB)
  have hPt : (1 - B)ᵀ = 1 + B := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hB, sub_neg_eq_add]
  have hQt : (1 + B)ᵀ = 1 - B := by
    rw [Matrix.transpose_add, Matrix.transpose_one, hB, ← sub_eq_add_neg]
  have hQ : (1 + B).det = (1 - B).det := by rw [← hPt, Matrix.det_transpose]
  have hQu : IsUnit (1 + B).det := hQ ▸ hP
  have hcomm : (1 + B) * (1 - B) = (1 - B) * (1 + B) := by noncomm_ring
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · rw [cayley,
      Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv, hQt, hPt]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 + B), hcomm, Matrix.mul_assoc (1 - B),
      Matrix.mul_nonsing_inv _ hQu, Matrix.mul_one, Matrix.nonsing_inv_mul _ hP]
  · rw [cayley, Matrix.det_mul, Matrix.det_nonsing_inv, hQ, Ring.inverse_mul_cancel _ hP]

theorem cayley_zero : cayley (0 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  simp [cayley]

end Cayley

/-- The derivative at `0` of the rotating point `cayley ((s/2) A) *ᵥ v`. -/
theorem hasDerivAt_cayley {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ = -A)
    (v : Fin m → ℝ) :
    HasDerivAt (fun s : ℝ => cayley ((s / 2) • A) *ᵥ v) (A *ᵥ v) 0 := by
  have hskew : ∀ s : ℝ, ((s / 2) • A)ᵀ = -((s / 2) • A) := fun s => by
    rw [Matrix.transpose_smul, hA, smul_neg]
  have h0 : cayley (((0 : ℝ) / 2) • A) = 1 := by simp [cayley_zero]
  have hcont : ContinuousAt (fun s : ℝ => cayley ((s / 2) • A) *ᵥ v) 0 := by
    have hB : Continuous fun s : ℝ => (s / 2) • A :=
      (continuous_id.div_const 2).smul continuous_const
    have hinv : ContinuousAt (fun s : ℝ => (1 - (s / 2) • A)⁻¹) 0 := by
      refine ContinuousAt.comp (g := Inv.inv) ?_ (continuous_const.sub hB).continuousAt
      refine continuousAt_matrix_inv _ ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (det_one_sub_ne_zero _ (hskew 0))
    have hmul : ContinuousAt (fun s : ℝ => cayley ((s / 2) • A)) 0 :=
      hinv.mul (continuous_const.add hB).continuousAt
    exact (continuous_id.matrix_mulVec continuous_const).continuousAt.comp hmul
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : ∀ s : ℝ, s ≠ 0 → slope (fun s : ℝ => cayley ((s / 2) • A) *ᵥ v) 0 s =
      A *ᵥ ((1 / 2 : ℝ) • (v + cayley ((s / 2) • A) *ᵥ v)) := by
    intro s hs
    have key := congrArg (· *ᵥ v) (one_sub_mul_cayley _ (hskew s))
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec] at key
    have hdiff : cayley ((s / 2) • A) *ᵥ v - v =
        s • (A *ᵥ ((1 / 2 : ℝ) • (v + cayley ((s / 2) • A) *ᵥ v))) := by
      rw [sub_eq_iff_eq_add] at key
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, smul_smul, sub_eq_iff_eq_add]
      conv_lhs => rw [key]
      module
    simp only [slope_def_module, sub_zero, h0, Matrix.one_mulVec]
    rw [hdiff, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hlim : Tendsto (fun s : ℝ => A *ᵥ ((1 / 2 : ℝ) • (v + cayley ((s / 2) • A) *ᵥ v)))
      (𝓝 0) (𝓝 (A *ᵥ v)) := by
    have hin : Tendsto (fun s : ℝ => (1 / 2 : ℝ) • (v + cayley ((s / 2) • A) *ᵥ v)) (𝓝 0)
        (𝓝 ((1 / 2 : ℝ) • (v + cayley (((0 : ℝ) / 2) • A) *ᵥ v))) :=
      (tendsto_const_nhds.add hcont).const_smul _
    have hc := ((continuous_const (y := A)).matrix_mulVec continuous_id).tendsto _ |>.comp hin
    have hval : A *ᵥ ((1 / 2 : ℝ) • (v + cayley (((0 : ℝ) / 2) • A) *ᵥ v)) = A *ᵥ v := by
      rw [h0, Matrix.one_mulVec]
      congr 1
      module
    exact hval ▸ hc
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hslope s hs).symm

/-! ### The first-order criterion -/

/-- In the view `R`, the infinitesimal rotation `A` and shift `τ` move every
point of `V` strictly into the shadow. -/
def InwardMotion (V : Finset (E n)) (R A : Matrix (Fin n) (Fin n) ℝ)
    (τ : E (n - 1)) : Prop :=
  ∀ v ∈ V, ∃ ε > (0 : ℝ),
    proj (R.toEuclideanLin v) + ε • (τ + proj (A.toEuclideanLin (R.toEuclideanLin v))) ∈
      interior ((fun p => proj (R.toEuclideanLin p)) '' convexHull ℝ (V : Set (E n)))

/-- **First order suffices**, in every dimension. -/
theorem isRupert_of_inward (V : Finset (E n))
    (R A : Matrix (Fin n) (Fin n) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (hA : Aᵀ = -A) (τ : E (n - 1))
    (h : InwardMotion V R A τ) : IsRupertND V := by
  set S := (fun p => proj (R.toEuclideanLin p)) '' convexHull ℝ (V : Set (E n)) with hSdef
  have hS : Convex ℝ S := (convex_convexHull ℝ _).linear_image (proj ∘ₗ R.toEuclideanLin)
  set C : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => cayley ((s / 2) • A) with hC
  have hC0 : C 0 = 1 := by simp [hC, cayley_zero]
  have hmem : ∀ s, C s ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := fun s =>
    cayley_mem _ (by rw [Matrix.transpose_smul, hA, smul_neg])
  have happ : ∀ (s : ℝ) (p : E n),
      (C s * R).toEuclideanLin p = (C s).toEuclideanLin (R.toEuclideanLin p) := fun s p => by
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ v ∈ V,
      s • τ + proj ((C s).toEuclideanLin (R.toEuclideanLin v)) ∈ interior S := by
    rw [eventually_all_finset]
    intro v hv
    have h0 : (0 : ℝ) • τ + proj ((C 0).toEuclideanLin (R.toEuclideanLin v)) =
        proj (R.toEuclideanLin v) := by
      simp [hC0, Matrix.toLpLin_apply]
    refine eventually_mem_interior hS
      (φ := fun s => s • τ + proj ((C s).toEuclideanLin (R.toEuclideanLin v)))
      (d := τ + proj (A.toEuclideanLin (R.toEuclideanLin v))) ?_ ?_ ?_
    · rw [h0]
      exact subset_closure ⟨v, subset_convexHull ℝ _ hv, rfl⟩
    · have hrot : HasDerivAt (fun s => (C s).toEuclideanLin (R.toEuclideanLin v))
          (A.toEuclideanLin (R.toEuclideanLin v)) 0 := by
        have hL := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
          |>.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            (hasDerivAt_cayley A hA (R.toEuclideanLin v).ofLp)
        exact hL
      have hproj := (LinearMap.toContinuousLinearMap (proj (n := n))).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hrot
      have hshift : HasDerivAt (fun s : ℝ => s • τ) τ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const τ
      exact hshift.add hproj
    · simp only [h0]
      exact h v hv
  obtain ⟨s, hs⟩ := hev.exists
  refine ⟨C s * R, mul_mem (hmem s) hR, s • τ, R, hR, ?_⟩
  have houter : {x | ∃ p ∈ convexHull ℝ (V : Set (E n)),
      proj (R.toEuclideanLin p) = x} = S := rfl
  rw [houter]
  rintro x ⟨p, hp, rfl⟩
  let g : (E n) →ᵃ[ℝ] (E (n - 1)) :=
    (AffineEquiv.constVAdd ℝ (E (n - 1)) (s • τ)).toAffineMap.comp
      (proj ∘ₗ (C s * R).toEuclideanLin).toAffineMap
  have hg : ∀ q, g q = s • τ + proj ((C s * R).toEuclideanLin q) := fun q => by
    simp [g, vadd_eq_add]
  have hsub : convexHull ℝ (V : Set (E n)) ⊆ g ⁻¹' interior S := by
    refine convexHull_min (fun v hv => ?_) (hS.interior.affine_preimage g)
    rw [Set.mem_preimage, hg, happ]
    exact hs v hv
  rw [← hg]
  exact hsub hp

end NopertND
