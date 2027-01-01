module

public import MinimalityExtra.SingularFlexStatements
public import MinimalityExtra.RobustCriterion
public import MinimalityExtra.SingularCurve
public import MinimalityExtra.VertexSplitting
public import MinimalityExtra.PassageSymmetry
public import Mathlib.Analysis.Matrix.Normed

/-! # Limits of passages (see `SingularFlexStatements.lean`) -/

@[expose] public section

open Filter Topology Minimality
open scoped RealInnerProductSpace Matrix

namespace Robust

open MinimalityExtra hiding cross

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

variable {ι : Type*}

/-! ## Passages and Rupert solids -/

/-- A passage in the sense of `Pass` puts each inner point into the interior of the outer shadow. -/
theorem Pass.mem_interior [Finite ι] [Nonempty ι] {w : ι → ℝ³} {Ri Ro : M₃} {o : ℝ²} (h : Pass w Ri o Ro) (i : ι) :
    o + sh Ri (w i) ∈ interior (convexHull ℝ (Set.range fun j => sh Ro (w j))) := by
  by_contra hcon
  have key : ∀ k : ℕ, ∃ z : ℝ², ‖z - (o + sh Ri (w i))‖ < 1 / ((k : ℝ) + 1) ∧
      z ∉ convexHull ℝ (Set.range fun j => sh Ro (w j)) := by
    intro k
    by_contra hk
    push Not at hk
    refine hcon (mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨1 / ((k : ℝ) + 1), by positivity, fun z hz => ?_⟩))
    exact hk z (by rwa [mem_ball_iff_norm] at hz)
  choose z hz hz' using key
  choose m hm using fun k => exists_separating (hz' k)
  have hm0 : ∀ k, m k ≠ 0 := by
    intro k h0
    have := hm k (Classical.arbitrary ι)
    simp [h0] at this
  obtain ⟨m₀, hm₀, φ, hφ, lm⟩ := (isCompact_sphere (0 : ℝ²) 1).tendsto_subseq (x := fun k => ‖m k‖⁻¹ • m k) fun k => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 (hm0 k)).ne']
  have lz : Tendsto z atTop (𝓝 (o + sh Ri (w i))) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hz k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨j, hj⟩ := h m₀ (by rintro rfl; simp at hm₀) i
  refine absurd hj (not_lt.2 ?_)
  refine le_of_tendsto_of_tendsto' (lm.inner (tendsto_const_nhds (x := sh Ro (w j)))) (lm.inner (lz.comp hφ.tendsto_atTop))
    fun k => ?_
  simp only [Function.comp_apply, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (hm _ j).le (by positivity)

/-- A family with a passage is Rupert. -/
theorem isRupert_of_pass [Fintype ι] [Nonempty ι] [DecidableEq ℝ³] {w : ι → ℝ³} {Ri Ro : M₃} {o : ℝ²} (hRi : Ri ∈ SO3)
    (hRo : Ro ∈ SO3) (h : Pass w Ri o Ro) : IsRupert (Finset.univ.image w) := by
  refine ⟨Ri, hRi, o, Ro, hRo, ?_⟩
  have hO : { proj_xy (Ro.toEuclideanLin x) | x ∈ convexHull ℝ ((Finset.univ.image w : Finset ℝ³) : Set ℝ³) } =
      convexHull ℝ (Set.range fun j => sh Ro (w j)) := by
    change RupertStab.gL Ro '' convexHull ℝ ((Finset.univ.image w : Finset ℝ³) : Set ℝ³) = _
    rw [LinearMap.image_convexHull, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    rfl
  intro inner_shadow outer_shadow
  change { o + proj_xy (Ri.toEuclideanLin x) | x ∈ convexHull ℝ ((Finset.univ.image w : Finset ℝ³) : Set ℝ³) } ⊆
    interior { proj_xy (Ro.toEuclideanLin x) | x ∈ convexHull ℝ ((Finset.univ.image w : Finset ℝ³) : Set ℝ³) }
  rw [hO]
  have hc := ((convex_convexHull ℝ (Set.range fun j => sh Ro (w j))).interior.translate_preimage_right
    o).linear_preimage (RupertStab.gL Ri)
  have hsub := convexHull_min (s := ((Finset.univ.image w : Finset ℝ³) : Set ℝ³)) (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact h.mem_interior i) hc
  rintro _ ⟨x, hx, rfl⟩
  exact hsub hx

/-- A fit, direction by direction. -/
theorem exists_le_of_fits {v : ι → ℝ³} {Ri Ro : M₃} {o : ℝ²}
    (h : ∀ i, o + sh Ri (v i) ∈ convexHull ℝ (Set.range fun j => sh Ro (v j))) (m : ℝ²) (i : ι) :
    ∃ j, ⟪m, o + sh Ri (v i)⟫ ≤ ⟪m, sh Ro (v j)⟫ := by
  by_contra hcon
  push Not at hcon
  have := convexHull_min (t := {y : ℝ² | ⟪m, y⟫ < ⟪m, o + sh Ri (v i)⟫}) (by rintro _ ⟨j, rfl⟩; exact hcon j)
    (convex_halfSpace_lt (innerₗ ℝ² m).isLinear _) (h i)
  exact lt_irrefl ⟪m, o + sh Ri (v i)⟫ this

theorem Pass.fits [Finite ι] [Nonempty ι] {w : ι → ℝ³} {Ri Ro : M₃} {o : ℝ²} (h : Pass w Ri o Ro) (i : ι) :
    o + sh Ri (w i) ∈ convexHull ℝ (Set.range fun j => sh Ro (w j)) := interior_subset (h.mem_interior i)

theorem Pass.rotations_ne [Finite ι] [Nonempty ι] {w : ι → ℝ³} {R : M₃} {o : ℝ²} (h : Pass w R o R) : False := by
  obtain ⟨m, hm, hmo⟩ : ∃ m : ℝ², m ≠ 0 ∧ 0 ≤ ⟪m, o⟫ := by
    by_cases ho : o = 0
    · exact ⟨!₂[1, 0], fun h => by simpa using congrArg (fun x : ℝ² => x 0) h, by simp [ho]⟩
    · exact ⟨o, ho, real_inner_self_nonneg⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => ⟪m, sh R (w j)⟫
  obtain ⟨j, hj⟩ := h m hm i
  rw [inner_add_right] at hj
  linarith [hi j]

/-! ## The limit pose -/

theorem exists_limit_pose [Fintype ι] [Nonempty ι] {v : ι → ℝ³} {w : ℕ → ι → ℝ³} {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²}
    (lw : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (v i))) (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3)
    (hp : ∀ k, Pass (w k) (Ri k) (o k) (Ro k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A ∈ SO3, ∃ R ∈ SO3, ∃ o₀ : ℝ², Tendsto (fun k => Ri (φ k)) atTop (𝓝 A) ∧
      Tendsto (fun k => Ro (φ k)) atTop (𝓝 R) ∧ Tendsto (fun k => o (φ k)) atTop (𝓝 o₀) ∧
      ∀ i, o₀ + sh A (v i) ∈ convexHull ℝ (Set.range fun j => sh R (v j)) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ i k, ‖w k i‖ ≤ C := by
    choose C hC using fun i => (lw i).norm.bddAbove_range
    refine ⟨∑ i, |C i|, fun i k => ?_⟩
    have h1 : ‖w k i‖ ≤ C i := hC i ⟨k, rfl⟩
    exact (h1.trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨⟨o₀, A, R⟩, ⟨-, hA, hR⟩, φ, hφ, hlim⟩ :=
    ((isCompact_closedBall (0 : ℝ²) (2 * C)).prod
      (isCompact_SO3.prod isCompact_SO3)).tendsto_subseq (x := fun k => (o k, Ri k, Ro k))
      (fun k => ⟨mem_closedBall_zero_iff.mpr ((hp k).norm_offset_le (hRi k) (hRo k) fun i => hC i k), hRi k, hRo k⟩)
  have lo : Tendsto (fun k => o (φ k)) atTop (𝓝 o₀) := (continuous_fst.tendsto _).comp hlim
  have l2 : Tendsto (fun k => (Ri (φ k), Ro (φ k))) atTop (𝓝 (A, R)) := (continuous_snd.tendsto _).comp hlim
  have lA : Tendsto (fun k => Ri (φ k)) atTop (𝓝 A) := (continuous_fst.tendsto _).comp l2
  have lR : Tendsto (fun k => Ro (φ k)) atTop (𝓝 R) := (continuous_snd.tendsto _).comp l2
  have lw' : ∀ i, Tendsto (fun k => w (φ k) i) atTop (𝓝 (v i)) := fun i => (lw i).comp hφ.tendsto_atTop
  refine ⟨φ, hφ, A, hA, R, hR, o₀, lA, lR, lo, fun i => ?_⟩
  by_contra hi
  obtain ⟨m, hm⟩ := exists_separating hi
  have hm0 : m ≠ 0 := by
    rintro rfl
    simpa using hm (Classical.arbitrary ι)
  have hev : ∀ᶠ k in atTop, ∀ j, ⟪m, sh (Ro (φ k)) (w (φ k) j)⟫ < ⟪m, o (φ k) + sh (Ri (φ k)) (w (φ k) i)⟫ := by
    rw [eventually_all]
    intro j
    exact (tendsto_const_nhds.inner (tendsto_sh lR (lw' j))).eventually_lt
      (tendsto_const_nhds.inner (lo.add (tendsto_sh lA (lw' i)))) (hm j)
  obtain ⟨k, hk⟩ := hev.exists
  obtain ⟨j, hj⟩ := hp (φ k) m hm0 i
  exact lt_asymm hj (hk j)

/-! ## The limit motion at coincident copies -/

/-- The view of the outer copy `R`, in the coordinates of the solid. -/
noncomputable def viewOf (R : M₃) : ℝ³ := Rᵀ.toEuclideanLin !₂[0, 0, 1]

theorem viewOf_ne_zero {R : M₃} (hR : R ∈ SO3) : viewOf R ≠ 0 := by
  intro h0
  have h1 : R.toEuclideanLin (viewOf R) = !₂[0, 0, 1] := by
    rw [viewOf, ← MinimalityExtra.tel_mul, mul_transpose_self_of_mem hR]; simp
  rw [h0, map_zero] at h1
  simpa using congrArg (fun x : ℝ³ => x 2) h1

/-- A screen direction as a direction in space. -/
theorem exists_screen {R : M₃} (hR : R ∈ SO3) {n : ℝ³} (hn : ⟪n, viewOf R⟫ = 0) :
    ∃ m : ℝ², (∀ x, ⟪m, sh R x⟫ = ⟪n, x⟫) ∧ n = Rᵀ.toEuclideanLin !₂[m 0, m 1, 0] := by
  have hn2 : (R.toEuclideanLin n) 2 = 0 := by
    rw [viewOf, inner_transpose, inner3] at hn; simpa using hn
  have back : Rᵀ.toEuclideanLin (R.toEuclideanLin n) = n := by
    rw [← MinimalityExtra.tel_mul, transpose_mul_self_of_mem hR]; simp
  refine ⟨proj_xy (R.toEuclideanLin n), fun x => ?_, ?_⟩
  · rw [sh, inner_proj hn2, ← inner_transpose, ← MinimalityExtra.tel_mul, transpose_mul_self_of_mem hR]; simp
  · conv_lhs => rw [← back]
    congr 1
    ext k; fin_cases k
    · simp [proj_xy]
    · simp [proj_xy]
    · simpa using hn2

theorem inner_lift (R : M₃) (m : ℝ²) (x : ℝ³) : ⟪Rᵀ.toEuclideanLin !₂[m 0, m 1, 0], x⟫ = ⟪m, sh R x⟫ := by
  rw [real_inner_comm, inner_transpose, inner3, sh_eq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [tel_apply]

theorem lift_orthogonal {R : M₃} (hR : R ∈ SO3) (m : ℝ²) : ⟪Rᵀ.toEuclideanLin !₂[m 0, m 1, 0], viewOf R⟫ = 0 := by
  rw [viewOf, inner_transpose, ← MinimalityExtra.tel_mul, mul_transpose_self_of_mem hR, inner3]; simp

theorem lift_ne_zero {R : M₃} (hR : R ∈ SO3) {m : ℝ²} (hm : m ≠ 0) : Rᵀ.toEuclideanLin !₂[m 0, m 1, 0] ≠ (0 : ℝ³) := by
  intro h0
  have h1 : R.toEuclideanLin (Rᵀ.toEuclideanLin !₂[m 0, m 1, 0]) = !₂[m 0, m 1, 0] := by
    rw [← MinimalityExtra.tel_mul, mul_transpose_self_of_mem hR]; simp
  rw [h0, map_zero] at h1
  apply hm
  ext k; fin_cases k
  · simpa using (congrArg (fun x : ℝ³ => x 0) h1).symm
  · simpa using (congrArg (fun x : ℝ³ => x 1) h1).symm

/-- An antisymmetric matrix is a cross product. -/
theorem exists_cross {A : M₃} (h : Aᵀ + A = 0) : ∃ ω : ℝ³, ∀ x, A.toEuclideanLin x = MinimalityExtra.cross ω x := by
  have hanti : ∀ i j, A j i + A i j = 0 := fun i j => by simpa using congrFun (congrFun h i) j
  refine ⟨!₂[A 2 1, A 0 2, A 1 0], fun x => ?_⟩
  ext i
  rw [tel_apply]
  fin_cases i <;> simp [MinimalityExtra.cross]
  · linear_combination ((x 0) / 2) * hanti 0 0 + x 1 * hanti 0 1
  · linear_combination ((x 1) / 2) * hanti 1 1 + x 2 * hanti 1 2
  · linear_combination ((x 2) / 2) * hanti 2 2 + x 0 * hanti 0 2

/-- If the two copies coincide in the limit, the difference of the poses has a limit direction `E₀`, and this gives a free
motion of the limit solid. -/
theorem exists_free_motion {n : ℕ} [Nonempty (Fin n)] {v : Fin n → ℝ³} {w : ℕ → Fin n → ℝ³}
    {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} {R : M₃} (hR : R ∈ SO3) (lw : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (v i)))
    (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3) (lRi : Tendsto Ri atTop (𝓝 R)) (lRo : Tendsto Ro atTop (𝓝 R))
    (hp : ∀ k, Pass (w k) (Ri k) (o k) (Ro k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (s : ℕ → ℝ) (E : ℕ → M₃) (E₀ : M₃) (ω τ : ℝ³), (∀ k, 0 < s k) ∧
      Tendsto E atTop (𝓝 E₀) ∧ (∀ k, Ri (φ k) = Ro (φ k) + s k • E k) ∧
      (∀ x, E₀.toEuclideanLin x = R.toEuclideanLin (MinimalityExtra.cross ω x)) ∧ IsFreeMotion v (viewOf R) ω τ := by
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
    fun k => ?_, hBω, viewOf_ne_zero hR, ?_, fun n hn => ?_⟩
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

/-- A solid with only coincident fits is a nopert. -/
theorem spansNopert_of_fits {n : ℕ} {v : Fin n → ℝ³} (hv : (interior (convexHull ℝ (Set.range v))).Nonempty)
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o, ShadowFits v Ri o Ro → Ri = Ro) : SpansNopert v := by
  refine ⟨(not_coplanar_iff_interior_convexHull_nonempty _).2 (by simpa using hv), fun hR => ?_⟩
  obtain ⟨z, hz⟩ := hv
  obtain ⟨_, i, -⟩ := convexHull_nonempty_iff.mp ⟨z, interior_subset hz⟩
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨Ri, hRi, Ro, hRo, o, hp⟩ := exists_pass_of_isRupert hR
  obtain rfl := hfit Ri hRi Ro hRo o fun i => hp.fits i
  exact hp.rotations_ne

theorem nonempty_of_spans {n : ℕ} {v : Fin n → ℝ³} (hv : (interior (convexHull ℝ (Set.range v))).Nonempty) :
    Nonempty (Fin n) := by
  obtain ⟨z, hz⟩ := hv
  obtain ⟨_, i, -⟩ := convexHull_nonempty_iff.mp ⟨z, interior_subset hz⟩
  exact ⟨i⟩

theorem not_pass_of_nopert {n : ℕ} {v : Fin n → ℝ³} (h : SpansNopert v) {Ri Ro : M₃} {o : ℝ²} (hRi : Ri ∈ SO3)
    (hRo : Ro ∈ SO3) : ¬ Pass v Ri o Ro := fun hp => by
  have := nonempty_of_spans h.interior_nonempty
  exact h.2 (isRupert_of_pass hRi hRo hp)

/-- If near `v` there are solids of a kind `P` that are not noperts, there is a sequence of them with passages. -/
theorem exists_passages {n : ℕ} {v : Fin n → ℝ³} (h : SpansNopert v) {P : (Fin n → ℝ³) → Prop}
    (hc : ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, dist (w i) (v i) < ε) → P w → SpansNopert w) :
    ∃ (w : ℕ → Fin n → ℝ³) (Ri Ro : ℕ → M₃) (o : ℕ → ℝ²), (∀ k, P (w k)) ∧
      (∀ i, Tendsto (fun k => w k i) atTop (𝓝 (v i))) ∧ (∀ k, Ri k ∈ SO3) ∧ (∀ k, Ro k ∈ SO3) ∧
      ∀ k, Pass (w k) (Ri k) (o k) (Ro k) := by
  obtain ⟨r, hr, hint⟩ := VertexSplitting.exists_interior_nonempty h.interior_nonempty
  have key : ∀ k : ℕ, ∃ w : Fin n → ℝ³, (∀ i, dist (w i) (v i) < 1 / ((k : ℝ) + 1)) ∧ P w ∧
      ∃ Ri ∈ SO3, ∃ Ro ∈ SO3, ∃ o, Pass w Ri o Ro := by
    intro k
    by_contra hk
    refine hc ⟨min r (1 / ((k : ℝ) + 1)), lt_min hr (by positivity), fun w hw hP =>
      ⟨(not_coplanar_iff_interior_convexHull_nonempty _).2 (by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
        exact hint w fun i => by rw [← dist_eq_norm]; exact (hw i).trans_le (min_le_left _ _)), fun hR => ?_⟩⟩
    · exact hk ⟨w, fun i => (hw i).trans_le (min_le_right _ _), hP, exists_pass_of_isRupert hR⟩
  choose w hw hP Ri hRi Ro hRo o hp using key
  exact ⟨w, Ri, Ro, o, hP, fun i => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun k => (hw k i).le) tendsto_one_div_add_atTop_nhds_zero_nat), hRi, hRo, hp⟩

/-- Near `v` a family that is similar to `v` in some order of the points is similar to `v` in the given order. -/
theorem eventually_similar {n : ℕ} {v : Fin n → ℝ³} (h : SpansNopert v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, dist (w i) (v i) < ε) → SpansNopert w →
      ∀ σ : Equiv.Perm (Fin n), Similar w (v ∘ σ) → Similar w v := by
  have hK : ((Set.range fun σ : Equiv.Perm (Fin n) => SingularNoperts.shape (v ∘ σ)) \ {SingularNoperts.shape v})ᶜ ∈
      𝓝 (SingularNoperts.shape v) :=
    ((Set.finite_range _).subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 ((SingularNoperts.continuousAt_shape h).eventually hK)
  refine ⟨ε, hε, fun w hw hwn σ hσ => ?_⟩
  have h1 := H ((dist_pi_lt_iff hε).2 hw)
  by_contra hne
  refine h1 ⟨⟨σ, (SingularNoperts.shape_eq_of_similar hσ).symm⟩, fun h2 => hne ?_⟩
  exact SingularNoperts.similar_of_shape_eq (SingularNoperts.total_pos hwn) (SingularNoperts.total_pos h) h2

end Robust
