module

public import MinimalityExtra.SingularLimits
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Critical pairs (see `SingularFlexStatements.lean`) -/

@[expose] public section

open Filter Topology Minimality
open scoped RealInnerProductSpace Matrix

namespace Robust

open MinimalityExtra hiding cross

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

variable {n : ℕ}

/-! ## Rigid motions of a part of the points -/

/-- A sequence in a finite type is constant along a subsequence. -/
theorem exists_const_subseq {κ : Type*} [Finite κ] (f : ℕ → κ) : ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, f (φ k) = a := by
  obtain ⟨a, ha⟩ : ∃ a, ∃ᶠ k in atTop, f k = a := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ᶠ k in atTop, ∀ a, f k ≠ a := eventually_all.2 fun a => by simpa [Filter.Frequently] using hcon a
    obtain ⟨k, hk⟩ := h1.exists
    exact hk _ rfl
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop ha
  exact ⟨a, φ, hφ, h⟩

/-- Two families with the same inner products differ by an orthogonal matrix. -/
theorem exists_orthogonal_of_inner {u v : Fin n → ℝ³} (h : ∀ i j, ⟪u i, u j⟫ = ⟪v i, v j⟫) :
    ∃ M ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ i, M.toEuclideanLin (u i) = v i := by
  let U := Fintype.linearCombination ℝ u
  let V := Fintype.linearCombination ℝ v
  have hn : ∀ c, ‖V c‖ = ‖U c‖ := by
    intro c
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [U, V, Fintype.linearCombination_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h]
  obtain ⟨T, hT⟩ := U.rangeRestrict.exists_rightInverse_of_surjective U.range_rangeRestrict
  have hT : ∀ x, U (T x) = x := fun x => congrArg Subtype.val (LinearMap.congr_fun hT x)
  let L : LinearMap.range U →ₗᵢ[ℝ] ℝ³ := ⟨V ∘ₗ T, fun x => by rw [LinearMap.comp_apply, hn, hT]; rfl⟩
  let L' := L.extend
  obtain ⟨M, hM, hML⟩ := SingularNoperts.exists_orthogonal_matrix
    (LinearIsometryEquiv.ofSurjective L' (LinearMap.surjective_of_injective (f := L'.toLinearMap) L'.injective))
  refine ⟨M, hM, fun i => ?_⟩
  have hU : U (Pi.single i 1) = u i := by simp [U, Fintype.linearCombination_apply_single]
  have hV : V (Pi.single i 1) = v i := by simp [V, Fintype.linearCombination_apply_single]
  have h1 : L' (U (Pi.single i 1)) = V (T ⟨U (Pi.single i 1), LinearMap.mem_range_self _ _⟩) :=
    L.extend_apply ⟨U (Pi.single i 1), LinearMap.mem_range_self _ _⟩
  rw [hML]
  change L' (u i) = v i
  rw [← hU, h1, ← hV, ← sub_eq_zero, ← map_sub, ← norm_eq_zero, hn, map_sub, hT, sub_self, norm_zero]

theorem isCompact_O3 : IsCompact (Matrix.orthogonalGroup (Fin 3) ℝ : Set M₃) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : (Matrix.orthogonalGroup (Fin 3) ℝ : Set M₃) = {M | Mᵀ * M = 1} := by
      ext M
      simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Matrix.mem_orthogonalGroup_iff']
    rw [this]
    exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : M₃)) (r := 1)).subset fun M hM => ?_
    rw [mem_closedBall_zero_iff]
    exact entrywise_sup_norm_bound_of_unitary hM

theorem tendsto_tel {M : ℕ → M₃} {M₀ : M₃} (h : Tendsto M atTop (𝓝 M₀)) {x : ℕ → ℝ³} {x₀ : ℝ³}
    (hx : Tendsto x atTop (𝓝 x₀)) : Tendsto (fun k => (M k).toEuclideanLin (x k)) atTop (𝓝 (M₀.toEuclideanLin x₀)) := by
  have e : ∀ (E : M₃) (x : ℝ³), E.toEuclideanLin x =
      (!₂[E 0 0 * x 0 + E 0 1 * x 1 + E 0 2 * x 2, E 1 0 * x 0 + E 1 1 * x 1 + E 1 2 * x 2,
        E 2 0 * x 0 + E 2 1 * x 1 + E 2 2 * x 2] : ℝ³) := by
    intro E x; ext i; rw [tel_apply]; fin_cases i <;> simp
  have c : Continuous fun p : M₃ × ℝ³ => p.1.toEuclideanLin p.2 := by
    have h : ∀ i j, Continuous fun p : M₃ × ℝ³ => p.1 i j := fun i j => continuous_fst.matrix_elem i j
    simp only [e]
    fun_prop
  have c' : Tendsto (fun p : M₃ × ℝ³ => p.1.toEuclideanLin p.2) (𝓝 (M₀, x₀)) (𝓝 (M₀.toEuclideanLin x₀)) := c.tendsto (M₀, x₀)
  exact Tendsto.comp (g := fun p : M₃ × ℝ³ => p.1.toEuclideanLin p.2) (f := fun a => (M a, x a)) c' (h.prodMk_nhds hx)

/-- If the distances between the points in `C` are kept, these points are moved by small rigid motions. -/
theorem exists_motions {v : Fin n → ℝ³} {w : ℕ → Fin n → ℝ³} (lw : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (v i)))
    (C : Set (Fin n)) (hC : ∀ k, ∀ i ∈ C, ∀ j ∈ C, dist (w k i) (w k j) = dist (v i) (v j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (O : ℕ → M₃) (b : ℕ → ℝ³), (∀ k, O k ∈ SO3) ∧ Tendsto O atTop (𝓝 1) ∧
      Tendsto b atTop (𝓝 0) ∧ ∀ k, ∀ i ∈ C, w (φ k) i = (O k).toEuclideanLin (v i) + b k := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · exact ⟨id, strictMono_id, fun _ => 1, fun _ => 0, fun _ => one_mem _, tendsto_const_nhds, tendsto_const_nhds,
      fun k i hi => absurd hi (Set.notMem_empty i)⟩
  have h1 : ∀ k, ∃ M ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ i ∈ C, M.toEuclideanLin (v i - v i₀) = w k i - w k i₀ := by
    intro k
    obtain ⟨M, hM, h⟩ := exists_orthogonal_of_inner (u := fun i => if i ∈ C then v i - v i₀ else 0)
      (v := fun i => if i ∈ C then w k i - w k i₀ else 0) fun i j => by
        by_cases hi : i ∈ C
        · by_cases hj : j ∈ C
          · simp only [hi, hj, ite_true]
            rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
              real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two, sub_sub_sub_cancel_right,
              sub_sub_sub_cancel_right]
            simp only [← dist_eq_norm]
            rw [hC k i hi j hj, hC k i hi i₀ hi₀, hC k j hj i₀ hi₀]
          · simp [hj]
        · simp [hi]
    refine ⟨M, hM, fun i hi => ?_⟩
    have := h i
    simpa only [hi, ite_true] using this
  choose M hM hMC using h1
  obtain ⟨M₀, hM₀, φ, hφ, lM⟩ := isCompact_O3.tendsto_subseq hM
  have h2 : ∀ i ∈ C, M₀.toEuclideanLin (v i - v i₀) = v i - v i₀ := fun i hi =>
    tendsto_nhds_unique (tendsto_tel lM tendsto_const_nhds)
      ((((lw i).comp hφ.tendsto_atTop).sub ((lw i₀).comp hφ.tendsto_atTop)).congr fun k => (hMC _ i hi).symm)
  have o1 : M₀ᵀ * M₀ = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hM₀
  have o2 : M₀ * M₀ᵀ = 1 := mul_eq_one_comm.mp o1
  have h3 : ∀ i ∈ C, M₀ᵀ.toEuclideanLin (v i - v i₀) = v i - v i₀ := fun i hi => by
    conv_lhs => rw [← h2 i hi]
    rw [← MinimalityExtra.tel_mul, o1]; simp
  have lO : Tendsto (fun k => M (φ k) * M₀ᵀ) atTop (𝓝 1) := by
    have := lM.mul (tendsto_const_nhds (x := M₀ᵀ))
    rwa [o2] at this
  have hOo : ∀ k, M (φ k) * M₀ᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := fun k => by
    refine mul_mem (hM _) ((Matrix.mem_orthogonalGroup_iff _ _).2 ?_)
    simpa [Matrix.star_eq_conjTranspose] using o1
  have hdet : ∀ᶠ k in atTop, 0 < (M (φ k) * M₀ᵀ).det := by
    have l : Tendsto (fun k => (M (φ k) * M₀ᵀ).det) atTop (𝓝 (1 : M₃).det) :=
      ((Continuous.matrix_det continuous_id).tendsto (1 : M₃)).comp lO
    rw [Matrix.det_one] at l
    exact l.eventually (lt_mem_nhds one_pos)
  obtain ⟨ψ, hψ, hdet⟩ := extraction_of_eventually_atTop hdet
  refine ⟨φ ∘ ψ, hφ.comp hψ, fun k => M (φ (ψ k)) * M₀ᵀ,
    fun k => w (φ (ψ k)) i₀ - (M (φ (ψ k)) * M₀ᵀ).toEuclideanLin (v i₀), fun k => ?_, lO.comp hψ.tendsto_atTop, ?_,
    fun k i hi => ?_⟩
  · refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨hOo _, ?_⟩
    have h4 : (M (φ (ψ k)) * M₀ᵀ).det * (M (φ (ψ k)) * M₀ᵀ).det = 1 := by
      have := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).1 (hOo (ψ k)))
      rwa [Matrix.det_one, Matrix.det_mul, Matrix.det_transpose] at this
    nlinarith only [h4, hdet k]
  · have l := ((lw i₀).comp (hφ.comp hψ).tendsto_atTop).sub
      (tendsto_tel (lO.comp hψ.tendsto_atTop) (tendsto_const_nhds (x := v i₀)))
    simpa using l
  · have h4 : (M (φ (ψ k)) * M₀ᵀ).toEuclideanLin (v i - v i₀) = w (φ (ψ k)) i - w (φ (ψ k)) i₀ := by
      rw [MinimalityExtra.tel_mul, h3 i hi, hMC _ i hi]
    rw [map_sub] at h4
    simp only [Function.comp_apply]
    rw [← add_sub_assoc, add_comm, add_sub_assoc, h4]
    abel

theorem sh_mul (A B : M₃) (x : ℝ³) : sh (A * B) x = sh A (B.toEuclideanLin x) := by
  rw [sh, MinimalityExtra.tel_mul, sh]

/-- Passages of `w k` give a passage of `v`, if the points that matter at the contacts of the limit pose are moved by small
rigid motions, one for the inner copy and one for the outer copy. -/
theorem exists_pass_of_motions [Nonempty (Fin n)] {v : Fin n → ℝ³} {w : ℕ → Fin n → ℝ³} {Ri Ro P Q : ℕ → M₃}
    {o : ℕ → ℝ²} {a b : ℕ → ℝ³} {A R : M₃} {o₀ : ℝ²} (lw : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (v i)))
    (lA : Tendsto Ri atTop (𝓝 A)) (lR : Tendsto Ro atTop (𝓝 R)) (lo : Tendsto o atTop (𝓝 o₀))
    (hfit : ShadowFits v A o₀ R) (hp : ∀ k, Pass (w k) (Ri k) (o k) (Ro k))
    (lP : Tendsto P atTop (𝓝 1)) (lQ : Tendsto Q atTop (𝓝 1)) (la : Tendsto a atTop (𝓝 0)) (lb : Tendsto b atTop (𝓝 0))
    (hP : ∀ k i, IsOnContact v A o₀ R A i → w k i = (P k).toEuclideanLin (v i) + a k)
    (hQ : ∀ k i, IsOnContact v A o₀ R R i → w k i = (Q k).toEuclideanLin (v i) + b k) :
    ∃ k, Pass v (Ri k * P k) (o k + sh (Ri k) (a k) - sh (Ro k) (b k)) (Ro k * Q k) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k, ∃ m : ℝ², m ≠ 0 ∧ ∃ i, ∀ j, ⟪m, sh (Ro k * Q k) (v j)⟫ ≤
      ⟪m, o k + sh (Ri k) (a k) - sh (Ro k) (b k) + sh (Ri k * P k) (v i)⟫ := by
    intro k
    have := hcon k
    unfold Pass at this
    push Not at this
    obtain ⟨m, hm, i, h⟩ := this
    exact ⟨m, hm, i, h⟩
  choose m hm i hi using key
  choose j hj using fun k => hp k (m k) (hm k) (i k)
  obtain ⟨⟨i₀, j₀⟩, φ, hφ, hij⟩ := exists_const_subseq fun k => (i k, j k)
  have hi0 : ∀ k, i (φ k) = i₀ := fun k => congrArg Prod.fst (hij k)
  have hj0 : ∀ k, j (φ k) = j₀ := fun k => congrArg Prod.snd (hij k)
  obtain ⟨m₀, hm₀, ψ, hψ, lm⟩ := (isCompact_sphere (0 : ℝ²) 1).tendsto_subseq (x := fun k => ‖m (φ k)‖⁻¹ • m (φ k))
    fun k => by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 (hm _)).ne']
  have hm0 : m₀ ≠ 0 := by rintro rfl; simp at hm₀
  have lχ : Tendsto (fun k => φ (ψ k)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have l1 : ∀ x, Tendsto (fun k => sh (Ri (φ (ψ k)) * P (φ (ψ k))) x) atTop (𝓝 (sh A x)) := fun x => by
    have := (lA.comp lχ).mul (lP.comp lχ)
    rw [mul_one] at this
    exact tendsto_sh this tendsto_const_nhds
  have l2 : ∀ x, Tendsto (fun k => sh (Ro (φ (ψ k)) * Q (φ (ψ k))) x) atTop (𝓝 (sh R x)) := fun x => by
    have := (lR.comp lχ).mul (lQ.comp lχ)
    rw [mul_one] at this
    exact tendsto_sh this tendsto_const_nhds
  have s0 : ∀ M : M₃, sh M 0 = 0 := fun M => by ext k; fin_cases k <;> simp [sh_eq]
  have l3 : Tendsto (fun k => o (φ (ψ k)) + sh (Ri (φ (ψ k))) (a (φ (ψ k))) - sh (Ro (φ (ψ k))) (b (φ (ψ k)))) atTop
      (𝓝 o₀) := by
    have := ((lo.comp lχ).add (tendsto_sh (lA.comp lχ) (la.comp lχ))).sub (tendsto_sh (lR.comp lχ) (lb.comp lχ))
    simpa [s0] using this
  have scale : ∀ k (x y : ℝ²), ⟪m (φ k), x⟫ ≤ ⟪m (φ k), y⟫ → ⟪‖m (φ k)‖⁻¹ • m (φ k), x⟫ ≤ ⟪‖m (φ k)‖⁻¹ • m (φ k), y⟫ := by
    intro k x y h
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have c1 : ∀ j', ⟪m₀, sh R (v j')⟫ ≤ ⟪m₀, o₀ + sh A (v i₀)⟫ := fun j' =>
    le_of_tendsto_of_tendsto' (lm.inner (l2 (v j'))) (lm.inner (l3.add (l1 (v i₀)))) fun k => by
      have := scale (ψ k) _ _ (hi (φ (ψ k)) j')
      rwa [hi0] at this
  have c2 : ⟪m₀, o₀ + sh A (v i₀)⟫ ≤ ⟪m₀, sh R (v j₀)⟫ :=
    le_of_tendsto_of_tendsto' (lm.inner ((lo.comp lχ).add (tendsto_sh (lA.comp lχ) ((lw i₀).comp lχ))))
      (lm.inner (tendsto_sh (lR.comp lχ) ((lw j₀).comp lχ))) fun k => by
      have := scale (ψ k) _ _ (hj (φ (ψ k))).le
      rwa [hi0, hj0] at this
  have hc : IsContactDirection v A o₀ R m₀ := ⟨hm0, i₀, c1⟩
  have hiC : IsOnContact v A o₀ R A i₀ := ⟨m₀, hc, fun i' => by
    obtain ⟨j', hj'⟩ := exists_le_of_fits hfit m₀ i'
    have := hj'.trans (c1 j')
    rw [inner_add_right, inner_add_right] at this
    exact le_of_add_le_add_left this⟩
  have hjC : IsOnContact v A o₀ R R j₀ := ⟨m₀, hc, fun j' => (c1 j').trans c2⟩
  have h1 := hi (φ 0) j₀
  have h2 := hj (φ 0)
  rw [hi0] at h1 h2
  rw [hj0, hP _ _ hiC, hQ _ _ hjC, sh_add_right, sh_add_right, ← sh_mul, ← sh_mul] at h2
  simp only [inner_add_right, inner_sub_right] at h1 h2
  linarith

/-! ## The theorems -/

/-- A solid is rigid to first order exactly if it has no free motion. -/
theorem rigidToFirstOrder_iff {v : Fin n → ℝ³} : RigidToFirstOrder v ↔ ∀ u ω τ, ¬ IsFreeMotion v u ω τ := by
  constructor
  · rintro h u ω τ ⟨hu, hω, hm⟩
    obtain ⟨m, hmu, H⟩ := h u ω τ hu hω
    obtain ⟨i, hi, hle⟩ := hm m hmu
    exact absurd (H i hi) (not_lt.2 hle)
  · intro h u ω τ hu hω
    by_contra hcon
    push Not at hcon
    exact h u ω τ ⟨hu, hω, hcon⟩

/-- A solid with the hypotheses of `RigidNopertIsRobust` has no critical pairs. So it satisfies the hypotheses of all
theorems here (with `S = ∅` in `SeparatedNopertIsNotIsolated`), and these are not contradictory. -/
theorem not_isCriticalPair_of_rigid {v : Fin n → ℝ³} (h : RigidToFirstOrder v)
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o, ShadowFits v Ri o Ro → Ri = Ro) (i j : Fin n) : ¬ IsCriticalPair v i j := by
  rintro (⟨u, ω, τ, hf, -⟩ | ⟨Ri, hRi, Ro, hRo, o, ho, hne, -⟩)
  · exact rigidToFirstOrder_iff.1 h u ω τ hf
  · exact hne (hfit Ri hRi Ro hRo o ho)

theorem criticalPair_symm {v : Fin n → ℝ³} {i j : Fin n} (h : IsCriticalPair v i j) : IsCriticalPair v j i := by
  rcases h with ⟨u, ω, τ, h, hi, hj⟩ | ⟨Ri, hRi, Ro, hRo, o, h, hne, h1 | h1⟩
  · exact Or.inl ⟨u, ω, τ, h, hj, hi⟩
  · exact Or.inr ⟨Ri, hRi, Ro, hRo, o, h, hne, Or.inl h1.symm⟩
  · exact Or.inr ⟨Ri, hRi, Ro, hRo, o, h, hne, Or.inr h1.symm⟩

theorem _root_.MinimalityExtra.criticalLengthsKeepNopert : CriticalLengthsKeepNopert := by
  intro n v hv
  have := nonempty_of_spans hv.interior_nonempty
  by_contra hcon
  obtain ⟨w, Ri, Ro, o, hw, lw, hRi, hRo, hp⟩ := exists_passages hv
    (P := fun w => ∀ i j, IsCriticalPair v i j → dist (w i) (w j) = dist (v i) (v j)) hcon
  obtain ⟨φ, hφ, A, hA, R, hR, o₀, lA, lR, lo, hfit⟩ := exists_limit_pose lw hRi hRo hp
  have lw1 : ∀ i, Tendsto (fun k => w (φ k) i) atTop (𝓝 (v i)) := fun i => (lw i).comp hφ.tendsto_atTop
  -- the points at the contacts form critical pairs
  have hcrit : (∀ i j, IsOnContact v A o₀ R A i → IsOnContact v A o₀ R A j → IsCriticalPair v i j) ∧
      ∀ i j, IsOnContact v A o₀ R R i → IsOnContact v A o₀ R R j → IsCriticalPair v i j := by
    by_cases hAR : A = R
    · subst hAR
      obtain ⟨-, -, -, -, -, ω, τ, -, -, -, -, hfree⟩ :=
        exists_free_motion hA lw1 (fun k => hRi _) (fun k => hRo _) lA lR fun k => hp (φ k)
      have hrim : ∀ i, IsOnContact v A o₀ A A i → IsOnRim v (viewOf A) i := by
        rintro i ⟨m, hm, hi⟩
        exact ⟨_, lift_ne_zero hA hm.1, lift_orthogonal hA m, fun j => by rw [inner_lift, inner_lift]; exact hi j⟩
      exact ⟨fun i j hi hj => Or.inl ⟨_, ω, τ, hfree, hrim i hi, hrim j hj⟩,
        fun i j hi hj => Or.inl ⟨_, ω, τ, hfree, hrim i hi, hrim j hj⟩⟩
    · exact ⟨fun i j hi hj => Or.inr ⟨A, hA, R, hR, o₀, hfit, hAR, Or.inl ⟨hi, hj⟩⟩,
        fun i j hi hj => Or.inr ⟨A, hA, R, hR, o₀, hfit, hAR, Or.inr ⟨hi, hj⟩⟩⟩
  obtain ⟨ψ, hψ, P, a, hPS, lP, la, hPa⟩ := exists_motions lw1 {i | IsOnContact v A o₀ R A i}
    fun k i hi j hj => hw _ i j (hcrit.1 i j hi hj)
  obtain ⟨χ, hχ, Q, b, hQS, lQ, lb, hQb⟩ := exists_motions (fun i => (lw1 i).comp hψ.tendsto_atTop)
    {i | IsOnContact v A o₀ R R i} fun k i hi j hj => hw _ i j (hcrit.2 i j hi hj)
  have t1 := hχ.tendsto_atTop
  have t2 := hψ.tendsto_atTop.comp t1
  obtain ⟨k, hk⟩ := exists_pass_of_motions (w := fun k => w (φ (ψ (χ k)))) (Ri := fun k => Ri (φ (ψ (χ k))))
    (Ro := fun k => Ro (φ (ψ (χ k)))) (o := fun k => o (φ (ψ (χ k)))) (P := fun k => P (χ k)) (a := fun k => a (χ k))
    (fun i => (lw1 i).comp t2) (lA.comp t2) (lR.comp t2) (lo.comp t2) hfit (fun k => hp _) (lP.comp t1) lQ
    (la.comp t1) lb (fun k i hi => hPa (χ k) i hi) (fun k i hi => hQb k i hi)
  exact not_pass_of_nopert hv (mul_mem (hRi _) (hPS _)) (mul_mem (hRo _) (hQS _)) hk

/-- A similarity that keeps one positive distance keeps all distances. -/
theorem dist_eq_of_similar {v w : Fin n → ℝ³} (h : Similar w v) {i j : Fin n} (hij : v i ≠ v j)
    (hd : dist (w i) (w j) = dist (v i) (v j)) (k l : Fin n) : dist (w k) (w l) = dist (v k) (v l) := by
  obtain ⟨r, hr, h⟩ := similar_iff_exists_pos_dist_eq.1 h
  have h1 := h i j
  rw [hd] at h1
  have h2 : 0 < dist (v i) (v j) := dist_pos.2 hij
  have hr1 : r = 1 := by
    have : (r - 1) * dist (v i) (v j) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right h2.ne'
    linarith
  rw [h, hr1, one_mul]

theorem _root_.MinimalityExtra.flexibleNopertIsNotIsolated : FlexibleNopertIsNotIsolated := by
  intro n v H hv
  obtain ⟨ε₁, hε₁, H₁⟩ := criticalLengthsKeepNopert n v hv.1
  obtain ⟨ε₂, hε₂, H₂⟩ := eventually_similar hv.1
  obtain ⟨hs, ε₃, hε₃, H₃⟩ := hv
  obtain ⟨w, hw, hcrit, ⟨i, j, hij, hd⟩, k, l, hkl⟩ := H (min ε₁ (min ε₂ ε₃)) (lt_min hε₁ (lt_min hε₂ hε₃))
  have hwn := H₁ w (fun i => (hw i).trans_le (min_le_left _ _)) hcrit
  obtain ⟨σ, hσ⟩ := H₃ w hwn fun i => (hw i).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  exact hkl (dist_eq_of_similar (H₂ w (fun i => (hw i).trans_le ((min_le_right _ _).trans (min_le_left _ _))) hwn σ hσ)
    hij hd k l)

/-- The points of a solid are not all at two places. -/
theorem not_two_places {v : Fin n → ℝ³} (hv : (interior (convexHull ℝ (Set.range v))).Nonempty) (x y : ℝ³) :
    ∃ i, v i ≠ x ∧ v i ≠ y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, hfx⟩ : ∃ f : ℝ³, f ≠ 0 ∧ ⟪x - y, f⟫ = 0 := by
    by_cases h : x - y = 0
    · exact ⟨!₂[1, 0, 0], fun h => by simpa using congrArg (fun x : ℝ³ => x 0) h, by simp [h]⟩
    · exact exists_orthogonal h
  refine hf (eq_zero_of_inner_const hv (c := ⟪f, x⟫) fun i => ?_)
  by_cases hi : v i = x
  · rw [hi]
  · rw [hcon i hi]
    rw [real_inner_comm, inner_sub_right] at hfx
    linarith

theorem _root_.MinimalityExtra.hiddenVertexCanMove : HiddenVertexCanMove := by
  intro n v h hv hfit hhid
  have hs := spansNopert_of_fits hv hfit
  have hcrit : ∀ i j, IsCriticalPair v i j → i ≠ h ∧ j ≠ h := by
    rintro i j (⟨u, ω, τ, hf, hi, hj⟩ | ⟨Ri, hRi, Ro, hRo, o, ho, hne, -⟩)
    · exact ⟨fun e => hhid u ω τ hf (e ▸ hi), fun e => hhid u ω τ hf (e ▸ hj)⟩
    · exact absurd (hfit Ri hRi Ro hRo o ho) hne
  have hkeep : ∀ x i j, IsCriticalPair v i j →
      dist (Function.update v h x i) (Function.update v h x j) = dist (v i) (v j) := fun x i j hij => by
    rw [Function.update_of_ne (hcrit i j hij).1, Function.update_of_ne (hcrit i j hij).2]
  have hnear : ∀ (x : ℝ³) (ε : ℝ), 0 < ε → dist x (v h) < ε → ∀ i, dist (Function.update v h x i) (v i) < ε := by
    intro x ε hε hx i
    by_cases hi : i = h
    · rw [hi, Function.update_self]; exact hx
    · rw [Function.update_of_ne hi, dist_self]; exact hε
  constructor
  · obtain ⟨ε, hε, H⟩ := criticalLengthsKeepNopert n v hs
    exact ⟨ε, hε, fun x hx => H _ (hnear x ε hε hx) (hkeep x)⟩
  · refine flexibleNopertIsNotIsolated n v fun ε hε => ?_
    obtain ⟨j, hj, -⟩ := not_two_places hv (v h) (v h)
    obtain ⟨l, hl, hlj⟩ := not_two_places hv (v h) (v j)
    have hjh : j ≠ h := fun e => hj (by rw [e])
    have hlh : l ≠ h := fun e => hl (by rw [e])
    have hpos : 0 < ‖v h - v j‖ := norm_pos_iff.2 (sub_ne_zero.2 hj.symm)
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / 2 / ‖v h - v j‖ := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; positivity
    refine ⟨Function.update v h (v h + δ • (v h - v j)), hnear _ ε hε ?_, hkeep _, ⟨l, j, hlj, ?_⟩, h, j, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le, hδ, div_mul_cancel₀ _ hpos.ne']
      linarith
    · rw [Function.update_of_ne hlh, Function.update_of_ne hjh]
    · rw [Function.update_self, Function.update_of_ne hjh, dist_eq_norm, dist_eq_norm]
      have : v h + δ • (v h - v j) - v j = (1 + δ) • (v h - v j) := by module
      rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith

/-! ## Turning one part about a line -/

/-- The rotation about the unit vector `e` with cosine `c` and sine `s`. -/
noncomputable def turn (e : ℝ³) (c s : ℝ) (x : ℝ³) : ℝ³ :=
  c • x + s • MinimalityExtra.cross e x + ((1 - c) * ⟪e, x⟫) • e

theorem turn_apply (e : ℝ³) (c s : ℝ) (x : ℝ³) (i : Fin 3) : turn e c s x i =
    c * x i + s * MinimalityExtra.cross e x i + (1 - c) * (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * e i := by
  simp only [turn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner3]

theorem norm_turn {e : ℝ³} (he : ‖e‖ = 1) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (x : ℝ³) : ‖turn e c s x‖ = ‖x‖ := by
  have he : e 0 * e 0 + e 1 * e 1 + e 2 * e 2 = 1 := by rw [← inner3, real_inner_self_eq_norm_sq, he]; norm_num
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner3, inner3]
  simp only [turn_apply]
  simp [MinimalityExtra.cross]
  obtain ⟨t, ht⟩ : ∃ t, t = e 0 * x 0 + e 1 * x 1 + e 2 * x 2 := ⟨_, rfl⟩
  have lag : (e 1 * x 2 - e 2 * x 1) ^ 2 + (e 2 * x 0 - e 0 * x 2) ^ 2 + (e 0 * x 1 - e 1 * x 0) ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) - t ^ 2 := by
    rw [ht]; linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * he
  rw [← ht]
  linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - t ^ 2) * hcs + s ^ 2 * lag + (1 - c) ^ 2 * t ^ 2 * he
    - 2 * c * (1 - c) * t * ht

theorem turn_sub (e : ℝ³) (c s : ℝ) (x y : ℝ³) : turn e c s x - turn e c s y = turn e c s (x - y) := by
  ext i; simp only [PiLp.sub_apply, turn_apply]
  fin_cases i <;> simp [MinimalityExtra.cross] <;> ring

theorem turn_axis {e : ℝ³} (he : ‖e‖ = 1) (c s : ℝ) {x : ℝ³} (hx : MinimalityExtra.cross e x = 0) : turn e c s x = x := by
  have he : e 0 * e 0 + e 1 * e 1 + e 2 * e 2 = 1 := by rw [← inner3, real_inner_self_eq_norm_sq, he]; norm_num
  have h0 : e 1 * x 2 - e 2 * x 1 = 0 := by simpa [MinimalityExtra.cross] using congrArg (fun x : ℝ³ => x 0) hx
  have h1 : e 2 * x 0 - e 0 * x 2 = 0 := by simpa [MinimalityExtra.cross] using congrArg (fun x : ℝ³ => x 1) hx
  have h2 : e 0 * x 1 - e 1 * x 0 = 0 := by simpa [MinimalityExtra.cross] using congrArg (fun x : ℝ³ => x 2) hx
  ext i; rw [turn_apply, hx]
  fin_cases i <;> simp
  · linear_combination (1 - c) * (x 0 * he + e 1 * h2 - e 2 * h1)
  · linear_combination (1 - c) * (x 1 * he - e 0 * h2 + e 2 * h0)
  · linear_combination (1 - c) * (x 2 * he + e 0 * h1 - e 1 * h0)

/-- Turning `x` but not `y` about the axis changes their distance, for one of the two senses of rotation. -/
theorem exists_turn_changes {e x y : ℝ³} (he : ‖e‖ = 1) (hx : MinimalityExtra.cross e x ≠ 0)
    (hy : MinimalityExtra.cross e y ≠ 0) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) :
    ‖turn e c s x - y‖ ≠ ‖x - y‖ ∨ ‖turn e c (-s) x - y‖ ≠ ‖x - y‖ := by
  by_contra hcon
  push Not at hcon
  have key : ∀ s, c ^ 2 + s ^ 2 = 1 → ‖turn e c s x - y‖ = ‖x - y‖ →
      (c - 1) * (⟪x, y⟫ - ⟪e, x⟫ * ⟪e, y⟫) + s * ⟪MinimalityExtra.cross e x, y⟫ = 0 := by
    intro s hcs h
    have h1 := congrArg (fun a => a ^ 2) h
    simp only [norm_sub_sq_real, norm_turn he hcs] at h1
    have h2 : ⟪turn e c s x, y⟫ = c * ⟪x, y⟫ + s * ⟪MinimalityExtra.cross e x, y⟫ + (1 - c) * ⟪e, x⟫ * ⟪e, y⟫ := by
      simp only [turn, inner_add_left, real_inner_smul_left]
    rw [h2] at h1
    linarith
  have h1 := key s hcs hcon.1
  have h2 := key (-s) (by rw [neg_sq]; exact hcs) hcon.2
  have hc : c - 1 ≠ 0 := fun h => hs (by
    have : c = 1 := by linarith
    rw [this] at hcs
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have p1 : ⟪x, y⟫ - ⟪e, x⟫ * ⟪e, y⟫ = 0 := (mul_eq_zero.1 (by linarith : (c - 1) * _ = 0)).resolve_left hc
  have p2 : ⟪MinimalityExtra.cross e x, y⟫ = 0 := (mul_eq_zero.1 (by linarith : s * _ = 0)).resolve_left hs
  have he : e 0 * e 0 + e 1 * e 1 + e 2 * e 2 = 1 := by rw [← inner3, real_inner_self_eq_norm_sq, he]; norm_num
  -- the parts orthogonal to the axis are then orthogonal and parallel
  have h3 : ⟪MinimalityExtra.cross e x, MinimalityExtra.cross e x⟫ * ⟪MinimalityExtra.cross e y, MinimalityExtra.cross e y⟫ = 0 := by
    have : ⟪MinimalityExtra.cross e x, MinimalityExtra.cross e x⟫ * ⟪MinimalityExtra.cross e y, MinimalityExtra.cross e y⟫ =
        (⟪x, y⟫ - ⟪e, x⟫ * ⟪e, y⟫) ^ 2 + ⟪MinimalityExtra.cross e x, y⟫ ^ 2 := by
      have l1 : ∀ z : ℝ³, ⟪MinimalityExtra.cross e z, MinimalityExtra.cross e z⟫ = ⟪z, z⟫ - ⟪e, z⟫ ^ 2 := by
        intro z; simp only [inner3]; simp [MinimalityExtra.cross]
        linear_combination (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) * he
      rw [l1, l1]
      have g : ⟪MinimalityExtra.cross e x, y⟫ ^ 2 = 1 * (⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ ^ 2) - ⟪e, x⟫ * (⟪e, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ * ⟪e, y⟫)
          + ⟪e, y⟫ * (⟪e, x⟫ * ⟪x, y⟫ - ⟪x, x⟫ * ⟪e, y⟫) := by
        rw [← he]; simp only [inner3]; simp [MinimalityExtra.cross]; ring
      rw [g]; ring
    rw [this, p1, p2]; ring
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact hx (inner_self_eq_zero.1 h4)
  · exact hy (inner_self_eq_zero.1 h4)

theorem cross_smul_left (r : ℝ) (e x : ℝ³) : MinimalityExtra.cross (r • e) x = r • MinimalityExtra.cross e x := by
  ext i; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring

/-- An axis direction that is parallel to neither of two given vectors. -/
theorem exists_axis_not_parallel {x y : ℝ³} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : ℝ³, MinimalityExtra.cross e x ≠ 0 ∧ MinimalityExtra.cross e y ≠ 0 := by
  by_cases h : MinimalityExtra.cross x y = 0
  · obtain ⟨f, hf, hxf⟩ := exists_orthogonal hx
    have hpos : 0 < ⟪x, x⟫ := real_inner_self_pos.2 hx
    have hfpos : 0 < ⟪f, f⟫ := real_inner_self_pos.2 hf
    have h0 : x 1 * y 2 - x 2 * y 1 = 0 := by simpa [MinimalityExtra.cross] using congrArg (fun x : ℝ³ => x 0) h
    have h1 : x 2 * y 0 - x 0 * y 2 = 0 := by simpa [MinimalityExtra.cross] using congrArg (fun x : ℝ³ => x 1) h
    have h2 : x 0 * y 1 - x 1 * y 0 = 0 := by simpa [MinimalityExtra.cross] using congrArg (fun x : ℝ³ => x 2) h
    have hyx : ⟪x, x⟫ • y = ⟪x, y⟫ • x := by
      ext i; simp only [PiLp.smul_apply, smul_eq_mul, inner3]
      fin_cases i <;> simp
      · linear_combination x 2 * h1 - x 1 * h2
      · linear_combination x 0 * h2 - x 2 * h0
      · linear_combination x 1 * h0 - x 0 * h1
    have hfy : ⟪y, f⟫ = 0 := by
      have := congrArg (fun z => ⟪z, f⟫) hyx
      simp only [real_inner_smul_left, hxf, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    have l1 : ∀ z : ℝ³, z ≠ 0 → ⟪z, f⟫ = 0 → MinimalityExtra.cross f z ≠ 0 := by
      intro z hz hzf h
      have : ⟪MinimalityExtra.cross f z, MinimalityExtra.cross f z⟫ = ⟪f, f⟫ * ⟪z, z⟫ - ⟪z, f⟫ ^ 2 := by
        simp only [inner3]; simp [MinimalityExtra.cross]; ring
      rw [h, hzf, inner_zero_left] at this
      linarith only [this, mul_pos hfpos (real_inner_self_pos.2 hz)]
    exact ⟨f, l1 x hx hxf, l1 y hy hfy⟩
  · refine ⟨x + y, fun h1 => h ?_, fun h1 => h ?_⟩
    · have : MinimalityExtra.cross (x + y) x = -MinimalityExtra.cross x y := by
        ext i; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring
      rwa [this, neg_eq_zero] at h1
    · have : MinimalityExtra.cross (x + y) y = MinimalityExtra.cross x y := by
        ext i; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring
      rwa [this] at h1

/-- No vertex lies between two others. -/
theorem not_between {v : Fin n → ℝ³} (hv : ConvexIndependent ℝ v) {a b c : Fin n} (hab : b ≠ a) (hbc : b ≠ c) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : v b = (1 - t) • v a + t • v c) : False := by
  have h2 : v b ∈ convexHull ℝ (v '' {a, c}) := by
    rw [h]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_image_of_mem v (by simp : a ∈ ({a, c} : Set (Fin n))))) (subset_convexHull ℝ _ (Set.mem_image_of_mem v (by simp : c ∈ ({a, c} : Set (Fin n)))))
      (by linarith) h0 (by ring)
  have := hv _ b h2
  simp [hab, hbc] at this

/-- No three vertices lie on a line. -/
theorem cross_ne_zero {v : Fin n → ℝ³} (hv : ConvexIndependent ℝ v) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    MinimalityExtra.cross (v b - v a) (v c - v a) ≠ 0 := by
  intro h
  have hb : v b - v a ≠ 0 := sub_ne_zero.2 fun e => hab (hv.injective e).symm
  obtain ⟨x, hx⟩ : ∃ x, x = v b - v a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = v c - v a := ⟨_, rfl⟩
  rw [← hx, ← hy] at h
  rw [← hx] at hb
  have hpos : 0 < ⟪x, x⟫ := real_inner_self_pos.2 hb
  have h0 : x 1 * y 2 - x 2 * y 1 = 0 := by simpa [MinimalityExtra.cross] using congrArg (fun x : ℝ³ => x 0) h
  have h1 : x 2 * y 0 - x 0 * y 2 = 0 := by simpa [MinimalityExtra.cross] using congrArg (fun x : ℝ³ => x 1) h
  have h2 : x 0 * y 1 - x 1 * y 0 = 0 := by simpa [MinimalityExtra.cross] using congrArg (fun x : ℝ³ => x 2) h
  have hyx : ⟪x, x⟫ • y = ⟪x, y⟫ • x := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, inner3]
    fin_cases i <;> simp
    · linear_combination x 2 * h1 - x 1 * h2
    · linear_combination x 0 * h2 - x 2 * h0
    · linear_combination x 1 * h0 - x 0 * h1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, y = t • x := ⟨⟪x, x⟫⁻¹ * ⟪x, y⟫, by rw [mul_smul, ← hyx, inv_smul_smul₀ hpos.ne']⟩
  have hc : v c = (1 - t) • v a + t • v b := by
    have : v c = y + v a := by rw [hy]; abel
    rw [this, ht, hx]; module
  rcases le_or_gt t 0 with ht0 | ht0
  · -- `a` between `b` and `c`
    have hd : 0 < 1 - t := by linarith
    refine not_between hv (a := b) (b := a) (c := c) hab hac (t := (1 - t)⁻¹) (by positivity) (inv_le_one_of_one_le₀ (by linarith)) ?_
    rw [hc, smul_add, smul_smul, inv_mul_cancel₀ hd.ne', one_smul, smul_smul]
    have : 1 - (1 - t)⁻¹ = -((1 - t)⁻¹ * t) := by field_simp; ring
    rw [this]; module
  · rcases le_or_gt t 1 with ht1 | ht1
    · exact not_between hv hac.symm hbc.symm ht0.le ht1 hc
    · refine not_between hv (a := a) (b := b) (c := c) hab.symm hbc (t := t⁻¹) (by positivity) (inv_le_one_of_one_le₀ ht1.le) ?_
      rw [hc, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
      have : 1 - t⁻¹ = -(t⁻¹ * (1 - t)) := by field_simp; ring
      rw [this]; module

/-- A line through the points `S` that misses `v a` and `v c`. -/
theorem exists_line {v : Fin n → ℝ³} (hv : ConvexIndependent ℝ v) {S : Finset (Fin n)} (hS : S.card ≤ 2) {a c : Fin n}
    (hac : a ≠ c) (ha : a ∉ S) (hc : c ∉ S) : ∃ p e : ℝ³, ‖e‖ = 1 ∧ MinimalityExtra.cross e (v a - p) ≠ 0 ∧
      MinimalityExtra.cross e (v c - p) ≠ 0 ∧ ∀ s ∈ S, MinimalityExtra.cross e (v s - p) = 0 := by
  have hself : ∀ e : ℝ³, MinimalityExtra.cross e 0 = 0 := fun e => by
    ext i; fin_cases i <;> simp [MinimalityExtra.cross]
  suffices h : ∃ p e : ℝ³, MinimalityExtra.cross e (v a - p) ≠ 0 ∧
      MinimalityExtra.cross e (v c - p) ≠ 0 ∧ ∀ s ∈ S, MinimalityExtra.cross e (v s - p) = 0 by
    obtain ⟨p, e, h1, h2, h3⟩ := h
    have he : e ≠ 0 := by
      rintro rfl
      exact h1 (by ext i; fin_cases i <;> simp [MinimalityExtra.cross])
    have hne : ‖e‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 he)
    refine ⟨p, ‖e‖⁻¹ • e, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 he)], ?_, ?_, fun s hs => ?_⟩
    · rw [cross_smul_left]; exact smul_ne_zero hne h1
    · rw [cross_smul_left]; exact smul_ne_zero hne h2
    · rw [cross_smul_left, h3 s hs, smul_zero]
  have hvac : v c - v a ≠ 0 := sub_ne_zero.2 fun e => hac (hv.injective e).symm
  have hcard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcard with h0 | h1 | h2
  · obtain rfl := Finset.card_eq_zero.1 h0
    have e1 : v a - ((2 : ℝ) • v a - v c) = v c - v a := by module
    have e2 : v c - ((2 : ℝ) • v a - v c) = (2 : ℝ) • (v c - v a) := by module
    obtain ⟨e, h1, h2⟩ := exists_axis_not_parallel (x := v a - ((2 : ℝ) • v a - v c)) (y := v c - ((2 : ℝ) • v a - v c))
      (by rw [e1]; exact hvac) (by rw [e2]; exact smul_ne_zero two_ne_zero hvac)
    exact ⟨_, e, h1, h2, by simp⟩
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.1 h1
    simp only [Finset.mem_singleton] at ha hc
    obtain ⟨e, h1, h2⟩ := exists_axis_not_parallel (x := v a - v s) (y := v c - v s) (sub_ne_zero.2 fun e => ha (hv.injective e))
      (sub_ne_zero.2 fun e => hc (hv.injective e))
    exact ⟨v s, e, h1, h2, by simp [hself]⟩
  · obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨v s, v t - v s, cross_ne_zero hv hst (Ne.symm ha.1) (Ne.symm ha.2), cross_ne_zero hv hst (Ne.symm hc.1) (Ne.symm hc.2), ?_⟩
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · rw [sub_self, hself]
    · ext i; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring

theorem _root_.MinimalityExtra.separatedNopertIsNotIsolated : SeparatedNopertIsNotIsolated := by
  intro n v hv S A hS hSA hA hC hsep hiso
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨c, hcS, hcA⟩ := hC
  have haS : a ∉ S := fun h => Finset.disjoint_left.1 hSA h ha
  have hac : a ≠ c := fun h => hcA (h ▸ ha)
  obtain ⟨p, e, he, hea, hec, heS⟩ := exists_line hv hS hac haS hcS
  have hv0 := hiso.1.interior_nonempty
  revert hiso
  refine flexibleNopertIsNotIsolated n v fun ε hε => ?_
  -- turned families
  let W : ℝ → ℝ → Fin n → ℝ³ := fun x s i => if i ∈ A then p + turn e x s (v i - p) else v i
  have hWA : ∀ x s i, i ∈ A → W x s i = p + turn e x s (v i - p) := fun x s i hi => by simp only [W, hi, ite_true]
  have hWn : ∀ x s i, i ∉ A → W x s i = v i := fun x s i hi => by simp only [W, hi, ite_false]
  have hWS : ∀ x s i, i ∈ S → W x s i = p + turn e x s (v i - p) := fun x s i hi => by
    rw [hWn x s i (Finset.disjoint_left.1 hSA hi), turn_axis he x s (heS i hi)]; abel
  have hin : ∀ x s, x ^ 2 + s ^ 2 = 1 → ∀ i j, (i ∈ A ∨ i ∈ S) → (j ∈ A ∨ j ∈ S) → dist (W x s i) (W x s j) = dist (v i) (v j) := by
    intro x s hxs i j hi hj
    have e1 : ∀ i, (i ∈ A ∨ i ∈ S) → W x s i = p + turn e x s (v i - p) := fun i hi => hi.elim (hWA x s i) (hWS x s i)
    rw [e1 i hi, e1 j hj, dist_add_left, dist_eq_norm, turn_sub, norm_turn he hxs, sub_sub_sub_cancel_right, dist_eq_norm]
  have hout : ∀ x s i j, i ∉ A → j ∉ A → dist (W x s i) (W x s j) = dist (v i) (v j) := fun x s i j hi hj => by
    rw [hWn x s i hi, hWn x s j hj]
  have hcrit : ∀ x s, x ^ 2 + s ^ 2 = 1 → ∀ i j, IsCriticalPair v i j → dist (W x s i) (W x s j) = dist (v i) (v j) := by
    intro x s hxs i j hij
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A ∨ j ∈ S
      · exact hin x s hxs i j (Or.inl hi) hj
      · push Not at hj
        exact absurd hij (hsep i hi j hj.2 hj.1)
    · by_cases hj : j ∈ A
      · by_cases hi' : i ∈ S
        · exact hin x s hxs i j (Or.inr hi') (Or.inl hj)
        · exact absurd (criticalPair_symm hij) (hsep j hj i hi' hi)
      · exact hout x s i j hi hj
  have hfix : ∃ i j, v i ≠ v j ∧ ∀ x s, x ^ 2 + s ^ 2 = 1 → dist (W x s i) (W x s j) = dist (v i) (v j) := by
    obtain ⟨i, hia, hic⟩ := not_two_places hv0 (v a) (v c)
    by_cases hi : i ∈ A
    · exact ⟨i, a, hia, fun x s h => hin x s h i a (Or.inl hi) (Or.inl ha)⟩
    · exact ⟨i, c, hic, fun x s _ => hout x s i c hi hcA⟩
  obtain ⟨i₁, j₁, hij₁, hfix⟩ := hfix
  -- a small angle
  have hlim : ∀ᶠ θ : ℝ in 𝓝 0, (∀ i, dist (W (Real.cos θ) (Real.sin θ) i) (v i) < ε) ∧
      ∀ i, dist (W (Real.cos θ) (-Real.sin θ) i) (v i) < ε := by
    have key : ∀ g : ℝ → ℝ, Continuous g → g 0 = 0 → ∀ᶠ θ : ℝ in 𝓝 0, ∀ i, dist (W (Real.cos θ) (g θ) i) (v i) < ε := by
      intro g hg g0
      rw [eventually_all]
      intro i
      have hcont : Continuous fun θ => dist (W (Real.cos θ) (g θ) i) (v i) := by
        by_cases hi : i ∈ A
        · simp only [hWA _ _ i hi, turn]
          have := Real.continuous_cos
          fun_prop
        · simp only [hWn _ _ i hi]; fun_prop
      have h0 : dist (W (Real.cos 0) (g 0) i) (v i) = 0 := by
        rw [g0, Real.cos_zero]
        by_cases hi : i ∈ A
        · rw [hWA _ _ i hi]; simp [turn]
        · rw [hWn _ _ i hi, dist_self]
      have := hcont.tendsto 0
      rw [h0] at this
      exact this.eventually (gt_mem_nhds hε)
    exact (key Real.sin Real.continuous_sin Real.sin_zero).and
      (key (fun θ => -Real.sin θ) Real.continuous_sin.neg (by simp))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hlim
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min (δ / 2) 1 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; exact min_le_right _ _
  have hθδ : θ < δ := by rw [hθ]; exact (min_le_left _ _).trans_lt (by linarith)
  have hnear := hball (y := θ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hθ0]; exact hθδ)
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.two_le_pi])).ne'
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcs' : Real.cos θ ^ 2 + (-Real.sin θ) ^ 2 = 1 := by rw [neg_sq]; exact hcs
  have hd : ∀ x s, dist (W x s a) (W x s c) = ‖turn e x s (v a - p) - (v c - p)‖ := fun x s => by
    rw [hWA x s a ha, hWn x s c hcA, dist_eq_norm]
    congr 1; abel
  have hd0 : dist (v a) (v c) = ‖(v a - p) - (v c - p)‖ := by rw [sub_sub_sub_cancel_right, dist_eq_norm]
  rcases exists_turn_changes he hea hec hcs hsin with h1 | h1
  · exact ⟨W (Real.cos θ) (Real.sin θ), hnear.1, hcrit _ _ hcs, ⟨i₁, j₁, hij₁, hfix _ _ hcs⟩, a, c, by rw [hd, hd0]; exact h1⟩
  · exact ⟨W (Real.cos θ) (-Real.sin θ), hnear.2, hcrit _ _ hcs', ⟨i₁, j₁, hij₁, hfix _ _ hcs'⟩, a, c, by rw [hd, hd0]; exact h1⟩

end Robust
