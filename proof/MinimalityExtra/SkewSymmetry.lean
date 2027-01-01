module

public import MinimalityExtra.SkewMirror

/-!
# Solids with a skew symmetry

- `solidWithASkewSymmetryIsRupert`: an affine map of the solid onto itself that changes the squared lengths by a nondegenerate form.
- `tipAndTwoTrianglesWithASkewTurnIsRupert`: the case of a skew third of a turn.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter

namespace MinimalityExtra

/-- A nondegenerate change of the squared lengths has the same strict sign on two perpendicular directions. -/
theorem exists_pair_of_the_same_sign (L : ℝ³ →ₗ[ℝ] ℝ³) (hS : ∀ x : ℝ³, x ≠ 0 → ∃ y : ℝ³, ⟪L x, L y⟫ ≠ ⟪x, y⟫) :
    ∃ (u v : ℝ³) (a b : ℝ), 0 < a * b ∧ ⟪L u, L u⟫ - ⟪u, u⟫ = a ∧ ⟪L v, L v⟫ - ⟪v, v⟫ = b ∧ ⟪L u, L v⟫ - ⟪u, v⟫ = 0 := by
  set A : ℝ³ →ₗ[ℝ] ℝ³ := LinearMap.adjoint L ∘ₗ L - LinearMap.id with hA
  have hS' : ∀ x y : ℝ³, ⟪A x, y⟫ = ⟪L x, L y⟫ - ⟪x, y⟫ := fun x y => by
    rw [hA, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, inner_sub_left, LinearMap.adjoint_inner_left]
  have hsym : A.IsSymmetric := fun x y => by
    rw [hS', real_inner_comm (A y), hS', real_inner_comm (L x), real_inner_comm x]
  have hn : Module.finrank ℝ ℝ³ = 3 := by simp
  set e := hsym.eigenvectorBasis hn with he
  set μ := hsym.eigenvalues hn with hμ
  have hAe : ∀ i, A (e i) = μ i • e i := fun i => hsym.apply_eigenvectorBasis hn i
  have hform : ∀ i j, ⟪L (e i), L (e j)⟫ - ⟪e i, e j⟫ = μ i * ⟪e i, e j⟫ := fun i j => by
    rw [← hS', hAe, real_inner_smul_left]
  have hdiag : ∀ i, ⟪L (e i), L (e i)⟫ - ⟪e i, e i⟫ = μ i := fun i => by
    rw [hform, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
  have hne : ∀ i, μ i ≠ 0 := fun i h0 => by
    obtain ⟨y, hy⟩ := hS (e i) (e.orthonormal.ne_zero i)
    apply hy
    rw [← sub_eq_zero, ← hS', hAe, h0, zero_smul, inner_zero_left]
  have hpair : ∃ i j : Fin 3, i ≠ j ∧ 0 < μ i * μ j := by
    rcases lt_or_gt_of_ne (hne 0) with h0 | h0 <;> rcases lt_or_gt_of_ne (hne 1) with h1 | h1 <;> rcases lt_or_gt_of_ne (hne 2) with h2 | h2
    all_goals first
      | exact ⟨0, 1, by decide, mul_pos_of_neg_of_neg h0 h1⟩
      | exact ⟨0, 1, by decide, mul_pos h0 h1⟩
      | exact ⟨0, 2, by decide, mul_pos_of_neg_of_neg h0 h2⟩
      | exact ⟨0, 2, by decide, mul_pos h0 h2⟩
      | exact ⟨1, 2, by decide, mul_pos_of_neg_of_neg h1 h2⟩
      | exact ⟨1, 2, by decide, mul_pos h1 h2⟩
  obtain ⟨i, j, hij, h⟩ := hpair
  exact ⟨e i, e j, μ i, μ j, h, hdiag i, hdiag j, by rw [hform, e.orthonormal.2 hij, mul_zero]⟩

theorem solidWithASkewSymmetryIsRupert : SolidWithASkewSymmetryIsRupert := by
  intro V T hV hT hS
  obtain ⟨u, v, a, b, hab, hu, hv, huv⟩ := exists_pair_of_the_same_sign T.linear hS
  have hdec : ∀ x, T x = T.linear x + T 0 := fun x => congrFun T.decomp x
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine SkewMirror.isRupert_of_two_vectors hV T (fun y hy => ?_) u v (hu ▸ ha) ?_
    · exact hT ▸ Set.mem_image_of_mem T (subset_convexHull ℝ _ hy)
    · rw [hu, hv, huv]; simpa using mul_pos ha hb
  · have hsurj : Function.Surjective T.linear := by
      intro w
      obtain ⟨z, hz⟩ := hV
      obtain ⟨ε, h1, h2⟩ := (((ContactMirror.tendsto_view z w).eventually (isOpen_interior.mem_nhds hz)).and self_mem_nhdsWithin).exists
      have h2 : 0 < ε := h2
      have hz' := interior_subset hz
      have hw' := interior_subset h1
      rw [← hT] at hz' hw'
      obtain ⟨x₁, _, e1⟩ := hz'
      obtain ⟨x₂, _, e2⟩ := hw'
      refine ⟨ε⁻¹ • (x₂ - x₁), ?_⟩
      have : T.linear (x₂ - x₁) = ε • w := by
        have : T x₂ - T x₁ = ε • w := by rw [e1, e2]; abel
        rw [← this, hdec x₂, hdec x₁, map_sub]; abel
      rw [map_smul, this, inv_smul_smul₀ h2.ne']
    set L := LinearEquiv.ofBijective T.linear ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩ with hL
    have hLa : ∀ x, L x = T.linear x := fun _ => rfl
    set U : ℝ³ →ᵃ[ℝ] ℝ³ := L.symm.toLinearMap.toAffineMap - AffineMap.const ℝ ℝ³ (L.symm (T 0)) with hU
    have hUl : ∀ x, U.linear (T.linear x) = x := fun x => by
      have : U.linear = L.symm.toLinearMap := by rw [hU]; simp
      rw [this, ← hLa]; exact L.symm_apply_apply x
    have hUT : ∀ x, U (T x) = x := fun x => by
      have : U (T x) = L.symm (T x) - L.symm (T 0) := rfl
      rw [this, ← map_sub, hdec x, add_sub_cancel_right, ← hLa, L.symm_apply_apply]
    refine SkewMirror.isRupert_of_two_vectors hV U (fun y hy => ?_) (T.linear u) (T.linear v) ?_ ?_
    · have hy' := subset_convexHull ℝ (V : Set ℝ³) hy
      rw [← hT] at hy'
      obtain ⟨x, hx, rfl⟩ := hy'
      rwa [hUT]
    · rw [hUl]; linarith
    · rw [hUl, hUl]
      have e1 : ⟪u, u⟫ - ⟪T.linear u, T.linear u⟫ = -a := by linarith
      have e2 : ⟪v, v⟫ - ⟪T.linear v, T.linear v⟫ = -b := by linarith
      have e3 : ⟪u, v⟫ - ⟪T.linear u, T.linear v⟫ = 0 := by linarith
      rw [e1, e2, e3]; simpa using mul_pos_of_neg_of_neg ha hb

theorem tipAndTwoTrianglesWithASkewTurnIsRupert : TipAndTwoTrianglesWithASkewTurnIsRupert := by
  intro p q hp hq hdet
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ ℝ³ := by simp
  set B := basisOfLinearIndependentOfCardEqFinrank hp hcard with hB
  have hBp : ∀ i, B i = p i := fun i => by rw [hB, coe_basisOfLinearIndependentOfCardEqFinrank]
  set L : ℝ³ →ₗ[ℝ] ℝ³ := B.constr ℝ fun i => p (i + 1) with hL
  have hLp : ∀ i, L (p i) = p (i + 1) := fun i => by rw [← hBp i, hL, B.constr_basis]
  have hmem : ∀ x, x ∈ tipAndTwoTriangles p q ↔ x = 0 ∨ (∃ i, x = p i) ∨ ∃ i, ∑ j, q i j • p j = x := fun x => by
    simp only [tipAndTwoTriangles, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and,
      Fin.exists_fin_succ, Fin.isValue, IsEmpty.exists_iff, or_false, or_assoc, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hstep : ∀ i, L (∑ j, q i j • p j) = ∑ j, q (i + 1) j • p j := fun i => by
    rw [map_sum, ← Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) fun j => q (i + 1) j • p j]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hLp, Equiv.coe_addRight, hq]
  have himg : L '' (tipAndTwoTriangles p q : Set ℝ³) = tipAndTwoTriangles p q := by
    have hsub : L '' (tipAndTwoTriangles p q : Set ℝ³) ⊆ tipAndTwoTriangles p q := by
      rintro _ ⟨x, hx, rfl⟩
      rcases (hmem x).1 hx with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (hmem _).2 (.inl (map_zero L))
      · exact (hmem _).2 (.inr (.inl ⟨i + 1, hLp i⟩))
      · exact (hmem _).2 (.inr (.inr ⟨i + 1, (hstep i).symm⟩))
    refine hsub.antisymm fun x hx => ?_
    have h3 : ∀ i : Fin 3, i - 1 + 1 = i := fun i => sub_add_cancel i 1
    rcases (hmem x).1 hx with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, (hmem _).2 (.inl rfl), map_zero L⟩
    · exact ⟨p (i - 1), (hmem _).2 (.inr (.inl ⟨_, rfl⟩)), by rw [hLp, h3]⟩
    · exact ⟨∑ j, q (i - 1) j • p j, (hmem _).2 (.inr (.inr ⟨_, rfl⟩)), by rw [hstep, h3]⟩
  have hint : (interior (convexHull ℝ (tipAndTwoTriangles p q : Set ℝ³))).Nonempty := by
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial, eq_top_iff, ← B.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have := vsub_mem_vectorSpan ℝ (s := (tipAndTwoTriangles p q : Set ℝ³)) ((hmem _).2 (.inr (.inl ⟨i, rfl⟩))) ((hmem 0).2 (.inl rfl))
    simpa [hBp] using this
  refine solidWithASkewSymmetryIsRupert _ L.toAffineMap hint ?_ fun x hx => ?_
  · rw [LinearMap.coe_toAffineMap, L.image_convexHull, himg]
  · rw [LinearMap.toAffineMap_linear]
    by_contra hc
    push Not at hc
    refine hdet (Matrix.exists_vecMul_eq_zero_iff.1 ⟨B.equivFun x, by simpa using hx, funext fun j => ?_⟩)
    have hx' : ∑ i, B.equivFun x i • p i = x := by
      simp only [← hBp]; exact B.sum_equivFun x
    have hLx : ∑ i, B.equivFun x i • p (i + 1) = L x := by
      conv_rhs => rw [← hx']
      simp only [map_sum, map_smul, hLp]
    have := sub_eq_zero.2 (hc (p j))
    rw [hLp, ← hLx] at this
    conv at this => lhs; arg 2; rw [← hx']
    simp only [sum_inner, real_inner_smul_left] at this
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
    exact this

/-- The hypotheses hold for concrete numbers: the three edges at the tip are perpendicular with the lengths `1`, `2`, `3`. -/
example : IsRupert (tipAndTwoTriangles ![!₂[1, 0, 0], !₂[0, 2, 0], !₂[0, 0, 3]] fun i j => ![1 / 5, 3 / 5, 7 / 10] (j - i)) := by
  refine tipAndTwoTrianglesWithASkewTurnIsRupert _ _ ?_ (fun i j => by rw [add_sub_add_right_eq_sub]) ?_
  · refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h0 := congrArg (fun v : ℝ³ => v 0) hg
    have h1 := congrArg (fun v : ℝ³ => v 1) hg
    have h2 := congrArg (fun v : ℝ³ => v 2) hg
    simp [Fin.sum_univ_three] at h0 h1 h2
    fin_cases i <;> assumption
  · simp [Matrix.det_fin_three, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num

end MinimalityExtra

