module

public import MinimalityExtra.CappedOctahedron.Statements14
public import MinimalityExtra.CappedOctahedron.Statements9
public import MinimalityExtra.RightAngledTipBounds
public import MinimalityExtra.TriangleHoldsShadow

/-!
# A capped octahedron goes through its base, seen along a side

- `triangleHoldsTwoWidthsOfShadowIsRupert`: a triangle in the solid that holds a rectangle around a shadow.
- `cappedOctahedronGoesThroughItsBaseAlongASide`: the passage for one side of the base and any slope of the picture.
- `triangleHoldsBoxAroundShadowIsRupert_of_widths`, `cappedOctahedronGoesThroughItsBaseOverASide_of_alongASide`: two older propositions are special cases.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

theorem triangleHoldsTwoWidthsOfShadowIsRupert : TriangleHoldsTwoWidthsOfShadowIsRupert := by
  intro V e P Q Y he hP hQ hY f hf hp E w hV h
  have hne : V.Nonempty := by
    rw [← ne_empty_iff_nonempty]; rintro rfl; simp at hP
  obtain ⟨θ, ⟨θ0, θ1⟩, hθ⟩ : ∃ θ ∈ Set.Icc (0 : ℝ) 1, P + θ • (Q - P) = f := by
    rw [segment_eq_image'] at hf
    exact hf
  obtain ⟨o, ho, xmin⟩ := V.exists_min_image (fun v => ⟪e 0, v⟫) hne
  obtain ⟨o', ho', ymin⟩ := V.exists_min_image (fun v => ⟪e 1, v⟫) hne
  have E0 : 0 ≤ E := by simpa using (hV o ho o ho).1
  have w0 : 0 ≤ w := by simpa using (hV o ho o ho).2
  obtain ⟨b, hb⟩ : ∃ b, b = Q - P := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = Y - f := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ‖b‖ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ‖a‖ := ⟨_, rfl⟩
  rw [← hb, ← ha, ← hs, ← hH] at h
  have s0' : 0 ≤ s := by rw [hs]; exact norm_nonneg _
  have H0' : 0 ≤ H := by rw [hH]; exact norm_nonneg _
  have sH : 0 < s * H := lt_of_le_of_lt (by positivity) h
  have s0 : 0 < s := pos_of_mul_pos_left sH H0'
  have H0 : 0 < H := pos_of_mul_pos_right sH s0'
  have aa : ⟪a, a⟫ = H ^ 2 := by rw [real_inner_self_eq_norm_sq, hH]
  have bb : ⟪b, b⟫ = s ^ 2 := by rw [real_inner_self_eq_norm_sq, hs]
  have ab : ⟪a, b⟫ = 0 := by rw [ha, hb]; exact hp
  have ba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact ab
  have eY : Y - P = a + θ • b := by rw [ha, hb, ← hθ]; module
  have e00 : ⟪e 0, e 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he.1, one_pow]
  have e11 : ⟪e 1, e 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he.1, one_pow]
  have e01 : ⟪e 0, e 1⟫ = 0 := he.2 (by decide)
  have e10 : ⟪e 1, e 0⟫ = 0 := he.2 (by decide)
  have h' : E / s + w / H < 1 := by
    rw [div_add_div _ _ s0.ne' H0.ne', div_lt_one sH]; linarith
  refine isRupert_of_weights hP hQ hY (m := ![s⁻¹ • e 0 - (θ / H) • e 1, H⁻¹ • e 1]) (m' := ![(s ^ 2)⁻¹ • b - (θ / H ^ 2) • a, (H ^ 2)⁻¹ • a]) ?_ ?_ ?_ ?_ ?_
    ![θ / H * (⟪e 1, o'⟫ + w) - s⁻¹ * ⟪e 0, o⟫, -(H⁻¹ * ⟪e 1, o'⟫)] fun v hv => ?_
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
        aa, bb, ab, ba, e00, e01, e10, e11] <;> field_simp <;> ring
  · rw [← hb]
    simp only [Matrix.cons_val_zero, inner_sub_left, real_inner_smul_left, bb, ab]; field_simp; ring
  · rw [← hb]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, real_inner_smul_left, ab, mul_zero]
  · rw [eY]
    simp only [Matrix.cons_val_zero, inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, aa, bb, ab, ba]; field_simp; ring
  · rw [eY]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, inner_add_right, real_inner_smul_left, real_inner_smul_right, aa, ab]; field_simp; ring
  · have x0 := sub_nonneg.2 (xmin v hv)
    have y0 := sub_nonneg.2 (ymin v hv)
    have x1 := (hV v hv o ho).1
    have y1 := (hV v hv o' ho').2
    rw [inner_sub_right] at x1 y1
    obtain ⟨x, hx⟩ : ∃ x, x = ⟪e 0, v⟫ - ⟪e 0, o⟫ := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = ⟪e 1, v⟫ - ⟪e 1, o'⟫ := ⟨_, rfl⟩
    have r0 : ⟪s⁻¹ • e 0 - (θ / H) • e 1, v⟫ + (θ / H * (⟪e 1, o'⟫ + w) - s⁻¹ * ⟪e 0, o⟫) = x / s + θ * ((w - y) / H) := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hx, hy]; ring
    have r1 : ⟪H⁻¹ • e 1, v⟫ + -(H⁻¹ * ⟪e 1, o'⟫) = y / H := by
      rw [real_inner_smul_left, hy]; ring
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [r0, r1]
    rw [← hx] at x0 x1
    rw [← hy] at y0 y1
    have k0 : 0 ≤ (w - y) / H := div_nonneg (by linarith) H0.le
    have k1 : θ * ((w - y) / H) ≤ (w - y) / H := mul_le_of_le_one_left k0 θ1
    have k2 : x / s ≤ E / s := div_le_div_of_nonneg_right x1 s0.le
    have k3 : (w - y) / H = w / H - y / H := sub_div _ _ _
    exact ⟨by positivity, by positivity, by linarith⟩

/-- `TriangleHoldsBoxAroundShadowIsRupert` is the same test, with the area in place of the altitude. The hull of the solid need not have inner points. -/
theorem triangleHoldsBoxAroundShadowIsRupert_of_widths : TriangleHoldsBoxAroundShadowIsRupert := by
  intro V e P Q Y S a c he _ hP hQ hY h0 h1 hS hS2 hV h
  obtain ⟨N, hN⟩ : ∃ N, N = ‖Q - P‖ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = ⟪Y - P, Q - P⟫ := ⟨_, rfl⟩
  rw [← hN, ← hg] at hS2
  rw [← hN] at h
  rw [← hg] at h0
  have n0' : 0 ≤ N := by rw [hN]; exact norm_nonneg _
  have n0 : 0 < N := n0'.lt_of_ne fun k => by
    rw [← k] at hS2
    nlinarith [sq_nonneg g, pow_pos hS 2]
  have qq : ⟪Q - P, Q - P⟫ = N ^ 2 := by rw [real_inner_self_eq_norm_sq, hN]
  have g1 : g ≤ N ^ 2 := by
    have e1 : ⟪Y - Q, P - Q⟫ = N ^ 2 - g := by
      rw [show Y - Q = (Y - P) - (Q - P) by abel, show P - Q = -(Q - P) by abel, inner_neg_right, inner_sub_left, qq, ← hg]; ring
    linarith
  have e2 : Y - (P + (g / N ^ 2) • (Q - P)) = (Y - P) - (g / N ^ 2) • (Q - P) := by module
  have H2 : ‖Y - (P + (g / N ^ 2) • (Q - P))‖ = S / N := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [e2, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← hg, ← hN, div_pow S, hS2]
    field_simp
    ring
  refine triangleHoldsTwoWidthsOfShadowIsRupert V e P Q Y he hP hQ hY (P + (g / N ^ 2) • (Q - P)) ?_ ?_ c a (fun v hv v' hv' => hV v' hv' v hv) ?_
  · rw [segment_eq_image']
    exact ⟨g / N ^ 2, ⟨by positivity, (div_le_one (by positivity)).2 g1⟩, rfl⟩
  · rw [e2, inner_sub_left, real_inner_smul_left, qq, ← hg]; field_simp; ring
  · rw [H2, ← hN]
    have k := mul_lt_mul_of_pos_right h (show 0 < S / N by positivity)
    have e3 : (c + a * N ^ 2 / S) * (S / N) = c * (S / N) + a * N := by field_simp
    rwa [e3] at k

theorem cappedOctahedronGoesThroughItsBaseAlongASide : CappedOctahedronGoesThroughItsBaseAlongASide := by
  intro T B A q d u hA hd hu u0 hh i j k f hf hp ν z a E w τ τ0 hτ hV h
  have hBV : ∀ l, B l ∈ convexHull ℝ ((insert T (univ.image B ∪ univ.image A) : Finset ℝ³) : Set ℝ³) := fun l =>
    subset_convexHull ℝ _ (mem_coe.2 (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem B (mem_univ l)))))
  obtain ⟨W, hW⟩ : ∃ W, W = ‖u‖ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ‖B i - f‖ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ‖B k - B j‖ := ⟨_, rfl⟩
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ Set.Icc (0 : ℝ) 1, B j + θ • (B k - B j) = f := by
    rw [segment_eq_image'] at hf
    exact hf
  have W0 : 0 < W := by rw [hW]; exact norm_pos_iff.2 u0
  have H0' : 0 ≤ H := by rw [hH]; exact norm_nonneg _
  have s0' : 0 ≤ s := by rw [hs]; exact norm_nonneg _
  simp only [← hW, ← hH] at hτ hV hh
  rw [← hs, ← hW] at h
  have E0 : 0 ≤ E := by simpa using (hV 0 0).1
  have w1 : 1 ≤ w := by simpa [ν, z] using (hV 1 2).2
  have τW : W < τ := by
    have h1 : s * W * 1 ≤ s * W * w := mul_le_mul_of_nonneg_left w1 (by positivity)
    exact lt_of_mul_lt_mul_left (by linarith : s * W < s * τ) s0'
  have τ1 : 0 < τ := W0.trans τW
  have s0 : 0 < s := s0'.lt_of_ne fun h0 => by
    rw [← h0] at h; linarith
  have H0 : 0 < H := H0'.lt_of_ne fun h0 => by
    rw [← h0] at hτ
    have h1 := pow_lt_pow_left₀ τW W0.le two_ne_zero
    linarith
  have bb : ⟪B k - B j, B k - B j⟫ = s ^ 2 := by rw [real_inner_self_eq_norm_sq, hs]
  have hjk : j ≠ k := by
    rintro rfl; simp at hs; exact s0.ne' hs
  have hij : i ≠ j := by
    rintro rfl
    have h1 : B i - f = (-θ) • (B k - B i) := by rw [← hθ]; module
    rw [h1, real_inner_smul_left, bb] at hp
    have h2 : -θ = 0 := (mul_eq_zero.1 hp).resolve_right (by positivity)
    rw [h1, h2, zero_smul, norm_zero] at hH
    exact H0.ne' hH
  have hik : i ≠ k := by
    rintro rfl
    have h1 : B i - f = (1 - θ) • (B i - B j) := by rw [← hθ]; module
    rw [h1, real_inner_smul_left, bb] at hp
    have h2 : 1 - θ = 0 := (mul_eq_zero.1 hp).resolve_right (by positivity)
    rw [h1, h2, zero_smul, norm_zero] at hH
    exact H0.ne' hH
  obtain ⟨g, hg⟩ : ∃ g, g = B i - f := ⟨_, rfl⟩
  have gg : ⟪g, g⟫ = H ^ 2 := by rw [real_inner_self_eq_norm_sq, hg, hH]
  have uu : ⟪u, u⟫ = W ^ 2 := by rw [real_inner_self_eq_norm_sq, hW]
  have eg : g = (B i - T) - (B j - T) - θ • ((B k - T) - (B j - T)) := by rw [hg, ← hθ]; module
  have ug : ⟪u, g⟫ = 0 := by
    rw [eg]; simp only [inner_sub_right, real_inner_smul_right, hh]; ring
  have gu : ⟪g, u⟫ = 0 := by rw [real_inner_comm]; exact ug
  have gjk : ⟪g, B k - T⟫ = ⟪g, B j - T⟫ := by
    have : ⟪g, (B k - T) - (B j - T)⟫ = 0 := by rw [sub_sub_sub_cancel_right, hg]; exact hp
    rw [inner_sub_right] at this
    linarith
  have gi : ⟪g, B i - T⟫ = ⟪g, B j - T⟫ + H ^ 2 := by
    nth_rewrite 2 [eg] at gg
    simp only [inner_sub_right, real_inner_smul_right, gjk] at gg
    simp only [inner_sub_right]
    linarith
  have sum3 := RightAngledTipBounds.sum_three d hij hjk hik
  have gj : ⟪g, B j - T⟫ = -(d i * H ^ 2) := by
    have h1 := gu
    rw [hu, inner_sum, RightAngledTipBounds.sum_three _ hij hjk hik] at h1
    simp only [real_inner_smul_right, gjk, gi] at h1
    rw [hd] at sum3
    linear_combination h1 + ⟪g, B j - T⟫ * sum3
  rw [gj] at gi gjk
  have cover : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
    have : ∀ a b c l : Fin 3, a ≠ b → b ≠ c → a ≠ c → l = a ∨ l = b ∨ l = c := by decide
    exact fun l => this i j k l hij hjk hik
  -- the two coordinates of the seven points
  have gA : ∀ l, ⟪g, A l - T⟫ = H ^ 2 * (q l i - d i * (∑ m, q l m - 1) - d i) := fun l => by
    rw [hA, inner_sum, RightAngledTipBounds.sum_three _ hij hjk hik, RightAngledTipBounds.sum_three _ hij hjk hik]
    simp only [real_inner_smul_right, gi, gj, gjk]; ring
  have uA : ∀ l, ⟪u, A l - T⟫ = W ^ 2 * ∑ m, q l m := fun l => by
    rw [hA, inner_sum, mul_sum]
    simp only [real_inner_smul_right, hh, mul_comm]
  have table : ∀ v ∈ (insert T (univ.image B ∪ univ.image A) : Finset ℝ³), ∃ n, ⟪g, v - T⟫ = H ^ 2 * (ν n - d i) ∧ ⟪u, v - T⟫ = W ^ 2 * z n := by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact ⟨0, by simp [ν], by simp [z]⟩
    rcases mem_union.1 hv with hv | hv <;> obtain ⟨l, -, rfl⟩ := mem_image.1 hv
    · rcases cover l with rfl | rfl | rfl
      · exact ⟨1, by rw [gi]; simp only [ν, Matrix.cons_val]; ring, by rw [hh]; simp [z]⟩
      · exact ⟨2, by rw [gj]; simp only [ν, Matrix.cons_val]; ring, by rw [hh]; simp [z]⟩
      · exact ⟨2, by rw [gjk]; simp only [ν, Matrix.cons_val]; ring, by rw [hh]; simp [z]⟩
    · fin_cases l
      · exact ⟨3, gA 0, uA 0⟩
      · exact ⟨4, gA 1, uA 1⟩
      · exact ⟨5, gA 2, uA 2⟩
  -- the axes of the screen
  have on : Orthonormal ℝ ![τ⁻¹ • (a • g - u), τ⁻¹ • ((W / H) • g + (a * H / W) • u)] := by
    have k00 : ⟪τ⁻¹ • (a • g - u), τ⁻¹ • (a • g - u)⟫ = 1 := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, gg, uu, ug, gu]
      field_simp
      linear_combination -hτ
    have k01 : ⟪τ⁻¹ • (a • g - u), τ⁻¹ • ((W / H) • g + (a * H / W) • u)⟫ = 0 := by
      simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, gg, uu, ug, gu]
      field_simp
      ring
    have k11 : ⟪τ⁻¹ • ((W / H) • g + (a * H / W) • u), τ⁻¹ • ((W / H) • g + (a * H / W) • u)⟫ = 1 := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, gg, uu, ug, gu]
      field_simp
      linear_combination -hτ
    rw [orthonormal_iff_ite]
    intro m n
    fin_cases m <;> fin_cases n
    · simpa using k00
    · simpa using k01
    · simpa using (real_inner_comm _ _).trans k01
    · simpa using k11
  refine triangleHoldsTwoWidthsOfShadowIsRupert _ _ (B j) (B k) (B i) on (hBV j) (hBV k) (hBV i) f hf hp (τ⁻¹ * E) (τ⁻¹ * (H * W * w)) (fun v hv v' hv' => ?_) ?_
  · obtain ⟨n, g1, u1⟩ := table v hv
    obtain ⟨n', g2, u2⟩ := table v' hv'
    have g3 : ⟪g, v - v'⟫ = H ^ 2 * (ν n - ν n') := by
      rw [← sub_sub_sub_cancel_right v v' T, inner_sub_right, g1, g2]; ring
    have u3 : ⟪u, v - v'⟫ = W ^ 2 * (z n - z n') := by
      rw [← sub_sub_sub_cancel_right v v' T, inner_sub_right, u1, u2]; ring
    obtain ⟨b1, b2⟩ := hV n n'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, g3, u3]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 τ0)
    · rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, g3, u3]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 τ0)
      have e : W / H * (H ^ 2 * (ν n - ν n')) + a * H / W * (W ^ 2 * (z n - z n')) = H * W * (ν n - ν n' + a * (z n - z n')) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left b2 (by positivity)
  · rw [← hH, ← hs]
    have k := mul_lt_mul_of_pos_left h (mul_pos (inv_pos.2 τ1) H0)
    have e : τ⁻¹ * H * (s * τ) = s * H := by field_simp
    rw [e] at k
    linarith

/-- `CappedOctahedronGoesThroughItsBaseOverASide` is the case `a = c i`, `w = 1`. The hull of the solid need not have inner points. -/
theorem cappedOctahedronGoesThroughItsBaseOverASide_of_alongASide : CappedOctahedronGoesThroughItsBaseOverASide := by
  intro T B A q c u hA hc hu u0 hh V _ i j k _ _ _ ci ρ hR hq f hf hp τ τ0 hτ h1 h2
  obtain ⟨M, M1, M2, hM⟩ : ∃ M, c i ^ 2 * ‖B i - f‖ ^ 2 ≤ M ∧ c i * ‖B i - f‖ ^ 2 - ‖u‖ ^ 2 ≤ M ∧
      M + ‖u‖ ^ 2 * (1 + ρ) < ‖B k - B j‖ * (τ - ‖u‖) := by
    rcases le_total (c i ^ 2 * ‖B i - f‖ ^ 2) (c i * ‖B i - f‖ ^ 2 - ‖u‖ ^ 2) with k | k
    · exact ⟨_, k, le_rfl, by linarith⟩
    · exact ⟨_, le_rfl, k, by linarith⟩
  have ρ0 : 0 ≤ ‖u‖ ^ 2 * ρ := mul_nonneg (sq_nonneg _) ((hR 0).1.trans (hR 0).2)
  have W2 := sq_nonneg ‖u‖
  have cH : 0 ≤ c i * ‖B i - f‖ ^ 2 := by positivity
  have cH2 : 0 ≤ c i ^ 2 * ‖B i - f‖ ^ 2 := by positivity
  have KA : ∀ l, (-(‖u‖ ^ 2 * (1 + ρ)) ≤ c i * ‖B i - f‖ ^ 2 * (q l i - c i * (∑ m, q l m - 1)) - ‖u‖ ^ 2 * ∑ m, q l m ∧
      c i * ‖B i - f‖ ^ 2 * (q l i - c i * (∑ m, q l m - 1)) - ‖u‖ ^ 2 * ∑ m, q l m ≤ M) ∧
      c i ≤ q l i - c i * (∑ m, q l m - 1) + c i * ∑ m, q l m ∧ q l i - c i * (∑ m, q l m - 1) + c i * ∑ m, q l m ≤ 1 + c i := fun l => by
    obtain ⟨R0, R1⟩ := hR l
    obtain ⟨q0, q1⟩ := hq l
    have a1 := mul_nonneg ci R0
    have a2 := mul_nonneg cH (sub_nonneg.2 q0)
    have a3 := mul_le_mul_of_nonneg_left (show q l i - c i * (∑ m, q l m - 1) ≤ 1 by linarith) cH
    have a4 := mul_nonneg W2 R0
    have a5 := mul_le_mul_of_nonneg_left R1 W2
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  let ν : Fin 6 → ℝ := ![c i, 1, 0, q 0 i - c i * (∑ m, q 0 m - 1), q 1 i - c i * (∑ m, q 1 m - 1), q 2 i - c i * (∑ m, q 2 m - 1)]
  let z : Fin 6 → ℝ := ![0, 1, 1, ∑ m, q 0 m, ∑ m, q 1 m, ∑ m, q 2 m]
  have K : ∀ n, (-(‖u‖ ^ 2 * (1 + ρ)) ≤ c i * ‖B i - f‖ ^ 2 * ν n - ‖u‖ ^ 2 * z n ∧ c i * ‖B i - f‖ ^ 2 * ν n - ‖u‖ ^ 2 * z n ≤ M) ∧
      c i ≤ ν n + c i * z n ∧ ν n + c i * z n ≤ 1 + c i := by
    intro n
    fin_cases n
    · simp only [ν, z, Fin.zero_eta, Matrix.cons_val_zero]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · simp only [ν, z, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · simp only [ν, z, Fin.reduceFinMk, Matrix.cons_val]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · exact KA 0
    · exact KA 1
    · exact KA 2
  refine cappedOctahedronGoesThroughItsBaseAlongASide T B A q c u hA hc hu u0 hh i j k f hf hp (c i) (M + ‖u‖ ^ 2 * (1 + ρ)) 1 τ τ0 hτ (fun v v' => ?_)
    (by linarith)
  change c i * ‖B i - f‖ ^ 2 * (ν v - ν v') - ‖u‖ ^ 2 * (z v - z v') ≤ _ ∧ ν v - ν v' + c i * (z v - z v') ≤ _
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := K v
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := K v'
  constructor <;> linarith

/-- The conditions of `CappedOctahedronGoesThroughItsBaseAlongASide` can be satisfied with coordinates that are greater than one. The solid is an octahedron
with one capped face. Here the side is `18`, the altitude is `3`, the height of the tip is `1`, and the slope is `1 / 4`. -/
example : ∃ (T : ℝ³) (B A : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ), (∀ l, A l - T = ∑ m, q l m • (B m - T)) ∧ 1 < q 1 0 ∧ 1 < q 2 0 ∧
    IsRupert (insert T (univ.image B ∪ univ.image A)) := by
  let B : Fin 3 → ℝ³ := ![!₂[0, 3 / 2, 1], !₂[-9, -3 / 2, 1], !₂[9, -3 / 2, 1]]
  let q : Fin 3 → Fin 3 → ℝ := ![![1 / 5, 4 / 5, 3 / 5], ![6 / 5, 1 / 5, 4 / 5], ![6 / 5, 2 / 5, 1 / 5]]
  have hA : ∀ l, (fun l => 0 + ∑ m, q l m • (B m - 0)) l - 0 = ∑ m, q l m • (B m - 0) := fun l => add_sub_cancel_left _ _
  refine ⟨0, B, _, q, hA, by norm_num [q], by norm_num [q], ?_⟩
  have nu : ‖(!₂[0, 0, 1] : ℝ³)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp
  have nh : ‖B 0 - !₂[0, -3 / 2, 1]‖ = 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_iff_mul_self_eq] <;> simp [B] <;> norm_num
  have ns : ‖B 2 - B 1‖ = 18 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_iff_mul_self_eq] <;> simp [B]
    norm_num
  refine cappedOctahedronGoesThroughItsBaseAlongASide 0 B _ q ![1 / 2, 1 / 4, 1 / 4] !₂[0, 0, 1] hA ?_ ?_ (norm_pos_iff.1 (by rw [nu]; norm_num)) ?_ 0 1 2
    !₂[0, -3 / 2, 1] ?_ ?_ (1 / 4) (123 / 40) 1 (5 / 4) (by norm_num) ?_ ?_ ?_
  · rw [Fin.sum_univ_three]; norm_num
  · rw [Fin.sum_univ_three]
    ext n
    fin_cases n <;> simp [B] <;> norm_num
  · intro l
    rw [nu]
    fin_cases l <;> simp [B, PiLp.inner_apply, Fin.sum_univ_three]
  · rw [segment_eq_image']
    refine ⟨1 / 2, by norm_num, ?_⟩
    ext n
    fin_cases n <;> simp [B]
    norm_num
  · simp [B, PiLp.inner_apply, Fin.sum_univ_three]
  · rw [nu, nh]; norm_num
  · rw [nu, nh]
    intro v v'
    simp only [Fin.sum_univ_three, q]
    fin_cases v <;> fin_cases v' <;> norm_num
  · rw [nu, ns]; norm_num

end MinimalityExtra

/-- info: 'MinimalityExtra.triangleHoldsTwoWidthsOfShadowIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.triangleHoldsTwoWidthsOfShadowIsRupert

/-- info: 'MinimalityExtra.cappedOctahedronGoesThroughItsBaseAlongASide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronGoesThroughItsBaseAlongASide

/-- info: 'MinimalityExtra.triangleHoldsBoxAroundShadowIsRupert_of_widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.triangleHoldsBoxAroundShadowIsRupert_of_widths

/-- info: 'MinimalityExtra.cappedOctahedronGoesThroughItsBaseOverASide_of_alongASide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronGoesThroughItsBaseOverASide_of_alongASide
