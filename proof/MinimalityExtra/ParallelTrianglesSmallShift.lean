module

public import MinimalityExtra.ParallelTrianglesSlide
public import MinimalityExtra.ParallelTrianglesSlideBounds

/-!
# Two parallel triangles and a tip: a small shift

`isRupert_of_small_shift`: if the solid `ParallelTriangles.solid` satisfies four of the necessary conditions for a solid that is not Rupert, and the least of the numbers `h i - m` is at most `24 / 100`, then the solid is Rupert. The passage is
`isRupert_of_slide`, with the slope `ρ = 67 / 100`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ParallelTriangles

variable {a b c : ℝ³} {h₀ h₁ h₂ m t : ℝ}

set_option maxHeartbeats 1000000 in
/-- The passage in normalized coordinates: `‖a‖² + y t = l y`, `‖b‖² + y t = y`, `‖c‖² + y t = w y`, and `h₁ ≤ h₀ ≤ h₂`. -/
theorem isRupert_of_slide_normalized (hdet : det3 a b c ≠ 0) {y l w : ℝ} (hy : 0 < y) (hl : 0 < l) (hl1 : l ≤ 1) (hwl : w ≤ l) (ht : 0 ≤ t)
    (haa : ⟪a, a⟫ = y * (l - t)) (hbb : ⟪b, b⟫ = y * (1 - t)) (hcc : ⟪c, c⟫ = y * (w - t)) (hab : ⟪a, b⟫ = -(y * t)) (hbc : ⟪b, c⟫ = -(y * t)) (hac : ⟪a, c⟫ = -(y * t))
    (hm : 1 / 2 ≤ m) (h1 : m < h₁) (h10 : h₁ ≤ h₀) (h02 : h₀ ≤ h₂) (h2' : h₂ < 1) (hz1 : h₁ - m ≤ 24 / 100)
    (hK : t * (h₀ + h₁ + h₂ - m - 1) * (1 + l) ≤ (h₀ + h₁ - m - 1) * l)
    (hE : h₂ * (h₂ - m) * w ≤ (1 - h₁) * (h₁ - m) + h₀ * (1 - h₀) * l + t * (h₀ + h₁ + h₂ - m - 1) ^ 2)
    (hO : (1 - l) * (h₀ + h₁ - m) ≤ (h₀ - h₁) * (1 + l)) (hO' : (l - w) * (h₂ + h₀ - m) ≤ (h₂ - h₀) * (l + w)) : IsRupert (solid a b c h₀ h₁ h₂ m) := by
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - h₀ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = h₀ - h₁ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = h₂ - h₀ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = h₁ - m := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = h₀ + h₁ + h₂ - m - 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by linarith
  rw [← hR] at hK hE
  obtain ⟨T, hT⟩ : ∃ T, T = t * R := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; exact mul_nonneg ht hR0.le
  rw [← hT] at hK
  have hqz : q ≤ z := by
    have : 0 ≤ (h₀ + h₁ - m - 1) * l := (mul_nonneg hT0 (by linarith)).trans hK
    have := nonneg_of_mul_nonneg_left this hl
    linarith
  have hq0 : 0 ≤ q := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hz0 : 0 ≤ z := by linarith
  have huq : u ≤ q := by linarith
  have hs : q + v + z ≤ 1 / 2 := by linarith
  obtain ⟨F, hF⟩ : ∃ F, F = ((z - q) * l - (1 + l) * T) / l := ⟨_, rfl⟩
  have hF1 : F * l = (z - q) * l - (1 + l) * T := by rw [hF]; exact div_mul_cancel₀ _ hl.ne'
  have hF0 : 0 ≤ F := by
    rw [hF]; refine div_nonneg ?_ hl.le
    have : z - q = h₀ + h₁ - m - 1 := by rw [hz, hq]; ring
    rw [this]; linarith
  have hF2 : F ≤ z - q := le_of_mul_le_mul_right (by rw [hF1]; linarith [mul_nonneg (by linarith : 0 ≤ 1 + l) hT0]) hl
  have hT1 : T * (1 + l) = (z - q - F) * l := by linear_combination hF1
  have k1 : 1 + (z - q) - v ≤ l * (1 + (z - q) + v) := by rw [hz, hq, hv]; linarith
  have k2 : l * (1 + (z - q) + v) ≤ w * (1 + (z - q) + v + 2 * u) := by rw [hz, hq, hv, hu]; linarith
  have main := Slide.main_bound (w := w) hz0 hq0 hv0 hu0 huq hs hqz hl k1 k2 hF0 hT1 hT0 (by
    have : t * R ^ 2 = T * (1 - 2 * q + u + z) := by rw [hT, hq, hu, hz]; linear_combination t * R * hR
    rw [this] at hE
    have e : (1 - q + u) * (z + v + u) = h₂ * (h₂ - m) := by rw [hq, hu, hz, hv]; ring
    have e' : (q + v) * z + (1 - q) * q * l = (1 - h₁) * (h₁ - m) + h₀ * (1 - h₀) * l := by rw [hq, hz, hv]; ring
    rw [e, e']; exact hE)
  rw [← hz] at hz1
  have hG0 : 0 ≤ F * (1 + F) := mul_nonneg hF0 (by linarith)
  have hv1 := Slide.v_le hv0 hz0 hz1 (by linarith)
  obtain ⟨hl2, hl3⟩ := Slide.l_ge (f := z - q) (by linarith) hv0 hv1 k1
  -- the shear
  have hd : 0 < l - t * (1 + l) := by
    refine pos_of_mul_pos_left (b := R) ?_ hR0.le
    have : (h₀ + h₁ - m - 1) * l < R * l := mul_lt_mul_of_pos_right (by linarith) hl
    rw [hT] at hK; linarith
  obtain ⟨e, he⟩ : ∃ e, e = t * l / (l - t * (1 + l)) := ⟨_, rfl⟩
  have he1 : e * (l - t * (1 + l)) = t * l := by rw [he]; exact div_mul_cancel₀ _ hd.ne'
  have he2 : e * (h₂ + F) = T := by
    refine mul_right_cancel₀ hl.ne' ?_
    rw [hT] at hF1 ⊢
    linear_combination R * he1 + e * hF1 + e * l * (hz - hq - hR)
  obtain ⟨he0, he3⟩ := Slide.shear (c := h₂) (by linarith) (by linarith) hF0 hl hl1 hT0 hT1 he2
  have hW := lt_weight hdet hy hl.ne' haa hbb hcc hab hbc hac he1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (1 - 67 / 100) * e := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; linarith
  have hσ1 : σ ≤ 22 / 100 * (z - q) := by rw [hσ]; linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 + (67 / 100) ^ 2 * l + (1 - 67 / 100) * σ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; linarith
  have hg : w - e ≤ l := by linarith
  obtain ⟨J, hJ⟩ : ∃ J, J = 67 / 100 * l * h₀ - (h₁ - m) - σ * (1 - h₂) := ⟨_, rfl⟩
  have hγ0 : 0 ≤ 1 - h₂ := by linarith
  have hγ : 1 - h₂ ≤ q := by linarith
  have hJ1 : 258 / 1000 * l ≤ J := by
    have := Slide.reach hz0 hz1 hq0 hqz hv0 hv1 hs k1 hl2 hγ0 hγ hσ1
    rw [hJ, ← hz]; rwa [show 1 - q = h₀ by linarith] at this
  have hJ0 : 0 < J := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = l * h₀ + 67 / 100 * l * (h₁ - m) - t * (h₀ + h₁ + h₂ - m - 1) * (1 + 67 / 100 * l) := ⟨_, rfl⟩
  have hQ' : Q = l * h₀ + 67 / 100 * l * z - T * (1 + 67 / 100 * l) := by rw [hQ, hT, hR, hz]
  have hQ1 : l * (1 - 33 / 100 * z) ≤ Q := by
    have : T * (1 + 67 / 100 * l) ≤ (z - q) * l := by linarith [mul_nonneg hT0 hl.le, mul_nonneg hF0 hl.le]
    rw [hQ', show h₀ = 1 - q by linarith]; linarith
  have hQ2 : Q ≤ l * (1 - q + 67 / 100 * z) := by
    have : 0 ≤ T * (1 + 67 / 100 * l) := mul_nonneg hT0 (by linarith)
    rw [hQ', show h₀ = 1 - q by linarith]; linarith
  have hQ0 : 0 < Q := lt_of_lt_of_le (mul_pos hl (by linarith)) hQ1
  have hσγ := mul_nonneg hσ0 hγ0
  have hγl : (1 - h₂) * l ≤ 24 / 100 * l := mul_le_mul_of_nonneg_right (by linarith) hl.le
  have hrA : l * (h₀ - m) ≤ h₀ - m := by have := mul_le_mul_of_nonneg_right hl1 (by linarith : 0 ≤ h₀ - m); linarith
  have hV0 : 0 ≤ (w - e) * κ := mul_nonneg (by linarith) hκ0
  refine isRupert_of_slide hdet (ρ := 67 / 100) (F := F) hy hl (by norm_num) (by norm_num) haa hbb hcc hab hbc hac he1 hσ hσ0 hκ rfl (by linarith) (by linarith) h2'
    ?_ hF0 (by linarith) (by linarith) ?_ ?_ hJ hJ0 hQ ?_ ?_ ?_
  · rw [hF1, hT, hR, hz, hq]; ring
  · have := mul_le_mul_of_nonneg_right hl2 (by linarith : 0 ≤ h₀)
    linarith
  · have : l * (h₀ + h₂ - m - 1) < h₁ := by
      rcases le_total 0 (h₀ + h₂ - m - 1) with h | h
      · have := mul_le_mul_of_nonneg_right hl1 h; linarith
      · have := mul_nonneg hl.le (neg_nonneg.2 h); linarith
    linarith
  · have := Slide.upper_test (g := w - e) (G := F * (1 + F)) hz0 hz1 hq0 hqz hv0 hv1 hl2 hl3 hγ0 hγ hσ1 hg hG0 (by linarith)
      (mul_le_mul hF2 (by linarith) (by linarith) (by linarith))
    rw [hκ, hJ, ← hz]
    rw [show 1 - q = h₀ by linarith] at this
    norm_num at this ⊢
    linarith
  · refine Slide.left_test hJ0 hV0 hγ0 ?_ ?_
    · have i1 : J ≤ 67 / 100 * l - z := by
        have := mul_le_mul_of_nonneg_left (by linarith : h₀ ≤ 1) hl.le
        rw [hJ, ← hz]; linarith
      have i2 : 67 / 100 * l - z < (67 / 100 * l - σ) * (1 - 33 / 100 * z) := by
        have := mul_nonneg hσ0 hz0
        have := mul_le_mul_of_nonneg_right hl1 hz0
        linarith
      have i3 := mul_le_mul_of_nonneg_left hQ1 (by linarith : 0 ≤ 67 / 100 * l - σ)
      have i4 := mul_lt_mul_of_pos_left (lt_of_le_of_lt i1 i2) hl
      linarith
    · have := mul_le_mul_of_nonneg_left (by linarith : 1 - h₂ ≤ 1 - 33 / 100 * z) hl.le
      linarith
  · have := Slide.right_test (z := z) (q := q) (l := l) (κ := κ) (γ := 1 - h₂) (g := w - e) (j := J / l) (p := Q / l) hz1 hqz hl2 hγ0 hγ hκ0 (by rw [hκ]; linarith) hg
      (by rw [le_div_iff₀ hl]; exact hJ1) (by rw [le_div_iff₀ hl]; nlinarith) (by rw [div_le_iff₀ hl]; linarith)
    rw [div_mul_cancel₀ _ hl.ne', div_mul_cancel₀ _ hl.ne'] at this
    have := mul_nonneg hσ0 (mul_pos hJ0 hQ0).le
    linarith

/-- **A small shift.** Let `W₀ = ‖a‖² + t`, `W₁ = ‖b‖² + t`, `W₂ = ‖c‖² + t`, where `-t ≤ 0` is the product of any two of the vectors, and let `h₁ ≤ h₀ ≤ h₂`. Suppose that there is no passage by a reflection (`hW`, `hO`, `hW'`, `hO'`: the
longer vector has the smaller coefficient, and the coefficients are not too close), and the rows `hK` and `hE` hold: these exclude two views with one hill. If `h₁ - m ≤ 24 / 100`, then the solid is Rupert. -/
theorem isRupert_of_small_shift (hdet : det3 a b c ≠ 0) (ht : 0 ≤ t) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t) {W₀ W₁ W₂ : ℝ}
    (h0W : W₀ = ‖a‖ ^ 2 + t) (h1W : W₁ = ‖b‖ ^ 2 + t) (h2W : W₂ = ‖c‖ ^ 2 + t)
    (hm : 1 / 2 ≤ m) (h1 : m < h₁) (h10 : h₁ ≤ h₀) (h02 : h₀ ≤ h₂) (h2' : h₂ < 1) (hz1 : h₁ - m ≤ 24 / 100)
    (hK : t * (h₀ + h₁ + h₂ - m - 1) * (W₀ + W₁) ≤ (h₀ + h₁ - m - 1) * (W₀ * W₁))
    (hE : h₂ * (h₂ - m) * W₂ ≤ (1 - h₁) * (h₁ - m) * W₁ + h₀ * (1 - h₀) * W₀ + t * (h₀ + h₁ + h₂ - m - 1) ^ 2)
    (hW : W₀ ≤ W₁) (hO : (W₁ - W₀) * (h₀ + h₁ - m) ≤ (h₀ - h₁) * (W₀ + W₁)) (hW' : W₂ ≤ W₀) (hO' : (W₀ - W₂) * (h₂ + h₀ - m) ≤ (h₂ - h₀) * (W₂ + W₀)) :
    IsRupert (solid a b c h₀ h₁ h₂ m) := by
  have pos : ∀ x : ℝ³, x ≠ 0 → 0 < ‖x‖ ^ 2 := fun x h => by have := norm_pos_iff.2 h; positivity
  have ha := pos a fun h => hdet (by rw [h]; simp [det3])
  have hb := pos b fun h => hdet (by rw [h]; simp [det3])
  have hy : 0 < W₁ := by linarith
  have hW0 : 0 < W₀ := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l * W₁ = W₀ := ⟨W₀ / W₁, div_mul_cancel₀ _ hy.ne'⟩
  obtain ⟨w, hw⟩ : ∃ w, w * W₁ = W₂ := ⟨W₂ / W₁, div_mul_cancel₀ _ hy.ne'⟩
  obtain ⟨t', ht'⟩ : ∃ t', t' * W₁ = t := ⟨t / W₁, div_mul_cancel₀ _ hy.ne'⟩
  refine isRupert_of_slide_normalized (y := W₁) (l := l) (w := w) (t := t') hdet hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) hm h1 h10 h02 h2' hz1 ?_ ?_ ?_ ?_
  · exact pos_of_mul_pos_left (by rw [hl]; exact hW0) hy.le
  · exact le_of_mul_le_mul_right (by linarith) hy
  · exact le_of_mul_le_mul_right (by linarith) hy
  · exact le_of_mul_le_mul_right (by linarith) hy
  · rw [real_inner_self_eq_norm_sq]; linarith
  · rw [real_inner_self_eq_norm_sq]; linarith
  · rw [real_inner_self_eq_norm_sq]; linarith
  · refine le_of_mul_le_mul_right ?_ (mul_pos hy hy)
    rw [← hl, ← ht'] at hK; linarith
  · refine le_of_mul_le_mul_right ?_ hy
    rw [← hl, ← hw, ← ht'] at hE; linarith
  · refine le_of_mul_le_mul_right ?_ hy
    rw [← hl] at hO; linarith
  · refine le_of_mul_le_mul_right ?_ hy
    rw [← hl, ← hw] at hO'; linarith

/-- An example that satisfies all hypotheses: the vectors are orthonormal, `h i = 4 / 5`, and `m = 3 / 5`. -/
theorem example_small_shift : IsRupert (solid (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) (4 / 5) (4 / 5) (4 / 5) (3 / 5)) := by
  refine isRupert_of_small_shift (t := 0) (W₀ := 1) (W₁ := 1) (W₂ := 1) ?_ le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | (norm_num; done) | simp [det3, PiLp.inner_apply]

end MinimalityExtra.ParallelTriangles

end
