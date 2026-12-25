module

public import MinimalityExtra.ParallelTrianglesRows

/-!
# Two parallel triangles and a tip: only the family of the Septopert can fail to be Rupert

The proof puts together the necessary conditions `Rows` and three passages. The last two steps are hypotheses here:

- `SlideCloses s`: if the smallest of the `hᵢ - m` is at most `s`, then the solid is Rupert (two sides of the copy slide along two sides of the solid);
- `CoverCloses s`: if it is at least `s`, and the `hᵢ` are not all equal, then the test for two views perpendicular to `c`, or the test for the chord from `a` to `b`, holds. This is a statement about eight real numbers.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.ParallelTriangles

variable {a b c : ℝ³} {h₀ h₁ h₂ m t s : ℝ}

/-- The test of `isRupert_of_turn`: two different views perpendicular to `c`. Here `W₀`, `W₁`, `W₂` are the squared lengths of `a`, `b`, `c` plus `t`. -/
def TurnTest (h₀ h₁ h₂ m t W₀ W₁ W₂ : ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v < 1 ∧ h₁ + (h₀ - m) * v + (h₂ - t * (h₀ + h₁ + h₂ - m - 1) / W₂) * v ≤ 1 ∧ h₁ + (h₀ - m) * v ≤ h₀ + (h₁ - m) * u ∧
    (W₁ - W₀) * (1 - u ^ 2) * (W₂ - t) < (v - u) * ((W₁ * (W₂ - t) - t * W₂) * (v + u) + 2 * (t * W₂))

/-- The test of `isRupert_of_long_chord`: the chord from `a` to `b`. -/
def ChordTest (h₀ h₁ h₂ m t W₀ W₁ W₂ : ℝ) : Prop :=
  ∃ U d L : ℝ, U = (W₀ + W₁) / 4 ∧ 4 * (U * d) = W₁ - W₀ ∧
    L * ((h₀ - h₁) * (W₂ + U * (1 - d ^ 2)) - (h₀ + h₁ + h₂ - m - 1) * d * W₂) = (h₀ + h₁ + h₂ - m - 1) * ((h₀ - h₁) * W₂ - (h₀ + h₁ + h₂ - m - 1) * d * (W₂ - t)) ∧
    h₀ - h₁ < L ∧ L < h₀ + h₁ - 2 * m

/-- The smallest `hᵢ - m` is at most `s`: the solid is Rupert. -/
def SlideCloses (s : ℝ) : Prop :=
  ∀ (a b c : ℝ³) (h₀ h₁ h₂ m t : ℝ), det3 a b c ≠ 0 → ⟪a, b⟫ = -t → ⟪b, c⟫ = -t → ⟪a, c⟫ = -t → Rows h₀ h₁ h₂ m t (‖a‖ ^ 2 + t) (‖b‖ ^ 2 + t) (‖c‖ ^ 2 + t) →
    h₁ ≤ h₂ → h₂ ≤ h₀ → h₁ - m ≤ s → IsRupert (solid a b c h₀ h₁ h₂ m)

/-- The smallest `hᵢ - m` is at least `s`: one of the two tests holds. -/
def CoverCloses (s : ℝ) : Prop :=
  ∀ h₀ h₁ h₂ m t W₀ W₁ W₂ : ℝ, Rows h₀ h₁ h₂ m t W₀ W₁ W₂ → h₁ ≤ h₂ → h₂ ≤ h₀ → h₁ < h₀ → s ≤ h₁ - m →
    TurnTest h₀ h₁ h₂ m t W₀ W₁ W₂ ∨ ChordTest h₀ h₁ h₂ m t W₀ W₁ W₂

/-- A cover from a smaller number on is also a cover from `s` on. -/
theorem CoverCloses.mono {s' : ℝ} (h : CoverCloses s') (hs : s' ≤ s) : CoverCloses s :=
  fun h₀ h₁ h₂ m t W₀ W₁ W₂ H h12 h20 h10 h' => h h₀ h₁ h₂ m t W₀ W₁ W₂ H h12 h20 h10 (hs.trans h')

/-- The larger coefficient belongs to the shorter vector. -/
theorem Rows.le {W₀ W₁ W₂ : ℝ} (H : Rows h₀ h₁ h₂ m t W₀ W₁ W₂) (h : h₁ ≤ h₀) : W₀ ≤ W₁ := by
  by_contra! hlt
  have k := H.r102.o hlt
  have k1 := mul_pos (show 0 < h₁ + h₀ - m by linarith [H.l0, H.l1, H.hm]) (sub_pos.2 hlt)
  have k2 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ W₁ + W₀ by linarith [H.w0, H.w1, H.ht])
  linarith

theorem isRupert_of_turnTest (hdet : det3 a b c ≠ 0) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t)
    (H : Rows h₀ h₁ h₂ m t (‖a‖ ^ 2 + t) (‖b‖ ^ 2 + t) (‖c‖ ^ 2 + t)) (h : h₁ ≤ h₀)
    (hT : TurnTest h₀ h₁ h₂ m t (‖a‖ ^ 2 + t) (‖b‖ ^ 2 + t) (‖c‖ ^ 2 + t)) : IsRupert (solid a b c h₀ h₁ h₂ m) := by
  obtain ⟨u, v, hu, huv, hv, t1, t2, t3⟩ := hT
  have hm := H.hm
  have l0 := H.l0
  have ht := H.ht
  have hR := H.hR
  have w0 : 0 < ‖a‖ ^ 2 + t := by linarith [H.w0]
  have w1 : 0 < ‖b‖ ^ 2 + t := by linarith [H.w1]
  have w2 : 0 < ‖c‖ ^ 2 + t := by linarith [H.w2]
  have hle : ‖a‖ ≤ ‖b‖ := le_of_sq_le_sq (by linarith [H.le h]) (norm_nonneg _)
  have k1 : 1 - h₀ ≤ h₁ - m := by
    by_contra! hk
    have := H.r012.k
    have k2 := mul_pos (show 0 < 1 + m - h₀ - h₁ by linarith) (mul_pos w0 w1)
    have k3 := mul_nonneg (mul_nonneg ht (show 0 ≤ h₀ + h₁ + h₂ - m - 1 by linarith)) (show 0 ≤ ‖a‖ ^ 2 + t + (‖b‖ ^ 2 + t) by linarith)
    linarith
  have k2 : m < h₂ - t * (h₀ + h₁ + h₂ - m - 1) / (‖c‖ ^ 2 + t) := by
    have : t * (h₀ + h₁ + h₂ - m - 1) / (‖c‖ ^ 2 + t) < h₂ - m := by
      rw [div_lt_iff₀ w2]
      refine lt_of_mul_lt_mul_right (a := ‖c‖ ^ 2 + t + (‖b‖ ^ 2 + t)) ?_ (by linarith)
      have k := H.r210.k
      have p1 := mul_pos (sub_pos.2 H.u1) (mul_pos w2 w1)
      have p2 := mul_pos (sub_pos.2 H.l2) (mul_pos w2 w2)
      linarith
    linarith
  exact isRupert_of_turn hdet ht hab hbc hac hle (by linarith) l0 H.l1 H.u0 H.u2 (by linarith) (by linarith) k1 rfl k2 hu huv hv t1 t2 (by linarith)

theorem isRupert_of_chordTest (hdet : det3 a b c ≠ 0) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t)
    (H : Rows h₀ h₁ h₂ m t (‖a‖ ^ 2 + t) (‖b‖ ^ 2 + t) (‖c‖ ^ 2 + t)) (h : h₁ < h₀)
    (hT : ChordTest h₀ h₁ h₂ m t (‖a‖ ^ 2 + t) (‖b‖ ^ 2 + t) (‖c‖ ^ 2 + t)) : IsRupert (solid a b c h₀ h₁ h₂ m) := by
  obtain ⟨U, d, L, hU, hd, hL, hL1, hL2⟩ := hT
  refine isRupert_of_long_chord (U := U) (d := d) (L := L) hdet hab hbc hac H.hm H.l2 H.u0 h.le (by rw [hU]; ring) (by rw [hd]; ring) (fun h0 => ?_) ?_ hL1 hL2
  · have := H.r012.o' (by linarith)
    linarith
  · linear_combination hL

/-- The coefficients are ordered. -/
theorem symmetric_of_ordered (hS : SlideCloses s) (hC : CoverCloses s) (hdet : det3 a b c ≠ 0) (hm : 0 < m) (l0 : m < h₀) (l1 : m < h₁) (l2 : m < h₂)
    (u0 : h₀ < 1) (u1 : h₁ < 1) (u2 : h₂ < 1) (hR : 1 + m < h₀ + h₁ + h₂) (h12 : h₁ ≤ h₂) (h20 : h₂ ≤ h₀) (hN : ¬ IsRupert (solid a b c h₀ h₁ h₂ m)) :
    (h₀ = h₁ ∧ h₁ = h₂) ∧ (‖a‖ = ‖b‖ ∧ ‖b‖ = ‖c‖) ∧ ⟪a, b⟫ = ⟪b, c⟫ ∧ ⟪b, c⟫ = ⟪a, c⟫ := by
  obtain ⟨t, hab, hbc, hac, H⟩ := rows_of_not_isRupert hdet hm l0 l1 l2 u0 u1 u2 hR hN
  rcases (h12.trans h20).eq_or_lt with h | h
  · have k1 := H.le h.le
    have k2 := H.swap.le h.ge
    have k3 := H.rotate.le (show h₂ ≤ h₁ by linarith)
    have k4 := H.rotate.swap.le h12
    have n1 : ‖a‖ = ‖b‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
    have n2 : ‖b‖ = ‖c‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
    exact ⟨⟨h.symm, by linarith⟩, ⟨n1, n2⟩, by rw [hab, hbc], by rw [hbc, hac]⟩
  · refine absurd ?_ hN
    rcases le_total (h₁ - m) s with hs | hs
    · exact hS a b c h₀ h₁ h₂ m t hdet hab hbc hac H h12 h20 hs
    · rcases hC h₀ h₁ h₂ m t _ _ _ H h12 h20 h hs with hT | hT
      · exact isRupert_of_turnTest hdet hab hbc hac H h.le hT
      · exact isRupert_of_chordTest hdet hab hbc hac H h hT

/-- **Uniqueness of the family of the Septopert among the solids with two parallel triangles and a tip.** If the two remaining steps hold for the same number `s`, then a solid that is not Rupert is symmetric. -/
theorem symmetric_of_not_isRupert (hS : SlideCloses s) (hC : CoverCloses s) (hdet : det3 a b c ≠ 0) (hm : 0 < m) (l0 : m < h₀) (l1 : m < h₁) (l2 : m < h₂)
    (u0 : h₀ < 1) (u1 : h₁ < 1) (u2 : h₂ < 1) (hR : 1 + m < h₀ + h₁ + h₂) (hN : ¬ IsRupert (solid a b c h₀ h₁ h₂ m)) :
    (h₀ = h₁ ∧ h₁ = h₂) ∧ (‖a‖ = ‖b‖ ∧ ‖b‖ = ‖c‖) ∧ ⟪a, b⟫ = ⟪b, c⟫ ∧ ⟪b, c⟫ = ⟪a, c⟫ := by
  have d1 := det3_rotate hdet
  have d2 := det3_rotate d1
  have n1 : ¬ IsRupert (solid b c a h₁ h₂ h₀ m) := by rwa [solid_rotate]
  have n2 : ¬ IsRupert (solid c a b h₂ h₀ h₁ m) := by rwa [solid_rotate, solid_rotate]
  have s1 := real_inner_comm a b
  have s2 := real_inner_comm b c
  have s3 := real_inner_comm a c
  -- `lo ≤ mid ≤ hi`, and the order of the arguments is hi, lo, mid
  rcases le_total h₀ h₁ with k1 | k1 <;> rcases le_total h₁ h₂ with k2 | k2
  · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := symmetric_of_ordered hS hC d2 hm l2 l0 l1 u2 u0 u1 (by linarith) k1 k2 n2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rcases le_total h₀ h₂ with k3 | k3
    · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := symmetric_of_ordered hS hC (det3_swap hdet) hm l1 l0 l2 u1 u0 u2 (by linarith) k3 k2 (by rwa [solid_swap])
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := symmetric_of_ordered hS hC d1 hm l1 l2 l0 u1 u2 u0 (by linarith) k3 k1 n1
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rcases le_total h₀ h₂ with k3 | k3
    · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := symmetric_of_ordered hS hC (det3_swap d1) hm l2 l1 l0 u2 u1 u0 (by linarith) k1 k3 (by rwa [solid_swap])
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact symmetric_of_ordered hS hC hdet hm l0 l1 l2 u0 u1 u2 hR k2 k3 hN
  · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := symmetric_of_ordered hS hC (det3_swap d2) hm l0 l2 l1 u0 u2 u1 (by linarith) k2 k1 (by rwa [solid_swap])
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end MinimalityExtra.ParallelTriangles

end
