module

public import MinimalityExtra.ParallelTrianglesUniqueness
public import MinimalityExtra.ParallelTrianglesCover

/-!
# Two parallel triangles and a tip: the inequalities if no `hᵢ - m` is small

`coverCloses`: Let `h₁ ≤ h₂ ≤ h₀`, not all equal, and `24 / 100 ≤ h₁ - m`. Then the test for two views perpendicular to `c`, or the test for the chord from `a` to `b`, holds.

There are eight real numbers. Put `z = h₁ - m`, `r = 1 - h₂`, `μ = h₀ - h₂`, `ν = h₂ - h₁`, and `R = h₀ + h₁ + h₂ - m - 1`. The lengths enter by `d = (W₁ - W₀) / (W₀ + W₁)` and `y = t R / W₁`. (`W₂` is only used in
`W₀ ≤ W₂ ≤ W₁`.)
- `chordTest_of_num`: the chord is sufficient if `d / (μ + ν)` is larger than a function of `z, r, μ, ν`.
- `turnTest_of_lt`: a simpler inequality for the two views.
- `bad_of_fail`: if both tests fail, we have the inequalities `Cover.Bad`.
- `Cover.go_eq_true`: the kernel cuts the region of `z, r, μ, ν` into small boxes. By `ParallelTrianglesCover.lean`, there is no solution of `Bad` in any of them.
-/

@[expose] public section

namespace MinimalityExtra.ParallelTriangles

open Cover

variable {z r m n y d t W₀ W₁ W₂ : ℝ}

/-- The chord from `a` to `b`. -/
theorem chordTest_of_num (hm0 : 0 ≤ m) (hD : 0 < m + n) (hmr : m ≤ r) (hrz : r ≤ z) (hs : r + n + z ≤ 1 / 2) (hy1 : 2 * y ≤ z - r)
    (hW0 : 0 < W₀) (h02 : W₀ ≤ W₂) (h21 : W₂ ≤ W₁) (hd0 : 0 < d) (hd : d * (W₀ + W₁) = W₁ - W₀) (hd1 : d * (1 + z + m - r) < m + n) (hy : t * (1 + z + m - 2 * r) = y * W₁) (hy0 : 0 ≤ y)
    (hcb : 0 < 2 * r * (1 + z + m - 2 * r) - (m + n) * (r + 1 + z + 2 * m + n)) (hnum : (m + n) * num 1 z r m n < d * den 1 z r m n) :
    ChordTest (1 - r + m) (1 - r - n) (1 - r) (1 - r - n - z) t W₀ W₁ W₂ := by
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + z + m - 2 * r := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D, D = m + n := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * z + m + n := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (W₀ + W₁) / 4 * (1 - d ^ 2) := ⟨_, rfl⟩
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hW2 : 0 < W₂ := by linarith
  have hW1 : 0 < W₁ := by linarith
  have e0 : 2 * W₀ = (1 - d) * (W₀ + W₁) := by linarith
  have e1 : 2 * W₁ = (1 + d) * (W₀ + W₁) := by linarith
  have X1 : 2 * X = W₁ * (1 - d) := by rw [hX]; linear_combination (-(1 - d) / 2) * e1
  have X0 : 2 * X = W₀ * (1 + d) := by rw [hX]; linear_combination (-(1 + d) / 2) * e0
  have hd2 : d < 1 := by
    by_contra! hneg
    linarith [mul_nonneg (sub_nonneg.2 hneg) (show 0 ≤ W₀ + W₁ by linarith)]
  have X2 : 0 < X := by linarith [mul_pos hW0 (show 0 < 1 + d by linarith)]
  rw [← hR] at hy hcb
  have hD0 : 0 < D := by linarith
  have hRd : 0 < D - R * d := by
    have := mul_nonneg hr0 hd0.le
    rw [hDd, hR]; linarith
  have hQ : 0 < D * (W₂ + X) - R * d * W₂ := by linarith [mul_pos hRd hW2, mul_pos hD0 X2]
  refine ⟨(W₀ + W₁) / 4, d, R * (D * W₂ - R * d * (W₂ - t)) / (D * (W₂ + X) - R * d * W₂), rfl, by linarith, ?_, ?_, ?_⟩
  · rw [show 1 - r + m - (1 - r - n) = D by rw [hDd]; ring, show 1 - r + m + (1 - r - n) + (1 - r) - (1 - r - n - z) - 1 = R by rw [hR]; ring, ← hX]
    exact div_mul_cancel₀ _ hQ.ne'
  · rw [show 1 - r + m - (1 - r - n) = D by rw [hDd]; ring, lt_div_iff₀ hQ]
    -- the lower end
    have hS : 0 < R + r := by linarith
    have k0 : D * (R + r + D) < 2 * ((R - D) * r) := by
      rw [← hDd] at hcb
      rw [show R + r + D = 1 + z + 2 * m + n - r by rw [hR, hDd]; ring]
      linarith
    have hRD : 0 < R - D := by
      by_contra! hneg
      linarith [mul_pos hD0 (show 0 < R + r + D by linarith), mul_nonneg (neg_nonneg.2 hneg) hr0]
    have hd1' : d * (R + r) < D := by rw [hR, hDd]; linarith
    have k1 : D * (D * (1 + d)) < 2 * ((R - D) * (D - R * d)) := by
      refine lt_of_mul_lt_mul_right (a := R + r) ?_ hS.le
      have a1 := mul_lt_mul_of_pos_left hd1' (mul_pos hD0 hD0)
      have a2 := mul_lt_mul_of_pos_left k0 hD0
      have a3 := mul_lt_mul_of_pos_left hd1' (mul_pos hRD hR0)
      linarith
    have k2 := mul_lt_mul_of_pos_right k1 hW2
    have k3 := mul_le_mul_of_nonneg_right h02 (show 0 ≤ D * D * (1 + d) from mul_nonneg (mul_pos hD0 hD0).le (by linarith))
    have k4 : D * D * (2 * X) = D * D * (W₀ * (1 + d)) := by rw [X0]
    have k5 : 0 ≤ R * d * (y * W₁) := by positivity
    rw [← hy] at k5
    linarith
  · rw [show 1 - r + m + (1 - r - n) - 2 * (1 - r - n - z) = B by rw [hB]; ring, div_lt_iff₀ hQ]
    -- the upper end
    have hM : 0 < 1 - 2 * r - n - z := by linarith
    have k0 : R - B = 1 - 2 * r - n - z := by rw [hR, hB]; ring
    have k1 : 2 * ((R - B) * (D - R * d) + R * d * y) < B * D * (1 - d) := by
      have a1 := mul_le_mul_of_nonneg_left hy1 (mul_pos hR0 hd0).le
      rw [k0]
      unfold num den at hnum
      rw [← hR, ← hDd] at hnum
      rw [← hB] at hnum
      have a3 : D * (2 * 1 - (4 * r + 4 * z + 3 * n + m)) = D * (2 * (1 - 2 * r - n - z) - B) := by rw [hB]; ring
      rw [a3] at hnum
      linarith
    have k2 := mul_lt_mul_of_pos_right k1 hW1
    have k3 := mul_le_mul_of_nonneg_right h21 (show 0 ≤ (R - B) * (D - R * d) by rw [k0]; exact (mul_pos hM hRd).le)
    have k4 : B * D * (2 * X) = B * D * (W₁ * (1 - d)) := by rw [X1]
    have k5 : R * d * (t * R) = R * d * (y * W₁) := by rw [hy]
    linarith

/-- Two views perpendicular to `c`. -/
theorem turnTest_of_lt (hR : 0 < 1 + z + m - 2 * r) (hW0 : 0 < W₀) (h01 : W₀ ≤ W₁) (h21 : W₂ ≤ W₁) (ht : 0 ≤ t) (ht2 : t < W₂) (hd : d * (W₀ + W₁) = W₁ - W₀)
    (hy : t * (1 + z + m - 2 * r) = y * W₁) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v < 1) (h1 : v * (1 - r + z + m + n - y) ≤ r + n) (h2 : (z + m + n) * v - (m + n) ≤ z * u)
    (h : 2 * d * (1 - u ^ 2) < (v - u) * (v + u + y / (1 + z + m - 2 * r) * (2 - (v + u)))) : TurnTest (1 - r + m) (1 - r - n) (1 - r) (1 - r - n - z) t W₀ W₁ W₂ := by
  have hW1 : 0 < W₁ := by linarith
  have hW2 : 0 < W₂ := by linarith
  refine ⟨u, v, hu, huv, hv, ?_, by linarith, ?_⟩
  · rw [show 1 - r + m + (1 - r - n) + (1 - r) - (1 - r - n - z) - 1 = 1 + z + m - 2 * r by ring, hy]
    have k : y ≤ y * W₁ / W₂ := by
      have hy0 : 0 ≤ y := by
        have := mul_nonneg ht hR.le
        rw [hy] at this
        exact nonneg_of_mul_nonneg_left this hW1
      rw [le_div_iff₀ hW2]; exact mul_le_mul_of_nonneg_left h21 hy0
    have := mul_le_mul_of_nonneg_right k (hu.trans huv.le)
    linarith
  · have e : y / (1 + z + m - 2 * r) = t / W₁ := by rw [div_eq_div_iff hR.ne' hW1.ne']; linarith
    rw [e] at h
    have k0 : u ^ 2 ≤ 1 := by
      have : u ^ 2 ≤ 1 ^ 2 := by gcongr; linarith
      linarith
    have hd0 : 0 ≤ d := by
      by_contra! hneg
      linarith [mul_neg_of_neg_of_pos hneg (show 0 < W₀ + W₁ by linarith)]
    have k1 : W₁ - W₀ ≤ 2 * d * W₁ := by rw [← hd]; linarith [mul_le_mul_of_nonneg_left h01 hd0]
    have k2 := mul_le_mul_of_nonneg_right k1 (mul_nonneg (sub_nonneg.2 k0) (sub_pos.2 ht2).le)
    have k3 := mul_lt_mul_of_pos_right h (mul_pos hW1 (sub_pos.2 ht2))
    have k4 : (v - u) * (v + u + t / W₁ * (2 - (v + u))) * (W₁ * (W₂ - t)) = (v - u) * (W₂ - t) * (W₁ * (v + u) + t * (2 - (v + u))) := by field_simp
    have k5 : 0 ≤ (v - u) * (t * (t * (2 - (v + u)))) := mul_nonneg (by linarith) (mul_nonneg ht (mul_nonneg ht (by linarith)))
    linarith

/-- If both tests fail, the parameters satisfy `Bad`. -/
theorem bad_of_fail {h₀ h₁ h₂ m : ℝ} (H : Rows h₀ h₁ h₂ m t W₀ W₁ W₂) (h12 : h₁ ≤ h₂) (h20 : h₂ ≤ h₀) (h10 : h₁ < h₀)
    (hT : ¬ TurnTest h₀ h₁ h₂ m t W₀ W₁ W₂) (hC : ¬ ChordTest h₀ h₁ h₂ m t W₀ W₁ W₂) :
    Bad 1 (h₁ - m) (1 - h₂) (h₀ - h₂) (h₂ - h₁) (t * (h₀ + h₁ + h₂ - m - 1) / W₁) ((W₁ - W₀) / (W₀ + W₁)) := by
  have hm := H.hm
  have ht := H.ht
  have w0 : 0 < W₀ := ht.trans_lt H.w0
  have w1 : 0 < W₁ := ht.trans_lt H.w1
  have w2 : 0 < W₂ := ht.trans_lt H.w2
  have hR := H.hR
  have u0 := H.u0
  have u2 := H.u2
  have l1 := H.l1
  have ord : ∀ {x x' w w' : ℝ}, 0 < x + x' - m → 0 < w → 0 < w' → x ≤ x' → (w < w' → (x + x' - m) * (w' - w) < (x - x') * (w + w')) → w' ≤ w := fun p q q' h k => by
    by_contra! hlt
    linarith [k hlt, mul_pos p (sub_pos.2 hlt), mul_nonneg (sub_nonneg.2 h) (add_pos q q').le]
  have h02 : W₀ ≤ W₂ := ord (by linarith [H.l0]) w2 w0 h20 H.r201.o
  have h21 : W₂ ≤ W₁ := ord (by linarith [H.l1]) w1 w2 h12 H.r120.o
  have h01 : W₀ < W₁ := lt_of_le_of_ne (h02.trans h21) fun h => h10.ne' (H.r012.o' h)
  have hW : 0 < W₀ + W₁ := by linarith
  obtain ⟨d, hdd⟩ : ∃ d, d = (W₁ - W₀) / (W₀ + W₁) := ⟨_, rfl⟩
  have hd : d * (W₀ + W₁) = W₁ - W₀ := by rw [hdd]; field_simp
  have hd0 : 0 < d := by rw [hdd]; exact div_pos (by linarith) hW
  obtain ⟨y, hyd⟩ : ∃ y, y = t * (h₀ + h₁ + h₂ - m - 1) / W₁ := ⟨_, rfl⟩
  have hy : t * (h₀ + h₁ + h₂ - m - 1) = y * W₁ := by rw [hyd]; field_simp
  rw [← hdd, ← hyd]
  have hy0 : 0 ≤ y := by rw [hyd]; exact div_nonneg (mul_nonneg ht (by linarith)) w1.le
  have k := H.r120.k
  rw [show h₁ + h₂ + h₀ - m - 1 = h₀ + h₁ + h₂ - m - 1 by ring, hy] at k
  have k1 : y * (W₁ + W₂) ≤ (h₁ + h₂ - m - 1) * W₂ := by
    refine le_of_mul_le_mul_right ?_ w1
    linarith
  have hf : 0 ≤ h₁ + h₂ - m - 1 := by
    by_contra! hneg
    linarith [mul_neg_of_neg_of_pos hneg w2, mul_nonneg hy0 (add_pos w1 w2).le]
  have hy1 : 2 * y ≤ h₁ - m - (1 - h₂) := by
    refine le_of_mul_le_mul_right ?_ w2
    linarith [mul_le_mul_of_nonneg_left h21 hy0]
  have ho := H.r012.o h01
  rw [← hd] at ho
  have hd1 : d * (h₀ + h₁ - m) < h₀ - h₁ := by
    refine lt_of_mul_lt_mul_right (a := W₀ + W₁) ?_ hW.le
    linarith
  have s0 : h₀ = 1 - (1 - h₂) + (h₀ - h₂) := by ring
  have s1 : h₁ = 1 - (1 - h₂) - (h₂ - h₁) := by ring
  have s2 : h₂ = 1 - (1 - h₂) := by ring
  have s3 : m = 1 - (1 - h₂) - (h₂ - h₁) - (h₁ - m) := by ring
  have hy' : t * (1 + (h₁ - m) + (h₀ - h₂) - 2 * (1 - h₂)) = y * W₁ := by rw [← hy]; ring
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, hy0, hy1, hd0, by linarith, ?_, fun c => ?_, fun u v hu huv hv h1 h2 => ?_⟩
  · have e := H.r012.e
    refine le_of_mul_le_mul_right ?_ hW
    have a1 : (1 - d) * (W₀ + W₁) = 2 * W₀ := by linarith
    have a2 : (1 + d) * (W₀ + W₁) = 2 * W₁ := by linarith
    have a3 := mul_le_mul_of_nonneg_left h21 (mul_nonneg (show 0 ≤ h₂ by linarith) (show 0 ≤ 1 - h₂ by linarith))
    have a4 : t * (h₀ + h₁ + h₂ - m - 1) ^ 2 = y * W₁ * (h₀ + h₁ + h₂ - m - 1) := by rw [← hy]; ring
    calc _ = h₀ * (h₀ - m) * ((1 - d) * (W₀ + W₁)) := by ring
      _ ≤ ((1 + d) * (W₀ + W₁)) * ((1 - h₁) * (h₁ - m) + h₂ * (1 - h₂) + y * (h₀ + h₁ + h₂ - m - 1)) := by rw [a1, a2]; linarith
      _ = _ := by ring
  · by_contra! hneg
    refine hC ?_
    rw [s0, s1, s2, s3]
    simp only [sub_sub_cancel]
    have := chordTest_of_num (z := h₁ - m) (r := 1 - h₂) (m := h₀ - h₂) (n := h₂ - h₁) (y := y) (d := d) (t := t) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hy1 w0 h02 h21 hd0 hd
      (by linarith) hy' hy0 c (by linarith)
    convert this using 1; ring
  · by_contra! hneg
    refine hT ?_
    have := turnTest_of_lt (z := h₁ - m) (r := 1 - h₂) (m := h₀ - h₂) (n := h₂ - h₁) (y := y) (d := d) (t := t) (by linarith) w0 h01.le h21 ht H.w2 hd hy' hu huv hv (by linarith) (by linarith)
      (by simp only [mul_one, one_mul, one_pow] at hneg; exact hneg)
    convert this using 1

/-- A computation in the kernel, a few seconds. The corner has `z = 24 / 100`, and the sides of the cube are `32 / 100`. -/
theorem Cover.go_eq_true : go 17 98304 0 0 0 = true := by decide +kernel

/-- **The cover.** If the smallest `hᵢ - m` is at least `24 / 100`, then the test for two views perpendicular to `c`, or the test for the chord from `a` to `b`, holds. -/
theorem coverCloses : CoverCloses (24 / 100) := by
  intro h₀ h₁ h₂ m t W₀ W₁ W₂ H h12 h20 h10 hs
  by_contra! hneg
  have B := bad_of_fail H h12 h20 h10 hneg.1 hneg.2
  have := B.m0
  have := B.n0
  have := B.mr
  have := B.rz
  have := B.sum
  exact go_sound (B.scale (o := 409600) (by norm_num)) 17 Cover.go_eq_true (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)

end MinimalityExtra.ParallelTriangles
