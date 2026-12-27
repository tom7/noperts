module

public import MinimalityExtra.ParallelTrianglesSlideCloses
public import MinimalityExtra.FreePentagon

/-!
# Two parallel triangles and a tip: the products of the coefficients and the lengths are equal

The solid is `ParallelTriangles.solid a b c h₀ h₁ h₂ m`. The three products of `a`, `b`, `c` are `-t`, and `W₀ = ‖a‖² + t`, `W₁ = ‖b‖² + t`, `W₂ = ‖c‖² + t`.

- `weight_le`, `weights_eq`: if there is no locally Rupert passage, then `h₀ W₀ = h₁ W₁ = h₂ W₂`. So the tip, and the centers `h₀ a + h₁ b + h₂ c` of the similarity, are on the line through the orthocenter of the first triangle
that is perpendicular to the planes of the two triangles.
- `chordTest`: then the passage along the longest chord works if the least `hᵢ - m` is at least `24 / 100`. No cover with boxes is needed.
- `symmetric_of_not_isRupert`: the uniqueness theorem.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter

namespace MinimalityExtra.ParallelTriangles

open MinimalityExtra.LexView (LexPos3)

variable {a b c : ℝ³} {h₀ h₁ h₂ m t : ℝ}

/-- The view next to the direction from `a` to `b`, tilted toward `-b` and then much less toward `c`. The outline is `0`, `b`, `H - m c`, `H - m a`, `c`. -/
theorem weight_aux (hD : Minimality.det3 a b c < 0) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h2' : h₂ < 1) (hs : 1 < h₀ + h₁)
    (hR : 1 + m < h₀ + h₁ + h₂) (ht : 0 ≤ t) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t) (hW : h₀ * (‖a‖ ^ 2 + t) < h₁ * (‖b‖ ^ 2 + t)) :
    IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  classical
  rw [← solid'_eq]
  refine Minimality.HasInwardMotion.isLocallyRupert ?_
  have z0 := sub_pos.2 h0
  have z1 := sub_pos.2 h1
  have z2 := sub_pos.2 h2
  have r2 := sub_pos.2 h2'
  have q := sub_pos.2 hs
  have R0 := sub_pos.2 hR
  have p1 := mul_pos hm q
  have p2 := mul_pos hm z2
  have p3 := mul_pos hm R0
  have p4 := mul_pos hm r2
  have p5 := mul_pos hm hm
  have ca : ⟪c, a⟫ = -t := by rw [real_inner_comm, hac]
  have cb : ⟪c, b⟫ = -t := by rw [real_inner_comm, hbc]
  have ba : ⟪b, a⟫ = -t := by rw [real_inner_comm, hab]
  have hc : 0 < ⟪c, c⟫ := real_inner_self_pos.2 fun h => by rw [h] at hD; simp [Minimality.det3_expand] at hD
  have hb : 0 < ⟪b, b⟫ := real_inner_self_pos.2 fun h => by rw [h] at hD; simp [Minimality.det3_expand] at hD
  have hA : 0 ≤ ‖a‖ ^ 2 := by positivity
  rw [real_inner_self_eq_norm_sq] at hb
  have ht' : ∀ x y z : ℝ, ⟪x • a + y • b + z • c, (-1 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c⟫ = y * (‖b‖ ^ 2 + t) - x * (‖a‖ ^ 2 + t) := fun x y z => by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hab, hbc, hac, ba, ca, cb, real_inner_self_eq_norm_sq]; ring
  have hW' := mul_nonneg hm.le (add_nonneg hA ht)
  refine Minimality.FreePentagon.hasInwardMotion_of_pentagon_next (u := (-1 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c) (v := (0 : ℝ) • a + (-1 : ℝ) • b + (0 : ℝ) • c)
    (w := (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c) (T := (0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c) (B := (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c)
    (F := h₀ • a + h₁ • b + (h₂ - m) • c) (D := (h₀ - m) • a + h₁ • b + h₂ • c) (L := (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c)
    (by simp [solid']) (by simp [solid']) (by simp [solid']) (by simp [solid']) (by simp [solid']) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 5
    · intro x hx n1 n2
      simp only [solid', Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl n1
      | exact absurd rfl n2
      | (simp only [det_coord]
         first
         | exact L0 (mul_pos_of_neg_of_neg hD (by linarith only [p1, p2, p3, p4, p5, z0, z1, z2, r2, q, R0, hm]))
         | exact L1 (by ring) (mul_pos_of_neg_of_neg hD (by linarith only [p1, p2, p3, p4, p5, z0, z1, z2, r2, q, R0, hm]))
         | exact L2 (by ring) (by ring) (mul_pos_of_neg_of_neg hD (by linarith only [p1, p2, p3, p4, p5, z0, z1, z2, r2, q, R0, hm])))
  · rw [det_coord]; exact mul_pos_of_neg_of_neg hD (by linarith)
  · rw [det_coord, det_coord]; exact mul_lt_mul_of_neg_left (by linarith) hD
  · rw [det_coord, det_coord]; exact mul_lt_mul_of_neg_left (by linarith) hD
  · simp only [inner_coord]
    simp only [inner_add_right, real_inner_smul_right, ca, cb]
    rcases ht.eq_or_lt with h | h
    · subst h
      exact L2 (by ring) (by ring) (by linarith only [hc])
    · exact L1 (by ring) (by linarith)
  · rw [ht', ht']; linarith
  · rw [ht', ht']; linarith
  · rw [ht', ht']; linarith
  · have : ⟪((0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c) - ((0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c), ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c) - ((0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c)⟫ = ⟪b, c⟫ := by
      simp only [zero_smul, one_smul, add_zero, zero_add, sub_zero]
    rw [this, hbc]; linarith

/-- **One order of the products.** If `h₁ W₁` is larger than `h₀ W₀`, then there is a free view next to the direction from `a` to `b`. The angles at the tip can be right angles. -/
theorem weight_le (hD : Minimality.det3 a b c ≠ 0) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h2' : h₂ < 1) (hs : 1 < h₀ + h₁)
    (hR : 1 + m < h₀ + h₁ + h₂) (ht : 0 ≤ t) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t) (hN : ¬ IsLocallyRupert (solid a b c h₀ h₁ h₂ m)) :
    h₁ * (‖b‖ ^ 2 + t) ≤ h₀ * (‖a‖ ^ 2 + t) := by
  by_contra! h
  refine hN ?_
  rcases lt_or_gt_of_ne hD with hd | hd
  · exact weight_aux hd hm h0 h1 h2 h2' hs hR ht hab hbc hac h
  · exact isLocallyRupert_of_neg (weight_aux (by rw [det_neg]; linarith) hm h0 h1 h2 h2' hs hR ht (by rw [inner_neg_neg, hab]) (by rw [inner_neg_neg, hbc])
      (by rw [inner_neg_neg, hac]) (by rw [norm_neg, norm_neg]; exact h))

/-- **The products are equal.** -/
theorem weights_eq (hdet : det3 a b c ≠ 0) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t) (ht : 0 ≤ t) (hm : 1 / 2 ≤ m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂)
    (h0' : h₀ < 1) (h2' : h₂ < 1) (hR : 1 + m < h₀ + h₁ + h₂) (hN : ¬ IsLocallyRupert (solid a b c h₀ h₁ h₂ m)) :
    h₀ * (‖a‖ ^ 2 + t) = h₁ * (‖b‖ ^ 2 + t) ∧ h₁ * (‖b‖ ^ 2 + t) = h₂ * (‖c‖ ^ 2 + t) := by
  have M : ∀ {a b c : ℝ³}, det3 a b c ≠ 0 → Minimality.det3 a b c ≠ 0 :=
    fun h h' => h (by simp only [Minimality.det3_expand] at h'; simp only [det3]; linarith only [h'])
  have hm0 : 0 < m := by linarith
  have ca := (real_inner_comm a c).trans hac
  have cb := (real_inner_comm b c).trans hbc
  have ba := (real_inner_comm a b).trans hab
  have d1 := det3_rotate hdet
  have n1 : ¬ IsLocallyRupert (solid b c a h₁ h₂ h₀ m) := by rwa [solid_rotate]
  have k1 := weight_le (M hdet) hm0 h0 h1 h2 h2' (by linarith) hR ht hab hbc hac hN
  have k2 := weight_le (M (det3_swap hdet)) hm0 h1 h0 h2 h2' (by linarith) (by linarith) ht ba hac hbc (by rwa [solid_swap])
  have k3 := weight_le (M d1) hm0 h1 h2 h0 h0' (by linarith) (by linarith) ht hbc ca ba n1
  have k4 := weight_le (M (det3_swap d1)) hm0 h2 h1 h0 h0' (by linarith) (by linarith) ht cb ba ca (by rwa [solid_swap])
  exact ⟨le_antisymm k2 k1, le_antisymm k4 k3⟩

/-! ## The chord -/

/-- The second triangle is not much larger than half of the first one. -/
theorem m_le {x y z R : ℝ} (hR : R = x + y + z + 2 * m - 1) (hy : 24 / 100 ≤ y) (hyz : y ≤ z) (hzx : z ≤ x) (hx : m + x < 1)
    (E : (x - 1 + (m + z)) * (m + y) - (1 - (m + y)) * y ≤ R * ((y + z + m - 1) / 2)) : m ≤ 615 / 1000 := by
  by_contra! h
  obtain ⟨p, rfl⟩ : ∃ p, y = 24 / 100 + p := ⟨y - 24 / 100, by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q, z = 24 / 100 + p + q := ⟨z - (24 / 100 + p), by ring⟩
  obtain ⟨r, rfl⟩ : ∃ r, x = 24 / 100 + p + q + r := ⟨x - (24 / 100 + p + q), by ring⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = 615 / 1000 + n := ⟨m - 615 / 1000, by ring⟩
  subst hR
  have hp : 0 ≤ p := by linarith only [hy]
  have hq : 0 ≤ q := by linarith only [hyz]
  have hr : 0 ≤ r := by linarith only [hzx]
  have hn : 0 < n := by linarith only [h]
  have hS : p + q + r + n < 145 / 1000 := by linarith only [hx]
  linarith only [hy, hyz, hzx, hx, E, hn, mul_nonneg hp hr, mul_nonneg hp hn.le, mul_nonneg hq hr, mul_nonneg hq hn.le,
    mul_nonneg hr hn.le, mul_nonneg hp (sub_nonneg.2 hS.le), mul_nonneg hq (sub_nonneg.2 hS.le), mul_nonneg hp hp]

/-- The upper bound for the length of the slide along the chord, if the two larger numbers are equal. -/
theorem upper_eq {y z : ℝ} (hm : 1 / 2 ≤ m) (hm' : m ≤ 615 / 1000) (hy : 24 / 100 ≤ y) (hyz : y ≤ z) (hz : m + z < 1) :
    (z + y + z + 2 * m - 1) * (1 - z + (y + z + m - 1) * (1 / 2 + (z - y) / (29 / 10))) < (1 + m) * (z + y) := by
  obtain ⟨p, rfl⟩ : ∃ p, y = 24 / 100 + p := ⟨y - 24 / 100, by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q, z = 24 / 100 + p + q := ⟨z - (24 / 100 + p), by ring⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = 615 / 1000 - n := ⟨615 / 1000 - m, by ring⟩
  have hp : 0 ≤ p := by linarith only [hy]
  have hq : 0 ≤ q := by linarith only [hyz]
  have hn : 0 ≤ n := by linarith only [hm']
  have hn' : n ≤ 115 / 1000 := by linarith only [hm]
  have hS : 0 < 145 / 1000 + n - p - q := by linarith only [hz]
  have a1 := mul_nonneg hp hq
  have a2 := mul_nonneg hp hn
  have a3 := mul_nonneg hq hn
  have a4 := mul_nonneg hp hS.le
  have a5 := mul_nonneg hq hS.le
  have a6 := mul_nonneg hn (sub_nonneg.2 hn')
  nlinarith only [hy, hyz, hm, hm', a1, a6, mul_nonneg a1 hS.le, mul_nonneg a5 hq, mul_nonneg a1 hn, mul_nonneg a3 (sub_nonneg.2 hn'),
    mul_nonneg a3 hq, mul_nonneg a1 hq]

/-- **The passage along the longest chord works** if all `hᵢ - m` are at least `24 / 100`. -/
theorem chordTest {W₀ W₁ W₂ : ℝ} (H : Rows h₀ h₁ h₂ m t W₀ W₁ W₂) (e1 : h₀ * W₀ = h₁ * W₁) (e2 : h₁ * W₁ = h₂ * W₂) (h12 : h₁ ≤ h₂) (h20 : h₂ ≤ h₀)
    (hz : 24 / 100 ≤ h₁ - m) : ChordTest h₀ h₁ h₂ m t W₀ W₁ W₂ := by
  have hm := H.hm
  have hR := H.hR
  have u0 := H.u0
  have ht := H.ht
  have p0 : 0 < h₀ := by linarith only [h12, h20, hz, hm, u0]
  have p1 : 0 < h₁ := by linarith
  have p2 : 0 < h₂ := by linarith
  obtain ⟨K, hK⟩ : ∃ K, K = h₀ * W₀ := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; exact mul_pos p0 (ht.trans_lt H.w0)
  obtain rfl : W₀ = K / h₀ := by rw [hK]; field_simp
  obtain rfl : W₁ = K / h₁ := by rw [hK, e1]; field_simp
  obtain rfl : W₂ = K / h₂ := by rw [hK, e1, e2]; field_simp
  obtain ⟨R, hRd⟩ : ∃ R, R = h₀ + h₁ + h₂ - m - 1 := ⟨_, rfl⟩
  have R0 : 0 < R := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = t * R / K := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  obtain rfl : t = y * K / R := by rw [hy]; field_simp
  have k := H.r210.k
  have e := H.r012.e
  rw [← hRd] at e
  rw [show h₂ + h₁ + h₀ - m - 1 = R by rw [hRd]; ring] at k
  have k' : y * (h₁ + h₂) ≤ h₁ + h₂ - m - 1 := by
    have s1 : y * K / R * R * (K / h₂ + K / h₁) = y * (h₁ + h₂) * (K ^ 2 / (h₁ * h₂)) := by field_simp
    have s2 : (h₂ + h₁ - m - 1) * (K / h₂ * (K / h₁)) = (h₁ + h₂ - m - 1) * (K ^ 2 / (h₁ * h₂)) := by field_simp; ring
    rw [s1, s2] at k
    exact le_of_mul_le_mul_right k (by positivity)
  have e' : (h₀ - m - 1 + h₂) * h₁ - (1 - h₁) * (h₁ - m) ≤ R * (y * h₁) := by
    have s1 : h₀ * (h₀ - m) * (K / h₀) = (h₀ - m) * h₁ * (K / h₁) := by field_simp
    have s2 : (1 - h₁) * (h₁ - m) * (K / h₁) + h₂ * (1 - h₂) * (K / h₂) + y * K / R * R ^ 2 = ((1 - h₁) * (h₁ - m) + (1 - h₂) * h₁ + R * (y * h₁)) * (K / h₁) := by field_simp
    rw [s1, s2] at e
    have := le_of_mul_le_mul_right e (show 0 < K / h₁ by positivity)
    linarith only [this]
  have y1 : y * h₁ ≤ (h₁ + h₂ - m - 1) / 2 := by linarith only [k', mul_nonneg y0 (sub_nonneg.2 h12)]
  have y2 : y * h₂ ≤ (h₁ + h₂ - m - 1) * (1 / 2 + (h₂ - h₁) / (29 / 10)) := by
    have s1 : y * (29 / 20) ≤ h₁ + h₂ - m - 1 := by nlinarith only [hz, hm, y0, y1]
    linarith only [k', mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 h12)]
  have hm' : m ≤ 615 / 1000 := by
    refine m_le (x := h₀ - m) (y := h₁ - m) (z := h₂ - m) (R := R) (by rw [hRd]; ring) hz (by linarith only [h12])
      (by linarith only [h20]) (by linarith only [u0]) ?_
    have := mul_le_mul_of_nonneg_left y1 R0.le
    refine le_trans (le_trans (le_of_eq (by ring)) e') (this.trans (le_of_eq (by ring)))
  have up := upper_eq (y := h₁ - m) (z := h₂ - m) hm hm' hz (by linarith only [h12]) (by linarith only [h20, u0])
  have hS : 0 ≤ h₁ + h₂ - m - 1 := le_trans (by positivity) k'
  have Q : (h₁ + h₂ - m - 1) * (1 / 2 + (h₂ - h₁) / (29 / 10)) ≤ h₂ - 1 / 2 := by nlinarith only [h12, h20, hm, u0, hS]
  have up' : R * (1 + m - h₂ + y * h₂) < (1 + m) * (h₀ + h₁ - 2 * m) := by
    have s1 := mul_le_mul_of_nonneg_left y2 R0.le
    have s2 := mul_nonneg (sub_nonneg.2 h20) (show 0 ≤ (1 + m) - (1 + m - h₂ + (h₁ + h₂ - m - 1) * (1 / 2 + (h₂ - h₁) / (29 / 10))) by linarith only [h12, h20, hm, u0, hS, Q])
    rw [hRd] at s1 ⊢
    linarith only [up, s1, s2]
  have lo : (1 + m) * (h₀ - h₁) < R * (1 + m - h₂ + y * h₂) := by
    have s1 := mul_nonneg R0.le (mul_nonneg y0 p2.le)
    have s2 := mul_nonneg R0.le (sub_nonneg.2 h20)
    have s3 : (1 + m) * (h₀ - h₁) < R * (1 + m - h₀) := by
      have a1 := mul_le_mul_of_nonneg_left (show h₀ - h₁ ≤ h₀ - m - 24 / 100 by linarith only [hz]) (show 0 ≤ 1 + m by linarith only [hm])
      have a2 := mul_le_mul_of_nonneg_right (show h₀ ≤ R by linarith only [hRd, hS]) (show 0 ≤ 1 + m - h₀ by linarith only [hm, u0])
      have a3 := mul_nonneg (sub_nonneg.2 u0.le) p0.le
      have a4 := mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hm)
      linarith only [h12, h20, hm, u0, hS, a1, a2, a3, a4]
    linarith only [s1, s2, s3]
  have m1 : 0 < 1 + m := by linarith only [hm]
  refine ⟨(K / h₀ + K / h₁) / 4, (h₀ - h₁) / (h₀ + h₁), R * (1 + m - h₂ + y * h₂) / (1 + m), rfl,
    by field_simp; ring, ?_, by rw [lt_div_iff₀ m1]; linarith only [lo], by rw [div_lt_iff₀ m1]; linarith only [up']⟩
  rw [← hRd]
  obtain rfl : h₂ = R + m + 1 - h₀ - h₁ := by linarith only [hRd]
  field_simp
  ring

/-! ## Uniqueness -/

theorem symmetric_of_ordered (hdet : det3 a b c ≠ 0) (hm : 0 < m) (l0 : m < h₀) (l1 : m < h₁) (l2 : m < h₂)
    (u0 : h₀ < 1) (u1 : h₁ < 1) (u2 : h₂ < 1) (hR : 1 + m < h₀ + h₁ + h₂) (h12 : h₁ ≤ h₂) (h20 : h₂ ≤ h₀) (hN : ¬ IsRupert (solid a b c h₀ h₁ h₂ m)) :
    (h₀ = h₁ ∧ h₁ = h₂) ∧ (‖a‖ = ‖b‖ ∧ ‖b‖ = ‖c‖) ∧ ⟪a, b⟫ = ⟪b, c⟫ ∧ ⟪b, c⟫ = ⟪a, c⟫ := by
  obtain ⟨t, hab, hbc, hac, H⟩ := rows_of_not_isRupert hdet hm l0 l1 l2 u0 u1 u2 hR hN
  obtain ⟨e1, e2⟩ := weights_eq hdet hab hbc hac H.ht H.hm l0 l1 l2 u0 u2 hR fun h => hN h.isRupert
  rcases (h12.trans h20).eq_or_lt with h | h
  · obtain rfl : h₂ = h₁ := le_antisymm (h20.trans h.ge) h12
    subst h
    have p : h₂ ≠ 0 := by linarith
    have n1 : ‖a‖ = ‖b‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [mul_left_cancel₀ p e1])
    have n2 : ‖b‖ = ‖c‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [mul_left_cancel₀ p e2])
    exact ⟨⟨rfl, rfl⟩, ⟨n1, n2⟩, by rw [hab, hbc], by rw [hbc, hac]⟩
  · refine absurd ?_ hN
    rcases le_total (h₁ - m) (24 / 100) with hs | hs
    · exact slideCloses a b c h₀ h₁ h₂ m t hdet hab hbc hac H h12 h20 hs
    · exact isRupert_of_chordTest hdet hab hbc hac H h (chordTest H e1 e2 h12 h20 hs)

/-- **Uniqueness of the family of the Septopert among the solids with two parallel triangles and a tip.** -/
theorem symmetric_of_not_isRupert (hdet : det3 a b c ≠ 0) (hm : 0 < m) (l0 : m < h₀) (l1 : m < h₁) (l2 : m < h₂)
    (u0 : h₀ < 1) (u1 : h₁ < 1) (u2 : h₂ < 1) (hR : 1 + m < h₀ + h₁ + h₂) (hN : ¬ IsRupert (solid a b c h₀ h₁ h₂ m)) :
    (h₀ = h₁ ∧ h₁ = h₂) ∧ (‖a‖ = ‖b‖ ∧ ‖b‖ = ‖c‖) ∧ ⟪a, b⟫ = ⟪b, c⟫ ∧ ⟪b, c⟫ = ⟪a, c⟫ := by
  have d1 := det3_rotate hdet
  have d2 := det3_rotate d1
  have n1 : ¬ IsRupert (solid b c a h₁ h₂ h₀ m) := by rwa [solid_rotate]
  have n2 : ¬ IsRupert (solid c a b h₂ h₀ h₁ m) := by rwa [solid_rotate, solid_rotate]
  have s1 := real_inner_comm a b
  have s2 := real_inner_comm b c
  have s3 := real_inner_comm a c
  have fin : ∀ {x y z : ℝ³} {f g k : ℝ}, det3 x y z ≠ 0 → m < f → m < g → m < k → f < 1 → g < 1 → k < 1 → 1 + m < f + g + k → g ≤ k → k ≤ f → ¬ IsRupert (solid x y z f g k m) →
      (f = g ∧ g = k) ∧ (‖x‖ = ‖y‖ ∧ ‖y‖ = ‖z‖) ∧ ⟪x, y⟫ = ⟪y, z⟫ ∧ ⟪y, z⟫ = ⟪x, z⟫ :=
    fun d a1 a2 a3 b1 b2 b3 r o1 o2 n => symmetric_of_ordered d hm a1 a2 a3 b1 b2 b3 r o1 o2 n
  rcases le_total h₀ h₁ with k1 | k1 <;> rcases le_total h₁ h₂ with k2 | k2
  · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := fin d2 l2 l0 l1 u2 u0 u1 (by linarith) k1 k2 n2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rcases le_total h₀ h₂ with k3 | k3
    · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := fin (det3_swap hdet) l1 l0 l2 u1 u0 u2 (by linarith) k3 k2 (by rwa [solid_swap])
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := fin d1 l1 l2 l0 u1 u2 u0 (by linarith) k3 k1 n1
      exact ⟨⟨by linarith only [k1, k3, e1], by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rcases le_total h₀ h₂ with k3 | k3
    · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := fin (det3_swap d1) l2 l1 l0 u2 u1 u0 (by linarith) k1 k3 (by rwa [solid_swap])
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := fin hdet l0 l1 l2 u0 u1 u2 (by linarith) k2 k3 hN
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := fin (det3_swap d2) l0 l2 l1 u0 u2 u1 (by linarith) k2 k1 (by rwa [solid_swap])
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end MinimalityExtra.ParallelTriangles

end
