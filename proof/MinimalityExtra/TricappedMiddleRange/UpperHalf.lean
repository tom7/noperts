module

public import MinimalityExtra.TricappedMiddleRange.Numbers

/-!
# The half `c ≤ vbar` of the middle range

The system `Sys` of `TricappedMiddleRangeNumbers` has no solution when `c ≤ vbar`, provided one polynomial inequality
in six variables (`PolynomialLemma`) holds. Nothing here uses geometry.
-/

@[expose] public section

namespace MinimalityExtra.TricappedMiddleRange

/-- **The polynomial lemma**, in positive coordinates: `B4 > 0` implies `C ≥ 0`. -/
def PolynomialLemma : Prop :=
  ∀ Y p H c z v : ℝ, 0 < Y → Y < 1 → 0 ≤ p → 0 < H → 0 < c → 0 < z → 0 < v →
    let k := H + c + z
    let V := k + v
    let t := Y + p + V
    c * t < 1 → 1 < t →
    let d := 1 - c
    let E := 1 - Y
    let x := Y + p
    let U := c + z
    let L := 1 + V
    let A := x + t * H
    let I := p + t * H
    let D := x + (t + 1) * k
    let e := t * Y - p
    let Δ := k + d * Y
    let Rn := k * V + d * (x * E + H * p)
    let q := (Y + k) * Rn - t * H * Y * Δ
    let F := (Y * x + H * A) * Δ + (Y + k + c * H + c * A) * Rn
    let f := A * E * Δ + L * c * Rn - q
    0 < A * D * f - I * L * F → 0 ≤ L * F * q - L * F * U * e * Δ - q * D * f

/-- The smaller of two bounds for `(L p + V (1 + k)²) / t`, for `L ≥ 1`, `t - L ≤ p`. -/
theorem min_bound {L p t N μ : ℝ} (L0 : 0 ≤ L) (p0 : 0 ≤ p) (pt : t - L ≤ p) (μ0 : 0 ≤ μ)
    (μL : μ ≤ L) (μN : μ * L ≤ N) : μ * t ≤ L * p + N := by
  have Lp := mul_nonneg L0 p0
  rcases le_total t L with h | h
  · have := mul_le_mul_of_nonneg_left h μ0
    linarith
  · have h1 := mul_le_mul_of_nonneg_right μL (sub_nonneg.2 h)
    have h2 := mul_le_mul_of_nonneg_left pt L0
    linarith

example : (1 : ℝ) * 2 ≤ 1 * 1 + 1 :=
  min_bound (L := 1) (p := 1) (t := 2) (N := 1) (μ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The case `tH ≤ V (1 + k)` of the scalar estimate. -/
theorem scalar_low {H k V t p N : ℝ} (H0 : 0 < H) (Hk : H < k) (kV : k < V) (t0 : 0 < t) (p0 : 0 ≤ p)
    (pt : t - (1 + V) ≤ p) (N0 : V * (1 + k) ^ 2 ≤ N) :
    1 + 2 * k ≤ (1 + V) * H * (1 / (1 + k) + t * H / (1 + t * H)) + ((1 + V) * p + N) / (t * H) := by
  have k0 : 0 < k := H0.trans Hk
  have V0 : 0 < V := k0.trans kV
  have tH : 0 < t * H := mul_pos t0 H0
  have k1 : 0 < 1 + k := by linarith
  have L0 : (0 : ℝ) ≤ 1 + V := by linarith
  have br0 : 0 ≤ t * H / (1 + t * H) := div_nonneg tH.le (by linarith)
  have S : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 + V → μ * (1 + V) ≤ V * (1 + k) ^ 2 → μ / H ≤ ((1 + V) * p + N) / (t * H) := by
    intro μ μ0 μL μN
    have := min_bound L0 p0 pt μ0 μL (μN.trans N0)
    rw [div_le_div_iff₀ H0 tH]
    have := mul_le_mul_of_nonneg_right this H0.le
    linarith
  have first : H ≤ (1 + V) * H * (1 / (1 + k)) := by
    rw [mul_one_div, le_div_iff₀ k1]
    have := mul_le_mul_of_nonneg_left (show 1 + k ≤ 1 + V by linarith) H0.le
    linarith
  have br : 0 ≤ (1 + V) * H * (t * H / (1 + t * H)) := mul_nonneg (mul_nonneg L0 H0.le) br0
  rw [mul_add]
  rcases le_total k 1 with hk | hk
  · have h1 : k * (1 + k) * (1 + V) ≤ V * (1 + k) ^ 2 := by
      have := mul_nonneg k1.le (sub_nonneg.2 kV.le)
      linarith
    have h2 : k * (1 + k) ≤ 1 + V := by
      have := mul_le_mul_of_nonneg_right hk k1.le
      linarith
    have := S (k * (1 + k)) (mul_nonneg k0.le k1.le) h2 h1
    have key : 1 + 2 * k ≤ H + k * (1 + k) / H := by
      rw [← sub_le_iff_le_add', le_div_iff₀ H0]
      have := mul_nonneg (sub_nonneg.2 Hk.le) (show 0 ≤ 1 + k - H by linarith)
      linarith
    linarith
  · have h1 : (1 + k) * (1 + V) ≤ V * (1 + k) ^ 2 := by
      have a := mul_nonneg V0.le (sub_nonneg.2 hk)
      have b : 0 ≤ V * k - 1 := by
        have := mul_le_mul hk (hk.trans kV.le) zero_le_one k0.le
        linarith
      have := mul_nonneg k1.le (show 0 ≤ V * (1 + k) - (1 + V) by linarith)
      linarith
    rcases le_total k (t * H) with hη | hη
    · have := S (1 + k) k1.le (by linarith) h1
      have bracket : 1 ≤ 1 / (1 + k) + t * H / (1 + t * H) := by
        have a : k / (1 + k) ≤ t * H / (1 + t * H) := by
          rw [div_le_div_iff₀ k1 (by linarith)]; linarith
        have b : 1 / (1 + k) + k / (1 + k) = 1 := by field_simp
        linarith
      have m1 := mul_le_mul_of_nonneg_left bracket (mul_nonneg L0 H0.le)
      have m2 := mul_le_mul_of_nonneg_right (show 1 + k ≤ 1 + V by linarith) H0.le
      have key : 2 * (1 + k) ≤ (1 + k) * H + (1 + k) / H := by
        have e : (1 + k) * H + (1 + k) / H - 2 * (1 + k) = (1 + k) * (H - 1) ^ 2 / H := by field_simp; ring
        have : 0 ≤ (1 + k) * (H - 1) ^ 2 / H := div_nonneg (mul_nonneg k1.le (sq_nonneg _)) H0.le
        linarith
      rw [mul_add] at m1
      linarith
    · have big : (1 + k) ^ 2 ≤ ((1 + V) * p + N) / (t * H) := by
        rw [le_div_iff₀ tH]
        have a := mul_le_mul_of_nonneg_left hη (sq_nonneg (1 + k))
        have b := mul_le_mul_of_nonneg_left kV.le (sq_nonneg (1 + k))
        have c := mul_nonneg L0 p0
        linarith
      have := mul_nonneg k0.le k0.le
      linarith

example : (1 : ℝ) + 2 * 2 ≤ (1 + 3) * 1 * (1 / (1 + 2) + 5 * 1 / (1 + 5 * 1)) + ((1 + 3) * 1 + 27) / (5 * 1) :=
  scalar_low (H := 1) (k := 2) (V := 3) (t := 5) (p := 1) (N := 27) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The case `V (1 + k) < tH` of the scalar estimate. -/
theorem scalar_high {H k V t p N : ℝ} (H0 : 0 < H) (Hk : H < k) (kV : k < V) (t1 : 1 < t) (p0 : 0 ≤ p)
    (pt : t - (1 + V) ≤ p) (η : V * (1 + k) < t * H)
    (N0 : V * (1 + k) ^ 2 - k / (t - 1) * (t * H - V * (1 + k)) ≤ N) :
    1 + 2 * k ≤ (1 + V) * H * (1 / (1 + k) + t * H / (1 + t * H)) + ((1 + V) * p + N) / (t * H) := by
  have k0 : 0 < k := H0.trans Hk
  have V0 : 0 < V := k0.trans kV
  have t0 : 0 < t := by linarith
  have tm : 0 < t - 1 := by linarith
  have tH : 0 < t * H := mul_pos t0 H0
  have k1 : 0 < 1 + k := by linarith
  have L0 : (0 : ℝ) ≤ 1 + V := by linarith
  have HL : H * (1 + V) ≤ V * (1 + k) := by
    have := mul_le_mul_of_nonneg_left Hk.le V0.le
    linarith
  have tL : 1 + V < t := by
    have : H * (1 + V) < H * t := by linarith
    exact lt_of_mul_lt_mul_left this H0.le
  obtain ⟨loss, hloss⟩ : ∃ l, l = k * (t - (1 + V)) / (t * (t - 1)) := ⟨_, rfl⟩
  have S : ((1 + V) * p + V * (1 + k) ^ 2) / (t * H) - loss ≤ ((1 + V) * p + N) / (t * H) := by
    have h1 : k / (t - 1) * (t * H - V * (1 + k)) ≤ loss * (t * H) := by
      have e : loss * (t * H) = k / (t - 1) * (H * (t - (1 + V))) := by rw [hloss]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg k0.le tm.le)
    have e : ((1 + V) * p + V * (1 + k) ^ 2) / (t * H) - loss
        = ((1 + V) * p + V * (1 + k) ^ 2 - loss * (t * H)) / (t * H) := by
      rw [sub_div, mul_div_cancel_right₀ _ tH.ne']
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) tH.le
  have bracket : 1 ≤ 1 / (1 + k) + t * H / (1 + t * H) := by
    have kη : k ≤ t * H := by
      have := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + k by linarith) V0.le
      linarith
    have a : k / (1 + k) ≤ t * H / (1 + t * H) := by
      rw [div_le_div_iff₀ k1 (by linarith)]; linarith
    have b : 1 / (1 + k) + k / (1 + k) = 1 := by field_simp
    linarith
  have m1 : (1 + V) * H ≤ (1 + V) * H * (1 / (1 + k) + t * H / (1 + t * H)) :=
    le_mul_of_one_le_right (mul_nonneg L0 H0.le) bracket
  have m2 : (1 + k) * H ≤ (1 + V) * H := mul_le_mul_of_nonneg_right (by linarith) H0.le
  have T : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 + V → μ * (1 + V) ≤ V * (1 + k) ^ 2 →
      μ / H ≤ ((1 + V) * p + V * (1 + k) ^ 2) / (t * H) := by
    intro μ μ0 μL μN
    have := min_bound L0 p0 pt μ0 μL μN
    rw [div_le_div_iff₀ H0 tH]
    have := mul_le_mul_of_nonneg_right this H0.le
    linarith
  have h2 : k ≤ 1 → k * (1 + k) * (1 + V) ≤ V * (1 + k) ^ 2 ∧ k * (1 + k) ≤ 1 + V := by
    intro hk
    constructor
    · have := mul_nonneg k1.le (sub_nonneg.2 kV.le)
      linarith
    · have := mul_le_mul_of_nonneg_right hk k1.le
      linarith
  rcases le_total 1 k with hk | hk
  · have h1 : (1 + k) * (1 + V) ≤ V * (1 + k) ^ 2 := by
      have b : 0 ≤ V * k - 1 := by
        have := mul_le_mul hk (hk.trans kV.le) zero_le_one k0.le
        linarith
      have := mul_nonneg k1.le (show 0 ≤ V * (1 + k) - (1 + V) by linarith)
      linarith
    have := T (1 + k) k1.le (by linarith) h1
    have small : loss < k := by
      rw [hloss, div_lt_iff₀ (mul_pos t0 tm)]
      refine mul_lt_mul_of_pos_left ?_ k0
      have := mul_nonneg tm.le tm.le
      linarith
    have one : loss < 1 := by
      have ktm : k < t := by linarith
      rw [hloss, div_lt_one (mul_pos t0 tm)]
      have x1 := mul_le_mul_of_nonneg_left (show t - (1 + V) ≤ t - 1 by linarith) k0.le
      have x2 := mul_lt_mul_of_pos_right ktm tm
      linarith
    have key : 2 * (1 + k) ≤ (1 + k) * H + (1 + k) / H := by
      have e : (1 + k) * H + (1 + k) / H - 2 * (1 + k) = (1 + k) * (H - 1) ^ 2 / H := by field_simp; ring
      have : 0 ≤ (1 + k) * (H - 1) ^ 2 / H := div_nonneg (mul_nonneg k1.le (sq_nonneg _)) H0.le
      linarith
    linarith
  · obtain ⟨a1, a2⟩ := h2 hk
    have Hm : H + k / H ≥ k + 1 := by
      have e : H + k / H - (k + 1) = (1 - H) * (k - H) / H := by field_simp; ring
      have : 0 ≤ (1 - H) * (k - H) / H := div_nonneg (mul_nonneg (by linarith) (by linarith)) H0.le
      linarith
    have main : (1 + k) * H + k * (1 + k) / H = (1 + k) * (H + k / H) := by ring
    have Hm' := mul_le_mul_of_nonneg_left Hm k1.le
    rcases le_total (1 / 2 : ℝ) k with hh | hh
    · have := T (k * (1 + k)) (mul_nonneg k0.le k1.le) a2 a1
      have small : loss ≤ k ^ 2 := by
        have half : loss ≤ k / 2 := by
          rw [hloss, div_le_div_iff₀ (mul_pos t0 tm) two_pos]
          have : (t - (1 + V)) * 2 ≤ t * (t - 1) := by
            rcases le_total 2 t with h2t | h2t
            · have := mul_le_mul_of_nonneg_right h2t tm.le
              linarith
            · have : (t - (1 + V)) * 2 ≤ t - 1 := by linarith
              have := mul_nonneg tm.le tm.le
              linarith
          have := mul_le_mul_of_nonneg_left this k0.le
          linarith
        have := mul_le_mul_of_nonneg_left hh k0.le
        linarith
      linarith
    · have ks : k * (1 + k) ≤ 1 := by
        have := mul_le_mul hh (show 1 + k ≤ 3 / 2 by linarith) k1.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        linarith
      have surplus : k * (1 + k) * t + (1 - k ^ 2) * (t - (1 + V)) ≤ (1 + V) * p + V * (1 + k) ^ 2 := by
        have x1 := mul_le_mul_of_nonneg_left pt L0
        have x2 := mul_le_mul_of_nonneg_right (show 1 - k ^ 2 ≤ 1 + V - k * (1 + k) by linarith) (sub_nonneg.2 tL.le)
        linarith
      have absorb : loss ≤ (1 - k ^ 2) * (t - (1 + V)) / (t * H) := by
        rw [hloss, div_le_div_iff₀ (mul_pos t0 tm) tH]
        have c1 : k * H ≤ (1 - k ^ 2) * (t - 1) := by
          have x1 : k * H ≤ k * (t - 1) := mul_le_mul_of_nonneg_left (by linarith) k0.le
          have x2 : k ≤ 1 - k ^ 2 := by linarith
          exact x1.trans (mul_le_mul_of_nonneg_right x2 tm.le)
        have := mul_le_mul_of_nonneg_left c1 (mul_nonneg t0.le (sub_nonneg.2 tL.le))
        linarith
      have big : k * (1 + k) / H + (1 - k ^ 2) * (t - (1 + V)) / (t * H)
          ≤ ((1 + V) * p + V * (1 + k) ^ 2) / (t * H) := by
        have e : k * (1 + k) / H = k * (1 + k) * t / (t * H) := by field_simp
        rw [e, ← add_div]
        exact div_le_div_of_nonneg_right surplus tH.le
      have := sq_nonneg k
      linarith

example : (1 : ℝ) + 2 * 2 ≤ (1 + 3) * 1 * (1 / (1 + 2) + 10 * 1 / (1 + 10 * 1)) + ((1 + 3) * 6 + 27) / (10 * 1) :=
  scalar_high (H := 1) (k := 2) (V := 3) (t := 10) (p := 6) (N := 27) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The scalar estimate which contradicts the failure of the cut `tH < (1 + k) r`. -/
theorem scalar_bound {H k V t p c m n : ℝ} (H0 : 0 < H) (Hk : H < k) (kV : k < V) (t1 : 1 < t) (p0 : 0 ≤ p)
    (pt : t - (1 + V) ≤ p) (c0 : 0 ≤ c) (ct : c * t < 1) (em : m * (1 - c) = k) (nk : (1 + k) * n ≤ c * (t * H)) :
    1 + 2 * k ≤ (1 + V) * H * (1 / (1 + k) + t * H / (1 + t * H)) + ((1 + V) * p + (1 + k) * (V + m * (V - n))) / (t * H) := by
  have k0 : 0 < k := H0.trans Hk
  have V0 : 0 < V := k0.trans kV
  have c1 : c < 1 := by
    have := mul_le_mul_of_nonneg_left t1.le c0
    linarith
  have d0 : 0 < 1 - c := by linarith
  have m0 : 0 < m := pos_of_mul_pos_left (em ▸ k0) d0.le
  have eN : (1 + k) * (V + m * (V - n)) = V * (1 + k) ^ 2 + m * (c * (V * (1 + k)) - (1 + k) * n) := by
    rw [← em]; ring
  have low : V * (1 + k) ^ 2 - c * m * (t * H - V * (1 + k)) ≤ (1 + k) * (V + m * (V - n)) := by
    have := mul_le_mul_of_nonneg_left nk m0.le
    rw [eN]; linarith
  rcases le_or_gt (t * H) (V * (1 + k)) with h | h
  · refine scalar_low H0 Hk kV (by linarith) p0 pt ?_
    have := mul_nonneg (mul_nonneg c0 m0.le) (sub_nonneg.2 h)
    linarith
  · refine scalar_high H0 Hk kV t1 p0 pt h (le_trans ?_ low)
    have cm : c * m ≤ k / (t - 1) := by
      rw [le_div_iff₀ (by linarith)]
      have : c * (t - 1) ≤ 1 - c := by linarith
      have := mul_le_mul_of_nonneg_left this m0.le
      rw [em] at this
      linarith
    have := mul_le_mul_of_nonneg_right cm (sub_nonneg.2 h.le)
    linarith

/-- **The cut from the second bound.** `B4 > 0` implies `tH < (1 + k) r`. -/
theorem cut {Y p H c k V t r : ℝ} (Y0 : 0 < Y) (Y1 : Y < 1) (p0 : 0 ≤ p) (H0 : 0 < H) (c0 : 0 < c) (Hk : H + c ≤ k)
    (kV : k < V) (et : t = Y + p + V) (t1 : 1 < t) (ct : c * t < 1) (r0 : 0 ≤ r)
    (er : r * ((1 - c) * Y + k) = k * V + (1 - c) * ((Y + p) * (1 - Y) + H * p))
    (B4 : (p + t * H) * (1 + V) * (Y * (Y + p) + H * (Y + p + t * H) + (Y + k + c * H + c * (Y + p + t * H)) * r)
      < (Y + p + t * H) * (Y + p + (t + 1) * k) * ((Y + p + t * H) * (1 - Y) + (1 + V) * c * r - ((Y + k) * r - t * H * Y))) :
    t * H < (1 + k) * r := by
  by_contra hc
  have hc := not_lt.1 hc
  have Hk' : H < k := by linarith
  have k0 : 0 < k := H0.trans Hk'
  have V0 : 0 < V := k0.trans kV
  have t0 : 0 < t := by linarith
  have c1 : c < 1 := by
    have := mul_le_mul_of_nonneg_left t1.le c0.le
    linarith
  have d0 : 0 < 1 - c := by linarith
  obtain ⟨m, em⟩ : ∃ m, m = k / (1 - c) := ⟨_, rfl⟩
  have em : m * (1 - c) = k := by rw [em]; field_simp
  have m0 : 0 < m := pos_of_mul_pos_left (em ▸ k0) d0.le
  have er' : (Y + m) * r = m * V + (Y + p) * (1 - Y) + H * p := by
    refine mul_right_cancel₀ d0.ne' ?_
    linear_combination er + (r - V) * em
  obtain ⟨n, en⟩ : ∃ n, n = c * r := ⟨_, rfl⟩
  have n0 : 0 ≤ n := en ▸ mul_nonneg c0.le r0
  have nk : (1 + k) * n ≤ c * (t * H) := by
    have := mul_le_mul_of_nonneg_left hc c0.le
    rw [en]; linarith
  have nH : n ≤ H := by
    have h1 : c * (t * H) ≤ H := by
      have := mul_le_mul_of_nonneg_right ct.le H0.le
      linarith
    have h2 := mul_nonneg k0.le n0
    linarith
  have nV : n ≤ V := by linarith
  have sb := scalar_bound H0 Hk' kV t1 p0 (by linarith) c0.le ct em nk
  obtain ⟨η, eη⟩ : ∃ η, η = t * H := ⟨_, rfl⟩
  have η0 : 0 < η := eη ▸ mul_pos t0 H0
  rw [← eη] at sb nk B4
  obtain ⟨A, eA⟩ : ∃ A, A = Y + p + η := ⟨_, rfl⟩
  rw [← eA] at B4
  have A0 : 0 < A := by linarith
  obtain ⟨F, eF⟩ : ∃ F, F = Y * (Y + p) + H * A + (Y + k + c * H + c * A) * r := ⟨_, rfl⟩
  obtain ⟨f, ef⟩ : ∃ f, f = A * (1 - Y) + (1 + V) * c * r - ((Y + k) * r - η * Y) := ⟨_, rfl⟩
  rw [← eF, ← ef] at B4
  obtain ⟨Φ, eΦ⟩ : ∃ Φ, Φ = 1 + H - H / (1 + η) + n := ⟨_, rfl⟩
  have H1 : H / (1 + η) ≤ H := div_le_self H0.le (by linarith)
  have Φ1 : 1 ≤ Φ := by linarith
  have FΦ : A * Φ ≤ F := by
    have e : F = A * (1 + H + n) - H * Y + (m - H) * (V - n) := by
      rw [eF, eA, en, eη, et]
      linear_combination er' - r * em
    have rho : 0 ≤ m - H := by
      have := mul_nonneg m0.le c0.le
      linarith
    have YA : H * Y ≤ A * (H / (1 + η)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
      have := mul_nonneg H0.le (mul_nonneg η0.le (show 0 ≤ 1 - Y by linarith))
      have := mul_nonneg H0.le p0
      rw [eA]; linarith
    have := mul_nonneg rho (sub_nonneg.2 nV)
    rw [eΦ, e]; linarith
  have F0 : 0 ≤ F := (mul_nonneg A0.le (by linarith)).trans FΦ
  have I0 : 0 < p + η := by linarith
  have L0 : (0 : ℝ) < 1 + V := by linarith
  have D0 : 0 < Y + p + (t + 1) * k := by
    have := mul_pos (show 0 < t + 1 by linarith) k0
    linarith
  have h1 : (p + η) * (1 + V) * Φ < (Y + p + (t + 1) * k) * f := by
    refine lt_of_mul_lt_mul_left (a := A) ?_ A0.le
    have := mul_le_mul_of_nonneg_left FΦ (mul_nonneg I0.le L0.le)
    linarith
  have f0 : 0 < f := by
    refine pos_of_mul_pos_right (lt_of_le_of_lt ?_ h1) D0.le
    exact mul_nonneg (mul_nonneg I0.le L0.le) (by linarith)
  have h2 : (p + η) * (1 + V) * Φ < t * (1 + k) * f := by
    refine h1.trans_le (mul_le_mul_of_nonneg_right ?_ f0.le)
    rw [et]; linarith
  have efb : f = H * Y + (1 + V + k) * n - (k - H) * V - c * m * (V - n) := by
    rw [ef, eA, en, eη, et]
    linear_combination -er' + (r + c * r - V) * em
  have fb : f ≤ H + (1 + V + k) * n - c * V - c * m * (V - n) := by
    have := mul_le_mul_of_nonneg_left Y1.le H0.le
    have := mul_le_mul_of_nonneg_right (show c ≤ k - H by linarith) V0.le
    linarith
  -- everything divided by `c η`
  obtain ⟨br, ebr⟩ : ∃ br, br = 1 / (1 + k) + η / (1 + η) := ⟨_, rfl⟩
  obtain ⟨N, eN⟩ : ∃ N, N = (1 + k) * (V + m * (V - n)) := ⟨_, rfl⟩
  rw [← ebr, ← eN] at sb
  have k1 : 0 < 1 + k := by linarith
  have nle : n ≤ c * η / (1 + k) := by rw [le_div_iff₀ k1]; linarith
  have coef : 0 ≤ (1 + k) * (1 + V + k) - (1 + V) * H := by
    have x1 := mul_le_mul_of_nonneg_left Hk'.le L0.le
    have x2 := mul_nonneg k1.le k1.le
    have x3 := mul_nonneg k1.le V0.le
    linarith
  have t2 := mul_le_mul_of_nonneg_left nle coef
  have e2 : ((1 + k) * (1 + V + k) - (1 + V) * H) * (c * η / (1 + k))
      = c * η * (1 + V + k) - c * η * ((1 + V) * H) * (1 / (1 + k)) := by field_simp
  have cηV : c * η * (V - k) ≤ H * (V - k) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have := mul_le_mul_of_nonneg_right ct.le H0.le
    rw [eη]; linarith
  have cηH : c * η * ((1 + V) * H * (η / (1 + η))) ≤ (1 + V) * H * H * (η / (1 + η)) := by
    have x : c * η ≤ H := by
      have := mul_le_mul_of_nonneg_right ct.le H0.le
      rw [eη]; linarith
    have := mul_le_mul_of_nonneg_right x (show 0 ≤ (1 + V) * H * (η / (1 + η)) from
      mul_nonneg (mul_nonneg L0.le H0.le) (div_nonneg η0.le (by linarith)))
    linarith
  have eΦ' : (1 + V) * H * Φ = (1 + V) * H + (1 + V) * H * H * (η / (1 + η)) + (1 + V) * H * n := by
    rw [eΦ]; field_simp; ring
  have Ip : p * (1 + V) ≤ p * (1 + V) * Φ := le_mul_of_one_le_right (mul_nonneg p0 L0.le) Φ1
  have h3 : p * (1 + V) < t * ((1 + k) * f - (1 + V) * H * Φ) := by
    have e : (p + η) * (1 + V) * Φ = p * (1 + V) * Φ + t * ((1 + V) * H * Φ) := by rw [eη]; ring
    linarith
  have h4 : (1 + k) * f - (1 + V) * H * Φ ≤ c * (η * (1 + 2 * k - (1 + V) * H * br) - N) := by
    have x := mul_le_mul_of_nonneg_left fb k1.le
    have e3 : (1 + k) * (H + (1 + V + k) * n - c * V - c * m * (V - n)) - (1 + V) * H * Φ
        = -(H * (V - k)) - (1 + V) * H * H * (η / (1 + η)) + ((1 + k) * (1 + V + k) - (1 + V) * H) * n - c * N := by
      rw [eΦ', eN]; ring
    have e4 : c * (η * (1 + 2 * k - (1 + V) * H * br) - N)
        = -(c * η * (V - k)) - c * η * ((1 + V) * H * (η / (1 + η)))
          + (c * η * (1 + V + k) - c * η * ((1 + V) * H) * (1 / (1 + k))) - c * N := by rw [ebr]; ring
    linarith
  obtain ⟨G, eG⟩ : ∃ G, G = η * (1 + 2 * k - (1 + V) * H * br) - N := ⟨_, rfl⟩
  rw [← eG] at h4
  have h5 : p * (1 + V) < c * t * G := by
    have := mul_le_mul_of_nonneg_left h4 t0.le
    linarith
  have G0 : 0 < G := by
    have : 0 < c * t * G := lt_of_le_of_lt (mul_nonneg p0 L0.le) h5
    exact pos_of_mul_pos_right this (mul_pos c0 t0).le
  have h6 : p * (1 + V) < G := by
    have := mul_le_mul_of_nonneg_right ct.le G0.le
    linarith
  have h7 : ((1 + V) * p + N) / η < 1 + 2 * k - (1 + V) * H * br := by
    rw [div_lt_iff₀ η0]; linarith
  linarith

/-- The hypotheses of `cut` are satisfiable. -/
example : (101 / 100 : ℝ) * (1 / 100) < (1 + 9 / 10) * (36099 / 36100) :=
  cut (Y := 1 / 100) (p := 0) (H := 1 / 100) (c := 3 / 4) (k := 9 / 10) (V := 1) (t := 101 / 100) (r := 36099 / 36100)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **The range `T < 1`.** The failure of the first certificate (`l25`), of the second one with the largest `v`
(`l4`) and the bound from `c ≤ v` (`l3`) contradict the polynomial lemma, in the letters `s = b - h`, `t = 1 / T`. -/
theorem below_one (P : PolynomialLemma) {a b c h M W T δ y q : ℝ} (c0 : 0 < c) (h0 : 0 < h) (b1 : b < 1)
    (ab : a < b) (T0 : 0 < T) (cT : c < T) (T1 : T < 1) (M0 : 0 < M) (MW : M < W) (WX : W ≤ a - h) (Wb : W < (b - h) * T)
    (eδ : δ = a - M) (ey : W = T * y)
    (eq : ((1 - c) * y + (h + c * (1 - h))) * q
      = (h + c * (1 - h)) * (b - a) + (1 - c) * ((a - h) * (b - h - y) + h * (a - h - W)))
    (l3 : δ * ((b - a) + (b - h) * T) ≤ (a + c * (1 - h) + (h + c * (1 - h)) * T) * (b - a - c * T))
    (l4 : δ * ((b - a) + (b - h) * T)
        * (T * ((a - h) * y + (y + (h + c * (1 - h))) * q + h * (a + c * q)) + a * c * q)
      < a * (a + c * (1 - h) + (h + c * (1 - h)) * T)
        * (T * (b * (a + c * q) - ((a - h) * y + (y + (h + c * (1 - h))) * q + h * (a + c * q))) + (b - a) * c * q))
    (l25 : M * ((y + (h + c * (1 - h))) * q - h * y) < c * (1 - h) * a * (y - (a - h - W))) : False := by
  obtain ⟨s, es⟩ : ∃ s, s = b - h := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [es]; linarith
  obtain ⟨t, et⟩ : ∃ t, t = 1 / T := ⟨_, rfl⟩
  have eT : T = 1 / t := by rw [et, one_div_one_div]
  have t0 : 0 < t := et ▸ one_div_pos.2 T0
  have t1 : 1 < t := by rw [et, lt_div_iff₀ T0]; linarith
  have ct : c * t < 1 := by rw [et, mul_one_div, div_lt_one T0]; exact cT
  obtain ⟨Y, eY⟩ : ∃ Y, Y = y / s := ⟨_, rfl⟩
  obtain ⟨H, eH⟩ : ∃ H, H = h / s := ⟨_, rfl⟩
  obtain ⟨p, ep⟩ : ∃ p, p = (a - h - W) * t / s := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ z, z = c * (1 - b) / s := ⟨_, rfl⟩
  obtain ⟨V, eV⟩ : ∃ V, V = (b - a) * t / s := ⟨_, rfl⟩
  obtain ⟨k, ek⟩ : ∃ k, k = H + c + z := ⟨_, rfl⟩
  have ey' : y = s * Y := by rw [eY]; field_simp
  have eh : h = s * H := by rw [eH]; field_simp
  have eb : b = s * (1 + H) := by rw [mul_add, ← eh, es]; ring
  have eW : W = s * Y / t := by rw [ey, eT, ey']; ring
  have eP : a - h - W = s * p / t := by rw [ep]; field_simp
  have ea : a = s * (Y + p + t * H) / t := by
    have e : s * (Y + p + t * H) / t = s * Y / t + s * p / t + s * H := by field_simp
    rw [e, ← eW, ← eP, ← eh]; ring
  have eg : b - a = s * V / t := by rw [eV]; field_simp
  have etV : t = Y + p + V := by
    refine mul_left_cancel₀ s0.ne' ?_
    have h1 : s * V = (b - a) * t := by rw [eg]; field_simp
    have h2 : s * p = (a - h - W) * t := by rw [eP]; field_simp
    have h3 : s * Y = W * t := by rw [eW]; field_simp
    rw [mul_add, mul_add, h1, h2, h3, es]; ring
  have sz : s * z = c * (1 - s - s * H) := by
    rw [show 1 - s - s * H = 1 - b by rw [eb]; ring, ez]; field_simp
  have Y0 : 0 < Y := eY ▸ div_pos (pos_of_mul_pos_right (ey ▸ M0.trans MW) T0.le) s0
  have Y1 : Y < 1 := by
    rw [eY, div_lt_one s0, es]
    refine lt_of_mul_lt_mul_left (a := T) ?_ T0.le
    rw [← ey]; linarith
  have p0 : 0 ≤ p := ep ▸ div_nonneg (mul_nonneg (by linarith) t0.le) s0.le
  have H0 : 0 < H := eH ▸ div_pos h0 s0
  have z0 : 0 < z := ez ▸ div_pos (mul_pos c0 (by linarith)) s0
  have k0 : 0 < k := by rw [ek]; linarith
  have E0 : 0 < 1 - Y := by linarith
  have c1 : c < 1 := by linarith
  have d0 : 0 < 1 - c := by linarith
  obtain ⟨Δ, eΔ⟩ : ∃ Δ, Δ = k + (1 - c) * Y := ⟨_, rfl⟩
  have Δ0 : 0 < Δ := by have := mul_pos d0 Y0; linarith
  obtain ⟨Rn, eRn⟩ : ∃ Rn, Rn = k * V + (1 - c) * ((Y + p) * (1 - Y) + H * p) := ⟨_, rfl⟩
  obtain ⟨r, er⟩ : ∃ r, r = Rn / Δ := ⟨_, rfl⟩
  have eRr : Rn = r * Δ := by rw [er]; field_simp
  have er' : r * ((1 - c) * Y + k) = k * V + (1 - c) * ((Y + p) * (1 - Y) + H * p) := by
    rw [← eRn, eRr, eΔ]; ring
  obtain ⟨A, eA⟩ : ∃ A, A = Y + p + t * H := ⟨_, rfl⟩
  obtain ⟨D, eD⟩ : ∃ D, D = Y + p + (t + 1) * k := ⟨_, rfl⟩
  obtain ⟨F, eF⟩ : ∃ F, F = Y * (Y + p) + H * (Y + p + t * H) + (Y + k + c * H + c * (Y + p + t * H)) * r := ⟨_, rfl⟩
  obtain ⟨f, ef⟩ : ∃ f, f = (Y + p + t * H) * (1 - Y) + (1 + V) * c * r - ((Y + k) * r - t * H * Y) := ⟨_, rfl⟩
  obtain ⟨q', eq'⟩ : ∃ q', q' = (Y + k) * r - t * H * Y := ⟨_, rfl⟩
  have A0 : 0 < A := by have := mul_pos t0 H0; rw [eA]; linarith
  have D0 : 0 < D := by have := mul_pos (show 0 < t + 1 by linarith) k0; rw [eD]; linarith
  -- the letters of the two certificates
  have itau : h + c * (1 - h) = s * k := by rw [ek, eh]; linear_combination -sz
  have icu : c * (1 - h) = s * (c + z) := by rw [eh]; linear_combination -sz
  have iq : q = s * r / t := by
    have N0 : 0 < s * Δ := mul_pos s0 Δ0
    refine mul_left_cancel₀ N0.ne' ?_
    have e1 : (1 - c) * y + (h + c * (1 - h)) = s * Δ := by rw [itau, ey', eΔ]; ring
    have e2 : b - h - y = s * (1 - Y) := by rw [← es, ey']; ring
    have e3 : a - h = s * (Y + p) / t := by rw [ea, eh]; field_simp; ring
    rw [← e1, eq, e1, itau, eg, e2, eP, e3, eh,
      show s * Δ * (s * r / t) = s ^ 2 * (r * ((1 - c) * Y + k)) / t by rw [eΔ]; ring, er']
    ring
  have iZ : a + c * (1 - h) + (h + c * (1 - h)) * T = s * D / t := by
    rw [itau, icu, ea, eD, eT, ek]; field_simp; ring
  have iL : (b - a) + (b - h) * T = s * (1 + V) / t := by rw [eg, ← es, eT]; ring
  have iJ : (a - h) * y + (y + (h + c * (1 - h))) * q + h * (a + c * q)
      = s ^ 2 * (Y * (Y + p) + H * (Y + p + t * H) + (Y + k + c * H) * r) / t := by
    rw [itau, iq, ey', ea, eh]; field_simp; ring
  have iF : T * ((a - h) * y + (y + (h + c * (1 - h))) * q + h * (a + c * q)) + a * c * q = s ^ 2 * F / t ^ 2 := by
    rw [iJ, iq, ea, eF, eT]; field_simp; ring
  have iU : T * (b * (a + c * q) - ((a - h) * y + (y + (h + c * (1 - h))) * q + h * (a + c * q))) + (b - a) * c * q
      = s ^ 2 * f / t ^ 2 := by
    rw [iJ, iq, eg, ea, eb, eT, ef, etV]
    have : Y + p + V ≠ 0 := etV ▸ t0.ne'
    field_simp
    ring
  have iQ : (y + (h + c * (1 - h))) * q - h * y = s ^ 2 * q' / t := by
    rw [itau, iq, ey', eh, eq']; field_simp
  have ie : y - (a - h - W) = s * (t * Y - p) / t := by rw [eP, ey']; field_simp
  have igc : b - a - c * T = s * (V - (k - H + c * H)) / t := by
    have e : s * (k - H + c * H) = c := by rw [ek]; linear_combination sz
    rw [mul_sub, e, eg, eT]; ring
  -- the three inequalities
  rw [iQ, icu, ie, ea, ← eA] at l25
  rw [iZ, iL, iF, iU, ea, ← eA] at l4
  rw [iZ, iL, igc] at l3
  have m25 : M * q' * t < s * (c + z) * A * (t * Y - p) := by
    have k0' : 0 < s ^ 2 / t ^ 2 := by positivity
    refine lt_of_mul_lt_mul_left (a := s ^ 2 / t ^ 2) ?_ k0'.le
    have e1 : s ^ 2 / t ^ 2 * (M * q' * t) = M * (s ^ 2 * q' / t) := by field_simp
    have e2 : s ^ 2 / t ^ 2 * (s * (c + z) * A * (t * Y - p))
        = s * (c + z) * (s * A / t) * (s * (t * Y - p) / t) := by field_simp
    rw [e1, e2]; exact l25
  have m4 : δ * t * (1 + V) * F < s * A * D * f := by
    have k0' : 0 < s ^ 3 / t ^ 4 := by positivity
    refine lt_of_mul_lt_mul_left (a := s ^ 3 / t ^ 4) ?_ k0'.le
    have e1 : s ^ 3 / t ^ 4 * (δ * t * (1 + V) * F) = δ * (s * (1 + V) / t) * (s ^ 2 * F / t ^ 2) := by field_simp
    have e2 : s ^ 3 / t ^ 4 * (s * A * D * f) = s * A / t * (s * D / t) * (s ^ 2 * f / t ^ 2) := by field_simp
    rw [e1, e2]; exact l4
  have m3 : δ * t * (1 + V) ≤ s * D * (V - (k - H + c * H)) := by
    have k0' : 0 < s / t ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ k0'
    have e1 : s / t ^ 2 * (δ * t * (1 + V)) = δ * (s * (1 + V) / t) := by field_simp
    have e2 : s / t ^ 2 * (s * D * (V - (k - H + c * H))) = s * D / t * (s * (V - (k - H + c * H)) / t) := by
      field_simp
    rw [e1, e2]; exact l3
  have Iδ : s * (p + t * H) < δ * t := by
    have h1 : a - W = s * (p + t * H) / t := by rw [ea, eW]; field_simp; ring
    have h2 : s * (p + t * H) / t < δ := by rw [← h1, eδ]; linarith
    rwa [div_lt_iff₀ t0] at h2
  have I0 : 0 < p + t * H := by have := mul_pos t0 H0; linarith
  -- `v > 0`
  have V0 : 0 < V := eV ▸ div_pos (mul_pos (sub_pos.2 ab) t0) s0
  have vk : k < V := by
    have B3 : (p + t * H) * (1 + V) < D * (V - (k - H + c * H)) := by
      refine lt_of_mul_lt_mul_left (a := s) ?_ s0.le
      have := mul_lt_mul_of_pos_right Iδ (show 0 < 1 + V by linarith)
      linarith
    by_contra hc
    have hc := not_lt.1 hc
    have e : D * (V - (k - H + c * H)) - (p + t * H) * (1 + V)
        = (V - k) * ((Y + p) + (t + 1) * (c + z)) - c * H * D - p * (1 + V) := by
      rw [eD, etV, ek]; ring
    have h1 : (V - k) * ((Y + p) + (t + 1) * (c + z)) ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_
      have := mul_nonneg (show 0 ≤ t + 1 by linarith) (show 0 ≤ c + z by linarith)
      linarith
    have h2 : 0 ≤ c * H * D := mul_nonneg (mul_nonneg c0.le H0.le) D0.le
    have h3 : 0 ≤ p * (1 + V) := mul_nonneg p0 (by linarith)
    linarith
  have V0 : 0 < V := k0.trans vk
  have L0 : 0 < 1 + V := by linarith
  have F0 : 0 ≤ (1 + V) * F := by
    refine mul_nonneg L0.le ?_
    have r0 : 0 ≤ r := by
      rw [er, eRn]
      refine div_nonneg ?_ Δ0.le
      have := mul_nonneg k0.le V0.le
      have := mul_nonneg d0.le (add_nonneg (mul_nonneg (show 0 ≤ Y + p by linarith) E0.le) (mul_nonneg H0.le p0))
      linarith
    have := mul_pos t0 H0
    rw [eF]
    have h1 : 0 ≤ Y * (Y + p) := mul_nonneg Y0.le (by linarith)
    have h2 : 0 ≤ H * (Y + p + t * H) := mul_nonneg H0.le (by linarith)
    have h3 : 0 ≤ (Y + k + c * H + c * (Y + p + t * H)) * r := by
      refine mul_nonneg ?_ r0
      have := mul_nonneg c0.le H0.le
      have := mul_nonneg c0.le (show 0 ≤ Y + p + t * H by linarith)
      linarith
    linarith
  have r0 : 0 ≤ r := by
    rw [er, eRn]
    refine div_nonneg ?_ Δ0.le
    have := mul_nonneg k0.le V0.le
    have := mul_nonneg d0.le (add_nonneg (mul_nonneg (show 0 ≤ Y + p by linarith) E0.le) (mul_nonneg H0.le p0))
    linarith
  have B4 : (p + t * H) * (1 + V) * F < A * D * f := by
    refine lt_of_mul_lt_mul_left (a := s) ?_ s0.le
    have h1 := mul_le_mul_of_nonneg_right Iδ.le F0
    linarith
  -- `q > 0`
  have qpos : 0 < q' := by
    have c' := cut Y0 Y1 p0 H0 c0 (show H + c ≤ k by rw [ek]; linarith) vk etV t1 ct r0 er' (by
      rw [← eF, ← ef, ← eA, ← eD]; exact B4)
    have h1 : t * H * Y < (Y + k) * r := by
      refine lt_of_mul_lt_mul_left (a := 1 + k) ?_ (by linarith)
      have h2 := mul_lt_mul_of_pos_left c' (show 0 < Y + k by linarith)
      have h3 := mul_nonneg (mul_nonneg (mul_pos t0 H0).le k0.le) E0.le
      linarith
    rw [eq']; linarith
  -- the polynomial lemma
  have C0 : 0 ≤ (1 + V) * F * q' - (1 + V) * F * (c + z) * (t * Y - p) - q' * D * f := by
    have hP := P Y p H c z (V - k) Y0 Y1 p0 H0 c0 z0 (sub_pos.2 vk)
    have e1 : k + (V - k) = V := by ring
    simp only [← ek, e1] at hP
    rw [← etV, ← eΔ, ← eRn] at hP
    have e2 : (Y + k) * Rn - t * H * Y * Δ = Δ * q' := by rw [eq', eRr]; ring
    have e3 : (Y * (Y + p) + H * (Y + p + t * H)) * Δ + (Y + k + c * H + c * (Y + p + t * H)) * Rn = Δ * F := by
      rw [eF, eRr]; ring
    have e4 : (Y + p + t * H) * (1 - Y) * Δ + (1 + V) * c * Rn - Δ * q' = Δ * f := by rw [ef, eq', eRr]; ring
    rw [e2, e3, e4, ← eA, ← eD] at hP
    have B4' : 0 < A * D * (Δ * f) - (p + t * H) * (1 + V) * (Δ * F) := by
      have := mul_pos Δ0 (sub_pos.2 B4)
      linarith
    have := hP ct t1 B4'
    refine nonneg_of_mul_nonneg_right (a := Δ ^ 2) ?_ (pow_pos Δ0 2)
    linarith
  have h1 : s * A * ((1 + V) * F - D * f) < M * t * ((1 + V) * F) := by
    have e : s * A = δ * t + M * t := by
      have e1 : s * A = a * t := by rw [ea, ← eA]; field_simp
      rw [e1, eδ]; ring
    have : s * A * ((1 + V) * F) - M * t * ((1 + V) * F) = δ * t * (1 + V) * F := by rw [e]; ring
    linarith
  have h2 := mul_lt_mul_of_pos_left h1 qpos
  have h3 := mul_le_mul_of_nonneg_right m25.le F0
  have h4 := mul_le_mul_of_nonneg_left (show (1 + V) * F * (c + z) * (t * Y - p) ≤ q' * ((1 + V) * F - D * f) by linarith)
    (mul_pos s0 A0).le
  linarith

/-- **The first comparison `R ≤ t a` is never the only one.** If the lower bound `H` is at most `A₁ = t a`, then
`A₁ < A₂`. Here `P = a - h - W` and `D = W - M`. -/
theorem second_above_first {b c h t P D : ℝ} (c0 : 0 < c) (b0 : 0 ≤ b) (hj : 0 < b + c - b * c)
    (ju : 0 < (b + c - b * c) * (1 - h) - b * t) (t0 : 0 ≤ t) (small : D + P < t + c * (1 - h))
    (le : (b + c - b * c) * (c * (1 - h) - D) - c * t * b + b * c * P ≤ 0) : c * (1 - h) * P < t * D := by
  rcases le_or_gt t P with h1 | h1
  · have h2 := mul_nonneg (mul_nonneg c0.le b0) (sub_nonneg.2 h1)
    have h3 : c * (1 - h) - D ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hj
    linarith
  · refine lt_of_mul_lt_mul_left (a := b + c - b * c) ?_ hj.le
    have h2 := mul_pos (mul_pos c0 ju) (sub_pos.2 h1)
    have h3 := mul_le_mul_of_nonneg_left le t0
    linarith

example : (1 / 2 : ℝ) * (1 - 1 / 10) * 0 < 1 / 2 * (9 / 20) :=
  second_above_first (b := 9 / 10) (c := 1 / 2) (h := 1 / 10) (t := 1 / 2) (P := 0) (D := 9 / 20) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **First certificate.** `R ≤ R*` contradicts the rows `(5)` and `(b)`. -/
theorem certificate_one {a b c h y W R L q : ℝ} (c0 : 0 < c) (c1 : c < 1) (h1 : h < 1) (y0 : 0 < y) (h0 : 0 < h)
    (eq : ((1 - c) * y + (h + c * (1 - h))) * q
      = (h + c * (1 - h)) * (b - a) + (1 - c) * ((a - h) * (b - h - y) + h * (a - h - W)))
    (r5 : (y + (h + c * (1 - h))) * L < c * (R - (a - h) * y))
    (rb : (1 - c) * ((b - h) * a - h * W) + c * (b - a) ≤ (1 - c) * R + (h + c * (1 - h)) * L)
    (up : R ≤ (a - h) * y + (y + (h + c * (1 - h))) * q) : False := by
  have d0 : 0 < 1 - c := by linarith
  have tau0 : 0 < h + c * (1 - h) := by have := mul_pos c0 (sub_pos.2 h1); linarith
  have N0 : 0 < (1 - c) * y + (h + c * (1 - h)) := by have := mul_pos d0 y0; linarith
  have ytau : 0 < y + (h + c * (1 - h)) := by linarith
  have m1 := mul_lt_mul_of_pos_left r5 tau0
  have m2 := mul_le_mul_of_nonneg_left rb ytau.le
  have m3 := mul_le_mul_of_nonneg_left up N0.le
  have e : ((1 - c) * y + (h + c * (1 - h))) * ((a - h) * y + (y + (h + c * (1 - h))) * q)
      = c * (h + c * (1 - h)) * ((a - h) * y)
        + (y + (h + c * (1 - h))) * ((1 - c) * ((b - h) * a - h * W) + c * (b - a)) := by
    linear_combination (y + (h + c * (1 - h))) * eq
  linarith

/-- **Second certificate.** `n ≥ c λ + c (r - 1) q` contradicts the rows `(5)`, `(b)` and `(c)`. Here `n = m z - h W`
with `z = a (K - 1)`, `m = b / K`, `r = (b + v) / K`. -/
theorem certificate_two {a b c h y T v K m r W R L q lam : ℝ} (c0 : 0 < c) (c1 : c < 1) (h0 : 0 < h) (hb : h < b) (h1' : h < 1)
    (y0 : 0 ≤ y) (q0 : 0 < q) (ey : W = T * y) (XW : 0 ≤ a - h) (mh : a < m) (vK : v < K) (r0 : 0 ≤ r)
    (eK : K * a = b - v * T) (em : m * K = b) (er : r * K = b + v)
    (eq : q = b - a + (1 - c) * lam)
    (el : ((1 - c) * y + (h + c * (1 - h))) * lam = (b - h) * y * (T - 1) + b * (a - h - W))
    (cert : c * lam + c * (r - 1) * q ≤ m * (b - a - v * T) - h * W)
    (r5 : (y + (h + c * (1 - h))) * L < c * (R - (a - h) * y))
    (rb : (1 - c) * ((b - h) * a - h * W) + c * (b - a) ≤ (1 - c) * R + (h + c * (1 - h)) * L)
    (rc : R ≤ a * (m - h) + (r - h) * L) : False := by
  have d0 : 0 < 1 - c := by linarith
  have emz : m * (b - a - v * T) = a * b - a * m := by linear_combination a * em - m * eK
  have res : (a - h) * y + (y + (h + c * (1 - h))) * q - a * (m - h) - c * (r - h) * q
      = m * (b - a - v * T) - h * W - c * lam - c * (r - 1) * q := by
    rw [emz, ey] at *
    linear_combination (y + h) * eq + el
  have K0 : 0 < K := by
    by_contra hc
    have hc := not_lt.1 hc
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by linarith) hc
    linarith
  have m0 : 0 < m := by linarith
  -- the coefficient `e` is positive
  have epos : 0 < y + h + c * (1 - r) := by
    by_contra hc
    have hc := not_lt.1 hc
    have er' : r = m + v / K := by
      refine mul_right_cancel₀ K0.ne' ?_
      rw [add_mul, div_mul_cancel₀ _ K0.ne', em, er]
    have vK1 : v / K < 1 := (div_lt_one K0).2 vK
    have key : (a - h) * (c * (r - 1) - h) < a * (m - h) := by
      have e : a * (m - h) - (a - h) * (c * (r - 1) - h)
          = (a - h) * ((1 - c) * m + c * (1 - v / K)) + h * (m - h) := by rw [er']; ring
      have h2 := mul_nonneg XW (add_nonneg (mul_nonneg d0.le m0.le) (mul_nonneg c0.le (sub_nonneg.2 vK1.le)))
      have h3 := mul_pos h0 (show 0 < m - h by linarith)
      linarith
    have h4 := mul_le_mul_of_nonneg_left (show y ≤ c * (r - 1) - h by linarith) XW
    have h5 := mul_nonpos_of_nonpos_of_nonneg hc q0.le
    linarith
  have ytau : 0 < y + (h + c * (1 - h)) := by have := mul_pos c0 (show 0 < 1 - h by linarith); linarith
  have Lq : L < c * q := by
    refine lt_of_mul_lt_mul_left (a := y + h + c * (1 - r)) ?_ epos.le
    have h1 := mul_le_mul_of_nonneg_left rc c0.le
    have h2 := mul_le_mul_of_nonneg_left (show a * (m - h) - (a - h) * y ≤ (y + h + c * (1 - r)) * q by linarith) c0.le
    linarith
  have cdr : 0 < c + (1 - c) * r := by have := mul_nonneg d0.le r0; linarith
  have h1 := mul_le_mul_of_nonneg_left rc d0.le
  have h2 := mul_le_mul_of_nonneg_left cert d0.le
  have h3 : (c + (1 - c) * r) * (c * q) ≤ (c + (1 - c) * r) * L := by
    have e : (c + (1 - c) * r) * (c * q) = c * (b - a) + (1 - c) * (c * lam + c * (r - 1) * q) := by
      linear_combination c * eq
    have e' : m * (b - a - v * T) - h * W = (b - h) * a - h * W - a * (m - h) := by rw [emz]; ring
    rw [e'] at h2
    linarith
  have := le_of_mul_le_mul_left h3 cdr
  linarith

set_option maxHeartbeats 1000000 in
/-- **The range `1 ≤ T`.** If the first certificate fails (`l25`), the second one holds. -/
theorem above_one {a b c h M W T y q lam v K m r : ℝ} (c0 : 0 < c) (c1 : c < 1) (h0 : 0 < h) (hb : h < b) (b1 : b < 1)
    (ab : a < b) (T1 : 1 ≤ T) (M0 : 0 < M) (MW : M < W) (WX : W ≤ a - h) (Wb : W < (b - h) * T)
    (ey : W = T * y) (cv : c ≤ v) (tT : ℝ) (etT : tT * T = M + c * (1 - h))
    (tT0 : 0 < tT)
    (Bz : (b - h + v) * (a - M) ≤ (tT + (h + c * (1 - h))) * (b - a - v * T))
    (eK : K * a = b - v * T) (em : m * K = b) (er : r * K = b + v)
    (eq : q = b - a + (1 - c) * lam)
    (el : ((1 - c) * y + (h + c * (1 - h))) * lam = (b - h) * y * (T - 1) + b * (a - h - W))
    (l25 : M * ((y + (h + c * (1 - h))) * q - h * y) < c * (1 - h) * a * (y - (a - h - W))) :
    c * lam + c * (r - 1) * q ≤ m * (b - a - v * T) - h * W := by
  have d0 : 0 < 1 - c := by linarith
  have u0 : 0 < 1 - h := by linarith
  have T0 : 0 < T := by linarith
  have v0 : 0 < v := c0.trans_le cv
  have W0 : 0 < W := M0.trans MW
  have y0 : 0 < y := pos_of_mul_pos_right (ey ▸ W0) T0.le
  have yW : y ≤ W := by
    have := mul_le_mul_of_nonneg_right T1 y0.le
    linarith
  have a0 : 0 < a := by linarith
  obtain ⟨tau, etau⟩ : ∃ x, x = h + c * (1 - h) := ⟨_, rfl⟩
  have tau0 : 0 < tau := by have := mul_pos c0 u0; linarith
  have tauc : c ≤ tau := by have := mul_nonneg h0.le d0.le; linarith
  rw [← etau] at Bz el l25
  obtain ⟨P, eP⟩ : ∃ x, x = a - h - W := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by linarith
  rw [← eP] at el l25
  obtain ⟨d, ed⟩ : ∃ x, x = a - M := ⟨_, rfl⟩
  have dh : h ≤ d := by linarith
  rw [← ed] at Bz
  obtain ⟨z, ez⟩ : ∃ x, x = b - a - v * T := ⟨_, rfl⟩
  rw [← ez] at Bz ⊢
  obtain ⟨A, eA⟩ : ∃ x, x = tT + tau := ⟨_, rfl⟩
  obtain ⟨B, eB⟩ : ∃ x, x = b - h + v := ⟨_, rfl⟩
  rw [← eA, ← eB] at Bz
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have d00 : 0 < d := h0.trans_le dh
  have z0 : 0 < z := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos B0 d00) Bz) A0.le
  -- `B > A`, hence `z ≥ δ`
  have ident : (tT + v) * (T - 1) = (1 - h - tT - (1 - b)) - (v - c) - z - (a - h - M) - c * h := by
    rw [ez]; linear_combination etT
  have sx : z + (a - h - M) + (v - c) + c * h ≤ 1 - h - tT - (1 - b) := by
    have := mul_nonneg (show 0 ≤ tT + v by linarith) (sub_nonneg.2 T1)
    linarith
  have BA1 : z + (a - h - M) + 2 * (v - c) + (2 * c - 1) * h ≤ B - A := by
    rw [eB, eA, etau]; linarith
  have BA : A < B := by
    by_contra hc
    have hc := not_lt.1 hc
    have zd : B * d ≤ A * z := by linarith
    have h1 : B * h ≤ A * z := (mul_le_mul_of_nonneg_left dh B0.le).trans zd
    have h2 : h < A := by
      have := mul_pos c0 u0
      linarith
    have h3 : 2 * c * h * A ≤ (B - A) * (A - h) := by
      have h4 := mul_le_mul_of_nonneg_left (show z + (2 * c - 1) * h ≤ B - A by linarith) A0.le
      linarith
    have h5 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hc) (sub_nonneg.2 h2.le)
    have h6 := mul_pos (mul_pos (mul_pos two_pos c0) h0) A0
    linarith
  have zd : d ≤ z := by
    have h1 := mul_le_mul_of_nonneg_right BA.le d00.le
    exact le_of_mul_le_mul_left (h1.trans Bz) A0
  -- `λ ≥ 0`
  have N0 : 0 < (1 - c) * y + tau := by have := mul_pos d0 y0; linarith
  have lam0 : 0 ≤ lam := by
    refine nonneg_of_mul_nonneg_right (a := (1 - c) * y + tau) ?_ N0
    rw [el]
    exact add_nonneg (mul_nonneg (mul_nonneg (by linarith) y0.le) (by linarith)) (mul_nonneg (by linarith) P0)
  have qg : v * T + d ≤ q := by
    have := mul_nonneg d0.le lam0
    linarith
  have vT0 : 0 < v * T := mul_pos v0 T0
  have br : v * T * (y + c) + d * tau ≤ (y + tau) * q - h * y := by
    have h1 := mul_le_mul_of_nonneg_left qg (show 0 ≤ y + tau by linarith)
    have h2 := mul_le_mul_of_nonneg_left tauc vT0.le
    have h3 := mul_le_mul_of_nonneg_right dh y0.le
    linarith
  have br0 : 0 < v * T * (y + c) + d * tau :=
    add_pos (mul_pos vT0 (by linarith)) (mul_pos d00 tau0)
  have Py : P < y := by
    by_contra hc
    have hc := not_lt.1 hc
    have h1 : 0 ≤ M * ((y + tau) * q - h * y) := mul_nonneg M0.le (by linarith)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg c0.le u0.le) a0.le) (sub_nonpos.2 hc)
    linarith
  -- the bound `p T (y + v) < u (y - P)` with `p = M / a`
  have pb : M * T * (y + v) < (1 - h) * a * (y - P) := by
    have h1 := mul_le_mul_of_nonneg_left br M0.le
    have h2 : M * (v * T * (y + c)) < c * (1 - h) * a * (y - P) := by
      have := mul_nonneg M0.le (mul_pos d00 tau0).le
      linarith
    have h3 : c * (y + v) ≤ v * (y + c) := by
      have := mul_le_mul_of_nonneg_right cv y0.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos M0 T0).le
    refine lt_of_mul_lt_mul_left (a := c) ?_ c0.le
    linarith
  have ya : y ≤ a := by linarith
  have av : a + v ≤ 1 := by
    have := mul_le_mul_of_nonneg_left T1 v0.le
    linarith
  have h1 : M * (a + v) ≤ a * a := by
    have h1 : M * (y + v) ≤ a * y := by
      have x1 : M * (y + v) ≤ M * T * (y + v) := by
        have := mul_le_mul_of_nonneg_left T1 (mul_nonneg M0.le (show 0 ≤ y + v by linarith))
        linarith
      have x2 : (1 - h) * a * (y - P) ≤ a * y := by
        have y1 := mul_le_mul_of_nonneg_left (show y - P ≤ y by linarith) (mul_nonneg u0.le a0.le)
        have y2 := mul_nonneg (mul_nonneg h0.le a0.le) y0.le
        linarith
      linarith
    have h2 : y * (a + v) ≤ a * (y + v) := by
      have := mul_le_mul_of_nonneg_right ya v0.le
      linarith
    refine le_of_mul_le_mul_left ?_ (show 0 < y + v by linarith)
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ a + v by linarith)
    have h4 := mul_le_mul_of_nonneg_left h2 a0.le
    linarith
  have va : v * a ≤ a - M := by
    refine le_of_mul_le_mul_left ?_ (show 0 < a + v by linarith)
    have := mul_le_mul_of_nonneg_left av (mul_nonneg a0.le v0.le)
    linarith
  have K0 : 0 < K := pos_of_mul_pos_left (show 0 < K * a by rw [eK]; linarith) a0.le
  have eKz : K * a = a + z := by rw [eK, ez]; ring
  have m0 : 0 < m := pos_of_mul_pos_left (em ▸ (show 0 < b by linarith)) K0.le
  have am : a < m := by
    refine lt_of_mul_lt_mul_right (a := K) ?_ K0.le
    rw [em, mul_comm, eK]; linarith
  -- `K ≥ 1 + v ≥ b + v`, so `r ≤ 1`
  have Kv : 1 + v ≤ K := by
    refine le_of_mul_le_mul_right ?_ a0
    linarith
  have r1 : r ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ K0
    rw [er]; linarith
  have q0 : 0 ≤ q := by linarith
  have crq : c * (r - 1) * q ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos c0.le (by linarith)) q0
  -- `M ≤ y`
  have My : M ≤ y := by
    have h1 : c * (W + h) ≤ (y + tau) * q - h * y := by
      have x1 : c * (W + h) ≤ v * T * y + d * tau + (d - h) * y := by
        have y1 := mul_le_mul_of_nonneg_right cv W0.le
        have y2 := mul_le_mul_of_nonneg_left tauc h0.le
        have y3 := mul_le_mul_of_nonneg_right dh tau0.le
        have y4 := mul_nonneg (sub_nonneg.2 dh) y0.le
        rw [ey] at y1 ⊢
        linarith
      have y1 := mul_le_mul_of_nonneg_left qg (show 0 ≤ y + tau by linarith)
      have y2 := mul_nonneg vT0.le tau0.le
      linarith
    have h2 : a * (y - P) ≤ (W + h) * y := by
      have eaW : a = W + h + P := by rw [eP]; ring
      have := mul_nonneg P0 (show 0 ≤ W + h + P - y by linarith)
      rw [eaW]; linarith
    have h3 := mul_le_mul_of_nonneg_left h1 M0.le
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg c0.le u0.le)
    have h5 : M * (c * (W + h)) ≤ (c * (W + h)) * ((1 - h) * y) := by linarith
    have h6 : M ≤ (1 - h) * y := by
      refine le_of_mul_le_mul_left ?_ (mul_pos c0 (show 0 < W + h by linarith))
      linarith
    have := mul_nonneg h0.le y0.le
    linarith
  -- the two cases
  have Nc : c ≤ (1 - c) * y + tau := by
    have := mul_nonneg d0.le (add_nonneg y0.le h0.le)
    linarith
  have Nl : ((1 - c) * y + tau) * lam ≤ b * (a - h - y) := by
    have h1 := mul_le_mul_of_nonneg_left (show y ≤ T * y by linarith [mul_le_mul_of_nonneg_right T1 y0.le]) h0.le
    rw [el, eP, ey]; linarith
  rcases le_or_gt (c * K) ((1 - c) * y + tau) with cK | cK
  · have h1 : c * lam ≤ m * (a - h - y) := by
      refine le_of_mul_le_mul_left ?_ K0
      have x1 := mul_le_mul_of_nonneg_right cK lam0
      have e : K * (m * (a - h - y)) = b * (a - h - y) := by rw [← em]; ring
      linarith
    have h2 : m * (a - h - y) ≤ m * z - h * W := by
      have x1 := mul_le_mul_of_nonneg_left (show (a - h - y) + h ≤ z by linarith) m0.le
      have x2 := mul_le_mul_of_nonneg_left (show W ≤ m by linarith) h0.le
      linarith
    linarith
  · have J0 : 0 < K - 1 := by linarith
    have Kc : (1 - c) * (y + h) < c * (K - 1) := by
      rw [etau] at cK; linarith
    have key : 0 ≤ b * (K * y - (a - h)) + h * (b * (K - 1) - K * W) := by
      have BKW : K * W ≤ B := by
        have h1 := mul_le_mul_of_nonneg_left WX K0.le
        have h2 := mul_nonneg h0.le J0.le
        have h3 := mul_nonneg v0.le T0.le
        rw [eB]; linarith
      obtain ⟨w, ew⟩ : ∃ x, x = (1 - c) * W / B := ⟨_, rfl⟩
      have b0 : 0 < b := by linarith
      obtain ⟨g, eg⟩ : ∃ x, x = v * T / b := ⟨_, rfl⟩
      have ewB : w * B = (1 - c) * W := by rw [ew]; field_simp
      have egb : g * b = v * T := by rw [eg]; field_simp
      have w0 : 0 ≤ w := ew ▸ div_nonneg (mul_nonneg d0.le W0.le) B0.le
      have wK : w * K ≤ 1 := by
        refine le_of_mul_le_mul_right ?_ B0
        have x1 := mul_le_mul_of_nonneg_left BKW d0.le
        have x2 := mul_nonneg c0.le B0.le
        have e : w * K * B = (1 - c) * (K * W) := by
          rw [show w * K * B = K * (w * B) by ring, ewB]; ring
        linarith
      have bW : b * W ≤ B * (W + h * T) := by
        have h1 := mul_pos h0 (show 0 < (b - h) * T + v * T - W by linarith)
        have h2 := mul_nonneg v0.le W0.le
        rw [eB]; linarith
      have Jg : w < (K - 1) * g := by
        refine lt_of_mul_lt_mul_right (a := b * B) ?_ (mul_pos b0 B0).le
        have e1 : w * (b * B) = (1 - c) * (b * W) := by
          rw [show w * (b * B) = b * (w * B) by ring, ewB]; ring
        have e2 : (K - 1) * g * (b * B) = (K - 1) * (v * T) * B := by rw [← egb]; ring
        have x1 := mul_le_mul_of_nonneg_left bW d0.le
        have x2 : (1 - c) * (W + h * T) < (K - 1) * (v * T) := by
          have y1 := mul_lt_mul_of_pos_right Kc T0
          have y2 := mul_le_mul_of_nonneg_right cv (mul_nonneg J0.le T0.le)
          rw [ey]; linarith
        have x3 := mul_lt_mul_of_pos_right x2 B0
        linarith
      -- the surplus of the failed certificate
      have s1 : M * T * (y + h * y + v) < (1 - h) * a * (y - P) + M * T * (h * y) := by linarith
      have sur : M * T * (v + h * y) < a * (1 - h) * (y * (1 - M / a * T) - P) := by
        have e : a * (1 - h) * (y * (1 - M / a * T) - P) = (1 - h) * a * (y - P) - (1 - h) * (M * T * y) := by
          field_simp
          ring
        rw [e]; linarith
      have dhT : -(d * 0) - (1 - c) * h * T ≤ B - A * T := by
        have e : B - A * T = (a - h - M) + z + (v - c) * (T + 1) + c * h - (1 - c) * h * T := by
          have : A * T = M + c * (1 - h) + tau * T := by rw [eA, add_mul, etT]
          rw [this, eB, ez, etau]; ring
        have := mul_nonneg (sub_nonneg.2 cv) (show 0 ≤ T + 1 by linarith)
        have := mul_nonneg c0.le h0.le
        linarith
      obtain ⟨p, ep⟩ : ∃ x, x = M / a := ⟨_, rfl⟩
      have pa' : p * a = M := by rw [ep]; field_simp
      have p0 : 0 ≤ p := ep ▸ div_nonneg M0.le a0.le
      have p1 : p ≤ 1 := by rw [ep, div_le_one a0]; linarith
      rw [← ep] at sur
      have JB : (1 - p) * B ≤ (K - 1) * A := by
        refine le_of_mul_le_mul_right ?_ a0
        have e : (1 - p) * B * a = B * d := by rw [ed, ← pa']; ring
        have e' : (K - 1) * A * a = A * z := by
          rw [show (K - 1) * A * a = A * (K * a - a) by ring, eKz]; ring
        linarith
      have Ky : y * (1 - p * T) - P - h * (K - 1) * w ≤ K * y - (a - h) := by
        have e : K * y - (a - h) = y * (1 - p * T) - P + y * (K - 1 - T * (1 - p)) := by rw [eP, ey]; ring
        have e1 : B * (y * (K - 1 - T * (1 - p))) + B * (h * (K - 1) * w)
            = y * ((K - 1) * (B + (1 - c) * h * T) - T * ((1 - p) * B)) := by
          rw [show B * (h * (K - 1) * w) = h * (K - 1) * (w * B) by ring, ewB, ey]; ring
        have x1 : (K - 1) * (A * T) ≤ (K - 1) * (B + (1 - c) * h * T) :=
          mul_le_mul_of_nonneg_left (by linarith) J0.le
        have x2 := mul_le_mul_of_nonneg_left JB T0.le
        have x3 : 0 ≤ B * (y * (K - 1 - T * (1 - p)) + h * (K - 1) * w) := by
          rw [mul_add, e1]; exact mul_nonneg y0.le (by linarith)
        have := nonneg_of_mul_nonneg_right x3 B0
        linarith
      have e : b * (K * y - (a - h)) + h * (b * (K - 1) - K * W)
          = b * ((K * y - (a - h)) + h * (K - 1 - K * W / b)) := by field_simp
      rw [e]
      refine mul_nonneg b0.le ?_
      have Ka : K * a ≤ b := by rw [eK]; linarith
      have hw := mul_nonneg (mul_nonneg h0.le J0.le) w0
      have g0 : 0 ≤ g := eg ▸ div_nonneg vT0.le b0.le
      have pos : 0 ≤ M * T * (v + h * y) :=
        mul_nonneg (mul_nonneg M0.le T0.le) (add_nonneg v0.le (mul_nonneg h0.le y0.le))
      rcases le_total (K - 1) 1 with J1 | J1
      · have hu : h * (1 - h) < v := by
          have h1 : (1 - c) * h < c := by
            have := mul_le_mul_of_nonneg_left J1 c0.le
            have := mul_nonneg d0.le y0.le
            linarith
          have h2 := mul_pos h0 (mul_pos h0 d0)
          have h3 : h * (1 - h) < c := by
            by_contra hc
            have := mul_le_mul_of_nonneg_right (not_lt.1 hc) (show 0 ≤ 1 + h by linarith)
            have := mul_pos h0 (mul_pos h0 h0)
            linarith
          linarith
        have ph : p * h ≤ y * (1 - p * T) - P := by
          have h1 : h * (1 - h) ≤ T * (v + h * y) := by
            have := mul_le_mul_of_nonneg_right T1 (add_nonneg v0.le (mul_nonneg h0.le y0.le))
            have := mul_nonneg h0.le y0.le
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1 M0.le
          refine le_of_mul_le_mul_left ?_ (mul_pos a0 u0)
          have e : a * (1 - h) * (p * h) = M * (h * (1 - h)) := by rw [← pa']; ring
          linarith
        have J2 : (K - 1) * g - p ≤ K - 1 - K * W / b := by
          have e : K - 1 - K * W / b = (K * (z - W) + v * T * (K - 1)) / b := by
            have : b = K * a + v * T := by rw [eK]; ring
            rw [eq_div_iff b0.ne', sub_mul, div_mul_cancel₀ _ b0.ne', ez, this]
            ring
          have e' : (K - 1) * g - p = (v * T * (K - 1) - p * b) / b := by
            rw [eg]; field_simp
          rw [e, e']
          refine div_le_div_of_nonneg_right ?_ b0.le
          have x1 := mul_le_mul_of_nonneg_left (show -M ≤ z - W by linarith) K0.le
          have x2 := mul_le_mul_of_nonneg_left Ka p0
          have x3 : p * (K * a) = K * M := by rw [← pa']; ring
          linarith
        have gw : w ≤ g := by
          have := mul_le_mul_of_nonneg_right J1 g0
          linarith
        have x1 := mul_le_mul_of_nonneg_left J2 h0.le
        have x2 := mul_le_mul_of_nonneg_left gw (mul_nonneg h0.le J0.le)
        linarith
      · have y0' : 0 ≤ y * (1 - p * T) - P := by
          refine nonneg_of_mul_nonneg_right (a := a * (1 - h)) ?_ (mul_pos a0 u0)
          linarith
        have J2 : K - 1 - 1 + g ≤ K - 1 - K * W / b := by
          have h1 : K * W / b ≤ 1 - g := by
            rw [div_le_iff₀ b0, sub_mul, egb, one_mul, ← eK]
            exact mul_le_mul_of_nonneg_left (show W ≤ a by linarith) K0.le
          linarith
        have Jw : (K - 1) * w ≤ K - 1 - 1 + g := by
          refine le_of_mul_le_mul_left ?_ J0
          have x1 : 0 ≤ (K - 1 - 1) * (K - 1 - w * K) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        have x1 := mul_le_mul_of_nonneg_left J2 h0.le
        have x2 := mul_le_mul_of_nonneg_left Jw h0.le
        linarith
    have h1 : K * (c * lam) ≤ K * (m * z - h * W) := by
      have Xy : 0 ≤ a - h - y := by linarith
      have x2 : c * lam ≤ b * (a - h - y) := by
        have N0' : 0 < (1 - c) * y + tau := N0
        refine le_of_mul_le_mul_left ?_ N0'
        have y1 := mul_le_mul_of_nonneg_left Nl c0.le
        have y2 := mul_le_mul_of_nonneg_right Nc (mul_nonneg (show 0 ≤ b by linarith) Xy)
        linarith
      have e : K * (m * z - h * W) = b * z - h * K * W := by rw [← em]; ring
      have ez' : z = a * (K - 1) := by linear_combination ez - eK
      have x3 := mul_le_mul_of_nonneg_left x2 K0.le
      have e' : b * z - h * K * W - K * (b * (a - h - y))
          = b * (K * y - (a - h)) + h * (b * (K - 1) - K * W) := by rw [ez']; ring
      linarith
    have := le_of_mul_le_mul_left h1 K0
    linarith

set_option maxHeartbeats 2000000 in
/-- The hypotheses of `above_one` are satisfiable. -/
example : (19 / 50 : ℝ) * (90 / 4823) + 19 / 50 * (91 / 200 - 1) * (142099 / 192920)
    ≤ 63 / 200 * (9 / 10 - 7 / 40 - 2 / 5 * 1) - 1 / 8 * (1 / 25) :=
  above_one (a := 7 / 40) (b := 9 / 10) (c := 19 / 50) (h := 1 / 8) (M := 1 / 500) (W := 1 / 25) (T := 1) (y := 1 / 25)
    (q := 142099 / 192920) (lam := 90 / 4823) (v := 2 / 5) (K := 20 / 7) (m := 63 / 200) (r := 91 / 200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (669 / 2000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The half `c ≤ vbar`.** Given the polynomial lemma, the system has no solution. -/
theorem no_solution_upper_half (P : PolynomialLemma) {b c h t alpha M W R L : ℝ} (B : Box b c h t alpha M)
    (cv : c ≤ vbar b c h t alpha M) : ¬ Sys b c h t alpha M W R L := by
  intro S
  have h0 := B.h0
  have hb := B.hb
  have b1 := B.b1
  have c0 := B.c0
  have c1 := B.c1
  have M0 := B.M0
  have ab := B.ab
  have MW := S.MW
  have WX := S.WX
  have u0 : 0 < 1 - h := by linarith
  have d0 : 0 < 1 - c := by linarith
  have t0 : 0 < t := (mul_pos h0 u0).trans B.t0
  have a0 : 0 < alpha := by linarith
  obtain ⟨T, hT⟩ : ∃ x, x = Tm c h t M := ⟨_, rfl⟩
  have etT : t * T = M + c * (1 - h) := by rw [hT, Tm]; field_simp
  have T0 : 0 < T := by
    refine pos_of_mul_pos_right (a := t) ?_ t0.le
    have := mul_pos c0 u0; linarith
  have cT : c < T := by
    refine lt_of_mul_lt_mul_left (a := t) ?_ t0.le
    have := mul_le_mul_of_nonneg_right B.t1 c0.le
    linarith
  have Wb : W < (b - h) * T := hT ▸ S.Wb
  have W0 : 0 < W := M0.trans MW
  obtain ⟨y, ey⟩ : ∃ x, x = W / T := ⟨_, rfl⟩
  have eW : W = T * y := by rw [ey]; field_simp
  have y0 : 0 < y := ey ▸ div_pos W0 T0
  have yb : y < b - h := by rw [ey, div_lt_iff₀ T0]; exact Wb
  obtain ⟨v, hv⟩ : ∃ x, x = vbar b c h t alpha M := ⟨_, rfl⟩
  have v0 : 0 < v := hv ▸ B.v0
  have v1 : v ≤ 1 := by rw [hv, vbar]; exact min_le_left _ _
  have cv' : c ≤ v := hv ▸ cv
  have tau0 : 0 < h + c * (1 - h) := by have := mul_pos c0 u0; linarith
  have Bz : (b - h + v) * (alpha - M) ≤ (t + (h + c * (1 - h))) * (b - alpha - v * T) := by
    have den : 0 < (t + (h + c * (1 - h))) * T + (alpha - M) :=
      add_pos (mul_pos (by linarith) T0) (by linarith)
    have : v ≤ ((t + (h + c * (1 - h))) * (b - alpha) - (b - h) * (alpha - M))
        / ((t + (h + c * (1 - h))) * T + (alpha - M)) := by rw [hv, vbar, ← hT]; exact min_le_right _ _
    rw [le_div_iff₀ den] at this
    linarith
  obtain ⟨K, hK⟩ : ∃ x, x = Kbar b c h t alpha M := ⟨_, rfl⟩
  have eK : K * alpha = b - v * T := by rw [hK, Kbar, ← hv, ← hT]; field_simp
  have vTz : 0 < b - alpha - v * T := by
    have h1 : 0 < (b - h + v) * (alpha - M) := mul_pos (by linarith) (by linarith)
    exact pos_of_mul_pos_right (h1.trans_le Bz) (by linarith)
  have K1 : 1 < K := by
    refine lt_of_mul_lt_mul_right (a := alpha) ?_ a0.le
    rw [eK]; linarith
  have K0 : 0 < K := by linarith
  obtain ⟨m, hm⟩ : ∃ x, x = b / K := ⟨_, rfl⟩
  have em : m * K = b := by rw [hm]; field_simp
  obtain ⟨r, hr⟩ : ∃ x, x = (b + v) / K := ⟨_, rfl⟩
  have er : r * K = b + v := by rw [hr]; field_simp
  have r0 : 0 ≤ r := hr ▸ div_nonneg (by linarith) K0.le
  have am : alpha < m := by
    refine lt_of_mul_lt_mul_right (a := K) ?_ K0.le
    rw [em, mul_comm, eK]
    have := mul_pos v0 T0
    linarith
  have N0 : 0 < (1 - c) * y + (h + c * (1 - h)) := by have := mul_pos d0 y0; linarith
  obtain ⟨lam, hlam⟩ : ∃ x, x = ((b - h) * y * (T - 1) + b * (alpha - h - W)) / ((1 - c) * y + (h + c * (1 - h))) :=
    ⟨_, rfl⟩
  have el : ((1 - c) * y + (h + c * (1 - h))) * lam = (b - h) * y * (T - 1) + b * (alpha - h - W) := by
    rw [hlam]; field_simp
  obtain ⟨q, eq⟩ : ∃ x, x = b - alpha + (1 - c) * lam := ⟨_, rfl⟩
  have eNq : ((1 - c) * y + (h + c * (1 - h))) * q = (h + c * (1 - h)) * (b - alpha)
      + (1 - c) * ((alpha - h) * (b - h - y) + h * (alpha - h - W)) := by
    rw [eq, eW] at *
    linear_combination (1 - c) * el
  have X0 : 0 < alpha - h := by linarith
  have q0 : 0 < q := by
    refine pos_of_mul_pos_right (a := (1 - c) * y + (h + c * (1 - h))) ?_ N0.le
    rw [eNq]
    refine add_pos_of_pos_of_nonneg (mul_pos tau0 (by linarith)) (mul_nonneg d0.le (add_nonneg ?_ ?_))
    · exact mul_nonneg X0.le (by linarith)
    · exact mul_nonneg h0.le (by linarith)
  -- the rows
  have r5 : (y + (h + c * (1 - h))) * L < c * (R - (alpha - h) * y) := by
    refine lt_of_mul_lt_mul_left (a := T) ?_ T0.le
    have hq := S.q
    rw [← hT] at hq
    have mx : max 0 (W - T * (alpha - h - W)) ≤ W :=
      max_le W0.le (by have := mul_nonneg T0.le (sub_nonneg.2 WX); linarith)
    have := mul_le_mul_of_nonneg_left mx (mul_nonneg c0.le h0.le)
    have e : T * ((y + (h + c * (1 - h))) * L) = (W + (h + c * (1 - h)) * T) * L := by rw [eW]; ring
    have e' : T * (c * (R - (alpha - h) * y)) = c * T * R - c * alpha * W + c * h * W := by rw [eW]; ring
    linarith
  have rb : (1 - c) * ((b - h) * alpha - h * W) + c * (b - alpha) ≤ (1 - c) * R + (h + c * (1 - h)) * L := by
    have l16 := S.l16
    linarith
  have rc : R ≤ alpha * (m - h) + (r - h) * L := by
    have lB := S.lB
    rw [← hK, ← hv] at lB
    refine le_of_mul_le_mul_left ?_ K0
    have e : K * (alpha * (m - h) + (r - h) * L) = alpha * b - alpha * h * K + (b + v - h * K) * L := by
      rw [← er, ← em]; ring
    linarith
  -- the first comparison is not needed
  have up : R ≤ upper c h t alpha M W := by
    rcases le_or_gt R (t * alpha) with h1 | h1
    swap
    · rcases le_max_iff.1 S.up with h2 | h2
      · exact absurd h2 (not_le.2 h1)
      · exact h2
    have low := S.low.trans h1
    rw [lower, ← hT, mul_comm t T, mul_comm T t, etT] at low
    have low' : (b + c - b * c) * (c * (1 - h) - (W - M)) - c * t * b + b * c * (alpha - h - W) ≤ 0 := by
      have : ((b + c - b * c) * (M + c * (1 - h) - W) - c * t * b + b * c * (alpha - h - W)) / c ≤ 0 := by linarith
      rw [div_le_iff₀ c0, zero_mul] at this
      linarith
    have j0 : 0 < b + c - b * c := by
      have := mul_pos (show 0 < 1 - b by linarith) c0
      linarith
    have ju : 0 < (b + c - b * c) * (1 - h) - b * t := by
      have := mul_pos (mul_pos c0 (show 0 < 1 - b by linarith)) u0
      have := mul_le_mul_of_nonneg_left B.t1 (show 0 ≤ b by linarith)
      linarith
    have small : (W - M) + (alpha - h - W) < t + c * (1 - h) := by
      have z_lt : b - alpha - v * T < b - h + v := by have := mul_pos v0 T0; linarith
      have : alpha - M < t + (h + c * (1 - h)) := by
        by_contra hc
        have hc := not_lt.1 hc
        have x1 := mul_le_mul_of_nonneg_left hc (show 0 ≤ b - h + v by linarith)
        have x2 := mul_lt_mul_of_pos_left z_lt (show 0 < t + (h + c * (1 - h)) by linarith)
        linarith
      linarith
    have s2 := second_above_first c0 (by linarith) j0 ju t0.le small low'
    refine h1.trans ?_
    rw [upper, le_div_iff₀ M0]
    have e : alpha * t * ((1 + c * (1 - h) / t) * W - c * (1 - h) / t * (alpha - h))
        = alpha * (t * W - c * (1 - h) * (alpha - h - W)) := by field_simp; ring
    have := mul_le_mul_of_nonneg_left s2.le a0.le
    rw [e]; linarith
  -- the first certificate
  have eup : upper c h t alpha M W = alpha * (t * W - c * (1 - h) * (alpha - h - W)) / M := by
    rw [upper]; field_simp; ring
  have eRs : M * ((alpha - h) * y + (y + (h + c * (1 - h))) * q)
      - alpha * (t * W - c * (1 - h) * (alpha - h - W))
      = M * ((y + (h + c * (1 - h))) * q - h * y) - c * (1 - h) * alpha * (y - (alpha - h - W)) := by
    have : t * W = (M + c * (1 - h)) * y := by rw [eW, ← etT]; ring
    rw [this]; ring
  rcases le_or_gt (upper c h t alpha M W) ((alpha - h) * y + (y + (h + c * (1 - h))) * q) with A | A
  · exact certificate_one c0 c1 (by linarith) y0 h0 eNq r5 rb (up.trans A)
  have l25 : M * ((y + (h + c * (1 - h))) * q - h * y) < c * (1 - h) * alpha * (y - (alpha - h - W)) := by
    rw [eup, lt_div_iff₀ M0] at A
    linarith
  -- the second certificate
  have two : c * lam + c * (r - 1) * q ≤ m * (b - alpha - v * T) - h * W → False := fun cert =>
    certificate_two c0 c1 h0 hb (by linarith) y0.le q0 eW X0.le am (by linarith) r0 eK em er eq el cert r5 rb rc
  rcases le_or_gt 1 T with T1 | T1
  · exact two (above_one c0 c1 h0 hb b1 ab T1 M0 MW WX Wb eW cv' t etT t0 Bz eK em er eq el l25)
  by_cases cert : c * lam + c * (r - 1) * q ≤ m * (b - alpha - v * T) - h * W
  · exact two cert
  have cert := not_le.1 cert
  -- the second certificate fails: in terms of `J₀`, `U₀`, `F₀`
  obtain ⟨J, eJ⟩ : ∃ x, x = (alpha - h) * y + (y + (h + c * (1 - h))) * q + h * (alpha + c * q) := ⟨_, rfl⟩
  obtain ⟨U, eU⟩ : ∃ x, x = b * (alpha + c * q) - J := ⟨_, rfl⟩
  obtain ⟨F, eF⟩ : ∃ x, x = T * J + alpha * c * q := ⟨_, rfl⟩
  obtain ⟨Z, eZ⟩ : ∃ x, x = alpha + c * (1 - h) + (h + c * (1 - h)) * T := ⟨_, rfl⟩
  have eZ' : Z = (t + (h + c * (1 - h))) * T + (alpha - M) := by rw [eZ]; linear_combination -etT
  have J0 : 0 < J := by
    have h1 := mul_nonneg X0.le y0.le
    have h2 := mul_pos (show 0 < y + (h + c * (1 - h)) by linarith) q0
    have h3 := mul_pos h0 (add_pos a0 (mul_pos c0 q0))
    rw [eJ]; linarith
  have F0 : 0 < F := eF ▸ add_pos (mul_pos T0 J0) (mul_pos (mul_pos a0 c0) q0)
  have res : (alpha - h) * y + (y + (h + c * (1 - h))) * q - alpha * (m - h) - c * (r - h) * q
      = m * (b - alpha - v * T) - h * W - c * lam - c * (r - 1) * q := by
    have emz : m * (b - alpha - v * T) = alpha * b - alpha * m := by linear_combination alpha * em - m * eK
    rw [emz, eW]
    rw [eW] at el
    linear_combination (y + h) * eq + el
  have f21 : 0 < alpha * U - (b - alpha) * J + v * F := by
    have h1 := mul_lt_mul_of_pos_left (show (alpha - h) * y + (y + (h + c * (1 - h))) * q - alpha * (m - h)
      - c * (r - h) * q < 0 by linarith) K0
    have e : K * alpha * ((alpha - h) * y + (y + (h + c * (1 - h))) * q - alpha * (m - h) - c * (r - h) * q)
        = -(alpha * U - (b - alpha) * J + v * F) + (K * alpha - (b - v * T)) * J := by
      have e1 : K * alpha * ((alpha - h) * y + (y + (h + c * (1 - h))) * q - alpha * (m - h) - c * (r - h) * q)
          = K * alpha * J - alpha * alpha * (m * K) - alpha * c * q * (r * K) := by rw [eJ]; ring
      rw [e1, em, er, eU, eF]; ring
    rw [show K * alpha - (b - v * T) = 0 by rw [eK, sub_self], zero_mul, add_zero] at e
    have h2 := mul_neg_of_pos_of_neg a0 (show K * ((alpha - h) * y + (y + (h + c * (1 - h))) * q - alpha * (m - h)
      - c * (r - h) * q) < 0 by linarith)
    linarith
  have vZ : v * T * Z ≤ (b - alpha) * Z - (alpha - M) * ((b - alpha) + (b - h) * T) := by
    have h1 := mul_le_mul_of_nonneg_left Bz T0.le
    have h2 : t * T = M + c * (1 - h) := etT
    have e1 : T * ((t + (h + c * (1 - h))) * (b - alpha - v * T)) = (b - alpha - v * T) * (Z - (alpha - M)) := by
      rw [eZ']; ring
    linarith
  have Z0 : 0 < Z := by
    rw [eZ']; exact add_pos (mul_pos (by linarith) T0) (by linarith)
  have l3 : (alpha - M) * ((b - alpha) + (b - h) * T) ≤ Z * (b - alpha - c * T) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cv' T0.le) Z0.le
    linarith
  have l4 : (alpha - M) * ((b - alpha) + (b - h) * T) * F < alpha * Z * (T * U + (b - alpha) * c * q) := by
    have h1 := mul_pos (mul_pos T0 Z0) f21
    have h2 := mul_le_mul_of_nonneg_right vZ F0.le
    have e : T * Z * (alpha * U - (b - alpha) * J + v * F) = alpha * Z * (T * U + (b - alpha) * c * q)
        - (b - alpha) * Z * F + v * T * Z * F := by rw [eF]; ring
    linarith
  rw [eZ] at l3 l4
  rw [eF, eU, eJ] at l4
  exact below_one P c0 h0 b1 ab T0 cT T1 M0 MW WX Wb rfl eW eNq l3 l4 l25


end MinimalityExtra.TricappedMiddleRange
