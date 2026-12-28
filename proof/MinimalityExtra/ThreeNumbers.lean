module

public import MinimalityExtra.ThreeNumbersBoxes

/-!
# An inequality in three numbers: one of two quotients is larger than a third one

The numbers are `ρ`, `t` and `τ`. The theorem `lt_max_of_three_numbers` says that `J₀ < max B₁ B₂` under some polynomial constraints. Without the two maximum operations, the claim is a
disjunction of two polynomial inequalities. We refute the opposite with the box certificates of `MinimalityExtra.BoxCertificate`: ten boxes in the variables `f = t / (t + ρ)`, `m = t + ρ` and `τ`.
-/

@[expose] public section

namespace MinimalityExtra.ThreeNumbers

open BoxCertificate Term

/-- A product with a smaller nonnegative factor on the left stays below a nonnegative bound. -/
theorem mul_le_of_smaller {a b A C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hC : 0 ≤ C) (h : b * A ≤ C) : a * A ≤ C := by
  rcases le_or_gt 0 A with k | k
  · exact (mul_le_mul_of_nonneg_right hab k).trans h
  · exact (mul_nonpos_of_nonneg_of_nonpos ha k.le).trans hC

/-- **The inequality in three numbers.** -/
theorem lt_max_of_three_numbers (ρ t τ : ℝ) (hρ : 0 < ρ) (ht : 0 < t) (htu : t < 1 - ρ) (hτ : 1 / 2 ≤ τ) (hτ1 : τ ≤ 1)
    (h : (t + max (ρ / τ) ((1 - ρ) * τ - t)) * (ρ + (1 - ρ) * τ) ≤ (1 - ρ) * (1 - ρ - t)) :
    let u := 1 - ρ
    let L₀ := u * τ
    let g := 1 + L₀
    let K := g - t
    let s₀ := max (ρ / τ) (L₀ - t)
    let L₂ := 3.15 * (s₀ + u / 2) + 1.4 / 2 * (1 + ρ) * t - t / K
    let H₀ := (1 + ρ) * g * K + 2 * ρ * g - u * t
    let J₀ := g + t / ρ * H₀ / (K * L₂)
    let B₁ := 1 / τ + u * t / ρ + (ρ + L₀) * t / K
    let B₂ := K / (1 - t - τ * L₀)
    J₀ < max B₁ B₂ := by
  intro u L₀ g K s₀ L₂ H₀ J₀ B₁ B₂
  have τ0 : 0 < τ := by linarith
  have u0 : 0 < u := by simp only [u]; linarith
  have L00 : 0 < L₀ := mul_pos u0 τ0
  have R0 : 0 ≤ ρ + L₀ := by linarith
  have h' : (t + s₀) * (ρ + L₀) ≤ u * (u - t) := h
  have s1 : ρ / τ ≤ s₀ := le_max_left _ _
  have s2 : L₀ - t ≤ s₀ := le_max_right _ _
  -- the two constraints without the maximum
  have G2 : 0 ≤ u - t - τ * (ρ + L₀) := by
    have a : L₀ * (ρ + L₀) ≤ (t + s₀) * (ρ + L₀) := mul_le_mul_of_nonneg_right (by linarith) R0
    have b : u * (τ * (ρ + L₀)) ≤ u * (u - t) := by
      refine le_of_eq_of_le ?_ (a.trans h')
      simp only [L₀]; ring
    linarith [le_of_mul_le_mul_left b u0]
  have G1 : 0 ≤ τ * u * (u - t) - (ρ + τ * t) * (ρ + L₀) := by
    have a : (t + ρ / τ) * (ρ + L₀) ≤ u * (u - t) := (mul_le_mul_of_nonneg_right (by linarith) R0).trans h'
    have b := mul_le_mul_of_nonneg_left a τ0.le
    have c : τ * ((t + ρ / τ) * (ρ + L₀)) = (ρ + τ * t) * (ρ + L₀) := by field_simp; ring
    linarith
  have tu : t ≤ 3 / 4 * u := by
    have a : 1 / 4 * u ≤ τ * (ρ + L₀) := by
      have b : 1 / 2 * u ≤ L₀ := by
        have := mul_le_mul_of_nonneg_left hτ u0.le
        simp only [L₀]; linarith
      have := mul_le_mul hτ (show 1 / 2 * u ≤ ρ + L₀ by linarith) (by linarith) τ0.le
      linarith
    linarith
  have u1 : u ≤ 1 := by simp only [u]; linarith
  have t1 : t < 1 := by linarith
  have K34 : 3 / 4 ≤ K := by
    have : 1 / 2 * u ≤ L₀ := by
      have := mul_le_mul_of_nonneg_left hτ u0.le
      simp only [L₀]; linarith
    simp only [K, g]; linarith
  have K0 : 0 < K := by linarith
  have D0 : 0 < 1 - t - τ * L₀ := by
    have a : u - t - τ * (ρ + L₀) + ρ + τ * ρ = 1 - t - τ * L₀ := by simp only [u]; ring
    linarith [mul_nonneg τ0.le hρ.le]
  have H0 : 0 ≤ H₀ := by
    have a : u * t ≤ (1 + ρ) * g * K := by
      have b : u * t ≤ 1 * (3 / 4) := mul_le_mul u1 (by linarith) ht.le zero_le_one
      have c : 1 * 1 ≤ (1 + ρ) * g := mul_le_mul (by linarith) (by simp only [g]; linarith) zero_le_one (by linarith)
      have d := mul_le_mul c K34 (by norm_num) (by linarith)
      linarith
    have : 0 ≤ 2 * ρ * g := mul_nonneg (by linarith) (by simp only [g]; linarith)
    simp only [H₀]; linarith
  -- the number `L = K * L₂` and its two lower bounds
  set L := K * (3.15 * (s₀ + u / 2) + 1.4 / 2 * (1 + ρ) * t) - t with hL
  set a := K * (3.15 * (ρ / τ + u / 2) + 1.4 / 2 * (1 + ρ) * t) - t with ha
  set b := K * (3.15 * (L₀ - t + u / 2) + 1.4 / 2 * (1 + ρ) * t) - t with hb
  have aL : a ≤ L := by
    simp only [ha, hL]
    have := mul_le_mul_of_nonneg_left s1 K0.le
    linarith
  have bL : b ≤ L := by
    simp only [hb, hL]
    have := mul_le_mul_of_nonneg_left s2 K0.le
    linarith
  have b0 : 0 < b := by
    have c : 1.3 * u ≤ 3.15 * (L₀ - t + u / 2) + 1.4 / 2 * (1 + ρ) * t := by
      have := mul_nonneg hρ.le ht.le
      have : 1 / 2 * u ≤ L₀ := by
        have := mul_le_mul_of_nonneg_left hτ u0.le
        simp only [L₀]; linarith
      linarith
    have d := mul_le_mul K34 c (by linarith) K0.le
    simp only [hb]; linarith
  have a0 : 0 < a := by
    have c : 1.57 * u ≤ 3.15 * (ρ / τ + u / 2) + 1.4 / 2 * (1 + ρ) * t := by
      have := mul_nonneg hρ.le ht.le
      have := div_nonneg hρ.le τ0.le
      linarith
    have d := mul_le_mul K34 c (by linarith) K0.le
    simp only [ha]; linarith
  have L0' : 0 < L := b0.trans_le bL
  have J : J₀ = g + t * H₀ / (ρ * L) := by
    have : K * L₂ = L := by
      simp only [L₂, hL]; field_simp
    simp only [J₀, this, div_mul_eq_mul_div, div_div]
  by_contra hc
  rw [not_lt, max_le_iff] at hc
  obtain ⟨c1, c2⟩ := hc
  rw [J] at c1 c2
  -- the two polynomial inequalities
  have P1 : L * (ρ * K * (1 - τ * g) + τ * t * (u * K + ρ * (ρ + L₀))) ≤ τ * t * K * H₀ := by
    have e : g + t * H₀ / (ρ * L) - B₁ = (τ * t * K * H₀ - L * (ρ * K * (1 - τ * g) + τ * t * (u * K + ρ * (ρ + L₀)))) / (ρ * L * τ * K) := by
      simp only [B₁]
      field_simp
      ring
    have := e ▸ sub_nonneg.2 c1
    rw [le_div_iff₀ (by positivity), zero_mul] at this
    linarith
  have P2 : L * (ρ * L₀ * (t + τ * g)) ≤ (1 - t - τ * L₀) * t * H₀ := by
    have e : g + t * H₀ / (ρ * L) - B₂ = ((1 - t - τ * L₀) * t * H₀ - L * (ρ * L₀ * (t + τ * g))) / (ρ * L * (1 - t - τ * L₀)) := by
      have := D0.ne'
      simp only [B₂]
      field_simp
      simp only [K, g]
      ring
    have := e ▸ sub_nonneg.2 c2
    rw [le_div_iff₀ (mul_pos (mul_pos hρ L0') D0), zero_mul] at this
    linarith
  -- the point of the box
  set m := t + ρ with hm
  set f := t / m with hf
  have m0 : 0 < m := by linarith
  have et : t = f * m := by rw [hf, div_mul_cancel₀ _ m0.ne']
  have er : ρ = (1 - f) * m := by rw [sub_mul, one_mul, ← et, hm]; ring
  have f0 : 0 ≤ f := div_nonneg ht.le m0.le
  have f1 : f ≤ 1 := (div_le_one m0).2 (by linarith)
  -- the factor `m` is removed from the rows
  set A1 := τ * f * (u * K + ρ * (ρ + L₀)) + (1 - f) * K * (1 - τ * g) with hA1
  set C1 := τ * f * K * H₀ with hC1
  set A2 := (1 - f) * L₀ * (t + τ * g) with hA2
  set C2 := (1 - t - τ * L₀) * f * H₀ with hC2
  have Q1 : L * A1 ≤ C1 := by
    refine le_of_mul_le_mul_left ?_ m0
    have x : ρ * K * (1 - τ * g) + τ * t * (u * K + ρ * (ρ + L₀)) = m * A1 := by
      rw [hA1]; linear_combination K * (1 - τ * g) * er + τ * (u * K + ρ * (ρ + L₀)) * et
    have y : τ * t * K * H₀ = m * C1 := by rw [hC1]; linear_combination τ * K * H₀ * et
    rw [x, y] at P1; linarith
  have Q2 : L * A2 ≤ C2 := by
    refine le_of_mul_le_mul_left ?_ m0
    have x : ρ * L₀ * (t + τ * g) = m * A2 := by rw [hA2]; linear_combination L₀ * (t + τ * g) * er
    have y : (1 - t - τ * L₀) * t * H₀ = m * C2 := by rw [hC2]; linear_combination (1 - t - τ * L₀) * H₀ * et
    rw [x, y] at P2; linarith
  have C10 : 0 ≤ C1 := mul_nonneg (mul_nonneg (mul_nonneg τ0.le f0) K0.le) H0
  have C20 : 0 ≤ C2 := mul_nonneg (mul_nonneg D0.le f0) H0
  have N1 := mul_le_of_smaller a0.le aL C10 Q1
  have N2 := mul_le_of_smaller b0.le bL C10 Q1
  have N3 := mul_le_of_smaller a0.le aL C20 Q2
  have N4 := mul_le_of_smaller b0.le bL C20 Q2
  -- the rows in the variables `f`, `m`, `τ`
  have er' : (1 - f) * m = ρ := er.symm
  have et' : f * m = t := et.symm
  have eL : 126 * ρ + 63 * τ * (1 - ρ) + 28 * (1 + ρ) * τ * t = 40 * τ * (3.15 * (ρ / τ + u / 2) + 1.4 / 2 * (1 + ρ) * t) := by
    simp only [u]; field_simp; ring
  have key := cover.sound (D := 8) (W := ![1, 0, 0]) (z := [f, m, τ]) (by norm_num) (fun l => by fin_cases l <;> norm_num) check_cover
    (by simp only [InBox]; push_cast; refine ⟨?_, ?_, ?_, trivial⟩ <;> constructor <;> linarith) (by
      simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      simp only [Row.val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, val_mul, val_sub, val_add, val_num, val_var, List.getD_cons_zero, List.getD_cons_succ,
        Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero, er', et']
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine (mul_nonneg (show (0 : ℝ) ≤ 40 * τ by linarith) (sub_nonneg.2 N1)).trans_eq ?_
        rw [eL, ha, hC1, hA1]; simp only [K, g, L₀, u, H₀]; ring
      · refine (mul_nonneg (show (0 : ℝ) ≤ 40 by norm_num) (sub_nonneg.2 N2)).trans_eq ?_
        rw [hb, hC1, hA1]; simp only [K, g, L₀, u, H₀]; ring
      · refine (mul_nonneg (show (0 : ℝ) ≤ 40 * τ by linarith) (sub_nonneg.2 N3)).trans_eq ?_
        rw [eL, ha, hC2, hA2]; simp only [K, g, L₀, u, H₀]; ring
      · refine (mul_nonneg (show (0 : ℝ) ≤ 40 by norm_num) (sub_nonneg.2 N4)).trans_eq ?_
        rw [hb, hC2, hA2]; simp only [K, g, L₀, u, H₀]; ring
      · exact G1
      · exact G2)
  simp only [Row.val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, val_num, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at key
  linarith

end MinimalityExtra.ThreeNumbers
