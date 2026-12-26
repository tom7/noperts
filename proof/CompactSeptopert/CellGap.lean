module

public import CompactSeptopert.Box
public import CompactSeptopert.LeafSpec

@[expose] public section

/-!
# The multipliers in the cell

For a pose in the cell, the contribution of the multipliers is at most 0 (`mult_nonpos`). `LeafGood.lean` uses this for all poses of a box.
-/

set_option linter.concreteInstances false

namespace CompactSeptopert

open scoped Matrix

/-! ### Scaling -/

theorem Cell.scale {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} (h : Cell n q₀ u) {c k : ℝ} (hk : 0 ≤ k) : Cell (c • n) (k * q₀) (k • u) := by
  refine ⟨?_, fun i => ?_⟩
  · have := mul_le_mul_of_nonneg_left h.sum hk
    rw [abs_mul, abs_of_nonneg hk]
    refine le_of_eq_of_le ?_ this
    rw [← abs_of_nonneg hk, ← abs_mul, abs_of_nonneg hk]; simp only [Pi.smul_apply, smul_eq_mul]; congr 1; ring
  · have := mul_le_mul_of_nonneg_left (h.mirror i) (sq_nonneg (c * k))
    simp only [smul_dotProduct, dotProduct_smul, map_smul, smul_eq_mul]
    refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> ring

variable [Solid]

theorem good_of_scale {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (h : Good (c • n) (k * q₀) (k • u)) : Good n q₀ u := by
  rintro ⟨τ, hτ⟩
  refine h ⟨(k ^ 2) • τ, fun d hd hd0 i => ?_⟩
  have hd' : d ⬝ᵥ n = 0 := by
    rw [dotProduct_smul, smul_eq_mul] at hd; exact (mul_eq_zero.mp hd).resolve_left hc
  obtain ⟨j, hj⟩ := hτ d hd' hd0 i
  refine ⟨j, ?_⟩
  have e1 : turn (k * q₀) (k • u) (vR i) = (k ^ 2) • turn q₀ u (vR i) := by
    funext j
    simp only [turn, smul_dotProduct, dotProduct_smul, map_smul, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : qsq (k * q₀) (k • u) = k ^ 2 * qsq q₀ u := by
    unfold qsq; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [e1, e2, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_add, mul_assoc]
  exact mul_lt_mul_of_pos_left hj (by positivity)

/-! ### The contribution of the multipliers -/

open Kernel Finset

variable {μ : Mul} {ν : ℕ → ℕ → ℤ} {w : ℕ → ℝ}

/-- A coordinate of the combination of the corner views. -/
noncomputable def cmb (w : ℕ → ℝ) (g : ℕ → ℤ) : ℝ := ∑ v ∈ range 4, w v * g v

/-- The combination of the corner views. -/
noncomputable def cN (w : ℕ → ℝ) (ν : ℕ → ℕ → ℤ) : Fin 3 → ℝ := fun i => cmb w (ν i)

omit [Solid] in
theorem cmb_sq (hw : ∀ v, 0 ≤ w v) (h1 : ∑ v ∈ range 4, w v = 1) (g : ℕ → ℤ) : cmb w g ^ 2 ≤ ∑ v ∈ range 4, w v * (g v : ℝ) ^ 2 := by
  have h : 0 ≤ ∑ v ∈ range 4, w v * ((g v : ℝ) - cmb w g) ^ 2 := sum_nonneg fun v _ => mul_nonneg (hw v) (sq_nonneg _)
  have e : ∑ v ∈ range 4, w v * ((g v : ℝ) - cmb w g) ^ 2 = ∑ v ∈ range 4, w v * (g v : ℝ) ^ 2 - 2 * cmb w g * cmb w g + cmb w g ^ 2 * ∑ v ∈ range 4, w v := by
    generalize hc : cmb w g = c
    conv_rhs => rw [show 2 * c * c = 2 * c * cmb w g by rw [hc]]
    unfold cmb; simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [e, h1] at h; linarith

/-- The coefficients of the linear function of `(t, u)` that the multipliers contribute, for the corner view `v`. -/
noncomputable def lM (μ : Mul) (ν : ℕ → ℕ → ℤ) (v : ℕ) : Fin 4 → ℝ :=
  ![536870912 * ((μ.v3 - μ.v2) * ν 0 v + ((μ.v1 - μ.v3) * ν 1 v + (μ.v2 - μ.v1) * ν 2 v)),
    536870912 * (μ.v0 * 16384 + ((μ.v1 - μ.v3) * ν 2 v - (μ.v2 - μ.v1) * ν 1 v)),
    536870912 * (μ.v0 * 16384 + ((μ.v2 - μ.v1) * ν 0 v - (μ.v3 - μ.v2) * ν 2 v)),
    536870912 * (μ.v0 * 16384 + ((μ.v3 - μ.v2) * ν 1 v - (μ.v1 - μ.v3) * ν 0 v))]
/-- The coefficient of `-|t|`. -/
noncomputable def kM (μ : Mul) (ν : ℕ → ℕ → ℤ) (v : ℕ) : ℝ :=
  (8796093022208 * |(μ.v0 : ℝ)| + 268435456 * (|(μ.v1 : ℝ)| + (|(μ.v2 : ℝ)| + |(μ.v3 : ℝ)|)) * (268435456 / μ.al + 1 : ℕ)) +
    (|(μ.v1 : ℝ)| + (|(μ.v2 : ℝ)| + |(μ.v3 : ℝ)|)) * μ.al * (2 * ((ν 0 v : ℝ) ^ 2 + (ν 1 v : ℝ) ^ 2 + (ν 2 v : ℝ) ^ 2))

omit [Solid] in
theorem Mz_real (t u0 u1 u2 a : ℤ) (v : ℕ) :
    (Mz μ ν t u0 u1 u2 a v : ℝ) = lM μ ν v 0 * t + (lM μ ν v 1 * u0 + (lM μ ν v 2 * u1 + lM μ ν v 3 * u2)) - a * kM μ ν v := by
  unfold Mz lM kM
  generalize 268435456 / μ.al + 1 = be
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring

omit [Solid] in
/-- **In the cell the multipliers contribute at most 0.** -/
theorem mult_nonpos (hμ : μ.Valid) (hw : ∀ v, 0 ≤ w v) (h1 : ∑ v ∈ range 4, w v = 1) {t a : ℝ} {u : Fin 3 → ℝ} (ha : |t| ≤ a) (hc : Cell (cN w ν) t u) :
    ∑ v ∈ range 4, w v * (lM μ ν v 0 * t + (lM μ ν v 1 * u 0 + (lM μ ν v 2 * u 1 + lM μ ν v 3 * u 2)) - a * kM μ ν v) ≤ 0 := by
  have q0 := cmb_sq hw h1 (ν 0); have q1 := cmb_sq hw h1 (ν 1); have q2 := cmb_sq hw h1 (ν 2)
  have hal : (0 : ℝ) < μ.al := by exact_mod_cast (by norm_num : 0 < 4096).trans_le hμ.bal
  have hbe : (268435456 : ℝ) ≤ μ.al * ((268435456 / μ.al + 1 : ℕ) : ℝ) := by
    have : 268435456 ≤ μ.al * (268435456 / μ.al + 1) := by
      have := Nat.div_add_mod 268435456 μ.al
      have := Nat.mod_lt 268435456 (show 0 < μ.al from (by norm_num : 0 < 4096).trans_le hμ.bal)
      rw [mul_add, mul_one]; omega
    exact_mod_cast this
  set sq := ∑ v ∈ range 4, w v * (ν 0 v : ℝ) ^ 2 + ∑ v ∈ range 4, w v * (ν 1 v : ℝ) ^ 2 + ∑ v ∈ range 4, w v * (ν 2 v : ℝ) ^ 2 with hsq
  have e : ∑ v ∈ range 4, w v * (lM μ ν v 0 * t + (lM μ ν v 1 * u 0 + (lM μ ν v 2 * u 1 + lM μ ν v 3 * u 2)) - a * kM μ ν v) =
      536870912 * (μ.v0 * 16384 * (u 0 + u 1 + u 2) + (t * ((μ.v3 - μ.v2) * cmb w (ν 0) + ((μ.v1 - μ.v3) * cmb w (ν 1) + (μ.v2 - μ.v1) * cmb w (ν 2))) +
        (u 0 * ((μ.v1 - μ.v3) * cmb w (ν 2) - (μ.v2 - μ.v1) * cmb w (ν 1)) + (u 1 * ((μ.v2 - μ.v1) * cmb w (ν 0) - (μ.v3 - μ.v2) * cmb w (ν 2)) +
          u 2 * ((μ.v3 - μ.v2) * cmb w (ν 1) - (μ.v1 - μ.v3) * cmb w (ν 0)))))) -
      a * (8796093022208 * |(μ.v0 : ℝ)|) - a * ((|(μ.v1 : ℝ)| + (|(μ.v2 : ℝ)| + |(μ.v3 : ℝ)|)) * (268435456 * ((268435456 / μ.al + 1 : ℕ) : ℝ) + μ.al * (2 * sq))) := by
    rw [hsq]
    unfold lM kM cmb
    generalize 268435456 / μ.al + 1 = be
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sum_range_succ, sum_range_zero] at h1 ⊢
    linear_combination (536870912 * (μ.v0 * 16384 * (u 0 + u 1 + u 2)) - a * (8796093022208 * |(μ.v0 : ℝ)| +
      268435456 * (|(μ.v1 : ℝ)| + (|(μ.v2 : ℝ)| + |(μ.v3 : ℝ)|)) * be)) * h1
  rw [e]
  generalize ((268435456 / μ.al + 1 : ℕ) : ℝ) = be at hbe ⊢
  set N0 := cmb w (ν 0) with hN0
  set N1 := cmb w (ν 1) with hN1
  set N2 := cmb w (ν 2) with hN2
  set Y := Real.sqrt (2 * (N0 ^ 2 + N1 ^ 2 + N2 ^ 2)) with hYd
  have hY : Y ^ 2 = 2 * (N0 ^ 2 + N1 ^ 2 + N2 ^ 2) := Real.sq_sqrt (by positivity)
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have key : 536870912 * Y ≤ 268435456 * be + μ.al * (2 * sq) := by
    have a : 536870912 * Y ≤ 268435456 * be + μ.al * Y ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hal
      nlinarith [sq_nonneg (μ.al * Y - 268435456)]
    have b : μ.al * Y ^ 2 ≤ μ.al * (2 * sq) := mul_le_mul_of_nonneg_left (by rw [hY]; linarith) hal.le
    linarith
  -- the four functions of the cell
  have c : ∀ i, |t * ((cN w ν) ⬝ᵥ mir i) + u ⬝ᵥ (mir i ⨯₃ cN w ν)| ≤ |t| * Y := by
    intro i
    refine abs_le_of_sq_le_sq ((hc.mirror i).trans_eq ?_) (mul_nonneg (abs_nonneg t) hY0)
    rw [mul_pow, hY, sq_abs]; simp [cN, dotProduct, Fin.sum_univ_three, hN0, hN1, hN2]; ring
  have p : ∀ {v x X : ℝ}, |x| ≤ X → v * x ≤ |v| * X := fun {v x X} h =>
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg v))
  have d0 := p (v := μ.v0) hc.sum
  have d1 := p (v := μ.v1) (c 0)
  have d2 := p (v := μ.v2) (c 1)
  have d3 := p (v := μ.v3) (c 2)
  simp [cN, dotProduct, Fin.sum_univ_three, mir, crossProduct, ← hN0, ← hN1, ← hN2] at d1 d2 d3
  have a0 : 0 ≤ a := (abs_nonneg t).trans ha
  have g0 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 8796093022208 * |(μ.v0 : ℝ)| by positivity)
  have hK : 0 ≤ |(μ.v1 : ℝ)| + (|(μ.v2 : ℝ)| + |(μ.v3 : ℝ)|) := by positivity
  generalize |(μ.v1 : ℝ)| = w1 at *; generalize |(μ.v2 : ℝ)| = w2 at *; generalize |(μ.v3 : ℝ)| = w3 at *
  have g1 := mul_le_mul ha (mul_le_mul_of_nonneg_left key hK) (by positivity) a0
  linarith [d0, d1, d2, d3, g0, g1]

end CompactSeptopert

end
