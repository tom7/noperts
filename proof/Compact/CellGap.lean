module

public import Compact.Corners
public import Compact.LeafSpec

@[expose] public section

/-!
# The multipliers in the cell

For a pose in the cell, the contribution of the multipliers is at most 0 (`mult_nonpos`). `LeafGood.lean` uses this for all poses of a box.
-/

namespace Compact

open scoped Matrix

open Kernel Finset

variable {μ : Mul} {d al : ℕ} {ν : ℕ → ℕ → ℤ} {w : ℕ → ℝ}

/-- A coordinate of the combination of the corner views. -/
noncomputable def cmb (w : ℕ → ℝ) (g : ℕ → ℤ) : ℝ := ∑ v ∈ range 4, w v * g v

/-- The combination of the corner views. -/
noncomputable def cN (w : ℕ → ℝ) (ν : ℕ → ℕ → ℤ) : Fin 3 → ℝ := fun i => cmb w (ν i)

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
  ![536870912 * (μ.m1 * ν 0 v + (μ.m2 * ν 1 v + μ.m3 * ν 2 v)),
    536870912 * ((μ.a0 + μ.m0) * ν 0 v + (μ.m2 * ν 2 v - μ.m3 * ν 1 v)),
    536870912 * ((μ.a1 + μ.m3) * ν 0 v + (μ.m0 * ν 1 v - μ.m1 * ν 2 v)),
    536870912 * ((μ.a2 - μ.m2) * ν 0 v + (μ.m1 * ν 1 v + μ.m0 * ν 2 v))]
/-- The coefficient of `-|t|`. -/
noncomputable def kM (d : ℕ) (μ : Mul) (al : ℕ) (ν : ℕ → ℕ → ℤ) (v : ℕ) : ℝ :=
  (8796093022208 * μ.av + 268435456 * μ.mv * (268435456 / al + 1 : ℕ)) + μ.mv * al * (d * ((ν 0 v : ℝ) ^ 2 + (ν 1 v : ℝ) ^ 2 + (ν 2 v : ℝ) ^ 2))

theorem Mz_real (t u0 u1 u2 a : ℤ) (v : ℕ) :
    (Mz d μ al ν t u0 u1 u2 a v : ℝ) = lM μ ν v 0 * t + (lM μ ν v 1 * u0 + (lM μ ν v 2 * u1 + lM μ ν v 3 * u2)) - a * kM d μ al ν v := by
  unfold Mz lM kM
  generalize 268435456 / al + 1 = be
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring

/-- **In the cell the multipliers contribute at most 0.** -/
theorem mult_nonpos (h0 : ν 0 = fun _ => 16384) (ha : 4096 ≤ al) (hw : ∀ v, 0 ≤ w v) (h1 : ∑ v ∈ range 4, w v = 1) {t a : ℝ} {u : Fin 3 → ℝ} (hta : |t| ≤ a)
    (hc : μ.Holds d (cN w ν) t u) :
    ∑ v ∈ range 4, w v * (lM μ ν v 0 * t + (lM μ ν v 1 * u 0 + (lM μ ν v 2 * u 1 + lM μ ν v 3 * u 2)) - a * kM d μ al ν v) ≤ 0 := by
  have q0 := cmb_sq hw h1 (ν 0); have q1 := cmb_sq hw h1 (ν 1); have q2 := cmb_sq hw h1 (ν 2)
  have hal : (0 : ℝ) < al := by exact_mod_cast (by norm_num : 0 < 4096).trans_le ha
  have hbe : (268435456 : ℝ) ≤ al * ((268435456 / al + 1 : ℕ) : ℝ) := by
    have : 268435456 ≤ al * (268435456 / al + 1) := by
      have := Nat.div_add_mod 268435456 al
      have := Nat.mod_lt 268435456 (show 0 < al from (by norm_num : 0 < 4096).trans_le ha)
      rw [mul_add, mul_one]; omega
    exact_mod_cast this
  set sq := ∑ v ∈ range 4, w v * (ν 0 v : ℝ) ^ 2 + ∑ v ∈ range 4, w v * (ν 1 v : ℝ) ^ 2 + ∑ v ∈ range 4, w v * (ν 2 v : ℝ) ^ 2 with hsq
  have hN : cmb w (ν 0) = 16384 := by unfold cmb; rw [h0, ← sum_mul, h1]; norm_num
  have e : ∑ v ∈ range 4, w v * (lM μ ν v 0 * t + (lM μ ν v 1 * u 0 + (lM μ ν v 2 * u 1 + lM μ ν v 3 * u 2)) - a * kM d μ al ν v) =
      536870912 * (cmb w (ν 0) * (μ.a0 * u 0 + μ.a1 * u 1 + μ.a2 * u 2) + (t * (cN w ν ⬝ᵥ ![(μ.m1 : ℝ), μ.m2, μ.m3]) +
        u ⬝ᵥ ((μ.m0 : ℝ) • cN w ν + ![(μ.m1 : ℝ), μ.m2, μ.m3] ⨯₃ cN w ν))) -
      a * (8796093022208 * μ.av) - a * (μ.mv * (268435456 * ((268435456 / al + 1 : ℕ) : ℝ) + al * (d * sq))) := by
    rw [hsq]
    unfold lM kM
    generalize 268435456 / al + 1 = be
    simp only [cN, cmb, dotProduct, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sum_range_succ, sum_range_zero] at h1 ⊢
    linear_combination (-a * (8796093022208 * μ.av + 268435456 * μ.mv * be)) * h1
  rw [e, hN]
  generalize ((268435456 / al + 1 : ℕ) : ℝ) = be at hbe ⊢
  have hY := Real.sq_sqrt (show 0 ≤ (d : ℝ) * (cN w ν ⬝ᵥ cN w ν) from mul_nonneg (Nat.cast_nonneg d) (sum_nonneg fun i _ => mul_self_nonneg _))
  have hY0 := Real.sqrt_nonneg ((d : ℝ) * (cN w ν ⬝ᵥ cN w ν))
  have g := hc.flip _ hY0 hY
  set Y := Real.sqrt ((d : ℝ) * (cN w ν ⬝ᵥ cN w ν))
  have key : 536870912 * Y ≤ 268435456 * be + al * (d * sq) := by
    have h : 536870912 * Y ≤ 268435456 * be + al * Y ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hal
      nlinarith [sq_nonneg (al * Y - 268435456)]
    have : al * Y ^ 2 ≤ al * (d * sq) := mul_le_mul_of_nonneg_left (by
      rw [hY]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
      simp only [cN, dotProduct, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; linarith) hal.le
    linarith
  have hY1 : 536870912 * (|t| * Y) ≤ a * (268435456 * be + al * (d * sq)) := by
    have := mul_le_mul hta key (by positivity) ((abs_nonneg t).trans hta)
    linarith
  have g1 := mul_le_mul_of_nonneg_left hY1 (Int.cast_nonneg (R := ℝ) hc.mv)
  have g0 := mul_le_mul_of_nonneg_left hta (Int.cast_nonneg (R := ℝ) hc.av)
  linarith [hc.turn]

end Compact

end
