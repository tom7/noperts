module

public import CompactSeptopert.Box
public import CompactSeptopert.LeafSpec

@[expose] public section

/-!
# The multipliers in the cell

For a pose in the cell, the contribution of the multipliers is at most 0 (`mult_nonpos`). With this, `good_of_leafOK` and `false_of_outOK` prove the claim of a leaf for all poses of
the box.
-/

namespace CompactSeptopert

open scoped Matrix

/-! ### Shifting and scaling -/

theorem cross_rot (f : Fin 3) (x y : Fin 3 → ℝ) : rot f x ⨯₃ rot f y = rot f (x ⨯₃ y) := by
  funext i; fin_cases f <;> fin_cases i <;> simp [rot, crossProduct]

theorem exists_mir_rot (f i : Fin 3) : ∃ i', rot f (mir i') = mir i := by
  refine ⟨i + f, funext fun j => ?_⟩
  fin_cases f <;> fin_cases i <;> fin_cases j <;> simp [rot, mir]

theorem Cell.rot {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} (h : Cell n q₀ u) (f : Fin 3) : Cell (rot f n) q₀ (rot f u) := by
  refine ⟨?_, fun i => ?_⟩
  · refine le_of_eq_of_le (congrArg _ ?_) h.sum
    fin_cases f <;> simp [CompactSeptopert.rot] <;> ring
  · obtain ⟨i', hi⟩ := exists_mir_rot f i
    rw [← hi, cross_rot, dot_rot, dot_rot, dot_rot]; exact h.mirror i'

theorem Cell.scale {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} (h : Cell n q₀ u) {c k : ℝ} (hk : 0 ≤ k) : Cell (c • n) (k * q₀) (k • u) := by
  refine ⟨?_, fun i => ?_⟩
  · have := mul_le_mul_of_nonneg_left h.sum hk
    rw [abs_mul, abs_of_nonneg hk]
    refine le_of_eq_of_le ?_ this
    rw [← abs_of_nonneg hk, ← abs_mul, abs_of_nonneg hk]; simp only [Pi.smul_apply, smul_eq_mul]; congr 1; ring
  · have := mul_le_mul_of_nonneg_left (h.mirror i) (sq_nonneg (c * k))
    simp only [smul_dotProduct, dotProduct_smul, map_smul, smul_eq_mul]
    refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> ring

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

theorem cmb_sq (hw : ∀ v, 0 ≤ w v) (h1 : ∑ v ∈ range 4, w v = 1) (g : ℕ → ℤ) : cmb w g ^ 2 ≤ ∑ v ∈ range 4, w v * (g v : ℝ) ^ 2 := by
  have h : 0 ≤ ∑ v ∈ range 4, w v * ((g v : ℝ) - cmb w g) ^ 2 := sum_nonneg fun v _ => mul_nonneg (hw v) (sq_nonneg _)
  have e : ∑ v ∈ range 4, w v * ((g v : ℝ) - cmb w g) ^ 2 = ∑ v ∈ range 4, w v * (g v : ℝ) ^ 2 - 2 * cmb w g * cmb w g + cmb w g ^ 2 * ∑ v ∈ range 4, w v := by
    generalize hc : cmb w g = c
    conv_rhs => rw [show 2 * c * c = 2 * c * cmb w g by rw [hc]]
    unfold cmb; simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [e, h1] at h; linarith

/-- The sum of the absolute values of the multipliers of the mirrors. -/
noncomputable def mK (μ : Mul) : ℝ := |(μ.v1 : ℝ)| + (|(μ.v2 : ℝ)| + |(μ.v3 : ℝ)|)

theorem sum_gT_le (hμ : μ.Valid) (hw : ∀ v, 0 ≤ w v) (h1 : ∑ v ∈ range 4, w v = 1) {Y : ℝ}
    (hY : Y ^ 2 = 2 * (cmb w (ν 0) ^ 2 + cmb w (ν 1) ^ 2 + cmb w (ν 2) ^ 2)) :
    ∑ v ∈ range 4, w v * (gT μ ν v : ℝ) ≤ 536870912 * (-|(μ.v0 : ℝ)| * 16384 +
      (cmb w (ν 0) * (μ.v3 - μ.v2) + (cmb w (ν 1) * (μ.v1 - μ.v3) + cmb w (ν 2) * (μ.v2 - μ.v1))) - mK μ * Y) := by
  have q0 := cmb_sq hw h1 (ν 0); have q1 := cmb_sq hw h1 (ν 1); have q2 := cmb_sq hw h1 (ν 2)
  have hK : 0 ≤ mK μ := by unfold mK; positivity
  have hal : (0 : ℝ) < μ.al := by exact_mod_cast (by norm_num : 0 < 4096).trans_le hμ.bal
  have hbe : (268435456 : ℝ) ≤ μ.al * ((268435456 / μ.al + 1 : ℕ) : ℝ) := by
    have : 268435456 ≤ μ.al * (268435456 / μ.al + 1) := by
      have := Nat.div_add_mod 268435456 μ.al
      have := Nat.mod_lt 268435456 (show 0 < μ.al from (by norm_num : 0 < 4096).trans_le hμ.bal)
      rw [mul_add, mul_one]; omega
    exact_mod_cast this
  have e : ∑ v ∈ range 4, w v * (gT μ ν v : ℝ) = 536870912 * (-|(μ.v0 : ℝ)| * 16384 +
      (cmb w (ν 0) * (μ.v3 - μ.v2) + (cmb w (ν 1) * (μ.v1 - μ.v3) + cmb w (ν 2) * (μ.v2 - μ.v1)))) - mK μ * (268435456 * ((268435456 / μ.al + 1 : ℕ) : ℝ) +
      μ.al * (2 * (∑ v ∈ range 4, w v * (ν 0 v : ℝ) ^ 2 + ∑ v ∈ range 4, w v * (ν 1 v : ℝ) ^ 2 + ∑ v ∈ range 4, w v * (ν 2 v : ℝ) ^ 2))) := by
    unfold gT mK
    generalize 268435456 / μ.al + 1 = be
    unfold cmb
    simp only [sum_range_succ, sum_range_zero] at h1 ⊢
    push_cast
    linear_combination (-(536870912 * 16384 * |(μ.v0 : ℝ)|) - (|(μ.v1 : ℝ)| + (|(μ.v2 : ℝ)| + |(μ.v3 : ℝ)|)) * 268435456 * be) * h1
  rw [e]
  generalize ((268435456 / μ.al + 1 : ℕ) : ℝ) = be at hbe ⊢
  have key : 536870912 * Y ≤ 268435456 * be + μ.al * (2 * (∑ v ∈ range 4, w v * (ν 0 v : ℝ) ^ 2 + ∑ v ∈ range 4, w v * (ν 1 v : ℝ) ^ 2 + ∑ v ∈ range 4, w v * (ν 2 v : ℝ) ^ 2)) := by
    have a : 536870912 * Y ≤ 268435456 * be + μ.al * Y ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hal
      nlinarith [sq_nonneg (μ.al * Y - 268435456)]
    have b : μ.al * Y ^ 2 ≤ μ.al * (2 * (∑ v ∈ range 4, w v * (ν 0 v : ℝ) ^ 2 + ∑ v ∈ range 4, w v * (ν 1 v : ℝ) ^ 2 + ∑ v ∈ range 4, w v * (ν 2 v : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by rw [hY]; linarith) hal.le
    linarith
  have := mul_le_mul_of_nonneg_left key hK
  linarith

/-- `gS` as an affine function of `a` and `b`. -/
noncomputable def gSc (σ : ℝ) (μ : Mul) (ν : ℕ → ℕ → ℤ) (v : ℕ) : Fin 3 → ℝ :=
  ![σ * 32768 * (μ.v0 * 16384 * 16384 + 16384 * ((μ.v1 - μ.v3) * ν 2 v - (μ.v2 - μ.v1) * ν 1 v)),
    σ * 32768 * (μ.v0 * 16384 + ((μ.v2 - μ.v1) * ν 0 v - (μ.v3 - μ.v2) * ν 2 v)),
    σ * 32768 * (μ.v0 * 16384 + ((μ.v3 - μ.v2) * ν 1 v - (μ.v1 - μ.v3) * ν 0 v))]

/-- The value of an affine function. -/
def aff (y : Fin 3 → ℝ) (a b : ℝ) : ℝ := y 0 + y 1 * a + y 2 * b

theorem gS_aff (σ : ℤ) (a b : ℤ) (v : ℕ) : (gS σ μ ν a b v : ℝ) = aff (gSc σ μ ν v) a b := by
  unfold gS aff gSc; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring

theorem sum_gS (σ : ℝ) (h1 : ∑ v ∈ range 4, w v = 1) (a b : ℝ) : ∑ v ∈ range 4, w v * aff (gSc σ μ ν v) a b =
    σ * 32768 * (μ.v0 * 16384 * (16384 + (a + b)) + (16384 * ((μ.v1 - μ.v3) * cmb w (ν 2) - (μ.v2 - μ.v1) * cmb w (ν 1)) +
      (a * ((μ.v2 - μ.v1) * cmb w (ν 0) - (μ.v3 - μ.v2) * cmb w (ν 2)) + b * ((μ.v3 - μ.v2) * cmb w (ν 1) - (μ.v1 - μ.v3) * cmb w (ν 0))))) := by
  unfold aff gSc cmb; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sum_range_succ, sum_range_zero] at h1 ⊢
  linear_combination (σ * 32768 * (μ.v0 * 16384 * (16384 + (a + b)))) * h1

/-- **In the cell the multipliers contribute at most 0.** -/
theorem mult_nonpos (hμ : μ.Valid) (hw : ∀ v, 0 ≤ w v) (h1 : ∑ v ∈ range 4, w v = 1) {σ T R a b : ℝ} (hT : 0 ≤ T)
    (hc : Cell (cN w ν) T ((σ * R) • ev 0 (a / 16384) (b / 16384))) :
    T * ∑ v ∈ range 4, w v * (gT μ ν v : ℝ) + R * ∑ v ∈ range 4, w v * aff (gSc σ μ ν v) a b ≤ 0 := by
  set N0 := cmb w (ν 0) with hN0
  set N1 := cmb w (ν 1) with hN1
  set N2 := cmb w (ν 2) with hN2
  set Y := Real.sqrt (2 * (N0 ^ 2 + N1 ^ 2 + N2 ^ 2)) with hYd
  have hY : Y ^ 2 = 2 * (N0 ^ 2 + N1 ^ 2 + N2 ^ 2) := Real.sq_sqrt (by positivity)
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have g := mul_le_mul_of_nonneg_left (sum_gT_le (ν := ν) hμ hw h1 hY) hT
  rw [sum_gS σ h1]
  -- the four functions of the cell
  have c0 : |σ * R * (16384 + (a + b)) / 16384| ≤ T := by
    have := hc.sum
    rw [abs_of_nonneg hT] at this
    refine le_of_eq_of_le (congrArg _ ?_) this
    simp [ev]; ring
  have c : ∀ i, |T * ((cN w ν) ⬝ᵥ mir i) + ((σ * R) • ev 0 (a / 16384) (b / 16384)) ⬝ᵥ (mir i ⨯₃ cN w ν)| ≤ T * Y := by
    intro i
    refine abs_le_of_sq_le_sq ((hc.mirror i).trans_eq ?_) (mul_nonneg hT hY0)
    rw [mul_pow, hY]; simp [cN, dotProduct, Fin.sum_univ_three, hN0, hN1, hN2]; ring
  have p : ∀ {v x X : ℝ}, |x| ≤ X → v * x ≤ |v| * X := fun {v x X} h =>
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg v))
  have d0 := p (v := μ.v0) c0
  have d1 := p (v := μ.v1) (c 0)
  have d2 := p (v := μ.v2) (c 1)
  have d3 := p (v := μ.v3) (c 2)
  simp [cN, dotProduct, Fin.sum_univ_three, mir, crossProduct, ev, ← hN0, ← hN1, ← hN2] at d1 d2 d3
  unfold mK at g
  linarith [d0, d1, d2, d3, g]

/-- The additional terms as real coefficients. -/
noncomputable def yc (kind : ℕ) (σ : ℝ) (μ : Mul) (ν : ℕ → ℕ → ℤ) (ch : ℕ → ℤ) (v : ℕ) : Fin 3 → ℝ :=
  if kind = 0 then gSc σ μ ν v + (![268435456 * (μ.l8 * ch v), 0, 0] : Fin 3 → ℝ) else ![gT μ ν v + 268435456 * (μ.l8 * ch v), 0, 0]
noncomputable def zc (kind : ℕ) (σ : ℝ) (μ : Mul) (ν : ℕ → ℕ → ℤ) (ch : ℕ → ℤ) (v : ℕ) : Fin 3 → ℝ :=
  if kind = 0 then 0 else gSc σ μ ν v + (![268435456 * (μ.l9 * ch v), 0, 0] : Fin 3 → ℝ)

theorem exr_aff {kind : ℕ} {ch : ℕ → ℤ} (σ a b : ℤ) (v : ℕ) : (exr kind σ μ ν ch a b v : ℝ) = aff (yc kind σ μ ν ch v) a b := by
  unfold exr yc; split
  · push_cast; rw [gS_aff]; simp [aff]; ring
  · push_cast; simp [aff]
theorem exs_aff {kind : ℕ} {ch : ℕ → ℤ} (σ a b : ℤ) (v : ℕ) : (exs kind σ μ ν ch a b v : ℝ) = aff (zc kind σ μ ν ch v) a b := by
  unfold exs zc; split
  · simp [aff]
  · push_cast; rw [gS_aff]; simp [aff]; ring

theorem ext_nonpos {kind : ℕ} {ch : ℕ → ℤ} (hμ : μ.Valid) (hw : ∀ v, 0 ≤ w v) (h1 : ∑ v ∈ range 4, w v = 1) {σ T R a b : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hk : if kind = 0 then T = 16384 else R = 16384) (hch : cmb w ch ≤ 0)
    (hc : Cell (cN w ν) T ((σ * R) • ev 0 (a / 16384) (b / 16384))) :
    ∑ v ∈ range 4, w v * (T ^ 2 * (ex2 kind μ ν ch v : ℝ) + T * R * aff (yc kind σ μ ν ch v) a b + R ^ 2 * aff (zc kind σ μ ν ch v) a b) ≤ 0 := by
  have m := mult_nonpos (ν := ν) hμ hw h1 hT hc
  have l8 : (0 : ℝ) ≤ μ.l8 := Nat.cast_nonneg _
  have l9 : (0 : ℝ) ≤ μ.l9 := Nat.cast_nonneg _
  by_cases h : kind = 0
  · subst h
    have e : ∑ v ∈ range 4, w v * (T ^ 2 * (ex2 0 μ ν ch v : ℝ) + T * R * aff (yc 0 σ μ ν ch v) a b + R ^ 2 * aff (zc 0 σ μ ν ch v) a b) =
        T * (T * ∑ v ∈ range 4, w v * (gT μ ν v : ℝ) + R * ∑ v ∈ range 4, w v * aff (gSc σ μ ν v) a b) + T * (268435456 * (μ.l9 * T + μ.l8 * R)) * cmb w ch := by
      unfold cmb; simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      simp [ex2, yc, zc, aff]; ring
    rw [e]
    have a1 := mul_nonpos_of_nonneg_of_nonpos hT m
    have a2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ T * (268435456 * (μ.l9 * T + μ.l8 * R)) by positivity) hch
    linarith
  · have e : ∑ v ∈ range 4, w v * (T ^ 2 * (ex2 kind μ ν ch v : ℝ) + T * R * aff (yc kind σ μ ν ch v) a b + R ^ 2 * aff (zc kind σ μ ν ch v) a b) =
        R * (T * ∑ v ∈ range 4, w v * (gT μ ν v : ℝ) + R * ∑ v ∈ range 4, w v * aff (gSc σ μ ν v) a b) + R * (268435456 * (μ.l8 * T + μ.l9 * R)) * cmb w ch := by
      unfold cmb; simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      simp [ex2, yc, zc, aff, h]; ring
    rw [e]
    have a1 := mul_nonpos_of_nonneg_of_nonpos hR m
    have a2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ R * (268435456 * (μ.l8 * T + μ.l9 * R)) by positivity) hch
    linarith

end CompactSeptopert

end
