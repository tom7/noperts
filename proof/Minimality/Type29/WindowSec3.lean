module

public import Minimality.Type29.WindowScalar

/-!
# The moving contradiction for k ≥ .62
Reductions (from (3), (4) of the window exclusion) are proved; the pure-real inequalities are
separate lemmas, all proved.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.WindowScalar

noncomputable section

/-- (16), `θ ≤ θ₀` version. -/
def Fl (k θ z σ : ℝ) : ℝ :=
  θ * (1 - z) / (k * (1 - θ)) + k * (1 - θ + θ * z) * σ * (1 + z / (1 - (1 - k) * z))
    / ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z)
/-- (16), `θ ≥ θ₀` version (first term `(1-z)/(kB)`). -/
def Fr (k θ z σ : ℝ) : ℝ :=
  (1 - z) / (k * (1 - (1 - k) * z)) + k * (1 - θ + θ * z) * σ * (1 + z / (1 - (1 - k) * z))
    / ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z)
/-- (20), `θ ≤ θ₀`. -/
def Gl (k θ z : ℝ) : ℝ :=
  θ * (1 - z) / (k * (1 - θ)) + sig2 θ z / (θ * (S k θ z + z))
/-- (20), `θ ≥ θ₀`. -/
def Gr (k θ z : ℝ) : ℝ :=
  (1 - z) / (k * (1 - (1 - k) * z)) + sig2 θ z / (θ * (S k θ z + z))

end

section Sec3
open Minimality.H29.WindowScalar

/-! ### Generic reductions -/

private lemma red_h4 {Y Yl w q : ℝ} (hYl : 0 < Yl) (hY : Yl ≤ Y) (hw : 0 ≤ w)
    (h : Y * (1 - q) ≤ w) : 1 ≤ w / Yl + q := by
  by_cases hq : q ≤ 1
  · have h1 : Yl * (1 - q) ≤ w :=
      le_trans (mul_le_mul_of_nonneg_right hY (by linarith)) h
    have : 1 - q ≤ w / Yl := by rw [le_div_iff₀ hYl]; linarith
    linarith
  · push Not at hq
    have : 0 ≤ w / Yl := div_nonneg hw hYl.le
    linarith

private lemma red_h3 {Y Yl w K T S2 z l B V k : ℝ} (hYl : 0 < Yl) (hY : Yl ≤ Y) (hw : 0 ≤ w)
    (hY1 : Y < 1) (hT : T ≤ z / S2) (hS2 : 0 < S2) (hz : 0 < z) (hK : 0 ≤ K)
    (hB : 0 < B) (hl : l * B ≤ z * Y) (hl0 : 0 ≤ l)
    (hc : 45 / 100 * k ≤ Y) (hV : V = S2 - (1 - 45 / 100 * k) * z) (hVpos : 0 < V)
    (h3 : w ≤ Y → (Y - w) * (1 - (1 - Y) * T) ≤ K * (l + Y) / S2) :
    1 ≤ w / Yl + K * (1 + z / B) / V := by
  have hY0 : 0 < Y := lt_of_lt_of_le hYl hY
  have hK2 : 0 ≤ K * (1 + z / B) / V := by positivity
  by_cases hwY : w ≤ Y
  · have h := h3 hwY
    have hZ : (1 - Y) * T ≤ (1 - Y) * (z / S2) :=
      mul_le_mul_of_nonneg_left hT (by linarith)
    have hYw : 0 ≤ Y - w := by linarith
    have h5 : (Y - w) * (1 - (1 - Y) * (z / S2)) ≤ K * (l + Y) / S2 :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) hYw) h
    have e1 : S2 * ((Y - w) * (1 - (1 - Y) * (z / S2))) = (Y - w) * (S2 - (1 - Y) * z) := by
      field_simp
    have e2 : S2 * (K * (l + Y) / S2) = K * (l + Y) := by field_simp
    have h6 : (Y - w) * (S2 - (1 - Y) * z) ≤ K * (l + Y) := by
      have := mul_le_mul_of_nonneg_left h5 hS2.le
      linarith
    have h7 : (Y - w) * V ≤ (Y - w) * (S2 - (1 - Y) * z) := by
      apply mul_le_mul_of_nonneg_left _ hYw
      rw [hV]; nlinarith only [hz, hc]
    have h8 : l ≤ z * Y / B := by rw [le_div_iff₀ hB]; exact hl
    have h9 : K * (l + Y) ≤ K * (Y * (1 + z / B)) := by
      apply mul_le_mul_of_nonneg_left _ hK
      have : z * Y / B = Y * (z / B) := by ring
      linarith only [h8, this]
    have h10 : (Y - w) * V ≤ Y * (K * (1 + z / B)) := by linarith only [h6, h7, h9]
    have h11 : (1 - w / Y) * V ≤ K * (1 + z / B) := by
      have e : (1 - w / Y) * V = (Y - w) * V / Y := by field_simp
      rw [e, div_le_iff₀ hY0]; linarith
    have h12 : w / Y ≤ w / Yl := div_le_div_of_nonneg_left hw hYl hY
    have h13 : (1 - w / Yl) * V ≤ (1 - w / Y) * V :=
      mul_le_mul_of_nonneg_right (by linarith) hVpos.le
    have : 1 - w / Yl ≤ K * (1 + z / B) / V := by
      rw [le_div_iff₀ hVpos]; linarith
    linarith
  · push Not at hwY
    have : 1 < w / Yl := by
      rw [lt_div_iff₀ hYl]; linarith
    linarith

private lemma Y45_aux {k θ z Y : ℝ} (hk0 : 0 < k) (hθ0 : 0 < θ) (hB : 837 / 1000 ≤ 1 - (1 - k) * z)
    (hYU : k * (1 - θ) ≤ Y) (hYB : k * (θ * (1 - (1 - k) * z)) ≤ Y) :
    45 / 100 * k ≤ Y := by
  set B := 1 - (1 - k) * z with hBdef
  rcases le_total (θ * (1 + B)) 1 with h | h
  · have h1 : 45 / 100 ≤ 1 - θ := by nlinarith only [mul_nonneg hθ0.le (sub_nonneg.2 hB), hθ0, h, hB]
    nlinarith only [hYU, hk0, h1]
  · have h1 : 45 / 100 ≤ θ * B := by
      by_contra hc; push Not at hc
      nlinarith only [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ B by linarith), hθ0, h, hc, hB]
    nlinarith only [hYB, hk0, h1]

private lemma n_bound484 {k z : ℝ} (h8 : Bounds8 k z) (hz0 : 1 / 10 ≤ z) (hz58 : z ≤ 58 / 100) :
    1 - k < 484 / 1000 * z := by
  obtain ⟨b1, b2, b3, b4⟩ := h8
  have hz : 0 < z := by linarith
  by_cases h1 : z ≤ 1 / 5
  · have := b1 hz0 h1; unfold n at this; nlinarith only [hz, this]
  · by_cases h2 : z ≤ 1 / 2
    · have := b2 (by linarith) h2; unfold n at this; nlinarith only [hz, this]
    · have := b3 (by linarith) (by linarith); unfold n at this; nlinarith only [hz58, this, hz0]

/-- `red3a`: from (3) get the necessary inequality (16) (bound `σ` for `sig1`). -/
private lemma red3a {k θ z σ Yl : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 2 / 5 < θ) (hθ1 : θ < 13 / 20)
    (hz0 : 1 / 10 ≤ z) (hz1 : z < 1) (hY1 : Y k θ z < 1)
    (hYl : 0 < Yl) (hYlY : Yl ≤ Y k θ z) (hY45 : 45 / 100 * k ≤ Y k θ z)
    (hYB : k * (θ * (1 - (1 - k) * z)) ≤ Y k θ z) (hB : 0 < 1 - (1 - k) * z)
    (hσ0 : 0 ≤ sig1 k θ z) (hσ : sig1 k θ z ≤ σ)
    (h3 : θ * (1 - z) ≤ Y k θ z →
      (Y k θ z - θ * (1 - z)) * (1 - (1 - Y k θ z) * T k θ z)
        ≤ k * P θ z * sig1 k θ z * (l k θ z + Y k θ z) / (S k θ z) ^ 2) :
    1 ≤ θ * (1 - z) / Yl + k * (1 - θ + θ * z) * σ * (1 + z / (1 - (1 - k) * z))
      / ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z) := by
  have hS : S k θ z = 1 + k * θ * z := by unfold S l; ring
  have hP : P θ z = 1 - θ + θ * z := by unfold P U; ring
  have hl : l k θ z = k * θ * z := rfl
  have hz : 0 < z := by linarith
  have hSp : 1 ≤ S k θ z := S_pos hk0 hθ0 hz0
  have hTle : T k θ z ≤ z / (S k θ z) ^ 2 := min_le_left _ _
  have hPpos : 0 < 1 - θ + θ * z := by nlinarith only [hk0, hS, hSp, hθ1]
  have hkθz : 0 ≤ k * θ * z := by positivity
  have hV : 0 < (1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z := by
    nlinarith only [mul_nonneg hkθz hkθz, mul_pos hk0 hz, hz1, hB, hS, hSp]
  have h3' : θ * (1 - z) ≤ Y k θ z →
      (Y k θ z - θ * (1 - z)) * (1 - (1 - Y k θ z) * T k θ z)
        ≤ k * (1 - θ + θ * z) * sig1 k θ z * (k * θ * z + Y k θ z) / (S k θ z) ^ 2 := by
    rw [hP, hl] at h3; exact h3
  have key := red_h3 (Y := Y k θ z) (Yl := Yl) (w := θ * (1 - z))
    (K := k * (1 - θ + θ * z) * sig1 k θ z) (T := T k θ z) (S2 := (S k θ z) ^ 2) (z := z)
    (l := k * θ * z) (B := 1 - (1 - k) * z) (V := (1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z)
    (k := k) hYl hYlY (by have := mul_nonneg (show 0 ≤ θ by linarith) (sub_nonneg.2 hz1.le); linarith)
    hY1 hTle (by positivity) hz (by positivity) hB
    (by have := mul_le_mul_of_nonneg_left hYB (show 0 ≤ z by linarith)
        linarith only [this]) hkθz hY45 (by rw [hS]) hV h3'
  refine le_trans key ?_
  have hm : k * (1 - θ + θ * z) * sig1 k θ z ≤ k * (1 - θ + θ * z) * σ :=
    mul_le_mul_of_nonneg_left hσ (by positivity)
  gcongr

/-! ### Pure-real inequalities -/

private lemma sec3c_poly {θ z : ℝ} (h0 : 2 / 5 ≤ θ) (h1 : θ ≤ 13 / 20) (h2 : 4 / 5 ≤ z) (h3 : z ≤ 1) :
    θ * (1 - z) / (62 / 100 * (1 - θ))
      + (1 - θ + 2 * θ * z) ^ 2 / (4 * (θ * (1 + 62 / 100 * θ * z + z))) < 1 := by
  have hU : 0 < 1 - θ := by linarith
  have hθ : 0 < θ := by linarith
  have hD1 : 0 < 62 / 100 * (1 - θ) := by positivity
  have hD2 : 0 < 4 * (θ * (1 + 62 / 100 * θ * z + z)) := by positivity
  rw [div_add_div _ _ hD1.ne' hD2.ne', div_lt_one (mul_pos hD1 hD2)]
  have a := sub_nonneg.2 h0
  have b := sub_nonneg.2 h1
  have c := sub_nonneg.2 h2
  have d := sub_nonneg.2 h3
  nlinarith only [mul_nonneg a b, mul_nonneg c d, mul_nonneg a c, mul_nonneg a d, mul_nonneg b c,
    mul_nonneg b d, mul_nonneg (mul_nonneg a b) c, mul_nonneg (mul_nonneg a b) d,
    mul_nonneg (mul_nonneg a c) d, mul_nonneg (mul_nonneg b c) d,
    mul_nonneg (mul_nonneg a b) (mul_nonneg c d), h1, h2, hU, a, b, c, d, h0]

/-- 3c: `z ≥ .8`. -/
private lemma gl_high {k θ z : ℝ} (hk : 62 / 100 ≤ k) (hk1 : k < 1) (hθ0 : 2 / 5 ≤ θ)
    (hθ1 : θ ≤ 13 / 20) (hz0 : 4 / 5 ≤ z) (hz1 : z ≤ 1) : Gl k θ z < 1 := by
  have hk0 : 0 < k := by linarith
  have hU : 0 < 1 - θ := by linarith
  have hθ : 0 < θ := by linarith
  have hz : 0 ≤ z := by linarith
  have hGl : Gl k θ z ≤ Gl (62 / 100) θ z := by
    unfold Gl
    apply add_le_add
    · apply div_le_div_of_nonneg_left (by linarith only [mul_nonneg hθ.le (sub_nonneg.2 hz1), hθ, hz1])
        (by positivity)
      exact mul_le_mul_of_nonneg_right hk hU.le
    · apply div_le_div_of_nonneg_left (by unfold sig2 U; positivity) (by unfold S l; positivity)
      have : 62 / 100 * θ * z ≤ k * θ * z := by
        have := mul_nonneg hθ.le hz; nlinarith only [hk, this]
      apply mul_le_mul_of_nonneg_left _ hθ.le
      unfold S l; linarith
  have e : Gl (62 / 100) θ z = θ * (1 - z) / (62 / 100 * (1 - θ))
      + (1 - θ + 2 * θ * z) ^ 2 / (4 * (θ * (1 + 62 / 100 * θ * z + z))) := by
    unfold Gl sig2 S l U; rw [div_div]
  linarith [sec3c_poly hθ0 hθ1 hz0 hz1]

/-- At `θ = .4`, `z ≤ .58`. -/
private lemma fl_end {k z σ : ℝ} (hk : 62 / 100 ≤ k) (hk1 : k < 1) (hz0 : 1 / 10 ≤ z) (hz1 : z ≤ 58 / 100)
    (hn : 1 - k < 484 / 1000 * z) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 3364 / 10000) :
    Fl k (2 / 5) z σ < 1 := by
  have hk0 : 0 < k := by linarith
  have hz : 0 < z := by linarith
  have hB : 837 / 1000 ≤ 1 - (1 - k) * z := by nlinarith only [hz1, hn, hk1]
  have hBp : 0 < 1 - (1 - k) * z := by linarith
  have hV : k ≤ (1 + k * (2 / 5) * z) ^ 2 - (1 - 45 / 100 * k) * z := by
    nlinarith only [mul_pos hk0 hz, mul_pos (mul_pos hk0 hk0) (mul_pos hz hz), mul_pos hk0 hz,
      mul_nonneg (sub_nonneg.2 hk1.le) (sub_nonneg.2 (show z ≤ 1 by linarith)), hk0, hz, hk1, hk,
      hz1]
  have hVp : 0 < (1 + k * (2 / 5) * z) ^ 2 - (1 - 45 / 100 * k) * z := by linarith
  have hzB : z / (1 - (1 - k) * z) ≤ 12 / 10 * z := by
    rw [div_le_iff₀ hBp]; nlinarith only [hk1, hB, hk, hn, hz0]
  have hP : 0 ≤ k * (1 - 2 / 5 + 2 / 5 * z) * σ * (1 + z / (1 - (1 - k) * z)) := by positivity
  have h2 : k * (1 - 2 / 5 + 2 / 5 * z) * σ * (1 + z / (1 - (1 - k) * z))
      / ((1 + k * (2 / 5) * z) ^ 2 - (1 - 45 / 100 * k) * z)
      ≤ (84 / 100 * (3364 / 10000)) * (1 + 12 / 10 * z) := by
    have hX : (1 - 2 / 5 + 2 / 5 * z) * σ * (1 + z / (1 - (1 - k) * z))
        ≤ (84 / 100 * (3364 / 10000)) * (1 + 12 / 10 * z) := by
      have hq : 0 ≤ z / (1 - (1 - k) * z) := by positivity
      have a1 : (1 - 2 / 5 + 2 / 5 * z) * σ ≤ 84 / 100 * (3364 / 10000) := by
        apply mul_le_mul (by linarith) hσ hσ0 (by norm_num)
      have a2 : 1 + z / (1 - (1 - k) * z) ≤ 1 + 12 / 10 * z := by linarith
      exact mul_le_mul a1 a2 (by positivity) (by norm_num)
    have hkV : k / ((1 + k * (2 / 5) * z) ^ 2 - (1 - 45 / 100 * k) * z) ≤ 1 := by
      rw [div_le_one hVp]; exact hV
    calc _ = ((1 - 2 / 5 + 2 / 5 * z) * σ * (1 + z / (1 - (1 - k) * z))) *
          (k / ((1 + k * (2 / 5) * z) ^ 2 - (1 - 45 / 100 * k) * z)) := by ring
      _ ≤ ((1 - 2 / 5 + 2 / 5 * z) * σ * (1 + z / (1 - (1 - k) * z))) * 1 :=
          mul_le_mul_of_nonneg_left hkV (by positivity)
      _ ≤ _ := by linarith
  have h1 : (2 / 5) * (1 - z) / (k * (1 - 2 / 5)) ≤ (2 / 3) * (1 - z) / (1 - 484 / 1000 * z) := by
    have e : (2 / 5) * (1 - z) / (k * (1 - 2 / 5)) = (2 / 3) * (1 - z) / k := by
      field_simp; ring
    rw [e]
    apply div_le_div_of_nonneg_left (by nlinarith only [hk, hk1, hz1]) (by nlinarith only [hk, hk1, hz1]) (by linarith)
  have h3 : (2 / 3) * (1 - z) / (1 - 484 / 1000 * z)
      + (84 / 100 * (3364 / 10000)) * (1 + 12 / 10 * z) < 1 := by
    have hd : 0 < 1 - 484 / 1000 * z := by linarith
    have : (2 / 3) * (1 - z) / (1 - 484 / 1000 * z) < 1 - (84 / 100 * (3364 / 10000)) * (1 + 12 / 10 * z) := by
      rw [div_lt_iff₀ hd]; nlinarith only [mul_nonneg hz.le (sub_nonneg.2 hz1), hk1, hk, hn, hz0]
    linarith
  unfold Fl
  linarith

/-- `q` decreases in `θ` for `θ ≥ θ₀ ≥ 1/2` (used to reduce `θ ≥ θ₀` to `θ₀`). -/
private lemma q_anti {θ₁ θ₂ z a b : ℝ} (hz0 : 1 / 2 ≤ z) (hz1 : z ≤ 1) (h1 : 0 < θ₁) (h12 : θ₁ ≤ θ₂)
    (hθ2 : θ₂ ≤ 13 / 20) (ha : 0 < a) (hb : 0 ≤ b) :
    (1 + (2 * z - 1) * θ₂) ^ 2 / (θ₂ * (a + b * θ₂))
      ≤ (1 + (2 * z - 1) * θ₁) ^ 2 / (θ₁ * (a + b * θ₁)) := by
  have h2 : 0 < θ₂ := by linarith
  have hc : 0 ≤ 2 * z - 1 := by linarith
  have hc1 : 2 * z - 1 ≤ 1 := by linarith
  have hA : (1 + (2 * z - 1) * θ₂) ^ 2 / θ₂ ≤ (1 + (2 * z - 1) * θ₁) ^ 2 / θ₁ := by
    rw [div_le_div_iff₀ h2 h1]
    have h3 : 0 ≤ (θ₂ - θ₁) * (1 - (2 * z - 1) ^ 2 * (θ₁ * θ₂)) := by
      apply mul_nonneg (by linarith)
      have : (2 * z - 1) ^ 2 ≤ 1 := by nlinarith only [hz1, hz0]
      have : θ₁ * θ₂ ≤ 1 := by nlinarith only [h1, h12, hθ2]
      nlinarith [sq_nonneg (2 * z - 1), mul_pos h1 h2]
    linarith only [h3]
  have hA0 : 0 ≤ (1 + (2 * z - 1) * θ₂) ^ 2 / θ₂ := by positivity
  have e : ∀ t : ℝ, (1 + (2 * z - 1) * t) ^ 2 / (t * (a + b * t))
      = (1 + (2 * z - 1) * t) ^ 2 / t / (a + b * t) := fun t => by rw [div_div]
  rw [e, e]
  exact div_le_div₀ (by positivity) hA (by positivity) (by nlinarith only [h12, hb])

/-! ### 3b at `θ ≥ θ₀` -/

def Np (n z : ℝ) : ℝ :=
  4 * (1 - n) * (1 - n * z) * ((2 - n * z) * (1 + z) + (1 - n) * z)
  - 4 * (1 - z) * ((2 - n * z) * (1 + z) + (1 - n) * z)
  - (2 - n * z + 2 * z - 1) ^ 2 * (1 - n) * (1 - n * z)

private lemma X1 {n z : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 508 / 1000 * z) (hz0 : 64 / 100 ≤ z) (hz1 : z ≤ 8 / 10) :
    0 < Np n z := by
  unfold Np
  have g := sub_nonneg.2 h1
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  nlinarith only [h0, g, s, t, mul_nonneg h0 g, mul_nonneg g g, mul_nonneg h0 s, mul_nonneg g s, mul_nonneg h0 t,
    mul_nonneg g t, mul_nonneg s t, mul_nonneg (mul_nonneg h0 g) s, mul_nonneg (mul_nonneg h0 g) t,
    mul_nonneg (mul_nonneg h0 s) t, mul_nonneg (mul_nonneg g s) t, mul_nonneg (mul_nonneg h0 h0) s,
    mul_nonneg (mul_nonneg h0 h0) g, mul_nonneg (mul_nonneg g g) s, mul_nonneg (mul_nonneg g g) h0]

private lemma X2_58 {n z : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ (18 / 25) * z + (-1711 / 12500)) (hz0 : (29 / 50) ≤ z)
    (hz1 : z ≤ (59 / 100)) : 0 < Np n z := by
  unfold Np
  have g := sub_nonneg.2 h1
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  nlinarith only [h0, g, s, t, mul_nonneg h0 g, mul_nonneg g g, mul_nonneg h0 s, mul_nonneg g s, mul_nonneg h0 t,
    mul_nonneg g t, mul_nonneg s t, mul_nonneg (mul_nonneg h0 g) s, mul_nonneg (mul_nonneg h0 g) t,
    mul_nonneg (mul_nonneg h0 s) t, mul_nonneg (mul_nonneg g s) t, mul_nonneg (mul_nonneg h0 h0) s,
    mul_nonneg (mul_nonneg h0 h0) g, mul_nonneg (mul_nonneg g g) s, mul_nonneg (mul_nonneg g g) h0]

private lemma X2_59 {n z : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ (91 / 125) * z + (-177 / 1250)) (hz0 : (59 / 100) ≤ z)
    (hz1 : z ≤ (3 / 5)) : 0 < Np n z := by
  unfold Np
  have g := sub_nonneg.2 h1
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  nlinarith only [h0, g, s, t, mul_nonneg h0 g, mul_nonneg g g, mul_nonneg h0 s, mul_nonneg g s, mul_nonneg h0 t,
    mul_nonneg g t, mul_nonneg s t, mul_nonneg (mul_nonneg h0 g) s, mul_nonneg (mul_nonneg h0 g) t,
    mul_nonneg (mul_nonneg h0 s) t, mul_nonneg (mul_nonneg g s) t, mul_nonneg (mul_nonneg h0 h0) s,
    mul_nonneg (mul_nonneg h0 h0) g, mul_nonneg (mul_nonneg g g) s, mul_nonneg (mul_nonneg g g) h0]

private lemma X2_60 {n z : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ (92 / 125) * z + (-183 / 1250)) (hz0 : (3 / 5) ≤ z)
    (hz1 : z ≤ (61 / 100)) : 0 < Np n z := by
  unfold Np
  have g := sub_nonneg.2 h1
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  nlinarith only [h0, g, s, t, mul_nonneg h0 g, mul_nonneg g g, mul_nonneg h0 s, mul_nonneg g s, mul_nonneg h0 t,
    mul_nonneg g t, mul_nonneg s t, mul_nonneg (mul_nonneg h0 g) s, mul_nonneg (mul_nonneg h0 g) t,
    mul_nonneg (mul_nonneg h0 s) t, mul_nonneg (mul_nonneg g s) t, mul_nonneg (mul_nonneg h0 h0) s,
    mul_nonneg (mul_nonneg h0 h0) g, mul_nonneg (mul_nonneg g g) s, mul_nonneg (mul_nonneg g g) h0]

private lemma X2_61 {n z : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ (93 / 125) * z + (-1891 / 12500)) (hz0 : (61 / 100) ≤ z)
    (hz1 : z ≤ (31 / 50)) : 0 < Np n z := by
  unfold Np
  have g := sub_nonneg.2 h1
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  nlinarith only [h0, g, s, t, mul_nonneg h0 g, mul_nonneg g g, mul_nonneg h0 s, mul_nonneg g s, mul_nonneg h0 t,
    mul_nonneg g t, mul_nonneg s t, mul_nonneg (mul_nonneg h0 g) s, mul_nonneg (mul_nonneg h0 g) t,
    mul_nonneg (mul_nonneg h0 s) t, mul_nonneg (mul_nonneg g s) t, mul_nonneg (mul_nonneg h0 h0) s,
    mul_nonneg (mul_nonneg h0 h0) g, mul_nonneg (mul_nonneg g g) s, mul_nonneg (mul_nonneg g g) h0]

private lemma X2_62 {n z : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ (94 / 125) * z + (-1953 / 12500)) (hz0 : (31 / 50) ≤ z)
    (hz1 : z ≤ (63 / 100)) : 0 < Np n z := by
  unfold Np
  have g := sub_nonneg.2 h1
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  nlinarith only [h0, g, s, t, mul_nonneg h0 g, mul_nonneg g g, mul_nonneg h0 s, mul_nonneg g s, mul_nonneg h0 t,
    mul_nonneg g t, mul_nonneg s t, mul_nonneg (mul_nonneg h0 g) s, mul_nonneg (mul_nonneg h0 g) t,
    mul_nonneg (mul_nonneg h0 s) t, mul_nonneg (mul_nonneg g s) t, mul_nonneg (mul_nonneg h0 h0) s,
    mul_nonneg (mul_nonneg h0 h0) g, mul_nonneg (mul_nonneg g g) s, mul_nonneg (mul_nonneg g g) h0]

private lemma X2_63 {n z : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ (19 / 25) * z + (-504 / 3125)) (hz0 : (63 / 100) ≤ z)
    (hz1 : z ≤ (16 / 25)) : 0 < Np n z := by
  unfold Np
  have g := sub_nonneg.2 h1
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  nlinarith only [h0, g, s, t, mul_nonneg h0 g, mul_nonneg g g, mul_nonneg h0 s, mul_nonneg g s, mul_nonneg h0 t,
    mul_nonneg g t, mul_nonneg s t, mul_nonneg (mul_nonneg h0 g) s, mul_nonneg (mul_nonneg h0 g) t,
    mul_nonneg (mul_nonneg h0 s) t, mul_nonneg (mul_nonneg g s) t, mul_nonneg (mul_nonneg h0 h0) s,
    mul_nonneg (mul_nonneg h0 h0) g, mul_nonneg (mul_nonneg g g) s, mul_nonneg (mul_nonneg g g) h0]


private lemma np_pos {k z : ℝ} (hk1 : k < 1) (h8 : Bounds8 k z) (hz0 : 58 / 100 ≤ z)
    (hz1 : z ≤ 4 / 5) : 0 < Np (1 - k) z := by
  have h0 : 0 ≤ 1 - k := by linarith
  obtain ⟨b1, b2, b3, b4⟩ := h8
  by_cases h64 : 16 / 25 ≤ z
  · have := b4 h64; unfold n at this
    exact X1 h0 this.le (by linarith) (by linarith)
  have h64' : z ≤ 16 / 25 := by linarith
  have h1 : 1 - k ≤ (252 / 1000 + 4 / 10 * z) * z := by
    have := b3 (by linarith) h64'; unfold n at this; exact this.le
  by_cases c0 : z ≤ (59 / 100)
  · have hza : (29 / 50) ≤ z := by linarith
    exact X2_58 h0 (by nlinarith only [mul_nonneg (sub_nonneg.2 hza) (sub_nonneg.2 c0), h1, hza, c0]) hza c0
  by_cases c1 : z ≤ (3 / 5)
  · have hza : (59 / 100) ≤ z := by linarith
    exact X2_59 h0 (by nlinarith only [mul_nonneg (sub_nonneg.2 hza) (sub_nonneg.2 c1), h1, hza, c1]) hza c1
  by_cases c2 : z ≤ (61 / 100)
  · have hza : (3 / 5) ≤ z := by linarith
    exact X2_60 h0 (by nlinarith only [mul_nonneg (sub_nonneg.2 hza) (sub_nonneg.2 c2), h1, hza, c2]) hza c2
  by_cases c3 : z ≤ (31 / 50)
  · have hza : (61 / 100) ≤ z := by linarith
    exact X2_61 h0 (by nlinarith only [mul_nonneg (sub_nonneg.2 hza) (sub_nonneg.2 c3), h1, hza, c3]) hza c3
  by_cases c4 : z ≤ (63 / 100)
  · have hza : (31 / 50) ≤ z := by linarith
    exact X2_62 h0 (by nlinarith only [mul_nonneg (sub_nonneg.2 hza) (sub_nonneg.2 c4), h1, hza, c4]) hza c4
  have hza : (63 / 100) ≤ z := by linarith
  exact X2_63 h0 (by nlinarith only [mul_nonneg (sub_nonneg.2 hza) (sub_nonneg.2 h64'), h1, hza, h64']) hza h64'

private lemma q2_anti {k θ₁ θ₂ z : ℝ} (hk0 : 0 < k) (hz0 : 1 / 2 ≤ z) (hz1 : z ≤ 1) (h1 : 0 < θ₁)
    (h12 : θ₁ ≤ θ₂) (hθ2 : θ₂ ≤ 13 / 20) :
    sig2 θ₂ z / (θ₂ * (S k θ₂ z + z)) ≤ sig2 θ₁ z / (θ₁ * (S k θ₁ z + z)) := by
  have hz : 0 < z := by linarith
  have e : ∀ t : ℝ, 0 < t → sig2 t z / (t * (S k t z + z))
      = (1 + (2 * z - 1) * t) ^ 2 / (t * ((1 + z) + (k * z) * t)) / 4 := by
    intro t ht
    have hp : 0 < 1 + z + k * z * t := by positivity
    unfold sig2 S l U
    have : 1 + k * t * z + z = (1 + z) + (k * z) * t := by ring
    rw [this]
    field_simp
    ring
  rw [e θ₁ h1, e θ₂ (by linarith)]
  have := q_anti (a := 1 + z) (b := k * z) hz0 hz1 h1 h12 hθ2 (by linarith) (by positivity)
  linarith

private lemma gr_theta0 {k z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hz0 : 58 / 100 ≤ z) (hz1 : z ≤ 4 / 5)
    (hN : 0 < Np (1 - k) z) : Gr k (1 / (2 - (1 - k) * z)) z < 1 := by
  have hz : 0 < z := by linarith
  have hC : 0 < 2 - (1 - k) * z := by nlinarith only [hk1, hz1, hk0, hz0]
  have hB : 0 < 1 - (1 - k) * z := by nlinarith only [hk1, hz1, hk0, hz0]
  have hW : 0 < (2 - (1 - k) * z) * (1 + z) + k * z := by positivity
  have e : sig2 (1 / (2 - (1 - k) * z)) z
      / (1 / (2 - (1 - k) * z) * (S k (1 / (2 - (1 - k) * z)) z + z))
      = (2 - (1 - k) * z + 2 * z - 1) ^ 2 / (4 * ((2 - (1 - k) * z) * (1 + z) + k * z)) := by
    set C := 2 - (1 - k) * z with hCdef
    unfold sig2 S l U
    have hp : 0 < C * (1 + z) + k * z := hW
    have hp2 : C + k * z + C * z ≠ 0 := by linarith only [hW]
    field_simp
    ring
  unfold Gr
  rw [e, div_add_div _ _ (by positivity) (by positivity), div_lt_one (by positivity)]
  unfold Np at hN
  linarith only [hN]

private lemma gr_mid {k θ z : ℝ} (hk : 62 / 100 ≤ k) (hk1 : k < 1) (h8 : Bounds8 k z)
    (hθ1 : θ ≤ 13 / 20) (hθ : 1 ≤ θ * (2 - (1 - k) * z)) (hz0 : 58 / 100 ≤ z) (hz1 : z ≤ 4 / 5) :
    Gr k θ z < 1 := by
  have hk0 : 0 < k := by linarith
  have hz : 0 < z := by linarith
  have hC : 0 < 2 - (1 - k) * z := by nlinarith only [hk, hk1, hz1, hz0]
  have hθ0 : 1 / (2 - (1 - k) * z) ≤ θ := by rw [div_le_iff₀ hC]; linarith
  have hpos : 0 < 1 / (2 - (1 - k) * z) := by positivity
  have h0 := gr_theta0 hk0 hk1 hz0 hz1 (np_pos hk1 h8 hz0 hz1)
  have hq := q2_anti (k := k) (z := z) hk0 (by linarith) (by linarith) hpos hθ0 hθ1
  unfold Gr at h0 ⊢
  linarith


/-- The cleared form of `Gl < 1` (cubic in `θ`). -/
def Pp (k z θ : ℝ) : ℝ :=
  4 * k * θ * (1 - θ) * ((1 + z) + k * z * θ) - 4 * (1 - z) * θ ^ 2 * ((1 + z) + k * z * θ)
    - k * (1 - θ) * (1 + (2 * z - 1) * θ) ^ 2

private lemma gl_iff {k θ z : ℝ} (hk0 : 0 < k) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hz : 0 < z) :
    Gl k θ z < 1 ↔ 0 < Pp k z θ := by
  have e : Gl k θ z = θ * (1 - z) / (k * (1 - θ))
      + (1 + (2 * z - 1) * θ) ^ 2 / (4 * (θ * ((1 + z) + k * z * θ))) := by
    unfold Gl sig2 S l U
    rw [div_div]
    have h1 : 1 - θ + 2 * θ * z = 1 + (2 * z - 1) * θ := by ring
    have h2 : 1 + k * θ * z + z = (1 + z) + k * z * θ := by ring
    rw [h1, h2]
  have hU : 0 < 1 - θ := by linarith
  have hD1 : 0 < k * (1 - θ) := by positivity
  have hD2 : 0 < 4 * (θ * ((1 + z) + k * z * θ)) := by positivity
  rw [e, div_add_div _ _ hD1.ne' hD2.ne', div_lt_one (mul_pos hD1 hD2)]
  unfold Pp
  constructor <;> intro h <;> linarith only [h]

private lemma Pp_chord {k z a b θ : ℝ} (hk0 : 1 / 2 ≤ k) (hk1 : k < 1) (hz0 : 1 / 2 ≤ z) (hz1 : z ≤ 1)
    (ha : 0 < a) (hab : a < b) (haθ : a ≤ θ) (hθb : θ ≤ b) :
    (b - θ) * Pp k z a + (θ - a) * Pp k z b ≤ (b - a) * Pp k z θ := by
  have hc3 : k * (-4 * z * (k + 1 - z) + (2 * z - 1) ^ 2) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
    nlinarith only [mul_nonneg (sub_nonneg.2 hk0) (sub_nonneg.2 hz0), sub_nonneg.2 hz1, hk0, hz1,
      hz0, hk1]
  have hc2 : 4 * k * (k * z - 1 - z) - 4 * (1 - z) * (1 + z)
      - k * ((2 * z - 1) ^ 2 - 2 * (2 * z - 1)) ≤ 0 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 hz0),
      mul_pos (show 0 < k by linarith)
      (show 0 < z by linarith),
      mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 hk1.le),
      mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.2 hz1), sq_nonneg (2 * z - 1), hk0, hk1, hz1,
      hz0]
  have hQ : (k * (-4 * z * (k + 1 - z) + (2 * z - 1) ^ 2)) * (θ + a + b)
      + (4 * k * (k * z - 1 - z) - 4 * (1 - z) * (1 + z)
      - k * ((2 * z - 1) ^ 2 - 2 * (2 * z - 1))) ≤ 0 := by
    have : 0 ≤ θ + a + b := by linarith
    linarith only [mul_nonneg (neg_nonneg.2 hc3) this, hc2, hc3, this]
  have key : (b - a) * Pp k z θ - ((b - θ) * Pp k z a + (θ - a) * Pp k z b)
      = (b - a) * (θ - a) * (b - θ) * (-((k * (-4 * z * (k + 1 - z) + (2 * z - 1) ^ 2)) * (θ + a + b)
      + (4 * k * (k * z - 1 - z) - 4 * (1 - z) * (1 + z)
      - k * ((2 * z - 1) ^ 2 - 2 * (2 * z - 1))))) := by
    unfold Pp; ring
  have : 0 ≤ (b - a) * (θ - a) * (b - θ) * (-((k * (-4 * z * (k + 1 - z) + (2 * z - 1) ^ 2)) * (θ + a + b)
      + (4 * k * (k * z - 1 - z) - 4 * (1 - z) * (1 + z)
      - k * ((2 * z - 1) ^ 2 - 2 * (2 * z - 1))))) := by
    apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  linarith

/-- `θ = .4` endpoint of 3b. -/
private lemma gl_end {k z : ℝ} (hk : 62 / 100 ≤ k) (hz0 : 58 / 100 ≤ z) (hz1 : z ≤ 4 / 5)
    (hn : 1 - k < 508 / 1000 * z) : Gl k (2 / 5) z < 1 := by
  have hk0 : 0 < k := by linarith
  have hz : 0 < z := by linarith
  have h1 : (2 / 5) * (1 - z) / (k * (1 - 2 / 5)) ≤ 399 / 1000 := by
    have e : (2 / 5) * (1 - z) / (k * (1 - 2 / 5)) = (2 / 3) * (1 - z) / k := by
      field_simp; ring
    rw [e, div_le_iff₀ hk0]; nlinarith only [hz0, hn, hz]
  have h2 : sig2 (2 / 5) z / (2 / 5 * (S k (2 / 5) z + z)) ≤ 558 / 1000 := by
    have hd : 0 < 2 / 5 * (S k (2 / 5) z + z) := by unfold S l; positivity
    rw [div_le_iff₀ hd]
    unfold sig2 S l U
    nlinarith only [mul_nonneg hz.le (sub_nonneg.2 hk),
      mul_nonneg (mul_nonneg hz.le hz.le) (sub_nonneg.2 hk), hz1, hz, hk, hz0]
  unfold Gl
  linarith

private lemma gl_mid {k θ z : ℝ} (hk : 62 / 100 ≤ k) (hk1 : k < 1) (h8 : Bounds8 k z)
    (hθ0 : 2 / 5 ≤ θ) (hθ : θ * (2 - (1 - k) * z) ≤ 1) (hz0 : 58 / 100 ≤ z) (hz1 : z ≤ 4 / 5) :
    Gl k θ z < 1 := by
  have hk0 : 0 < k := by linarith
  have hz : 0 < z := by linarith
  have hC : 0 < 2 - (1 - k) * z := by nlinarith only [hk, hk1, hz1, hz0]
  have hb : θ ≤ 1 / (2 - (1 - k) * z) := by rw [le_div_iff₀ hC]; linarith
  have hab : 2 / 5 < 1 / (2 - (1 - k) * z) := by
    rw [lt_div_iff₀ hC]; nlinarith only [mul_nonneg (sub_nonneg.2 hk1.le) hz.le, hk, hk1, hz]
  have hb1 : 1 / (2 - (1 - k) * z) < 1 := by
    rw [div_lt_one hC]; nlinarith only [mul_nonneg (sub_nonneg.2 hk1.le) hz.le, hk, hk1, hz1, hz0]
  have hn : 1 - k < 508 / 1000 * z := by
    obtain ⟨b1, b2, b3, b4⟩ := h8
    by_cases h64 : 16 / 25 ≤ z
    · have := b4 h64; unfold n at this; exact this
    · push Not at h64
      have := b3 (by linarith) h64.le; unfold n at this; nlinarith only [hk, h64, this, hk1, hz0]
  have hGa := gl_end hk hz0 hz1 hn
  have hGb : Gl k (1 / (2 - (1 - k) * z)) z < 1 := by
    have h0 := gr_theta0 hk0 hk1 hz0 hz1 (np_pos hk1 h8 hz0 hz1)
    have hBp : 0 < 1 - (1 - k) * z := by nlinarith only [hk, hk1, hz1, hz0]
    have e : Gl k (1 / (2 - (1 - k) * z)) z = Gr k (1 / (2 - (1 - k) * z)) z := by
      unfold Gl Gr
      congr 1
      set C := 2 - (1 - k) * z with hCdef
      have hC1 : C - 1 = 1 - (1 - k) * z := by rw [hCdef]; ring
      have hne : C ≠ 0 := hC.ne'
      have : 1 - 1 / C = (1 - (1 - k) * z) / C := by rw [← hC1]; field_simp
      rw [this]
      field_simp
    rw [e]; exact h0
  have pa := (gl_iff hk0 (by norm_num : (0:ℝ) < 2 / 5) (by norm_num) hz).1 hGa
  have pb := (gl_iff hk0 (by linarith) hb1 hz).1 hGb
  have hch := Pp_chord (k := k) (z := z) (a := 2 / 5) (b := 1 / (2 - (1 - k) * z)) (θ := θ)
    (by linarith) hk1 (by linarith) (by linarith) (by norm_num) hab hθ0 hb
  rw [gl_iff hk0 (by linarith) (by linarith) hz]
  have h1 : 0 < (1 / (2 - (1 - k) * z) - θ) * Pp k z (2 / 5) + (θ - 2 / 5) * Pp k z (1 / (2 - (1 - k) * z)) := by
    rcases eq_or_lt_of_le hθ0 with h | h
    · subst h; have : 0 < (1 / (2 - (1 - k) * z) - 2 / 5) := by linarith
      nlinarith only [mul_pos this pa, this, pa]
    · have h' : 0 < θ - 2 / 5 := by linarith
      have := mul_pos h' pb
      have h2 : 0 ≤ (1 / (2 - (1 - k) * z) - θ) * Pp k z (2 / 5) :=
        mul_nonneg (by linarith) pa.le
      linarith
  have h3 : 0 < (1 / (2 - (1 - k) * z) - 2 / 5) * Pp k z θ := lt_of_lt_of_le h1 hch
  exact pos_of_mul_pos_right h3 (by linarith) |>.trans_le le_rfl

/-! ### 3a, `z ≤ .5`, `θ ≥ θ₀` -/

/-- cleared form of `(1-z)/D1 + Q2 < 1` for `r` -/
def Hu (r z : ℝ) : Prop :=
  (1 - z) * (8 * (1 + 45 / 100 * z + 1 / 4 * z ^ 2))
    + ((1 - r * z) * (1 - r * z ^ 2)) * ((1 + z) * (1 / 2 + z) ^ 2 * (1 + 113 / 100 * z))
    < ((1 - r * z) * (1 - r * z ^ 2)) * (8 * (1 + 45 / 100 * z + 1 / 4 * z ^ 2))

private lemma hu_100_44 {z : ℝ} (hz0 : (1 / 10) ≤ z) (hz1 : z ≤ (11 / 100)) : Hu (11 / 25) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_110_44 {z : ℝ} (hz0 : (11 / 100) ≤ z) (hz1 : z ≤ (3 / 25)) : Hu (11 / 25) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_120_44 {z : ℝ} (hz0 : (3 / 25) ≤ z) (hz1 : z ≤ (13 / 100)) : Hu (11 / 25) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_130_44 {z : ℝ} (hz0 : (13 / 100) ≤ z) (hz1 : z ≤ (7 / 50)) : Hu (11 / 25) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_140_44 {z : ℝ} (hz0 : (7 / 50) ≤ z) (hz1 : z ≤ (3 / 20)) : Hu (11 / 25) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_150_44 {z : ℝ} (hz0 : (3 / 20) ≤ z) (hz1 : z ≤ (4 / 25)) : Hu (11 / 25) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_160_44 {z : ℝ} (hz0 : (4 / 25) ≤ z) (hz1 : z ≤ (17 / 100)) : Hu (11 / 25) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_170_44 {z : ℝ} (hz0 : (17 / 100) ≤ z) (hz1 : z ≤ (9 / 50)) : Hu (11 / 25) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_180_44 {z : ℝ} (hz0 : (9 / 50) ≤ z) (hz1 : z ≤ (19 / 100)) : Hu (11 / 25) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_190_44 {z : ℝ} (hz0 : (19 / 100) ≤ z) (hz1 : z ≤ (1 / 5)) : Hu (11 / 25) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_200_46 {z : ℝ} (hz0 : (1 / 5) ≤ z) (hz1 : z ≤ (1 / 4)) : Hu (23 / 50) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_250_46 {z : ℝ} (hz0 : (1 / 4) ≤ z) (hz1 : z ≤ (3 / 10)) : Hu (23 / 50) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_300_46 {z : ℝ} (hz0 : (3 / 10) ≤ z) (hz1 : z ≤ (7 / 20)) : Hu (23 / 50) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_350_46 {z : ℝ} (hz0 : (7 / 20) ≤ z) (hz1 : z ≤ (2 / 5)) : Hu (23 / 50) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_400_46 {z : ℝ} (hz0 : (2 / 5) ≤ z) (hz1 : z ≤ (9 / 20)) : Hu (23 / 50) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]

private lemma hu_450_46 {z : ℝ} (hz0 : (9 / 20) ≤ z) (hz1 : z ≤ (1 / 2)) : Hu (23 / 50) z := by
  unfold Hu
  have s := sub_nonneg.2 hz0
  have t := sub_nonneg.2 hz1
  linarith only [mul_nonneg (pow_nonneg s 0) (pow_nonneg t 7),
    mul_nonneg (pow_nonneg s 1) (pow_nonneg t 6),
    mul_nonneg (pow_nonneg s 2) (pow_nonneg t 5),
    mul_nonneg (pow_nonneg s 3) (pow_nonneg t 4),
    mul_nonneg (pow_nonneg s 4) (pow_nonneg t 3),
    mul_nonneg (pow_nonneg s 5) (pow_nonneg t 2),
    mul_nonneg (pow_nonneg s 6) (pow_nonneg t 1),
    mul_nonneg (pow_nonneg s 7) (pow_nonneg t 0)]


private lemma hu44 {z : ℝ} (hz0 : (1 / 10) ≤ z) (hz1 : z ≤ (1 / 5)) : Hu (44 / 100) z := by
  by_cases c0 : z ≤ (11 / 100)
  · have h := hu_100_44 (by linarith) c0
    rwa [show (44:ℝ) / 100 = 11 / 25 by norm_num]
  by_cases c1 : z ≤ (3 / 25)
  · have h := hu_110_44 (by linarith) c1
    rwa [show (44:ℝ) / 100 = 11 / 25 by norm_num]
  by_cases c2 : z ≤ (13 / 100)
  · have h := hu_120_44 (by linarith) c2
    rwa [show (44:ℝ) / 100 = 11 / 25 by norm_num]
  by_cases c3 : z ≤ (7 / 50)
  · have h := hu_130_44 (by linarith) c3
    rwa [show (44:ℝ) / 100 = 11 / 25 by norm_num]
  by_cases c4 : z ≤ (3 / 20)
  · have h := hu_140_44 (by linarith) c4
    rwa [show (44:ℝ) / 100 = 11 / 25 by norm_num]
  by_cases c5 : z ≤ (4 / 25)
  · have h := hu_150_44 (by linarith) c5
    rwa [show (44:ℝ) / 100 = 11 / 25 by norm_num]
  by_cases c6 : z ≤ (17 / 100)
  · have h := hu_160_44 (by linarith) c6
    rwa [show (44:ℝ) / 100 = 11 / 25 by norm_num]
  by_cases c7 : z ≤ (9 / 50)
  · have h := hu_170_44 (by linarith) c7
    rwa [show (44:ℝ) / 100 = 11 / 25 by norm_num]
  by_cases c8 : z ≤ (19 / 100)
  · have h := hu_180_44 (by linarith) c8
    rwa [show (44:ℝ) / 100 = 11 / 25 by norm_num]
  have h := hu_190_44 (by linarith) hz1
  rwa [show (44:ℝ) / 100 = 11 / 25 by norm_num]

private lemma hu46 {z : ℝ} (hz0 : (1 / 5) ≤ z) (hz1 : z ≤ (1 / 2)) : Hu (46 / 100) z := by
  by_cases c0 : z ≤ (1 / 4)
  · have h := hu_200_46 (by linarith) c0
    rwa [show (46:ℝ) / 100 = 23 / 50 by norm_num]
  by_cases c1 : z ≤ (3 / 10)
  · have h := hu_250_46 (by linarith) c1
    rwa [show (46:ℝ) / 100 = 23 / 50 by norm_num]
  by_cases c2 : z ≤ (7 / 20)
  · have h := hu_300_46 (by linarith) c2
    rwa [show (46:ℝ) / 100 = 23 / 50 by norm_num]
  by_cases c3 : z ≤ (2 / 5)
  · have h := hu_350_46 (by linarith) c3
    rwa [show (46:ℝ) / 100 = 23 / 50 by norm_num]
  by_cases c4 : z ≤ (9 / 20)
  · have h := hu_400_46 (by linarith) c4
    rwa [show (46:ℝ) / 100 = 23 / 50 by norm_num]
  have h := hu_450_46 (by linarith) hz1
  rwa [show (46:ℝ) / 100 = 23 / 50 by norm_num]


set_option maxHeartbeats 1000000 in
private lemma fr_core {k θ z r : ℝ} (hk : 62 / 100 ≤ k) (hk1 : k < 1) (hn : 1 - k ≤ r * z) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 46 / 100) (hθ5 : 1 / 2 ≤ θ) (hθ1 : θ ≤ 13 / 20) (hz0 : 1 / 10 ≤ z)
    (hz1 : z ≤ 1 / 2) (hu : Hu r z) :
    Fr k θ z ((1 - θ + 2 * θ * z) ^ 2 / 4) < 1 := by
  unfold Fr
  have hk0 : 0 < k := by linarith
  have hz : 0 < z := by linarith
  have hnz : (1 - k) * z ≤ r * z ^ 2 := by nlinarith only [hn, hk, hk1, hz0]
  have hz2' : z ^ 2 ≤ 1 / 4 := by nlinarith only [hz1, hk, hk1, hz0]
  have hrz2 : r * z ^ 2 ≤ 115 / 1000 := by
    calc r * z ^ 2 ≤ 46 / 100 * (1 / 4) := mul_le_mul hr1 hz2' (sq_nonneg z) (by norm_num)
      _ = 115 / 1000 := by norm_num
  have hBlow : 885 / 1000 ≤ 1 - (1 - k) * z := by linarith
  have hBp : 0 < 1 - (1 - k) * z := by linarith
  have hB1 : 1 - r * z ^ 2 ≤ 1 - (1 - k) * z := by linarith
  have hrz : r * z ≤ 23 / 100 := by nlinarith only [hr1, hr0, hz1]
  have hD1p : 0 < (1 - r * z) * (1 - r * z ^ 2) := by
    apply mul_pos <;> linarith
  have hD1k : (1 - r * z) * (1 - r * z ^ 2) ≤ k * (1 - (1 - k) * z) :=
    mul_le_mul (by linarith) hB1 (by linarith) hk0.le
  have hfirst : (1 - z) / (k * (1 - (1 - k) * z)) ≤ (1 - z) / ((1 - r * z) * (1 - r * z ^ 2)) :=
    div_le_div_of_nonneg_left (by linarith) hD1p hD1k
  have hW : 0 < 1 + 45 / 100 * z + 1 / 4 * z ^ 2 := by positivity
  have hkz : 0 ≤ k * z := by positivity
  have hV1 : (1 + k * z / 2) ^ 2 ≤ (1 + k * θ * z) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [mul_nonneg (sub_nonneg.2 hθ5) hkz, hθ5, hkz]
  have hV2 : k * (1 + 45 / 100 * z + 1 / 4 * z ^ 2)
      ≤ (1 + k * z / 2) ^ 2 - (1 - 45 / 100 * k) * z := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hk1.le) (show 0 ≤ 1 - z - k * z ^ 2 / 4 by nlinarith),
      hk, hk1, hz1, hz2']
  have hVp : 0 < (1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z :=
    lt_of_lt_of_le (mul_pos hk0 hW) (by linarith)
  have hkV : k / ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z)
      ≤ 1 / (1 + 45 / 100 * z + 1 / 4 * z ^ 2) := by
    rw [div_le_div_iff₀ hVp hW]; linarith [hV1, hV2]
  have hθz : 0 ≤ θ * z := mul_nonneg (by linarith) hz.le
  have hP : 1 - θ + θ * z ≤ (1 + z) / 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hθ5) (show 0 ≤ 1 - z by linarith), hθ5, hk, hk1, hz1]
  have hP0 : 0 ≤ 1 - θ + θ * z := by linarith
  have hσa : 1 - θ + 2 * θ * z ≤ 1 / 2 + z := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hθ5) (show 0 ≤ 1 / 2 - z by linarith), hθ5, hz1]
  have hσb : 0 ≤ 1 - θ + 2 * θ * z := by linarith
  have hσ : (1 - θ + 2 * θ * z) ^ 2 / 4 ≤ (1 / 2 + z) ^ 2 / 4 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hσb hσa 2) (by norm_num)
  have hσ0 : 0 ≤ (1 - θ + 2 * θ * z) ^ 2 / 4 := by positivity
  have hz2 : z / (1 - (1 - k) * z) ≤ 113 / 100 * z := by
    rw [div_le_iff₀ hBp]; nlinarith only [hk1, hn, hrz2, hr0]
  have hzB : 0 ≤ z / (1 - (1 - k) * z) := by positivity
  have hE2 : k * (1 - θ + θ * z) * ((1 - θ + 2 * θ * z) ^ 2 / 4) * (1 + z / (1 - (1 - k) * z))
        / ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z)
      ≤ (1 + z) * (1 / 2 + z) ^ 2 * (1 + 113 / 100 * z) / (8 * (1 + 45 / 100 * z + 1 / 4 * z ^ 2)) := by
    calc _ = ((1 - θ + θ * z) * ((1 - θ + 2 * θ * z) ^ 2 / 4) * (1 + z / (1 - (1 - k) * z)))
          * (k / ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z)) := by ring
      _ ≤ (((1 + z) / 2) * ((1 / 2 + z) ^ 2 / 4) * (1 + 113 / 100 * z))
          * (1 / (1 + 45 / 100 * z + 1 / 4 * z ^ 2)) := by
        apply mul_le_mul _ hkV (by positivity) (by positivity)
        apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
        exact mul_le_mul hP hσ hσ0 (by positivity)
      _ = _ := by field_simp; ring
  have hfin : (1 - z) / ((1 - r * z) * (1 - r * z ^ 2))
      + (1 + z) * (1 / 2 + z) ^ 2 * (1 + 113 / 100 * z) / (8 * (1 + 45 / 100 * z + 1 / 4 * z ^ 2)) < 1 := by
    rw [div_add_div _ _ hD1p.ne' (by positivity), div_lt_one (mul_pos hD1p (by positivity))]
    unfold Hu at hu; nlinarith only [hu]
  linarith

private lemma fr_low5 {k θ z : ℝ} (hk : 62 / 100 ≤ k) (hk1 : k < 1) (h8 : Bounds8 k z)
    (hθ5 : 1 / 2 ≤ θ) (hθ1 : θ ≤ 13 / 20) (hz0 : 1 / 10 ≤ z) (hz1 : z ≤ 1 / 2) :
    Fr k θ z ((1 - θ + 2 * θ * z) ^ 2 / 4) < 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := h8
  by_cases h : z ≤ 1 / 5
  · have := b1 hz0 h; unfold n at this
    exact fr_core hk hk1 this.le (by norm_num) (by norm_num) hθ5 hθ1 hz0 hz1 (hu44 hz0 h)
  · push Not at h
    have := b2 h.le hz1; unfold n at this
    exact fr_core hk hk1 this.le (by norm_num) (by norm_num) hθ5 hθ1 hz0 hz1 (hu46 h.le hz1)

private lemma fr_low {k θ z : ℝ} (hk : 62 / 100 ≤ k) (hk1 : k < 1) (h8 : Bounds8 k z)
    (hθ1 : θ ≤ 13 / 20) (hθ : 1 ≤ θ * (2 - (1 - k) * z)) (hz0 : 1 / 10 ≤ z) (hz1 : z ≤ 1 / 2) :
    Fr k θ z ((1 - θ + 2 * θ * z) ^ 2 / 4) < 1 := by
  have hz : 0 < z := by linarith
  have hC : 0 < 2 - (1 - k) * z := by nlinarith only [hk, hk1, hz1, hz0]
  have hθp : 0 < θ := by
    by_contra h; push Not at h
    linarith only [mul_nonpos_of_nonpos_of_nonneg h hC.le, hθ, h, hC]
  have hθ5 : 1 / 2 ≤ θ := by nlinarith only [mul_nonneg (sub_nonneg.2 hk1.le) hz.le, hθ, hk1, hz, hC]
  exact fr_low5 hk hk1 h8 hθ5 hθ1 hz0 hz1



/-! ### 3a, `z ≤ .5`, `θ ≤ θ₀`: chord for the quartic -/

/-- Cleared form of `Fl < 1` for `z ≤ .5` (quartic in `θ`), `B = 1 - (1-k) z`. -/
noncomputable def Qf (k z B θ : ℝ) : ℝ :=
  k * (1 - θ) * (B * ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z))
    - θ * (1 - z) * (B * ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z))
    - k * (1 - θ) * (k * (1 - θ + θ * z) * ((1 - θ + 2 * θ * z) ^ 2 / 4) * (B + z))

private lemma V_pos {k θ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 0 ≤ θ) (hz : 0 < z) (hz1 : z < 1) :
    0 < (1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z := by
  have hx : 0 ≤ k * θ * z := by positivity
  nlinarith only [mul_nonneg hx hx, mul_pos hk0 hz, hz1, hx, hk0, hz]

private lemma fl_iff {k θ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hz : 0 < z)
    (hz1 : z < 1) (hB : 0 < 1 - (1 - k) * z) :
    Fl k θ z ((1 - θ + 2 * θ * z) ^ 2 / 4) < 1 ↔ 0 < Qf k z (1 - (1 - k) * z) θ := by
  have hV := V_pos hk0 hk1 hθ0 hz hz1
  have hU : 0 < 1 - θ := by linarith
  have hD1 : 0 < k * (1 - θ) := mul_pos hk0 hU
  have hD2 : 0 < (1 - (1 - k) * z) * ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z) :=
    mul_pos hB hV
  unfold Fl Qf
  have e1 : 1 + z / (1 - (1 - k) * z) = ((1 - (1 - k) * z) + z) / (1 - (1 - k) * z) :=
    one_add_div hB.ne'
  rw [e1]
  have e2 : k * (1 - θ + θ * z) * ((1 - θ + 2 * θ * z) ^ 2 / 4)
      * (((1 - (1 - k) * z) + z) / (1 - (1 - k) * z))
      / ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z)
      = k * (1 - θ + θ * z) * ((1 - θ + 2 * θ * z) ^ 2 / 4) * ((1 - (1 - k) * z) + z)
      / ((1 - (1 - k) * z) * ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z)) := by
    field_simp
  rw [e2, div_add_div _ _ hD1.ne' hD2.ne', div_lt_one (mul_pos hD1 hD2)]
  constructor <;> intro h <;> nlinarith only [h]

set_option maxHeartbeats 1000000 in
private lemma Qf_chord {k z B a b θ : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hz0 : 1 / 10 ≤ z) (hz1 : z ≤ 1 / 2)
    (hBp : 0 < B) (ha : 0 < a) (hab : a ≤ b) (haθ : a ≤ θ) (hθb : θ ≤ b)
    (hs : θ + a + b ≤ 3 / 2) :
    (b - θ) * Qf k z B a + (θ - a) * Qf k z B b ≤ (b - a) * Qf k z B θ := by
  have hz : 0 < z := by linarith
  have hθ0 : 0 ≤ θ := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hs0 : 0 ≤ θ + a + b := by linarith
  have hQd : 0 ≤ θ ^ 2 + (a + b) * θ + a ^ 2 + a * b + b ^ 2 := by positivity
  have hw0 : 0 ≤ k ^ 2 * (B + z) / 4 := by positivity
  have hf : 0 ≤ 1 - z := by linarith
  have he : 0 ≤ 1 - 2 * z := by linarith
  have hT1 : (-(k ^ 2 * (B + z) / 4) * ((1 - z) * (1 - 2 * z) ^ 2))
      * (θ ^ 2 + (a + b) * θ + a ^ 2 + a * b + b ^ 2) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ hQd
    have : 0 ≤ (k ^ 2 * (B + z) / 4) * ((1 - z) * (1 - 2 * z) ^ 2) :=
      mul_nonneg hw0 (mul_nonneg hf (sq_nonneg _))
    linarith
  have hkz2 : k * z ≤ 2 := by nlinarith only [hk1, hk0, hz1]
  have hv : k ^ 2 * z ^ 2 ≤ 2 * k * z := by
    linarith only [mul_nonneg (mul_pos hk0 hz).le (sub_nonneg.2 hkz2), hk0, hz, hkz2]
  have hrest : -(k * B * (k ^ 2 * z ^ 2)) * (θ + a + b) - (1 - z) * B * (k ^ 2 * z ^ 2) * (θ + a + b)
      + k * B * (k ^ 2 * z ^ 2 - 2 * k * z) - (1 - z) * B * (2 * k * z) ≤ 0 := by
    have h1 : 0 ≤ k * B * (k ^ 2 * z ^ 2) * (θ + a + b) := by positivity
    have h2 : 0 ≤ (1 - z) * B * (k ^ 2 * z ^ 2) * (θ + a + b) := by positivity
    have h3 : k * B * (k ^ 2 * z ^ 2 - 2 * k * z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h4 : 0 ≤ (1 - z) * B * (2 * k * z) := by positivity
    linarith only [h1, h2, h3, h4]
  have hg0 : 3 / 2 * ((2 - z) * (1 - 2 * z) ^ 2 + 2 * (1 - 2 * z) * (1 - z))
      ≤ (1 - z) + 2 * (1 - 2 * z) * (2 - z) + (1 - 2 * z) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hz0) (sub_nonneg.2 hz1),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hz0) (sub_nonneg.2 hz1)) (sub_nonneg.2 hz0),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hz0) (sub_nonneg.2 hz1)) (sub_nonneg.2 hz1), hk0, hk1,
      hz0, hz1]
  have hg1 : 0 ≤ (2 - z) * (1 - 2 * z) ^ 2 + 2 * (1 - 2 * z) * (1 - z) := by
    have := mul_nonneg he hf
    linarith only [this, mul_nonneg (show 0 ≤ 2 - z by linarith only [hz1]) (sq_nonneg (1 - 2 * z))]
  have hW5 : (k ^ 2 * (B + z) / 4) * (((1 + (1 - z)) * (1 - 2 * z) ^ 2 + 2 * (1 - 2 * z) * (1 - z))
      * (θ + a + b) - ((1 - z) + 2 * (1 - 2 * z) * (1 + (1 - z)) + (1 - 2 * z) ^ 2)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hw0
    have : ((1 + (1 - z)) * (1 - 2 * z) ^ 2 + 2 * (1 - 2 * z) * (1 - z)) * (θ + a + b)
        ≤ ((1 + (1 - z)) * (1 - 2 * z) ^ 2 + 2 * (1 - 2 * z) * (1 - z)) * (3 / 2) :=
      mul_le_mul_of_nonneg_left hs (by linarith only [hg1])
    nlinarith only [hg0, this]
  have hR : (-(k ^ 2 * (B + z) / 4) * ((1 - z) * (1 - 2 * z) ^ 2))
      * (θ ^ 2 + (a + b) * θ + a ^ 2 + a * b + b ^ 2)
      + (-(k * B * (k ^ 2 * z ^ 2)) - (1 - z) * B * (k ^ 2 * z ^ 2)
        - (k ^ 2 * (B + z) / 4) * (-(1 + (1 - z)) * (1 - 2 * z) ^ 2 - 2 * (1 - 2 * z) * (1 - z)))
        * (θ + a + b)
      + (k * B * (k ^ 2 * z ^ 2 - 2 * k * z) - (1 - z) * B * (2 * k * z)
        - (k ^ 2 * (B + z) / 4) * ((1 - z) + 2 * (1 - 2 * z) * (1 + (1 - z)) + (1 - 2 * z) ^ 2))
      ≤ 0 := by
    linarith only [hT1, hrest, hW5]
  have key : (b - a) * Qf k z B θ - ((b - θ) * Qf k z B a + (θ - a) * Qf k z B b)
      = (b - a) * (θ - a) * (b - θ) * (-((-(k ^ 2 * (B + z) / 4) * ((1 - z) * (1 - 2 * z) ^ 2))
      * (θ ^ 2 + (a + b) * θ + a ^ 2 + a * b + b ^ 2)
      + (-(k * B * (k ^ 2 * z ^ 2)) - (1 - z) * B * (k ^ 2 * z ^ 2)
        - (k ^ 2 * (B + z) / 4) * (-(1 + (1 - z)) * (1 - 2 * z) ^ 2 - 2 * (1 - 2 * z) * (1 - z)))
        * (θ + a + b)
      + (k * B * (k ^ 2 * z ^ 2 - 2 * k * z) - (1 - z) * B * (2 * k * z)
        - (k ^ 2 * (B + z) / 4) * ((1 - z) + 2 * (1 - 2 * z) * (1 + (1 - z)) + (1 - 2 * z) ^ 2)))) := by
    unfold Qf; ring
  have hnn : 0 ≤ (b - a) * (θ - a) * (b - θ) * (-((-(k ^ 2 * (B + z) / 4) * ((1 - z) * (1 - 2 * z) ^ 2))
      * (θ ^ 2 + (a + b) * θ + a ^ 2 + a * b + b ^ 2)
      + (-(k * B * (k ^ 2 * z ^ 2)) - (1 - z) * B * (k ^ 2 * z ^ 2)
        - (k ^ 2 * (B + z) / 4) * (-(1 + (1 - z)) * (1 - 2 * z) ^ 2 - 2 * (1 - 2 * z) * (1 - z)))
        * (θ + a + b)
      + (k * B * (k ^ 2 * z ^ 2 - 2 * k * z) - (1 - z) * B * (2 * k * z)
        - (k ^ 2 * (B + z) / 4) * ((1 - z) + 2 * (1 - 2 * z) * (1 + (1 - z)) + (1 - 2 * z) ^ 2)))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  linarith

private lemma fl_low {k θ z : ℝ} (hk : 62 / 100 ≤ k) (hk1 : k < 1) (h8 : Bounds8 k z)
    (hθ0 : 2 / 5 ≤ θ) (hθ : θ * (2 - (1 - k) * z) ≤ 1) (hz0 : 1 / 10 ≤ z) (hz1 : z ≤ 1 / 2) :
    Fl k θ z ((1 - θ + 2 * θ * z) ^ 2 / 4) < 1 := by
  have hk0 : 0 < k := by linarith
  have hz : 0 < z := by linarith
  have hn484 := n_bound484 h8 hz0 (by linarith)
  have hnz : (1 - k) * z ≤ 121 / 1000 := by nlinarith only [hz1, hn484, hk1]
  have hC : 0 < 2 - (1 - k) * z := by nlinarith only [hnz]
  have hB : 0 < 1 - (1 - k) * z := by linarith
  have hb : θ ≤ 1 / (2 - (1 - k) * z) := by rw [le_div_iff₀ hC]; linarith
  have hb5 : 1 / 2 ≤ 1 / (2 - (1 - k) * z) := by
    rw [div_le_div_iff₀ (by norm_num) hC]; linarith only [mul_nonneg (sub_nonneg.2 hk1.le) hz.le, hk1, hz]
  have hb54 : 1 / (2 - (1 - k) * z) ≤ 54 / 100 := by
    rw [div_le_iff₀ hC]; linarith
  have hGa : Fl k (2 / 5) z ((1 - 2 / 5 + 2 * (2 / 5) * z) ^ 2 / 4) < 1 :=
    fl_end hk hk1 hz0 (by linarith) hn484 (by positivity) (by nlinarith only [hz1, hk, hn484, hk1, hz0])
  have hGb : Fl k (1 / (2 - (1 - k) * z)) z
      ((1 - 1 / (2 - (1 - k) * z) + 2 * (1 / (2 - (1 - k) * z)) * z) ^ 2 / 4) < 1 := by
    have h0 := fr_low5 hk hk1 h8 hb5 (by linarith) hz0 hz1
    have e : Fl k (1 / (2 - (1 - k) * z)) z
        ((1 - 1 / (2 - (1 - k) * z) + 2 * (1 / (2 - (1 - k) * z)) * z) ^ 2 / 4)
        = Fr k (1 / (2 - (1 - k) * z)) z
        ((1 - 1 / (2 - (1 - k) * z) + 2 * (1 / (2 - (1 - k) * z)) * z) ^ 2 / 4) := by
      unfold Fl Fr
      congr 1
      set C := 2 - (1 - k) * z with hCdef
      have hC1 : C - 1 = 1 - (1 - k) * z := by rw [hCdef]; ring
      have hne : C ≠ 0 := hC.ne'
      have : 1 - 1 / C = (1 - (1 - k) * z) / C := by rw [← hC1]; field_simp
      rw [this]
      field_simp
    rw [e]; exact h0
  have hb1 : 1 / (2 - (1 - k) * z) < 1 := by linarith
  have pa := (fl_iff hk0 hk1 (by norm_num) (by norm_num) hz (by linarith) hB).1 hGa
  have pb := (fl_iff hk0 hk1 (by linarith) hb1 hz (by linarith) hB).1 hGb
  have hch := Qf_chord (k := k) (z := z) (B := 1 - (1 - k) * z) (a := 2 / 5)
    (b := 1 / (2 - (1 - k) * z)) (θ := θ) hk0 hk1 hz0 hz1 hB (by norm_num) (by linarith) hθ0 hb
    (by linarith)
  rw [fl_iff hk0 hk1 (by linarith) (by linarith) hz (by linarith) hB]
  have h1 : 0 < (1 / (2 - (1 - k) * z) - θ) * Qf k z (1 - (1 - k) * z) (2 / 5)
      + (θ - 2 / 5) * Qf k z (1 - (1 - k) * z) (1 / (2 - (1 - k) * z)) := by
    rcases eq_or_lt_of_le hθ0 with h | h
    · subst h
      have : 0 < (1 / (2 - (1 - k) * z) - 2 / 5) := by linarith
      nlinarith only [mul_pos this pa, this, pa]
    · have h' : 0 < θ - 2 / 5 := by linarith
      have := mul_pos h' pb
      have h2 : 0 ≤ (1 / (2 - (1 - k) * z) - θ) * Qf k z (1 - (1 - k) * z) (2 / 5) :=
        mul_nonneg (by linarith) pa.le
      linarith
  have h3 : 0 < (1 / (2 - (1 - k) * z) - 2 / 5) * Qf k z (1 - (1 - k) * z) θ :=
    lt_of_lt_of_le h1 hch
  exact pos_of_mul_pos_right h3 (by linarith) |>.trans_le le_rfl


/-! ### 3a, `.5 < z ≤ .58`: the `θ₀` check by a Bernstein certificate -/

noncomputable def Mm3 (n z : ℝ) : ℝ :=
  ((2 - n * z) + (1 - n) * z) ^ 2 - (1 - 45 / 100 * (1 - n)) * z * (2 - n * z) ^ 2
noncomputable def N3 (n z : ℝ) : ℝ :=
  (1 - n) * (1 - n * z) * Mm3 n z - (1 - z) * Mm3 n z
    - (1 - n) ^ 2 * z ^ 2 * (1 - n * z + z) ^ 2 * (2 - n * z)

/-- The Bernstein basis of bidegree `(5, 10)` in `(t, a)` and `(c, d)`. -/
def N3b (t a c d : ℝ) (i j : ℕ) : ℝ := t ^ i * a ^ (5 - i) * c ^ j * d ^ (10 - j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma N3_pos_box {t z : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz0 : 1 / 2 ≤ z) (hz1 : z ≤ 29 / 50) :
    0 < N3 (121 / 250 * z * t) z := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - t := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = z - 1 / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 29 / 50 - z := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have key : N3 (121 / 250 * z * t) z =
      (268470649936049359050552507503 / 2048000000000000000) * N3b t a c d 0 0 +
      (269309883334486859050552507503 / 204800000000000000) * N3b t a c d 0 1 +
      (2429462167783819231454972567527 / 409600000000000000) * N3b t a c d 0 2 +
      (811068077737835577151657522509 / 51200000000000000) * N3b t a c d 0 3 +
      (5681580816625786540061602657563 / 204800000000000000) * N3b t a c d 0 4 +
      (17042805364916422120184807972689 / 512000000000000000) * N3b t a c d 0 5 +
      (5675415142797661540061602657563 / 204800000000000000) * N3b t a c d 0 6 +
      (809270714456585577151657522509 / 51200000000000000) * N3b t a c d 0 7 +
      (2421105966611944231454972567527 / 409600000000000000) * N3b t a c d 0 8 +
      (268016328646986859050552507503 / 204800000000000000) * N3b t a c d 0 9 +
      (266764351107924359050552507503 / 2048000000000000000) * N3b t a c d 0 10 +
      (202753429629652874675552507503 / 409600000000000000) * N3b t a c d 1 0 +
      (202435024478285687175552507503 / 40960000000000000) * N3b t a c d 1 1 +
      (1817406905485235247079972567527 / 81920000000000000) * N3b t a c d 1 2 +
      (603744171921185186526657522509 / 10240000000000000) * N3b t a c d 1 3 +
      (4207861554046929118186602657563 / 40960000000000000) * N3b t a c d 1 4 +
      (12556564143854654542059807972689 / 102400000000000000) * N3b t a c d 1 5 +
      (4159138416513350993186602657563 / 40960000000000000) * N3b t a c d 1 6 +
      (589809138893466436526657522509 / 10240000000000000) * N3b t a c d 1 7 +
      (1754593289654563372079972567527 / 81920000000000000) * N3b t a c d 1 8 +
      (193107343031473187175552507503 / 40960000000000000) * N3b t a c d 1 9 +
      (191058572170824749675552507503 / 409600000000000000) * N3b t a c d 1 10 +
      (145738490559904949870865007503 / 204800000000000000) * N3b t a c d 2 0 +
      (144635866528838055339615007503 / 20480000000000000) * N3b t a c d 2 1 +
      (1290456835520711931650285067527 / 40960000000000000) * N3b t a c d 2 2 +
      (425949162432974126956345022509 / 5120000000000000) * N3b t a c d 2 3 +
      (2949088034399998087913165157563 / 20480000000000000) * N3b t a c d 2 4 +
      (8740201933141751783270745472689 / 51200000000000000) * N3b t a c d 2 5 +
      (2874587725706067039475665157563 / 20480000000000000) * N3b t a c d 2 6 +
      (404665402619940221331345022509 / 5120000000000000) * N3b t a c d 2 7 +
      (1194695256736747145087785067527 / 40960000000000000) * N3b t a c d 2 8 +
      (130452153998152231589615007503 / 20480000000000000) * N3b t a c d 2 9 +
      (128013987045632326433365007503 / 204800000000000000) * N3b t a c d 2 10 +
      (96591223567335980144302507503 / 204800000000000000) * N3b t a c d 3 0 +
      (95019979144743817058365007503 / 20480000000000000) * N3b t a c d 3 1 +
      (840033276468876604501847567527 / 40960000000000000) * N3b t a c d 3 2 +
      (274632336459240484378220022509 / 5120000000000000) * N3b t a c d 3 3 +
      (1882504847848983024436602657563 / 20480000000000000) * N3b t a c d 3 4 +
      (5521064924181846112958245472689 / 51200000000000000) * N3b t a c d 3 5 +
      (1796021230912462394677227657563 / 20480000000000000) * N3b t a c d 3 6 +
      (249935813861725487808470022509 / 5120000000000000) * N3b t a c d 3 7 +
      (728996990060882386550822567527 / 40960000000000000) * N3b t a c d 3 8 +
      (78590482381646514297465007503 / 20480000000000000) * N3b t a c d 3 9 +
      (76086980999341526312927507503 / 204800000000000000) * N3b t a c d 3 10 +
      (54529353203658001628677507503 / 409600000000000000) * N3b t a c d 4 0 +
      (52752067313785381999771257503 / 40960000000000000) * N3b t a c d 4 1 +
      (458118148762556990244035067527 / 81920000000000000) * N3b t a c d 4 2 +
      (146946399620965884866501272509 / 10240000000000000) * N3b t a c d 4 3 +
      (986904180100441162874102657563 / 40960000000000000) * N3b t a c d 4 4 +
      (2831536848119376983807464222689 / 102400000000000000) * N3b t a c d 4 5 +
      (899515795869243774046090157563 / 40960000000000000) * N3b t a c d 4 6 +
      (121997548943565651302948272509 / 10240000000000000) * N3b t a c d 4 7 +
      (345992644888621613167511887527 / 81920000000000000) * N3b t a c d 4 8 +
      (36170778449362265902019849503 / 40960000000000000) * N3b t a c d 4 9 +
      (33850711533845473137409327503 / 409600000000000000) * N3b t a c d 4 10 +
      (4705858112219551257083927657 / 512000000000000000) * N3b t a c d 5 0 +
      (8527308232021869085212777189 / 102400000000000000) * N3b t a c d 5 1 +
      (8578840836672016419442255197 / 25600000000000000) * N3b t a c d 5 2 +
      (20125327657976638463157862817 / 25600000000000000) * N3b t a c d 5 3 +
      (60663490949570740914992949547 / 51200000000000000) * N3b t a c d 5 4 +
      (304572534487876473121350275407 / 256000000000000000) * N3b t a c d 5 5 +
      (20376394044420872815592591961 / 25600000000000000) * N3b t a c d 5 6 +
      (8758245867876053986210565317 / 25600000000000000) * N3b t a c d 5 7 +
      (8778625713779089483234298813 / 102400000000000000) * N3b t a c d 5 8 +
      (195420525830018127491186073 / 20480000000000000) * N3b t a c d 5 9 +
      (8094901821763140949447492497 / 190734863281250000000000000000 : ℝ) := by
    simp only [N3b, Nat.reduceSub]
    rw [ha, hc, hd]; unfold N3 Mm3; ring
  rw [key]
  simp only [N3b, Nat.reduceSub]
  positivity

private lemma N3_pos {n z : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 121 / 250 * z) (hz0 : 1 / 2 ≤ z)
    (hz1 : z ≤ 29 / 50) : 0 < N3 n z := by
  have hz : 0 < z := by linarith
  have hd : 0 < 121 / 250 * z := by positivity
  have ht0 : 0 ≤ n / (121 / 250 * z) := div_nonneg h0 hd.le
  have ht1 : n / (121 / 250 * z) ≤ 1 := by rw [div_le_one hd]; exact h1
  have := N3_pos_box ht0 ht1 hz0 hz1
  have e : 121 / 250 * z * (n / (121 / 250 * z)) = n := by field_simp
  rwa [e] at this

private lemma fr_theta0_aux {k z B C M : ℝ} (hk0 : 0 < k) (hz : 0 < z) (hBp : 0 < B) (hCB : C = 1 + B)
    (hCp : 0 < C) (hMdef : M = (C + k * z) ^ 2 - (1 - 45 / 100 * k) * z * C ^ 2) (hMp : 0 < M)
    (hN : 0 < k * B * M - (1 - z) * M - k ^ 2 * z ^ 2 * (B + z) ^ 2 * C) :
    (1 - z) / (k * B) + k * (1 - 1 / C + 1 / C * z) * z ^ 2 * (1 + z / B)
      / ((1 + k * (1 / C) * z) ^ 2 - (1 - 45 / 100 * k) * z) < 1 := by
  have eV : (1 + k * (1 / C) * z) ^ 2 - (1 - 45 / 100 * k) * z = M / C ^ 2 := by
    rw [hMdef]; field_simp
  have eP : 1 - 1 / C + 1 / C * z = (B + z) / C := by
    rw [hCB]; field_simp; ring
  have e2 : k * ((B + z) / C) * z ^ 2 * (1 + z / B) / (M / C ^ 2)
      = k * z ^ 2 * (B + z) ^ 2 * C / (B * M) := by
    field_simp
  rw [eV, eP, e2, div_add_div _ _ (by positivity) (by positivity),
    div_lt_one (by positivity)]
  nlinarith only [hN, hBp]

private lemma fr_theta0_mid {k z : ℝ} (hk : 62 / 100 ≤ k) (hk1 : k < 1) (hz0 : 1 / 2 ≤ z)
    (hz1 : z ≤ 58 / 100) (hn : 1 - k ≤ 121 / 250 * z) :
    Fr k (1 / (2 - (1 - k) * z)) z (z ^ 2) < 1 := by
  have hk0 : 0 < k := by linarith
  have hz : 0 < z := by linarith
  have hz2 : z * z ≤ 3364 / 10000 := by nlinarith only [hz1, hk, hk1, hz0]
  have hnz : (1 - k) * z ≤ 121 / 250 * z * z := mul_le_mul_of_nonneg_right hn hz.le
  have hBp : 0 < 1 - (1 - k) * z := by nlinarith only [hz2, hnz]
  have hCp : 0 < 2 - (1 - k) * z := by nlinarith only [hz2, hnz]
  have hN := N3_pos (n := 1 - k) (z := z) (by linarith) hn hz0 (by linarith)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 - (1 - k) * z := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 - (1 - k) * z := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (C + k * z) ^ 2 - (1 - 45 / 100 * k) * z * C ^ 2 := ⟨_, rfl⟩
  have hCB : C = 1 + B := by rw [hB, hC]; ring
  rw [← hB] at hBp; rw [← hC] at hCp
  have hVp := V_pos (θ := 1 / C) hk0 hk1 (by positivity) hz (by linarith)
  have hMp : 0 < M := by
    have : M = C ^ 2 * ((1 + k * (1 / C) * z) ^ 2 - (1 - 45 / 100 * k) * z) := by
      rw [hM]; field_simp
    rw [this]; positivity
  have e3 : N3 (1 - k) z = k * B * M - (1 - z) * M - k ^ 2 * z ^ 2 * (B + z) ^ 2 * C := by
    rw [hM, hB, hC]; unfold N3 Mm3; ring
  rw [e3] at hN
  have := fr_theta0_aux hk0 hz hBp hCB hCp hM hMp hN
  unfold Fr
  rw [← hB, ← hC]
  exact this

private lemma fr_mid {k θ z : ℝ} (hk : 62 / 100 ≤ k) (hk1 : k < 1) (h8 : Bounds8 k z)
    (hθ1 : θ ≤ 13 / 20) (hθ : 1 ≤ θ * (2 - (1 - k) * z)) (hz0 : 1 / 2 < z) (hz1 : z ≤ 58 / 100) :
    Fr k θ z (z ^ 2) < 1 := by
  have hk0 : 0 < k := by linarith
  have hz : 0 < z := by linarith
  have hn484 := n_bound484 h8 (by linarith) hz1
  have hn484' : 1 - k ≤ 121 / 250 * z := by linarith
  have hC : 0 < 2 - (1 - k) * z := by nlinarith only [hk, hz0, hz1]
  have hθ0 : 1 / (2 - (1 - k) * z) ≤ θ := by rw [div_le_iff₀ hC]; linarith
  have hpos : 0 < 1 / (2 - (1 - k) * z) := by positivity
  have h0 := fr_theta0_mid hk hk1 hz0.le hz1 hn484'
  have hz2 : z * z ≤ 3364 / 10000 := by nlinarith only [hz1, hz0]
  have hnz : (1 - k) * z ≤ 121 / 250 * z * z := mul_le_mul_of_nonneg_right hn484' hz.le
  have hBp : 0 < 1 - (1 - k) * z := by nlinarith only [hz0, hz1, hz2, hnz]
  refine lt_of_le_of_lt ?_ h0
  unfold Fr
  refine add_le_add le_rfl ?_
  set θ₀ := 1 / (2 - (1 - k) * z) with hθ₀
  have hP : 1 - θ + θ * z ≤ 1 - θ₀ + θ₀ * z := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hθ0) (show 0 ≤ 1 - z by linarith), hθ0, hz0, hz1]
  have hP0 : 0 ≤ 1 - θ + θ * z := by
    have : 0 ≤ θ * z := mul_nonneg (by linarith) hz.le
    linarith
  have hV0 := V_pos (θ := θ₀) hk0 hk1 hpos.le hz (by linarith)
  have hV1 : (1 + k * θ₀ * z) ^ 2 ≤ (1 + k * θ * z) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith only [mul_nonneg hk0.le hz.le,
      mul_nonneg (mul_nonneg hk0.le hz.le) (sub_nonneg.2 hθ0), hk0, hz, hθ0]
  apply div_le_div₀ _ _ hV0 (by linarith)
  · have hq : 0 ≤ 1 + z / (1 - (1 - k) * z) := by positivity
    have : 0 ≤ 1 - θ₀ + θ₀ * z := by linarith
    positivity
  · have hq : 0 ≤ 1 + z / (1 - (1 - k) * z) := by positivity
    have h1 : k * (1 - θ + θ * z) ≤ k * (1 - θ₀ + θ₀ * z) := mul_le_mul_of_nonneg_left hP hk0.le
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg z)
    exact mul_le_mul_of_nonneg_right h2 hq

/-- Cleared form of `Fl < 1` for `σ = z²` (cubic in `θ`). -/
noncomputable def Qg (k z B θ : ℝ) : ℝ :=
  k * (1 - θ) * (B * ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z))
    - θ * (1 - z) * (B * ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z))
    - k * (1 - θ) * (k * (1 - θ + θ * z) * (z ^ 2) * (B + z))

private lemma fl_iff2 {k θ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hz : 0 < z)
    (hz1 : z < 1) (hB : 0 < 1 - (1 - k) * z) :
    Fl k θ z (z ^ 2) < 1 ↔ 0 < Qg k z (1 - (1 - k) * z) θ := by
  have hV := V_pos hk0 hk1 hθ0 hz hz1
  have hU : 0 < 1 - θ := by linarith
  have hD1 : 0 < k * (1 - θ) := mul_pos hk0 hU
  have hD2 : 0 < (1 - (1 - k) * z) * ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z) :=
    mul_pos hB hV
  unfold Fl Qg
  have e1 : 1 + z / (1 - (1 - k) * z) = ((1 - (1 - k) * z) + z) / (1 - (1 - k) * z) :=
    one_add_div hB.ne'
  rw [e1]
  have e2 : k * (1 - θ + θ * z) * (z ^ 2) * (((1 - (1 - k) * z) + z) / (1 - (1 - k) * z))
      / ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z)
      = k * (1 - θ + θ * z) * (z ^ 2) * ((1 - (1 - k) * z) + z)
      / ((1 - (1 - k) * z) * ((1 + k * θ * z) ^ 2 - (1 - 45 / 100 * k) * z)) := by
    field_simp
  rw [e2, div_add_div _ _ hD1.ne' hD2.ne', div_lt_one (mul_pos hD1 hD2)]
  constructor <;> intro h <;> nlinarith only [h]

private lemma Qg_chord {k z B a b θ : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hz0 : 1 / 2 ≤ z) (hz1 : z ≤ 58 / 100)
    (hBp : 0 < B) (ha : 0 < a) (hab : a ≤ b) (haθ : a ≤ θ) (hθb : θ ≤ b) :
    (b - θ) * Qg k z B a + (θ - a) * Qg k z B b ≤ (b - a) * Qg k z B θ := by
  have hz : 0 < z := by linarith
  have hkz2 : k * z ≤ 2 := by nlinarith only [hk1, hk0, hz1]
  have hv : k ^ 2 * z ^ 2 ≤ 2 * k * z := by
    linarith only [mul_nonneg (mul_pos hk0 hz).le (sub_nonneg.2 hkz2), hk0, hz, hkz2]
  have hc3 : -(k * B * (k ^ 2 * z ^ 2)) - (1 - z) * B * (k ^ 2 * z ^ 2) ≤ 0 := by
    have h1 : 0 ≤ k * B * (k ^ 2 * z ^ 2) := by positivity
    have h2 : 0 ≤ (1 - z) * B * (k ^ 2 * z ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) hBp.le) (by positivity)
    linarith
  have hc2 : k * B * (k ^ 2 * z ^ 2 - 2 * k * z) - (1 - z) * B * (2 * k * z)
      - k ^ 2 * z ^ 2 * (B + z) * (1 - z) ≤ 0 := by
    have h3 : k * B * (k ^ 2 * z ^ 2 - 2 * k * z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h4 : 0 ≤ (1 - z) * B * (2 * k * z) :=
      mul_nonneg (mul_nonneg (by linarith) hBp.le) (by positivity)
    have h5 : 0 ≤ k ^ 2 * z ^ 2 * (B + z) * (1 - z) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hs0 : 0 ≤ θ + a + b := by linarith
  have hR : (-(k * B * (k ^ 2 * z ^ 2)) - (1 - z) * B * (k ^ 2 * z ^ 2)) * (θ + a + b)
      + (k * B * (k ^ 2 * z ^ 2 - 2 * k * z) - (1 - z) * B * (2 * k * z)
      - k ^ 2 * z ^ 2 * (B + z) * (1 - z)) ≤ 0 := by
    linarith only [mul_nonneg (neg_nonneg.2 hc3) hs0, hc2, hc3, hs0]
  have key : (b - a) * Qg k z B θ - ((b - θ) * Qg k z B a + (θ - a) * Qg k z B b)
      = (b - a) * (θ - a) * (b - θ) * (-((-(k * B * (k ^ 2 * z ^ 2)) - (1 - z) * B * (k ^ 2 * z ^ 2))
        * (θ + a + b) + (k * B * (k ^ 2 * z ^ 2 - 2 * k * z) - (1 - z) * B * (2 * k * z)
      - k ^ 2 * z ^ 2 * (B + z) * (1 - z)))) := by
    unfold Qg; ring
  have hnn : 0 ≤ (b - a) * (θ - a) * (b - θ) * (-((-(k * B * (k ^ 2 * z ^ 2)) - (1 - z) * B * (k ^ 2 * z ^ 2))
        * (θ + a + b) + (k * B * (k ^ 2 * z ^ 2 - 2 * k * z) - (1 - z) * B * (2 * k * z)
      - k ^ 2 * z ^ 2 * (B + z) * (1 - z)))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  linarith

private lemma fl_mid {k θ z : ℝ} (hk : 62 / 100 ≤ k) (hk1 : k < 1) (h8 : Bounds8 k z)
    (hθ0 : 2 / 5 ≤ θ) (hθ : θ * (2 - (1 - k) * z) ≤ 1) (hz0 : 1 / 2 < z) (hz1 : z ≤ 58 / 100) :
    Fl k θ z (z ^ 2) < 1 := by
  have hk0 : 0 < k := by linarith
  have hz : 0 < z := by linarith
  have hn484 := n_bound484 h8 (by linarith) hz1
  have hn484' : 1 - k ≤ 121 / 250 * z := by linarith
  have hz2 : z * z ≤ 3364 / 10000 := by nlinarith only [hz1, hk, hk1, hz0]
  have hnz : (1 - k) * z ≤ 121 / 250 * z * z := mul_le_mul_of_nonneg_right hn484' hz.le
  have hC : 0 < 2 - (1 - k) * z := by nlinarith only [hz0, hz1, hz2, hnz]
  have hB : 0 < 1 - (1 - k) * z := by nlinarith only [hz0, hz1, hz2, hnz]
  have hb : θ ≤ 1 / (2 - (1 - k) * z) := by rw [le_div_iff₀ hC]; linarith
  have hb5 : 1 / 2 ≤ 1 / (2 - (1 - k) * z) := by
    rw [div_le_div_iff₀ (by norm_num) hC]; linarith only [mul_nonneg (sub_nonneg.2 hk1.le) hz.le, hk1, hz]
  have hb1 : 1 / (2 - (1 - k) * z) < 1 := by
    rw [div_lt_one hC]; nlinarith only [mul_nonneg (sub_nonneg.2 hk1.le) hz.le, hz0, hz1, hz2, hnz]
  have hGa : Fl k (2 / 5) z (z ^ 2) < 1 :=
    fl_end hk hk1 (by linarith) hz1 hn484 (by positivity) (by nlinarith only [hz2])
  have hGb : Fl k (1 / (2 - (1 - k) * z)) z (z ^ 2) < 1 := by
    have h0 := fr_theta0_mid hk hk1 hz0.le hz1 hn484'
    have e : Fl k (1 / (2 - (1 - k) * z)) z (z ^ 2) = Fr k (1 / (2 - (1 - k) * z)) z (z ^ 2) := by
      unfold Fl Fr
      congr 1
      set C := 2 - (1 - k) * z with hCdef
      have hC1 : C - 1 = 1 - (1 - k) * z := by rw [hCdef]; ring
      have hne : C ≠ 0 := hC.ne'
      have : 1 - 1 / C = (1 - (1 - k) * z) / C := by rw [← hC1]; field_simp
      rw [this]
      field_simp
    rw [e]; exact h0
  have pa := (fl_iff2 hk0 hk1 (by norm_num) (by norm_num) hz (by linarith) hB).1 hGa
  have pb := (fl_iff2 hk0 hk1 (by linarith) hb1 hz (by linarith) hB).1 hGb
  have hch := Qg_chord (k := k) (z := z) (B := 1 - (1 - k) * z) (a := 2 / 5)
    (b := 1 / (2 - (1 - k) * z)) (θ := θ) hk0 hk1 hz0.le hz1 hB (by norm_num) (by linarith) hθ0 hb
  rw [fl_iff2 hk0 hk1 (by linarith) (by linarith) hz (by linarith) hB]
  have h1 : 0 < (1 / (2 - (1 - k) * z) - θ) * Qg k z (1 - (1 - k) * z) (2 / 5)
      + (θ - 2 / 5) * Qg k z (1 - (1 - k) * z) (1 / (2 - (1 - k) * z)) := by
    rcases eq_or_lt_of_le hθ0 with h | h
    · subst h
      have : 0 < (1 / (2 - (1 - k) * z) - 2 / 5) := by linarith
      nlinarith only [mul_pos this pa, this, pa]
    · have h' : 0 < θ - 2 / 5 := by linarith
      have := mul_pos h' pb
      have h2 : 0 ≤ (1 / (2 - (1 - k) * z) - θ) * Qg k z (1 - (1 - k) * z) (2 / 5) :=
        mul_nonneg (by linarith) pa.le
      linarith
  have h3 : 0 < (1 / (2 - (1 - k) * z) - 2 / 5) * Qg k z (1 - (1 - k) * z) θ :=
    lt_of_lt_of_le h1 hch
  exact pos_of_mul_pos_right h3 (by linarith) |>.trans_le le_rfl

/-! ### Analytic steps (convexity chords and the `θ₀` checks) -/






/-! ### Assembly -/

theorem sec3_false {k θ z : ℝ} (hk1 : k < 1) (hk62 : 62 / 100 ≤ k)
    (hθ0 : 2 / 5 < θ) (hθ1 : θ < 13 / 20) (hz0 : 1 / 10 ≤ z) (hz1 : z < 1)
    (hY : Y k θ z < 1) (hG : 0 < G k θ z)
    (h1 : n k * (1 / T k θ z - S k θ z)
      ≤ G k θ z * (S k θ z / (θ * D k θ z) - 1))
    (h8 : Bounds8 k z)
    (h3 : θ * (1 - z) ≤ Y k θ z →
      (Y k θ z - θ * (1 - z)) * (1 - (1 - Y k θ z) * T k θ z)
        ≤ k * P θ z * sig1 k θ z * (l k θ z + Y k θ z) / (S k θ z) ^ 2)
    (h4 : Y k θ z * (1 - sig2 θ z / (θ * (S k θ z + z))) ≤ θ * (1 - z)) : False := by
  have hk0 : 0 < k := by linarith
  obtain ⟨hf1, hf2, hf3⟩ := wall18_facts hk0 hk1 hθ0 hθ1 hz0 hz1 hG h1
  have hnk : n k = 1 - k := rfl
  have hU : U θ = 1 - θ := rfl
  have hPd : P θ z = U θ + θ * z := rfl
  have hz : 0 < z := by linarith
  have hθ : 0 < θ := by linarith
  have hPz : z ≤ P θ z := by
    rw [hPd, hU]; nlinarith only [mul_nonneg (sub_nonneg.2 hz1.le) (show 0 ≤ 1 - θ by linarith), hz1, hθ1]
  have hnU : n k < U θ := by
    have : n k * z ≤ n k * P θ z := mul_le_mul_of_nonneg_left hPz (by rw [hnk]; linarith)
    nlinarith only [this, hk1, hf1, hk62, hz0]
  have hθk : θ < k := by rw [hU, hnk] at hnU; linarith
  have hn38 : 1 - k ≤ 38 / 100 := by linarith
  have hB : 0 < 1 - (1 - k) * z := by nlinarith only [hk62, hk1, hz1]
  have hYU : k * (1 - θ) ≤ Y k θ z := Y_ge_d k θ z
  have hYB : k * (θ * (1 - (1 - k) * z)) ≤ Y k θ z := Y_ge_B hk0 hk1 hθ0 hθ1 hz1 hz0
  have hw : 0 ≤ θ * (1 - z) := mul_nonneg hθ.le (sub_nonneg.2 hz1.le)
  have hq4 := h4
  by_cases hz8 : 4 / 5 ≤ z
  · -- 3c
    have hYl : 0 < k * (1 - θ) := mul_pos hk0 (by linarith)
    have := red_h4 hYl hYU hw hq4
    have hg := gl_high hk62 hk1 hθ0.le hθ1.le hz8 hz1.le
    unfold Gl at hg
    have e : (S k θ z + z) = S k θ z + z := rfl
    linarith
  · push Not at hz8
    by_cases hz58 : 58 / 100 ≤ z
    · -- 3b
      rcases le_total (θ * (2 - (1 - k) * z)) 1 with hθc | hθc
      · have hYl : 0 < k * (1 - θ) := mul_pos hk0 (by linarith)
        have := red_h4 hYl hYU hw hq4
        have hg := gl_mid hk62 hk1 h8 hθ0.le hθc hz58 hz8.le
        unfold Gl at hg
        linarith
      · have hYl : 0 < k * (θ * (1 - (1 - k) * z)) := by positivity
        have := red_h4 hYl hYB hw hq4
        have e : θ * (1 - z) / (k * (θ * (1 - (1 - k) * z))) = (1 - z) / (k * (1 - (1 - k) * z)) := by
          field_simp
        rw [e] at this
        have hg := gr_mid hk62 hk1 h8 hθ1.le hθc hz58 hz8.le
        unfold Gr at hg
        linarith
    · -- 3a
      push Not at hz58
      have hn484 := n_bound484 h8 hz0 hz58.le
      have hB837 : 837 / 1000 ≤ 1 - (1 - k) * z := by nlinarith only [hz58, hn484, hk1]
      have hY45 := Y45_aux hk0 hθ hB837 hYU hYB
      have hσ0 := sig1_nonneg k θ z
      -- σ-hat
      have hσ : ∃ σ, sig1 k θ z ≤ σ ∧ (z ≤ 1 / 2 → σ = (1 - θ + 2 * θ * z) ^ 2 / 4) ∧
          (1 / 2 < z → σ = z ^ 2) := by
        by_cases hzh : z ≤ 1 / 2
        · refine ⟨(1 - θ + 2 * θ * z) ^ 2 / 4, ?_, fun _ => rfl, fun h => absurd h (not_lt.2 hzh)⟩
          unfold sig1; rw [ite_eq_left hzh]; unfold U; exact le_refl _
        · push Not at hzh
          exact ⟨z ^ 2, (sig1_bounds hk0 hk1 hθ hθk hzh hz1).1, fun h => absurd h (not_le.2 hzh),
            fun _ => rfl⟩
      obtain ⟨σ, hσle, hσ1, hσ2⟩ := hσ
      rcases le_total (θ * (2 - (1 - k) * z)) 1 with hθc | hθc
      · have hYl : 0 < k * (1 - θ) := mul_pos hk0 (by linarith)
        have hr := red3a hk0 hk1 hθ0 hθ1 hz0 hz1 hY hYl hYU hY45 hYB hB hσ0 hσle h3
        have hr' : 1 ≤ Fl k θ z σ := by unfold Fl; exact hr
        by_cases hzh : z ≤ 1 / 2
        · rw [hσ1 hzh] at hr'; exact absurd hr' (not_le.2 (fl_low hk62 hk1 h8 hθ0.le hθc hz0 hzh))
        · push Not at hzh
          rw [hσ2 hzh] at hr'
          exact absurd hr' (not_le.2 (fl_mid hk62 hk1 h8 hθ0.le hθc hzh hz58.le))
      · have hYl : 0 < k * (θ * (1 - (1 - k) * z)) := by positivity
        have hr := red3a hk0 hk1 hθ0 hθ1 hz0 hz1 hY hYl hYB hY45 hYB hB hσ0 hσle h3
        have e : θ * (1 - z) / (k * (θ * (1 - (1 - k) * z))) = (1 - z) / (k * (1 - (1 - k) * z)) := by
          field_simp
        rw [e] at hr
        have hr' : 1 ≤ Fr k θ z σ := by unfold Fr; exact hr
        by_cases hzh : z ≤ 1 / 2
        · rw [hσ1 hzh] at hr'
          exact absurd hr' (not_le.2 (fr_low hk62 hk1 h8 hθ1.le hθc hz0 hzh))
        · push Not at hzh
          rw [hσ2 hzh] at hr'
          exact absurd hr' (not_le.2 (fr_mid hk62 hk1 h8 hθ1.le hθc hzh hz58.le))

end Sec3

end Minimality.H29.WindowScalar
