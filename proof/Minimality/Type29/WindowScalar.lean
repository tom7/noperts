module

public import MathlibSubset

/-!
# Type 29 window scalar exclusion (A204, section 1a)
Plain transcription of A204 section 1a.  See STATEMENT.md.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.WindowScalar

noncomputable section

def n (k : ℝ) : ℝ := 1 - k
def U (θ : ℝ) : ℝ := 1 - θ
def m (k θ : ℝ) : ℝ := k * θ
def l (k θ z : ℝ) : ℝ := k * θ * z
def d (k θ : ℝ) : ℝ := k * U θ
def P (θ z : ℝ) : ℝ := U θ + θ * z
def D (k θ z : ℝ) : ℝ := k * P θ z
def S (k θ z : ℝ) : ℝ := 1 + l k θ z

def Y (k θ z : ℝ) : ℝ :=
  max (d k θ) ((θ - n k * z) / (1 + n k * U θ / (k * θ) - n k * z))
def A (k θ z : ℝ) : ℝ := Y k θ z * (1 - d k θ) / (m k θ + n k * Y k θ z)
def E (k θ z : ℝ) : ℝ := max θ (A k θ z)
def T (k θ z : ℝ) : ℝ :=
  min (z / (S k θ z) ^ 2) (k * θ * z * P θ z / ((S k θ z) ^ 2 * Y k θ z))
def G (k θ z : ℝ) : ℝ :=
  m k θ * S k θ z - (k + l k θ z) * (1 - d k θ) * E k θ z

def sig1 (k θ z : ℝ) : ℝ :=
  if z ≤ 1 / 2 then (U θ + 2 * θ * z) ^ 2 / 4
  else (1 + (2 * z - 1) * (1 - n k * θ * z / (k * (1 + θ * z)))) ^ 2 / 4
def sig2 (θ z : ℝ) : ℝ := (U θ + 2 * θ * z) ^ 2 / 4
/-- A204 (8): the piecewise Wall18 bounds on `n / z` for `k ≥ .62` (section 2). -/
def Bounds8 (k z : ℝ) : Prop :=
  (1 / 10 ≤ z → z ≤ 1 / 5 → n k < 44 / 100 * z) ∧
  (1 / 5 ≤ z → z ≤ 1 / 2 → n k < 46 / 100 * z) ∧
  (1 / 2 ≤ z → z ≤ 16 / 25 → n k < (252 / 1000 + 4 / 10 * z) * z) ∧
  (16 / 25 ≤ z → n k < 508 / 1000 * z)

end


section Lemmas
open Minimality.H29.WindowScalar

lemma n_pos {k : ℝ} (hk1 : k < 1) : 0 < n k := by unfold n; linarith

lemma U_pos {θ : ℝ} (hθ1 : θ < 13 / 20) : 0 < U θ := by unfold U; linarith

lemma den_pos {k θ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 2 / 5 < θ)
    (hθ1 : θ < 13 / 20) (hz1 : z < 1) (hz0 : 1 / 10 ≤ z) :
    0 < 1 + n k * U θ / (k * θ) - n k * z := by
  have hn := n_pos hk1
  have hU := U_pos hθ1
  have h1 : 0 < n k * U θ / (k * θ) := by positivity
  have h2 : n k * z < 1 := by unfold n; nlinarith
  linarith

/-- (5), first half: `Y ≥ k U`. -/
lemma Y_ge_d (k θ z : ℝ) : k * U θ ≤ Y k θ z := le_max_left _ _

/-- (5): `Y ≥ k θ (1 - n z)` (the balanced lower bound). -/
lemma Y_ge_B {k θ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 2 / 5 < θ)
    (hθ1 : θ < 13 / 20) (hz1 : z < 1) (hz0 : 1 / 10 ≤ z) :
    k * (θ * (1 - n k * z)) ≤ Y k θ z := by
  have hden := den_pos hk0 hk1 hθ0 hθ1 hz1 hz0
  by_cases hθ : 0 ≤ 2 * θ - 1 - n k * z * θ
  · refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ hden]
    have hkθ : k * θ ≠ 0 := by positivity
    have e : θ - n k * z - k * (θ * (1 - n k * z))
        * (1 + n k * U θ / (k * θ) - n k * z)
        = (n k + k * n k * z) * (2 * θ - 1 - n k * z * θ) := by
      unfold n U; field_simp; ring
    have hn := n_pos hk1
    have : 0 ≤ (n k + k * n k * z) * (2 * θ - 1 - n k * z * θ) := by
      apply mul_nonneg _ hθ; positivity
    linarith
  · refine le_trans ?_ (Y_ge_d k θ z)
    apply mul_le_mul_of_nonneg_left _ hk0.le
    unfold U; push Not at hθ; nlinarith

lemma Y_pos {k θ z : ℝ} (hk0 : 0 < k) (hθ1 : θ < 13 / 20) : 0 < Y k θ z :=
  lt_of_lt_of_le (mul_pos hk0 (U_pos hθ1)) (Y_ge_d k θ z)

lemma T_pos {k θ z : ℝ} (hk0 : 0 < k) (hθ0 : 2 / 5 < θ) (hθ1 : θ < 13 / 20)
    (hz0 : 1 / 10 ≤ z) : 0 < T k θ z := by
  have hY := Y_pos (z := z) hk0 hθ1
  have hS : 0 < S k θ z := by unfold S l; positivity
  have hP : 0 < P θ z := by unfold P U; nlinarith
  unfold T
  apply lt_min
  · positivity
  · positivity

lemma S_pos {k θ z : ℝ} (hk0 : 0 < k) (hθ0 : 2 / 5 < θ) (hz0 : 1 / 10 ≤ z) :
    1 ≤ S k θ z := by
  unfold S l
  have : 0 ≤ k * θ * z := by positivity
  linarith

private lemma d_lt_one {k θ : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 2 / 5 < θ) :
    d k θ < 1 := by
  unfold d U; nlinarith [mul_pos hk0 (show 0 < θ by linarith)]

/-- `G ≤ kθ(U S - n P)` from `E ≥ θ`. -/
lemma G_le {k θ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 2 / 5 < θ)
    (hz0 : 1 / 10 ≤ z) :
    G k θ z ≤ k * θ * (U θ * S k θ z - n k * P θ z) := by
  have hd := d_lt_one hk0 hk1 hθ0
  have hl : 0 ≤ l k θ z := by unfold l; positivity
  have hc : 0 ≤ (k + l k θ z) * (1 - d k θ) := by
    apply mul_nonneg <;> linarith
  have := mul_le_mul_of_nonneg_left (le_max_left θ (A k θ z)) hc
  unfold G
  have e : m k θ * S k θ z - (k + l k θ z) * (1 - d k θ) * θ
      = k * θ * (U θ * S k θ z - n k * P θ z) := by
    simp only [m, S, l, d, U, n, P]; ring
  change _ ≤ _ at this
  have h2 : (k + l k θ z) * (1 - d k θ) * E k θ z ≥ (k + l k θ z) * (1 - d k θ) * θ := this
  linarith

set_option maxHeartbeats 800000 in
/-- Core algebra of section 1c. -/
private lemma core_alg (n k θ z U P S Y G T : ℝ) (hk : 0 < k) (hθ : 0 < θ) (hz : 0 < z)
    (hn : 0 < n) (hU : 0 < U) (hP : 0 < P) (hS : 1 ≤ S) (hz1 : z < 1)
    (hY : 0 < Y) (hT : 0 < T) (hG : 0 < G)
    (hGb : G ≤ k * θ * (U * S - n * P))
    (hT1 : T ≤ z / S ^ 2) (hT2 : T ≤ k * θ * z * P / (S ^ 2 * Y))
    (hkU : k * U ≤ Y)
    (h1 : n * (1 / T - S) ≤ G * (S / (θ * (k * P)) - 1)) :
    n * P < z * U ∧ n < θ * z ∧
      n * P * (S ^ 2 - z * (k * θ * P)) ≤ z * U * S * (S - k * θ * P) := by
  have hS0 : 0 < S := by linarith
  have hQ : 0 < k * θ * P := by positivity
  have hUS : 0 < U * S - n * P := by
    have : 0 < k * θ * (U * S - n * P) := lt_of_lt_of_le hG hGb
    exact pos_of_mul_pos_right this (by positivity) |> fun h => by
      nlinarith [this, mul_pos hk hθ]
  have hX : 0 < S / (θ * (k * P)) - 1 := by
    by_contra hc
    push Not at hc
    have h2 : G * (S / (θ * (k * P)) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hG.le hc
    have h3 : S ^ 2 / z ≤ 1 / T := by
      rw [div_le_div_iff₀ hz hT]; rw [le_div_iff₀ (by positivity)] at hT1; nlinarith
    have h4 : 0 < n * (S ^ 2 / z - S) := by
      apply mul_pos hn
      rw [sub_pos, lt_div_iff₀ hz]; nlinarith
    nlinarith
  have hGX : G * (S / (θ * (k * P)) - 1)
      ≤ (U * S - n * P) * (S - k * θ * P) / P := by
    calc G * (S / (θ * (k * P)) - 1)
        ≤ (k * θ * (U * S - n * P)) * (S / (θ * (k * P)) - 1) :=
          mul_le_mul_of_nonneg_right hGb hX.le
      _ = _ := by field_simp
  have hmain : n * (1 / T - S) ≤ (U * S - n * P) * (S - k * θ * P) / P :=
    le_trans h1 hGX
  have hQS : 0 < z * (k * θ * P) * (U * S - n * P) := by positivity
  have hTT : 1 / (z / S ^ 2) ≤ 1 / T :=
    one_div_le_one_div_of_le hT hT1
  have ha : n * P * (S ^ 2 - z * (k * θ * P)) ≤ z * U * S * (S - k * θ * P) := by
    have h3 : n * (S ^ 2 / z - S) ≤ (U * S - n * P) * (S - k * θ * P) / P := by
      refine le_trans ?_ hmain
      have : S ^ 2 / z ≤ 1 / T := by simpa [one_div_div] using hTT
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right this S) hn.le
      linarith
    have h5 := mul_le_mul_of_nonneg_right h3 (mul_pos hz hP).le
    have e1 : n * (S ^ 2 / z - S) * (z * P) = n * P * S * (S - z) := by
      field_simp
    have e2 : (U * S - n * P) * (S - k * θ * P) / P * (z * P)
        = z * (U * S - n * P) * (S - k * θ * P) := by field_simp
    rw [e1, e2] at h5
    nlinarith [h5]
  refine ⟨?_, ?_, ha⟩
  · have hS2 : 0 < S ^ 2 := by positivity
    have : (n * P - z * U) * S ^ 2 < 0 := by nlinarith
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) hS2.le]
  · have hTT2 : 1 / (k * θ * z * P / (S ^ 2 * Y)) ≤ 1 / T :=
      one_div_le_one_div_of_le hT hT2
    have h3 : n * (S ^ 2 * Y / (k * θ * z * P) - S)
        ≤ (U * S - n * P) * (S - k * θ * P) / P := by
      refine le_trans ?_ hmain
      have : S ^ 2 * Y / (k * θ * z * P) ≤ 1 / T := by simpa [one_div_div] using hTT2
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right this S) hn.le
      linarith
    have h5 := mul_le_mul_of_nonneg_right h3 (mul_pos hz hQ).le
    have e1 : n * (S ^ 2 * Y / (k * θ * z * P) - S) * (z * (k * θ * P))
        = n * (S ^ 2 * Y - S * (k * θ * z * P)) := by
      field_simp
    have e2 : (U * S - n * P) * (S - k * θ * P) / P * (z * (k * θ * P))
        = z * k * θ * (U * S - n * P) * (S - k * θ * P) := by field_simp
    have hP' : (z * (k * θ * P)) = z * (k * θ * P) := rfl
    have h5' : n * (S ^ 2 * Y - S * (k * θ * z * P))
        ≤ z * k * θ * (U * S - n * P) * (S - k * θ * P) := by
      have e3 : z * (k * θ * P) = k * θ * z * P := by ring
      rw [e3] at e1 e2 h5
      rw [e1, e2] at h5; linarith
    have hS2 : 0 < S ^ 2 := by positivity
    -- n Y S^2 < z k θ U S^2
    have h6 : n * Y * S ^ 2 < z * k * θ * U * S ^ 2 := by
      nlinarith [mul_pos (mul_pos (mul_pos hz hk) hθ) hQ, mul_pos (mul_pos hz hQ) hUS]
    have h7 : n * (k * U) * S ^ 2 ≤ n * Y * S ^ 2 := by
      have := mul_le_mul_of_nonneg_left hkU hn.le
      exact mul_le_mul_of_nonneg_right this hS2.le
    have h8 : k * U * S ^ 2 * (n - θ * z) < 0 := by nlinarith
    have h9 : 0 < k * U * S ^ 2 := by positivity
    by_contra hc; push Not at hc
    exact absurd h8 (not_lt.2 (mul_nonneg h9.le (sub_nonneg.2 hc)))

/-- Wall18 consequences (A204 section 1c, (7) and the `F₀` inequality). -/
lemma wall18_facts {k θ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 2 / 5 < θ)
    (hθ1 : θ < 13 / 20) (hz0 : 1 / 10 ≤ z) (hz1 : z < 1)
    (hG : 0 < G k θ z)
    (h1 : n k * (1 / T k θ z - S k θ z)
      ≤ G k θ z * (S k θ z / (θ * D k θ z) - 1)) :
    n k * P θ z < z * U θ ∧ n k < θ * z ∧
    n k * P θ z * (S k θ z ^ 2 - z * (k * θ * P θ z))
      ≤ z * U θ * S k θ z * (S k θ z - k * θ * P θ z) := by
  have hP : 0 < P θ z := by unfold P U; nlinarith
  have hU := U_pos hθ1
  have hn := n_pos hk1
  have h1' : n k * (1 / T k θ z - S k θ z)
      ≤ G k θ z * (S k θ z / (θ * (k * P θ z)) - 1) := h1
  exact core_alg (n k) k θ z (U θ) (P θ z) (S k θ z) (Y k θ z) (G k θ z) (T k θ z)
    hk0 (by linarith) (by linarith) hn hU hP (S_pos hk0 hθ0 hz0) hz1
    (Y_pos hk0 hθ1) (T_pos hk0 hθ0 hθ1 hz0) hG (G_le hk0 hk1 hθ0 hz0)
    (min_le_left _ _) (min_le_right _ _) (Y_ge_d k θ z) h1'

lemma sig1_nonneg (k θ z : ℝ) : 0 ≤ sig1 k θ z := by
  unfold sig1; split_ifs <;> positivity

/-- For `z > 1/2`: `sig1 ≤ z²`, and the improved bound when `x ≥ z/5`. -/
lemma sig1_bounds {k θ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 0 < θ)
    (hθk : θ < k) (hz5 : 1 / 2 < z) (hz1 : z < 1) :
    sig1 k θ z ≤ z ^ 2 ∧ (1 / 5 * k * (1 + θ * z) ≤ n k * θ →
      sig1 k θ z ≤ z ^ 2 * (119 / 100 - 38 / 100 * z)) := by
  have hz0 : 0 < z := by linarith
  have hden : 0 < k * (1 + θ * z) := by positivity
  have hsig : sig1 k θ z =
      (1 + (2 * z - 1) * (1 - n k * θ * z / (k * (1 + θ * z)))) ^ 2 / 4 := by
    unfold sig1; rw [ite_eq_right (by linarith)]
  set x := n k * θ * z / (k * (1 + θ * z)) with hxdef
  have hn : 0 < n k := n_pos hk1
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hxdef, div_le_one hden]; unfold n; nlinarith [mul_pos hθ0 hz0]
  rw [hsig]
  have hg0 : 0 ≤ 1 + (2 * z - 1) * (1 - x) := by nlinarith
  have hg1 : 1 + (2 * z - 1) * (1 - x) ≤ 2 * z := by nlinarith
  refine ⟨by nlinarith, fun hx => ?_⟩
  · have hx2 : 1 / 5 * z ≤ x := by
      rw [hxdef, le_div_iff₀ hden]; nlinarith [hx]
    have hg2 : 1 + (2 * z - 1) * (1 - x) ≤ 2 * z - 1 / 5 * z * (2 * z - 1) := by
      nlinarith
    have : (1 + (2 * z - 1) * (1 - x)) ^ 2 ≤ (2 * z - 1 / 5 * z * (2 * z - 1)) ^ 2 :=
      pow_le_pow_left₀ hg0 hg2 2
    nlinarith [mul_nonneg (mul_nonneg hz0.le hz0.le) (sub_nonneg.2 hz1.le),
      mul_nonneg (sub_nonneg.2 hz5.le) (sub_nonneg.2 hz1.le), sq_nonneg (2 * z - 1)]

/-- Section 4, `θ ≤ 1/2`. -/
private lemma sec4_small (k θ z σ Y P S : ℝ) (hk5 : 1 / 2 < k) (hk6 : k < 62 / 100)
    (hθ0 : 2 / 5 < θ) (hθ5 : θ ≤ 1 / 2) (hnθ : 1 - k < θ * z) (hz1 : z < 1)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ z ^ 2) (hY : k * (1 - θ) ≤ Y)
    (hP : P = 1 - θ + θ * z) (hS : S = 1 + k * θ * z)
    (h2 : Y ≤ θ * (1 - z) + k * P * σ / (S + z)) : False := by
  have hz : 76 / 100 < z := by nlinarith
  have hw : 0 < 1 + 6 / 5 * z := by linarith
  have hS1 : 1 + 6 / 5 * z ≤ S + z := by rw [hS]; nlinarith
  have hSp : 0 < S + z := by linarith
  have hP1 : P ≤ 1 := by rw [hP]; nlinarith
  have hP0 : 0 < P := by rw [hP]; nlinarith
  have hPσ : P * σ ≤ z ^ 2 := by nlinarith
  have key : k * P * σ / (S + z) ≤ k * z ^ 2 / (1 + 6 / 5 * z) := by
    rw [div_le_div_iff₀ hSp hw]
    have a1 : k * (P * σ) * (1 + 6 / 5 * z) ≤ k * z ^ 2 * (1 + 6 / 5 * z) := by
      apply mul_le_mul_of_nonneg_right _ hw.le
      exact mul_le_mul_of_nonneg_left hPσ (by linarith)
    have a2 : k * z ^ 2 * (1 + 6 / 5 * z) ≤ k * z ^ 2 * (S + z) :=
      mul_le_mul_of_nonneg_left hS1 (by positivity)
    nlinarith
  have h3 : k * (1 - θ) ≤ θ * (1 - z) + k * z ^ 2 / (1 + 6 / 5 * z) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hw.le
  have e : (1 + 6 / 5 * z) * (k * z ^ 2 / (1 + 6 / 5 * z)) = k * z ^ 2 := by
    field_simp
  rw [mul_add, e] at h4
  have hkz : 1 - z / 2 ≤ k := by nlinarith
  have hq : 0 ≤ (1 + 6 / 5 * z) / 2 - z ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hkz) hq, sq_nonneg (z - 7 / 10),
    mul_nonneg (sub_nonneg.2 hz1.le) hw.le, mul_pos hw (show 0 < z by linarith),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hz1.le) hw.le) (show 0 ≤ 1 / 2 - θ by linarith),
    mul_nonneg (sub_nonneg.2 hθ5) (mul_nonneg hw.le (sub_nonneg.2 hz1.le))]

private lemma poly_pos (z : ℝ) (h0 : 3 / 5 ≤ z) (h1 : z ≤ 1) :
    0 < z * (1 + 5 / 4 * z) * (62 / 100) * (1044 / 1000) * (38 / 100)
      - (1 + 5 / 4 * z) * (1 - z) * (z - 1044 / 1000 * (38 / 100))
      - z ^ 2 * (62 / 100) * (z ^ 2 * (119 / 100 - 38 / 100 * z)) := by
  have a := sub_nonneg.2 h0
  have b := sub_nonneg.2 h1
  nlinarith [mul_nonneg a b, sq_nonneg (z - 4 / 5), mul_nonneg a (sq_nonneg (z - 4 / 5)),
    mul_nonneg b (sq_nonneg (z - 4 / 5)), mul_nonneg (mul_nonneg a b) (sq_nonneg (z - 4 / 5)),
    mul_nonneg (mul_nonneg a a) (sq_nonneg (z - 4 / 5))]

/-- Section 4, `θ ≥ 1/2`: the `1.044` strengthening (22). -/
private lemma sec4_cancel (k θ z P S Q U n : ℝ) (hk5 : 1 / 2 < k) (hk6 : k < 62 / 100)
    (hθ5 : 1 / 2 ≤ θ) (hθk : θ < k) (hz1 : z < 1) (hz0 : 0 < z)
    (hn : n = 1 - k) (hU : U = 1 - θ) (hP : P = U + θ * z) (hS : S = 1 + k * θ * z)
    (hQ : Q = k * θ * P)
    (ha : n * P * (S ^ 2 - z * Q) ≤ z * U * S * (S - Q)) :
    1044 / 1000 * (n * P) ≤ z * U ∧ 0 < P ∧ 1 + z / 4 ≤ S := by
  have hkθ1 : 1 / 4 ≤ k * θ := by
    have := mul_le_mul hk5.le hθ5 (by norm_num) (by linarith); linarith
  have hkθ2 : k * θ < 385 / 1000 := by
    have := mul_lt_mul_of_pos_left hθk (show 0 < k by linarith)
    nlinarith
  have hθ6 : θ < 62 / 100 := by linarith
  have hz' : 0 ≤ 1 - z := sub_nonneg.2 hz1.le
  have hP1 : P ≤ 1 := by
    have := mul_nonneg hz' (show 0 ≤ θ by linarith)
    rw [hP, hU]; linarith
  have hP2 : 38 / 100 + 62 / 100 * z ≤ P := by
    have := mul_nonneg hz' (show 0 ≤ 62 / 100 - θ by linarith)
    rw [hP, hU]; linarith
  have hP0 : 0 < P := by linarith
  have hSge : 1 + z / 4 ≤ S := by
    have := mul_le_mul_of_nonneg_right hkθ1 hz0.le
    rw [hS]; linarith
  have hSle : S < 139 / 100 := by
    have := mul_le_mul_of_nonneg_left hz1.le (show 0 ≤ k * θ by positivity)
    rw [hS]; linarith
  have hQle : Q ≤ 385 / 1000 := by
    have := mul_le_mul_of_nonneg_left hP1 (show 0 ≤ k * θ by positivity)
    rw [hQ]; linarith
  have hSQ0 : 0 < S - Q := by linarith
  have hSQ1 : S - Q ≤ 1 := by
    have e : S - Q = 1 - k * θ * U * (1 - z) := by rw [hS, hQ, hP, hU]; ring
    have h0 : 0 ≤ k * θ * U * (1 - z) := by
      have : 0 ≤ U := by rw [hU]; linarith
      exact mul_nonneg (mul_nonneg (by positivity) this) hz'
    linarith
  have hSz : 1 - 3 / 4 * z ≤ S - z := by linarith
  have hPSz : 1 / 4 ≤ P * (S - z) := by
    have := mul_le_mul hP2 hSz (by linarith) hP0.le
    have h2 := mul_nonneg hz' (show 0 ≤ 13 / 100 + 465 / 1000 * z by linarith)
    linarith
  have hQS : 1 / 16 ≤ Q * (S - z) := by
    rw [hQ]
    have := mul_le_mul hkθ1 hPSz (by norm_num) (by positivity)
    linarith
  have hSS : S * (S - Q) ≤ 139 / 100 := by
    have := mul_le_mul hSle.le hSQ1 hSQ0.le (by norm_num)
    linarith
  have hS0 : 0 < S := by linarith
  have hnP : 0 ≤ n * P := by
    have : 0 < n := by rw [hn]; linarith
    positivity
  refine ⟨?_, hP0, hSge⟩
  have h1 : 1044 / 1000 * (S * (S - Q)) ≤ S ^ 2 - z * Q := by linarith
  have h2' : n * P * (1044 / 1000 * (S * (S - Q))) ≤ n * P * (S ^ 2 - z * Q) :=
    mul_le_mul_of_nonneg_left h1 hnP
  have h3 : (1044 / 1000 * (n * P)) * (S * (S - Q)) ≤ (z * U) * (S * (S - Q)) := by
    linarith
  exact le_of_mul_le_mul_right h3 (mul_pos hS0 hSQ0)

set_option maxHeartbeats 800000 in
/-- Section 4, `θ ≥ 1/2`: the final contradiction. -/
private lemma sec4_final (k θ z σ Y P S U n : ℝ) (hk5 : 1 / 2 < k) (hk6 : k < 62 / 100)
    (hθ5 : 1 / 2 ≤ θ) (hz6 : 6 / 10 < z) (hz1 : z < 1)
    (hn : n = 1 - k) (hU : U = 1 - θ) (hP : P = U + θ * z) (hS : S = 1 + k * θ * z)
    (hP0 : 0 < P) (hSge : 1 + z / 4 ≤ S) (hcancel : 1044 / 1000 * (n * P) ≤ z * U)
    (hkθ1 : 1 / 4 ≤ k * θ)
    (hσ : σ ≤ z ^ 2 * (119 / 100 - 38 / 100 * z)) (hY : k * U ≤ Y)
    (h2 : Y ≤ θ * (1 - z) + k * P * σ / (S + z)) : False := by
  have hz0 : 0 < z := by linarith
  have hk0 : 0 < k := by linarith
  have hU' : U = P - θ * z := by linarith
  have hθz : θ * z ^ 2 ≤ P * (z - 1044 / 1000 * n) := by
    have : z * U = z * P - θ * z ^ 2 := by rw [hU']; ring
    linarith
  have hw : 0 < 1 + 5 / 4 * z := by linarith
  have hSp : 0 < S + z := by linarith
  have hw1 : 1 + 5 / 4 * z ≤ S + z := by
    have := mul_le_mul_of_nonneg_right hkθ1 hz0.le
    rw [hS]; linarith
  have hσ' : 0 ≤ z ^ 2 * (119 / 100 - 38 / 100 * z) := by
    have : 0 ≤ 119 / 100 - 38 / 100 * z := by linarith
    positivity
  have hkP : 0 < k * P := by positivity
  have key : k * P * σ / (S + z)
      ≤ k * P * (z ^ 2 * (119 / 100 - 38 / 100 * z)) / (1 + 5 / 4 * z) := by
    rw [div_le_div_iff₀ hSp hw]
    have a1 : k * P * σ * (1 + 5 / 4 * z)
        ≤ k * P * (z ^ 2 * (119 / 100 - 38 / 100 * z)) * (1 + 5 / 4 * z) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ hkP.le) hw.le
    have a2 : k * P * (z ^ 2 * (119 / 100 - 38 / 100 * z)) * (1 + 5 / 4 * z)
        ≤ k * P * (z ^ 2 * (119 / 100 - 38 / 100 * z)) * (S + z) :=
      mul_le_mul_of_nonneg_left hw1 (by positivity)
    linarith
  set σ' := z ^ 2 * (119 / 100 - 38 / 100 * z) with hσ'def
  have h3 : k * U ≤ θ * (1 - z) + k * P * σ' / (1 + 5 / 4 * z) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hw.le
  have e : (1 + 5 / 4 * z) * (k * P * σ' / (1 + 5 / 4 * z)) = k * P * σ' := by
    field_simp
  rw [mul_add, e] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 hz0.le
  have hA : (1 + 5 / 4 * z) * k * (1044 / 1000 * (n * P))
      ≤ (1 + 5 / 4 * z) * k * (z * U) :=
    mul_le_mul_of_nonneg_left hcancel (by positivity)
  have hE : (1 + 5 / 4 * z) * k * (1044 / 1000 * (n * P))
      ≤ z * ((1 + 5 / 4 * z) * (θ * (1 - z)) + k * P * σ') := by linarith
  have hF := mul_le_mul_of_nonneg_left hE hz0.le
  have hD : (1 + 5 / 4 * z) * (1 - z) * (θ * z ^ 2)
      ≤ (1 + 5 / 4 * z) * (1 - z) * (P * (z - 1044 / 1000 * n)) :=
    mul_le_mul_of_nonneg_left hθz (mul_nonneg hw.le (sub_nonneg.2 hz1.le))
  have hmono : 0 < z * (1 + 5 / 4 * z) * k * (1044 / 1000) * n
      - (1 + 5 / 4 * z) * (1 - z) * (z - 1044 / 1000 * n) - z ^ 2 * k * σ' := by
    have hk : k = 1 - n := by linarith
    have hp := poly_pos z (by linarith) hz1.le
    have hdiff : z * (1 + 5 / 4 * z) * k * (1044 / 1000) * n
      - (1 + 5 / 4 * z) * (1 - z) * (z - 1044 / 1000 * n) - z ^ 2 * k * σ'
      - (z * (1 + 5 / 4 * z) * (62 / 100) * (1044 / 1000) * (38 / 100)
      - (1 + 5 / 4 * z) * (1 - z) * (z - 1044 / 1000 * (38 / 100))
      - z ^ 2 * (62 / 100) * σ')
      = (n - 38 / 100) * ((1 + 5 / 4 * z) * (1044 / 1000) * z * (1 - n - 38 / 100)
        + (1 + 5 / 4 * z) * (1 - z) * (1044 / 1000) + z ^ 2 * σ') := by
      rw [hk]; ring
    have hn5 : 38 / 100 ≤ n := by rw [hn]; linarith
    have hnn : n < 1 / 2 := by rw [hn]; linarith
    have hnonneg : 0 ≤ (n - 38 / 100) * ((1 + 5 / 4 * z) * (1044 / 1000) * z * (1 - n - 38 / 100)
        + (1 + 5 / 4 * z) * (1 - z) * (1044 / 1000) + z ^ 2 * σ') := by
      apply mul_nonneg (by linarith)
      have h1 : 0 ≤ (1 + 5 / 4 * z) * (1044 / 1000) * z * (1 - n - 38 / 100) := by
        apply mul_nonneg (by positivity); linarith
      have h2 : 0 ≤ (1 + 5 / 4 * z) * (1 - z) * (1044 / 1000) :=
        mul_nonneg (mul_nonneg hw.le (sub_nonneg.2 hz1.le)) (by norm_num)
      have h3 : 0 ≤ z ^ 2 * σ' := by positivity
      linarith
    have hp' : 0 < z * (1 + 5 / 4 * z) * (62 / 100) * (1044 / 1000) * (38 / 100)
      - (1 + 5 / 4 * z) * (1 - z) * (z - 1044 / 1000 * (38 / 100))
      - z ^ 2 * (62 / 100) * σ' := hp
    linarith
  have : P * (z * (1 + 5 / 4 * z) * k * (1044 / 1000) * n
      - (1 + 5 / 4 * z) * (1 - z) * (z - 1044 / 1000 * n) - z ^ 2 * k * σ') ≤ 0 := by
    linarith [hF, hD]
  linarith [mul_pos hP0 hmono]

/-- Section 4, `θ ≥ 1/2`. -/
private lemma sec4_big (k θ z σ Y P S Q U n : ℝ) (hk5 : 1 / 2 < k) (hk6 : k < 62 / 100)
    (hθ5 : 1 / 2 ≤ θ) (hθk : θ < k) (hz6 : 6 / 10 < z) (hz1 : z < 1)
    (hn : n = 1 - k) (hU : U = 1 - θ) (hP : P = U + θ * z) (hS : S = 1 + k * θ * z)
    (hQ : Q = k * θ * P)
    (ha : n * P * (S ^ 2 - z * Q) ≤ z * U * S * (S - Q))
    (hσ : σ ≤ z ^ 2 * (119 / 100 - 38 / 100 * z)) (hY : k * U ≤ Y)
    (h2 : Y ≤ θ * (1 - z) + k * P * σ / (S + z)) : False := by
  obtain ⟨hc, hP0, hSge⟩ := sec4_cancel k θ z P S Q U n hk5 hk6 hθ5 hθk hz1
    (by linarith) hn hU hP hS hQ ha
  have hkθ1 : 1 / 4 ≤ k * θ := by
    have := mul_le_mul hk5.le hθ5 (by norm_num) (by linarith); linarith
  exact sec4_final k θ z σ Y P S U n hk5 hk6 hθ5 hz6 hz1 hn hU hP hS hP0 hSge hc hkθ1 hσ hY h2

/-- Section 4: the side `k < .62` is empty. -/
theorem sec4_false {k θ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hθ0 : 2 / 5 < θ) (hθ1 : θ < 13 / 20) (hz0 : 1 / 10 ≤ z) (hz1 : z < 1)
    (hG : 0 < G k θ z)
    (h1 : n k * (1 / T k θ z - S k θ z)
      ≤ G k θ z * (S k θ z / (θ * D k θ z) - 1))
    (h2 : Y k θ z ≤ θ * (1 - z) + k * P θ z * sig1 k θ z / (S k θ z + z))
    (hk62 : k < 62 / 100) : False := by
  obtain ⟨hf1, hf2, hf3⟩ := wall18_facts hk0 hk1 hθ0 hθ1 hz0 hz1 hG h1
  have hnk : n k = 1 - k := rfl
  have hU : U θ = 1 - θ := rfl
  have hPd : P θ z = U θ + θ * z := rfl
  have hSd : S k θ z = 1 + k * θ * z := by unfold S l; ring
  have hPz : z ≤ P θ z := by rw [hPd, hU]; nlinarith [mul_nonneg (sub_nonneg.2 hz1.le) (show 0 ≤ 1 - θ by linarith)]
  have hnU : n k < U θ := by
    have : n k * z ≤ n k * P θ z := mul_le_mul_of_nonneg_left hPz (by rw [hnk]; linarith)
    have hz : 0 < z := by linarith
    nlinarith
  have hk5 : 1 / 2 < k := by rw [hnk] at hf2; rw [hU, hnk] at hnU; nlinarith
  have hθk : θ < k := by rw [hU, hnk] at hnU; linarith
  have hY := Y_ge_d k θ z
  have hσ0 := sig1_nonneg k θ z
  have hnθ : 1 - k < θ * z := by rw [hnk] at hf2; exact hf2
  rcases le_total θ (1 / 2) with hθ5 | hθ5
  · have hz5 : 1 / 2 < z := by nlinarith
    have hb := sig1_bounds (z := z) hk0 hk1 (by linarith) hθk hz5 hz1
    exact sec4_small k θ z _ _ (P θ z) (S k θ z) hk5 hk62 hθ0 hθ5 hnθ hz1 hσ0 hb.1 hY
      (by rw [hPd, hU]) hSd h2
  · have hz6 : 6 / 10 < z := by nlinarith
    have hθ3 : 1 + θ * z ≤ 3 * θ := by nlinarith
    have hx : 1 / 5 * k * (1 + θ * z) ≤ n k * θ := by
      rw [hnk]
      have hpos : 0 ≤ 1 + θ * z := by nlinarith
      have a := mul_le_mul_of_nonneg_right hk62.le hpos
      have b : 38 / 100 * θ ≤ (1 - k) * θ :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hb := sig1_bounds (z := z) hk0 hk1 (by linarith) hθk (by linarith) hz1
    exact sec4_big k θ z _ _ (P θ z) (S k θ z) _ (U θ) (n k) hk5 hk62 hθ5 hθk hz6 hz1
      hnk hU hPd hSd rfl hf3 (hb.2 hx) hY h2

end Lemmas

end Minimality.H29.WindowScalar
