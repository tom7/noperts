module

public import Minimality.Type29.NeedleFacts
public import Minimality.Type29.NeedleCones

@[expose] public section

set_option autoImplicit false

/-!
# Type 29: the bounds of a needle give the bounds of `ConeBounds`

`NeedleBounds` collects rows of the convexity and obtuseness conditions. With a few sharper ranges (`Sharp`) they imply the
numeric bounds `ConeBounds`, hence every corner of the shadow except the one at `A`.

In the proof `p = M / N`, `D = k - q`, and three facts carry all estimates: `r ≤ p`; the depth difference `D` is at most a
little more than `l + r`; and `k p - q` is of second order, at most a constant times `(l + r) (D - l) ^ 2`.
-/

namespace Minimality.H29.NeedleMotion

/-- The ranges that are used in addition to `NeedleBounds`. The first alternative of `w_le` holds for `28 ≤ a`, the second one
for `a < 28` and `1 ≤ k`, the third one for `k < 1` and `10 ≤ g`. -/
structure Sharp (N M l r q h k w z : ℝ) : Prop where
  z_lt : z < 1
  l_le : l ≤ 47 / 1000
  l_le_r : l ≤ 79 / 1000 * r
  w_le_r : w ≤ r / 8
  r_ge : 3067 / 10000 ≤ r
  w_le : w ≤ 1 / 28 ∨ (1 ≤ k ∧ 4545 / 10000 ≤ r ∧ w ≤ 447 / 10000) ∨ (949 / 1000 ≤ k ∧ w ≤ 43 / 1000)
  h_ge : q * N ≤ k * M → 97 / 100 * (k * M) ≤ h * N

/-- `NeedleBounds` and `Sharp` are consistent: the instance of `NeedleBounds`. -/
example : Sharp (3 / 100) (2 / 100) (1 / 100) (1 / 2) (6 / 10) (8 / 10) (9 / 10) (1 / 100) (999 / 1000) := by
  constructor <;> norm_num

/-! ### The estimates in the letters `k, r, l, p, D` -/

private theorem p_lb {k r l p D : ℝ} (hk : 884 / 1000 ≤ k) (hrp : r ≤ p) (hp : p ≤ 1) (hl : l ≤ 79 / 1000 * r)
    (hD : D ≤ 10505 / 10000 * (l + r)) (hq : k * (1 - p) ≤ D + 79 / 1000 * r) : 42 / 100 ≤ p := by
  have := mul_le_mul_of_nonneg_right hk (sub_nonneg.2 hp)
  linarith

/-- `D ≤ 3/5`. -/
private theorem D_le {k r l p D : ℝ} (hk : k ≤ 1038 / 1000) (hr : 0 < r) (hr1 : r ≤ 1) (hrp : r ≤ p) (hp : p ≤ 1)
    (hl0 : 0 < l) (hl : l ≤ 79 / 1000 * r) (hDk : D ≤ k)
    (hD : D ≤ 10505 / 10000 * (l + r)) (hG : D - k * (1 - p) ≤ 3206 / 10000 * ((l + r) * (D - l) ^ 2)) :
    D ≤ 3 / 5 := by
  by_contra hc
  push Not at hc
  have h1 : (l + r) * (D - l) ^ 2 ≤ 1079 / 1000 * r * D ^ 2 := by
    refine mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _) (by linarith)
  have h2 : k * (1 - p) ≤ 1038 / 1000 * (1 - r) := mul_le_mul hk (by linarith) (by linarith) (by norm_num)
  have h3 := mul_nonneg (mul_nonneg hr.le (show 0 ≤ D - 3 / 5 by linarith)) (show 0 ≤ 1038 / 1000 - D by linarith)
  have h4 := mul_nonneg (show 0 ≤ 1 - r by linarith) (show 0 ≤ D - 3 / 5 by linarith)
  linarith

private theorem D_le_two {k r l p D : ℝ} (hk : k ≤ 1038 / 1000) (hr1 : r ≤ 1) (hp : p ≤ 1)
    (hl0 : 0 < l) (hl : l ≤ 79 / 1000 * r) (hDl : l ≤ D) (hD : D ≤ 3 / 5)
    (hG : D - k * (1 - p) ≤ 3206 / 10000 * ((l + r) * (D - l) ^ 2)) : D ≤ 2 * (1 - p) := by
  have h1 : (l + r) * (D - l) ^ 2 ≤ 1079 / 1000 * (3 / 5 * D) := by
    refine mul_le_mul (by linarith) ?_ (sq_nonneg _) (by norm_num)
    have := pow_le_pow_left₀ (show 0 ≤ D - l by linarith) (show D - l ≤ D by linarith) 2
    have := mul_le_mul_of_nonneg_right hD (hl0.le.trans hDl)
    linarith
  have h2 := mul_le_mul_of_nonneg_right hk (sub_nonneg.2 hp)
  linarith

private theorem mr_lb {k r l p D : ℝ} (hk : 884 / 1000 ≤ k)  (hr1 : r ≤ 1) (hrp : r ≤ p)
    (hl0 : 0 < l) (hl : l ≤ 79 / 1000 * r) (hDl : l ≤ D)
    (hG : D - k * (1 - p) ≤ 3206 / 10000 * ((l + r) * (D - l) ^ 2))
    (hD : D ≤ 104 / 100 * (l + r) ∨ (1 ≤ k ∧ D ≤ 10505 / 10000 * (l + r) ∧
      D - k * (1 - p) ≤ 2862 / 10000 * ((l + r) * (D - l) ^ 2)) ∨ (949 / 1000 ≤ k ∧ D ≤ 10485 / 10000 * (l + r) ∧
      D - k * (1 - p) ≤ 3009 / 10000 * ((l + r) * (D - l) ^ 2))) :
    11 / 25 ≤ l + r - D + k * (1 - r) := by
  have hkr := mul_le_mul_of_nonneg_right hk (sub_nonneg.2 hr1)
  have hkp : k * (1 - p) ≤ k * (1 - r) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rcases le_total r (957 / 2000) with hc | hc
  · rcases hD with hD | ⟨hk1, hD, -⟩ | ⟨hk1, hD, -⟩
    · linarith
    · have := mul_le_mul_of_nonneg_right hk1 (sub_nonneg.2 hr1); linarith
    · have := mul_le_mul_of_nonneg_right hk1 (sub_nonneg.2 hr1); linarith
  · have key : D - k * (1 - p) ≤ (l + r) * (3490 / 10000 * r ^ 2) := by
      rcases hD with hD | ⟨-, hD, hG⟩ | ⟨-, hD, hG⟩
      · have := pow_le_pow_left₀ (show 0 ≤ D - l by linarith) (show D - l ≤ 10432 / 10000 * r by linarith) 2
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ l + r by linarith)
        have := mul_nonneg (show 0 ≤ l + r by linarith) (sq_nonneg r)
        linarith
      · have := pow_le_pow_left₀ (show 0 ≤ D - l by linarith) (show D - l ≤ 1055 / 1000 * r by linarith) 2
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ l + r by linarith)
        have := mul_nonneg (show 0 ≤ l + r by linarith) (sq_nonneg r)
        linarith
      · have := pow_le_pow_left₀ (show 0 ≤ D - l by linarith) (show D - l ≤ 1055 / 1000 * r by linarith) 2
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ l + r by linarith)
        have := mul_nonneg (show 0 ≤ l + r by linarith) (sq_nonneg r)
        linarith
    have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hr1
    have h2 : 0 ≤ l * (1 - 3490 / 10000 * r ^ 2) := mul_nonneg hl0.le (by linarith)
    have h3 : 11 / 25 ≤ r - 3490 / 10000 * r ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ r - 957 / 2000 by linarith) (sub_nonneg.2 hr1)) (show 0 ≤ r by linarith),
        mul_nonneg (show 0 ≤ r - 957 / 2000 by linarith) (sub_nonneg.2 hr1)]
    linarith

private theorem gap_aux {a l D m k u : ℝ} (hl : l ≤ 47 / 1000) (hk0 : 0 < k) (hk : k ≤ 1038 / 1000)
     (hDa : 32 / 100 * a ≤ D)  (hm0 : 0 ≤ m) (hu : m ≤ k * u)
    (hΨ : 0 ≤ 96 / 100 * a - 3 * D + m * (1953 / 1000 + (D - 32 / 100 * a) * (963 / 1000))) :
    0 ≤ (32 / 100 * a - D) * (3 - u) + (2 - l) * (k * u) := by
  have h1 : 963 / 1000 * m ≤ u := by
    refine le_of_mul_le_mul_left ?_ hk0
    have := mul_le_mul_of_nonneg_right hk hm0; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hDa)
  have h3 := mul_le_mul (show 1953 / 1000 ≤ 2 - l by linarith) hu hm0 (by linarith)
  linarith

/-- The inequality `hΨ` of `gap_aux` for large `D`: reduce to the smallest `a = D / δ`, then a cubic in `D`. -/
private theorem psi_large {c δ a D e : ℝ} (hc0 : 0 < c) (hc : c ≤ 3206 / 10000) (hD6 : D ≤ 3 / 5) (hD0 : 0 < D)
    (hδ : 0 < δ) (hA : e * δ = 1) (he : e ≤ 1) (he0 : 9 / 10 ≤ e) (hDa : D ≤ δ * a)
    (hf : 0 ≤ 96 / 100 * e - 3 + (1 - c * e * D ^ 2) * (1953 / 1000 + D * (1 - 32 / 100 * e) * (963 / 1000))) :
    0 ≤ 96 / 100 * a - 3 * D + (D - c * (a * D ^ 2)) * (1953 / 1000 + (D - 32 / 100 * a) * (963 / 1000)) := by
  obtain ⟨t, ht⟩ : ∃ t, a = e * D + t := ⟨a - e * D, by ring⟩
  have ht0 : 0 ≤ t := by
    refine nonneg_of_mul_nonneg_right ?_ hδ
    have : δ * t = δ * a - e * δ * D := by rw [ht]; ring
    rw [this, hA]; linarith
  have hD2 : D ^ 2 ≤ 9 / 25 := by nlinarith
  have h1 := mul_nonneg hD0.le hf
  have hcD : c * D ^ 2 ≤ 1155 / 10000 := by
    have := mul_le_mul hc hD2 (sq_nonneg D) (by norm_num); linarith
  have hcD0 : 0 ≤ c * D ^ 2 := by positivity
  have hY : 1953 / 1000 + D * (1 - 32 / 100 * e) * (963 / 1000) ≤ 2600 / 1000 := by
    have := mul_le_mul hD6 (show 1 - 32 / 100 * e ≤ 1 by linarith) (by linarith) (by norm_num); linarith
  have hY0 : 0 ≤ 1953 / 1000 + D * (1 - 32 / 100 * e) * (963 / 1000) := by
    have := mul_nonneg hD0.le (show 0 ≤ 1 - 32 / 100 * e by linarith); linarith
  have g1 : c * D ^ 2 * (1953 / 1000 + D * (1 - 32 / 100 * e) * (963 / 1000)) ≤ 1155 / 10000 * (2600 / 1000) :=
    mul_le_mul hcD hY hY0 (by norm_num)
  have g2 := mul_le_mul_of_nonneg_left g1 ht0
  have g3 : 0 ≤ t * (c * e * D ^ 3) := by positivity
  have g4 : 0 ≤ t ^ 2 * (c * D ^ 2) := by positivity
  have g5 := mul_le_mul_of_nonneg_left hD6 ht0
  subst ht
  linarith

private theorem psi_small {c a D : ℝ} (hc : c ≤ 3206 / 10000) (hD0 : 0 < D) (ha : 3067 / 10000 ≤ a)
    (hD : D ≤ 26 / 100) (hDa : 32 / 100 * a ≤ D) (hm0 : 0 ≤ D - c * (a * D ^ 2)) :
    0 ≤ 96 / 100 * a - 3 * D + (D - c * (a * D ^ 2)) * (1953 / 1000 + (D - 32 / 100 * a) * (963 / 1000)) := by
  have h1 := mul_nonneg hm0 (sub_nonneg.2 hDa)
  have h2 : a * (c * D ^ 2) ≤ a * (3206 / 10000 * (26 / 100) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact mul_le_mul hc (pow_le_pow_left₀ hD0.le hD 2) (sq_nonneg _) (by norm_num)
  linarith

private theorem cubic_nonneg {D : ℝ} (h0 : 26 / 100 ≤ D) (h1 : D ≤ 3 / 5) :
    0 ≤ 96 / 100 * (25 / 26) - 3 + (1 - 3206 / 10000 * (25 / 26) * D ^ 2) *
      (1953 / 1000 + D * (1 - 32 / 100 * (25 / 26)) * (963 / 1000)) := by
  have a := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
  have b := mul_nonneg a (show 0 ≤ D by linarith)
  linarith

private theorem cubic_nonneg' {D : ℝ} (h0 : 26 / 100 ≤ D) (h1 : D ≤ 3 / 5) :
    0 ≤ 96 / 100 * (10000 / 10505) - 3 + (1 - 2862 / 10000 * (10000 / 10505) * D ^ 2) *
      (1953 / 1000 + D * (1 - 32 / 100 * (10000 / 10505)) * (963 / 1000)) := by
  have a := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
  have b := mul_nonneg a (show 0 ≤ D by linarith)
  linarith

private theorem cubic_nonneg'' {D : ℝ} (h0 : 26 / 100 ≤ D) (h1 : D ≤ 3 / 5) :
    0 ≤ 96 / 100 * (10000 / 10485) - 3 + (1 - 3009 / 10000 * (10000 / 10485) * D ^ 2) *
      (1953 / 1000 + D * (1 - 32 / 100 * (10000 / 10485)) * (963 / 1000)) := by
  have a := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
  have b := mul_nonneg a (show 0 ≤ D by linarith)
  linarith

/-- The gap between the depths of `A` and `Q`, divided by `N`. -/
private theorem gap_lb {k r l p D : ℝ} (hk0 : 0 < k) (hk : k ≤ 1038 / 1000) (hr : 3067 / 10000 ≤ r)
    (hr1 : r ≤ 1) (hl0 : 0 < l) (hl : l ≤ 47 / 1000) (hp0 : 0 ≤ p) (hp : p ≤ 1) (hDl : l ≤ D) (hD6 : D ≤ 3 / 5)
    (hD : (D ≤ 104 / 100 * (l + r) ∧ D - k * (1 - p) ≤ 3206 / 10000 * ((l + r) * (D - l) ^ 2)) ∨
      (D ≤ 10505 / 10000 * (l + r) ∧ D - k * (1 - p) ≤ 2862 / 10000 * ((l + r) * (D - l) ^ 2)) ∨
      (D ≤ 10485 / 10000 * (l + r) ∧ D - k * (1 - p) ≤ 3009 / 10000 * ((l + r) * (D - l) ^ 2))) :
    0 ≤ (32 / 100 * (l + r) - D) * (2 + p) + (2 - l) * (k * (1 - p)) := by
  have hD0 : 0 < D := by linarith
  have ha0 : 0 < l + r := by linarith
  rcases le_total D (32 / 100 * (l + r)) with h | hDa
  · have := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 2 + p by linarith)
    have := mul_nonneg (show 0 ≤ 2 - l by linarith) (mul_nonneg hk0.le (sub_nonneg.2 hp))
    linarith
  have hsq : (l + r) * (D - l) ^ 2 ≤ (l + r) * D ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) ha0.le
  have e : (32 / 100 * (l + r) - D) * (2 + p) = (32 / 100 * (l + r) - D) * (3 - (1 - p)) := by ring
  have hmpos : ∀ c : ℝ, 0 < c → c ≤ 3206 / 10000 → 0 ≤ D - c * ((l + r) * D ^ 2) := by
    intro c h0 h1
    have h2 : (l + r) * D ≤ 1047 / 1000 * (3 / 5) := mul_le_mul (by linarith) hD6 hD0.le (by norm_num)
    have h3 := mul_le_mul h1 h2 (mul_pos ha0 hD0).le (by norm_num)
    have h4 := mul_nonneg hD0.le (show 0 ≤ 1 - c * ((l + r) * D) by linarith)
    linarith
  rw [e]
  rcases hD with ⟨hD, hG⟩ | ⟨hD, hG⟩ | ⟨hD, hG⟩
  · have hm := hmpos (3206 / 10000) (by norm_num) le_rfl
    refine gap_aux hl hk0 hk hDa hm (by linarith) ?_
    rcases le_total D (26 / 100) with h | h
    · exact psi_small le_rfl hD0 (by linarith) h hDa hm
    · exact psi_large (δ := 104 / 100) (e := 25 / 26) (by norm_num) le_rfl hD6 hD0 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hD (cubic_nonneg h hD6)
  · have hm := hmpos (2862 / 10000) (by norm_num) (by norm_num)
    refine gap_aux hl hk0 hk hDa hm (by linarith) ?_
    rcases le_total D (26 / 100) with h | h
    · exact psi_small (by norm_num) hD0 (by linarith) h hDa hm
    · exact psi_large (δ := 10505 / 10000) (e := 10000 / 10505) (by norm_num) (by norm_num) hD6 hD0 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hD (cubic_nonneg' h hD6)
  · have hm := hmpos (3009 / 10000) (by norm_num) (by norm_num)
    refine gap_aux hl hk0 hk hDa hm (by linarith) ?_
    rcases le_total D (26 / 100) with h | h
    · exact psi_small (by norm_num) hD0 (by linarith) h hDa hm
    · exact psi_large (δ := 10485 / 10000) (e := 10000 / 10485) (by norm_num) (by norm_num) hD6 hD0 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hD (cubic_nonneg'' h hD6)

/-- For small `w` the difference `D` is small when `k` is small. -/
private theorem D_le_linear {k r l p D : ℝ} (hk0 : 884 / 1000 ≤ k) (hr1 : r ≤ 1) (hrp : r ≤ p)
    (hl0 : 0 < l) (hl : l ≤ 79 / 1000 * r)  (hD6 : D ≤ 3 / 5)
    (hD : D ≤ 104 / 100 * (l + r)) (hG : D - k * (1 - p) ≤ 3206 / 10000 * ((l + r) * (D - l) ^ 2)) :
    D ≤ 52 / 100 + (k - 884 / 1000) := by
  rcases le_total r (4633 / 10000) with hc | hc
  · linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨κ, hκ⟩ : ∃ κ, k = 884 / 1000 + κ := ⟨k - 884 / 1000, by ring⟩
  have hκ0 : 0 ≤ κ := by linarith
  have hκ1 : κ ≤ 8 / 100 := by linarith
  have hkp : k * (1 - p) ≤ k * (1 - r) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h1 : (D - l) ^ 2 ≤ 3 / 5 * (D - l) := by
    have := mul_le_mul_of_nonneg_right (show D - l ≤ 3 / 5 by linarith) (show 0 ≤ D - l by linarith); linarith
  obtain ⟨s, hs⟩ : ∃ s, D = 52 / 100 + κ + s := ⟨D - 52 / 100 - κ, by ring⟩
  have hs0 : 0 ≤ s := by linarith
  -- `(D - l)^2` at `D = 0.52 + κ + s`
  have h2 : (l + r) * (D - l) ^ 2 ≤ (l + r) * ((52 / 100 + κ - l) ^ 2 + 12 / 10 * s) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have := mul_nonneg hs0 (show 0 ≤ 12 / 10 - (D - l + (52 / 100 + κ - l)) by linarith)
    have e : (D - l) ^ 2 - (52 / 100 + κ - l) ^ 2 = s * (D - l + (52 / 100 + κ - l)) := by rw [hs]; ring
    linarith
  have h3 : (52 / 100 + κ - l) ^ 2 ≤ 2704 / 10000 + 112 / 100 * κ - 961 / 1000 * l := by
    have := mul_nonneg hκ0 (sub_nonneg.2 hκ1)
    have := mul_nonneg hκ0 hl0.le
    have := mul_nonneg hl0.le (show 0 ≤ 79 / 1000 - l by linarith)
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ l + r by linarith)
  have h5 := mul_nonneg hs0 (show 0 ≤ 1079 / 1000 - (l + r) by linarith)
  have h6 := mul_nonneg hκ0 (show 0 ≤ 1 - r by linarith)
  have h7 := mul_nonneg hκ0 (show 0 ≤ 1079 / 1000 - (l + r) by linarith)
  have h8 := mul_nonneg hl0.le (show 0 ≤ r - 4633 / 10000 by linarith)
  have h9 := mul_nonneg hl0.le hl0.le
  have h10 := mul_nonneg hκ0 (sub_nonneg.2 hc)
  have h11 := mul_nonneg hκ0 (sub_nonneg.2 hl)
  subst hκ
  linarith

private theorem T3_aux {k r l p D q w lam : ℝ} (hk0 : 884 / 1000 ≤ k) (hk : k ≤ 1038 / 1000) (hr1 : r ≤ 1) (hrp : r ≤ p)
    (hl0 : 0 < l) (hl : l ≤ 79 / 1000 * r) (hl1 : l ≤ 47 / 1000) (hD6 : D ≤ 3 / 5) (hq : q = k - D)
    (hw0 : 0 < w)
    (hc : (w ≤ 1 / 28 ∧ D ≤ 104 / 100 * (l + r) ∧ D - k * (1 - p) ≤ 3206 / 10000 * ((l + r) * (D - l) ^ 2)) ∨
      (w ≤ 447 / 10000 ∧ 1 ≤ k) ∨ (w ≤ 43 / 1000 ∧ 949 / 1000 ≤ k)) (hlam : lam ^ 2 = 9 / 25 * w) :
    2 + (q + 2 * k + 1 / 5) * w + lam * (q + k * l) < q + 2 * k := by
  have hq0 : 0 ≤ q := by linarith
  have h2 : k * l ≤ 1038 / 1000 * l := mul_le_mul_of_nonneg_right hk hl0.le
  have h0 : 0 ≤ q + k * l := by have := mul_nonneg (show 0 ≤ k by linarith) hl0.le; linarith
  rcases hc with ⟨hw, hD, hG⟩ | ⟨hw, hk1⟩ | ⟨hw, hk1⟩
  · have hlb := D_le_linear hk0 hr1 hrp hl0 hl hD6 hD hG
    have hl4 : lam ≤ 1134 / 10000 := by
      refine le_of_sq_le_sq ?_ (by norm_num); rw [hlam]; linarith
    have a1 := mul_le_mul_of_nonneg_left hw (show 0 ≤ q + 2 * k + 1 / 5 by linarith)
    have a2 := mul_le_mul_of_nonneg_right hl4 h0
    have hl5 : l ≤ 37 / 1000 ∨ 468 / 1000 ≤ r := by
      rcases le_total l (37 / 1000) with h | h
      · exact Or.inl h
      · right; linarith
    linarith
  · have hl4 : lam ≤ 1269 / 10000 := by
      refine le_of_sq_le_sq ?_ (by norm_num); rw [hlam]; linarith
    have a1 := mul_le_mul_of_nonneg_left hw (show 0 ≤ q + 2 * k + 1 / 5 by linarith)
    have a2 := mul_le_mul_of_nonneg_right hl4 h0
    linarith
  · have hl4 : lam ≤ 1245 / 10000 := by
      refine le_of_sq_le_sq ?_ (by norm_num); rw [hlam]; linarith
    have a1 := mul_le_mul_of_nonneg_left hw (show 0 ≤ q + 2 * k + 1 / 5 by linarith)
    have a2 := mul_le_mul_of_nonneg_right hl4 h0
    linarith

/-! ### The estimates in the letters of `NeedleBounds` -/

section rows
variable {N M L l r q h k w x ν η z y : ℝ}

private theorem N_pos (B : NeedleBounds N M L l r q h k w x ν η z y) : 0 < N := B.M_pos.trans_le B.M_le

private theorem rN_le_M (B : NeedleBounds N M L l r q h k w x ν η z y) : r * N ≤ M := by
  have ha : 0 < l + r := by linarith [B.l_pos, B.r_ge]
  refine le_of_mul_le_mul_left ?_ ha
  linarith [B.rN_le, B.M_ge]

/-- `(k - q) (1 - y) ≤ (l + r) (z - η)`. -/
private theorem D_mul_le (B : NeedleBounds N M L l r q h k w x ν η z y) : (k - q) * (1 - y) ≤ (l + r) * (z - η) := by
  have ha : 0 < l + r := by linarith [B.l_pos, B.r_ge]
  have hD : 0 ≤ k - q := by linarith [B.l_pos, B.lq_le]
  refine le_of_mul_le_mul_right ?_ B.w_pos
  have h1 := mul_nonneg (sub_nonneg.2 B.h_le) (sub_nonneg.2 B.M_le_L)
  have h2 := mul_le_mul_of_nonneg_left B.M_ge hD
  have h3 := mul_le_mul_of_nonneg_left (show (k - q) * M ≤ (z - η) * w by linarith [B.OA]) ha.le
  linarith

private theorem η_nonneg (B : NeedleBounds N M L l r q h k w x ν η z y) (hg : q * N ≤ k * M) : 0 ≤ η := by
  have h1 : 0 < 1 - y := by linarith [B.y_le_w, B.w_le]
  have ha : 0 ≤ l + r := by linarith [B.l_pos, B.r_ge]
  exact nonneg_of_mul_nonneg_right ((mul_nonneg ha (sub_nonneg.2 hg)).trans B.AQ) h1

/-- If `k M ≤ q N` then `η` is at least `-(q - k M / N) (y - ν) / r`. -/
private theorem η_lb (B : NeedleBounds N M L l r q h k w x ν η z y) {p : ℝ} (hp : M = p * N) (hg : k * p ≤ q) :
    -((q - k * p) * (y - ν)) ≤ r * η := by
  have h1 : 0 < 1 - y := by linarith [B.y_le_w, B.w_le]
  have h2 := mul_le_mul_of_nonneg_left B.N_le (sub_nonneg.2 hg)
  have h3 := mul_le_mul_of_nonneg_left B.AQ (show 0 ≤ r by linarith [B.r_ge])
  refine le_of_mul_le_mul_left ?_ h1
  subst hp
  linarith

/-- `D ≤ δ (l + r)`. -/
private theorem D_le_of (B : NeedleBounds N M L l r q h k w x ν η z y) {ω δ : ℝ} (hw : w ≤ ω) (hω : ω < 1)
    (hδ : 1 + 79 / 1000 * ω ≤ δ * (1 - ω)) : k - q ≤ δ * (l + r) := by
  have ha : 0 ≤ l + r := by linarith [B.l_pos, B.r_ge]
  have hD : 0 ≤ k - q := by linarith [B.l_pos, B.lq_le]
  refine le_of_mul_le_mul_right ?_ (sub_pos.2 hω)
  have h1 := mul_le_mul_of_nonneg_left (show 1 - ω ≤ 1 - y by linarith [B.y_le_w]) hD
  have h2 := mul_le_mul_of_nonneg_left (show z - η ≤ 1 + 79 / 1000 * ω by linarith [B.z_le, B.η_ge]) ha
  have h3 := mul_le_mul_of_nonneg_left hδ ha
  linarith [D_mul_le B]

/-- `k p - q` is of second order. -/
private theorem G_le (B : NeedleBounds N M L l r q h k w x ν η z y) {p ω κ c : ℝ} (hp : M = p * N)
    (hh : q * N ≤ k * M → 97 / 100 * (k * M) ≤ h * N) (hw : w ≤ ω) (hω : ω < 1) (hκ : κ ≤ k) (hκ0 : 0 < κ) (hc : 0 ≤ c)
    (hcc : 2732 / 10000 ≤ c * (κ * (1 - ω))) :
    k * p - q ≤ c * ((l + r) * (k - q - l) ^ 2) := by
  have hN := N_pos B
  have ha : 0 < l + r := by linarith [B.l_pos, B.r_ge]
  have hX : 0 ≤ (l + r) * (k - q - l) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  rcases le_total (k * p) q with h0 | h0
  · have := mul_nonneg hc hX; linarith
  have hqN : q * N ≤ k * M := by have := mul_le_mul_of_nonneg_right h0 hN.le; rw [hp]; linarith
  have hp0 : 0 < p := pos_of_mul_pos_left (hp ▸ B.M_pos) hN.le
  have hη := η_nonneg B hqN
  have hk : 0 < k := by linarith
  have hh2 : 97 / 100 * (k * p) ≤ h := by
    refine le_of_mul_le_mul_right ?_ hN
    have := hh hqN; rw [hp] at this; linarith
  have h1 : 4 * (l * (k * M - q * N)) ≤ (k - q - l) ^ 2 * w * w := by
    have h4 := pow_le_pow_left₀ (show 0 ≤ η - ν by linarith [B.ν_nonpos]) B.η_sub_ν_le 2
    linarith [B.AX, sq_nonneg (η + ν)]
  have hg0 : 0 ≤ k * M - q * N := by linarith
  have h2 : w * h ≤ 106 / 100 * l := by
    have := mul_nonneg (mul_nonneg B.w_pos.le (show 0 ≤ h by linarith [B.h_ge])) B.l_pos.le
    linarith [B.w_le_l]
  -- `4 h (k M - q N) ≤ 1.06 D² w`
  have h3 : 4 * (h * (k * M - q * N)) ≤ 106 / 100 * ((k - q - l) ^ 2 * w) := by
    refine le_of_mul_le_mul_left ?_ B.l_pos
    have g1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ h by linarith [B.h_ge])
    have g2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg (k - q - l)) B.w_pos.le)
    linarith
  have h4 : w * (1 - ω) ≤ (l + r) * M := by
    have := mul_le_mul_of_nonneg_right (show 1 - ω ≤ 1 - y by linarith [B.y_le_w]) B.w_pos.le
    linarith [B.M_ge]
  have hω' : 0 < 1 - ω := sub_pos.2 hω
  have h5 : 4 * (97 / 100 * (k * p) * (k * M - q * N)) * (1 - ω) ≤ 106 / 100 * ((k - q - l) ^ 2 * ((l + r) * M)) := by
    have g1 := mul_le_mul_of_nonneg_right hh2 hg0
    have g2 := mul_le_mul_of_nonneg_right (show 4 * (97 / 100 * (k * p) * (k * M - q * N)) ≤
      106 / 100 * ((k - q - l) ^ 2 * w) by linarith) hω'.le
    have g3 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (k - q - l))
    linarith
  have h6 : k * (1 - ω) * (k * p - q) ≤ 2732 / 10000 * ((l + r) * (k - q - l) ^ 2) := by
    have hpN : 0 < p * N := mul_pos hp0 hN
    refine le_of_mul_le_mul_right ?_ hpN
    have := mul_nonneg hX hpN.le
    rw [hp] at h5
    linarith
  have h7 : κ * (1 - ω) * (k * p - q) ≤ k * (1 - ω) * (k * p - q) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ hω'.le) (sub_nonneg.2 h0)
  refine le_of_mul_le_mul_left ?_ (mul_pos hκ0 hω')
  have := mul_le_mul_of_nonneg_right hcc hX
  linarith

/-- The point `Q` is on the side of `Y`. The hypotheses are rows of `NeedleBounds`; no lower bound for `h` is used. -/
theorem y_nonneg_of_rows (hN : 0 < N) (hw : 0 < w) (hM : 0 < M) (hMN : M ≤ N) (hML : M ≤ L) (hl : 0 < l)
    (hr : 3067 / 10000 ≤ r) (hk : k ≤ 1038 / 1000) (hlq : l + q ≤ k) (hhk : h ≤ k) (hwx : w ≤ x)
     (hη0 : η - ν ≤ (k - l - q) * w) (hνy : ν + r * x < y)  (hz : z ≤ 1)
    (hNl : r * (l + r) * N ≤ (y - ν) * (1 - y)) (hMg : (1 - y) * w ≤ (l + r) * M)
    (hAQ : (l + r) * (k * M - q * N) ≤ (1 - y) * η) (hq : q * N ≤ k * M + 79 / 1000 * r * N)
    (hOA : (k - q) * M + (k - h) * (L - M) ≤ (z - η) * w) : 0 ≤ y := by
  by_contra hy
  push Not at hy
  obtain ⟨p, hp⟩ : ∃ p, M = p * N := ⟨M / N, (div_mul_cancel₀ _ hN.ne').symm⟩
  have hp1 : p ≤ 1 := le_of_mul_le_mul_right (by rw [← hp, one_mul]; exact hMN) hN
  have hp0 : 0 < p := pos_of_mul_pos_left (hp ▸ hM) hN.le
  have ha : 0 < l + r := by linarith
  have hD : 0 ≤ k - l - q := by linarith
  have hy1' : 0 < 1 - y := by linarith
  have hyν : 0 < y - ν := by
    have := mul_pos (show 0 < r by linarith) (hw.trans_le hwx); linarith
  -- `r w ≤ p (y - ν)`
  have h1 : r * w ≤ p * (y - ν) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos ha hN)
    have g1 := mul_le_mul_of_nonneg_right hNl hw.le
    have g2 := mul_le_mul_of_nonneg_left hMg hyν.le
    rw [hp] at g2
    linarith
  have h1' : r * w < p * -ν := h1.trans_lt (mul_lt_mul_of_pos_left (by linarith) hp0)
  rcases le_total (k * p) q with h0 | h0
  · have hq' : q - k * p ≤ 79 / 1000 * r := by
      refine le_of_mul_le_mul_right ?_ hN
      rw [hp] at hq; linarith
    have h3 : -((q - k * p) * (y - ν)) ≤ r * η := by
      have h2 := mul_le_mul_of_nonneg_left hNl (sub_nonneg.2 h0)
      have h3 := mul_le_mul_of_nonneg_left hAQ (show 0 ≤ r by linarith)
      refine le_of_mul_le_mul_left ?_ hy1'
      rw [hp] at h3
      linarith
    have h4 : (q - k * p) * (y - ν) ≤ 79 / 1000 * r * -ν :=
      mul_le_mul hq' (by linarith) hyν.le (by linarith)
    have h5 : -(79 / 1000 * -ν) ≤ η := by
      refine le_of_mul_le_mul_left ?_ (show 0 < r by linarith); linarith
    have h6 : 921 / 1000 * -ν ≤ k * (1 - p) * w := by
      have := mul_le_mul_of_nonneg_right (show k - l - q ≤ k * (1 - p) by linarith) hw.le; linarith
    have h7 := mul_le_mul_of_nonneg_left h6 hp0.le
    have h8 : p * (k * (1 - p)) ≤ 1038 / 1000 * (1 / 4) := by
      have g1 := mul_le_mul_of_nonneg_right hk (mul_nonneg hp0.le (sub_nonneg.2 hp1))
      linarith [sq_nonneg (p - 1 / 2)]
    have h9 := mul_le_mul_of_nonneg_right h8 hw.le
    have h10 := mul_le_mul_of_nonneg_right hr hw.le
    linarith
  · have hqN : q * N ≤ k * M := by have := mul_le_mul_of_nonneg_right h0 hN.le; rw [hp]; linarith
    have hη : 0 ≤ η := nonneg_of_mul_nonneg_right ((mul_nonneg ha.le (sub_nonneg.2 hqN)).trans hAQ) hy1'
    have g1 : (k - q) * (1 - y) ≤ (l + r) * (z - η) := by
      refine le_of_mul_le_mul_right ?_ hw
      have h1 := mul_nonneg (sub_nonneg.2 hhk) (sub_nonneg.2 hML)
      have h2 := mul_le_mul_of_nonneg_left hMg (show 0 ≤ k - q by linarith)
      have h3 := mul_le_mul_of_nonneg_left (show (k - q) * M ≤ (z - η) * w by linarith) ha.le
      linarith
    have h3 : k - q ≤ l + r := by
      have g2 := mul_le_mul_of_nonneg_left (show z - η ≤ 1 by linarith) ha.le
      have g3 := mul_nonneg (show 0 ≤ k - q by linarith) (neg_nonneg.2 hy.le)
      linarith
    have h4 := mul_le_mul_of_nonneg_right (show k - l - q ≤ r by linarith) hw.le
    have h5 : p * -ν ≤ 1 * -ν := mul_le_mul_of_nonneg_right hp1 (by linarith)
    linarith

private theorem y_nonneg (B : NeedleBounds N M L l r q h k w x ν η z y) (hr : 3067 / 10000 ≤ r) : 0 ≤ y :=
  y_nonneg_of_rows (N_pos B) B.w_pos B.M_pos B.M_le B.M_le_L B.l_pos hr B.k_le B.lq_le B.h_le B.w_le_x
    B.η_sub_ν_le B.ν_lt_y B.z_le B.N_le B.M_ge B.AQ B.q_le B.OA

private theorem ν_ge (B : NeedleBounds N M L l r q h k w x ν η z y) {p : ℝ} (hp : M = p * N) (hrp : r ≤ p)
    (hl : l ≤ 79 / 1000 * r) (hD : k - q ≤ 10505 / 10000 * (l + r)) (hD6 : k - q ≤ 3 / 5) : -(3 / 5 * w) ≤ ν := by
  have hN := N_pos B
  have hw := B.w_pos
  have hr : 0 < r := by linarith [B.r_ge]
  have h2 := B.η_sub_ν_le
  rcases le_total (k * p) q with h0 | h0
  · have hq : q - k * p ≤ 79 / 1000 * r := by
      refine le_of_mul_le_mul_right ?_ hN
      have := B.q_le; rw [hp] at this; linarith
    rcases le_total r (47 / 100) with hc | hc
    · have := mul_le_mul_of_nonneg_right (show k - l - q ≤ 52 / 100 by linarith) hw.le
      linarith [B.η_ge]
    · have h3 := η_lb B hp h0
      have h4 := mul_le_mul_of_nonneg_left (show y - ν ≤ w by linarith [B.y_le]) (sub_nonneg.2 h0)
      obtain ⟨g, hg⟩ : ∃ g, g = q - k * p := ⟨_, rfl⟩
      rw [← hg] at h3 h4 hq
      have h5 : k - l - q ≤ 1038 / 1000 * (1 - r) - g := by
        have g1 := mul_le_mul_of_nonneg_left hrp (show 0 ≤ k by linarith [B.k_ge])
        have g2 := mul_le_mul_of_nonneg_right B.k_le (sub_nonneg.2 B.r_le)
        linarith [B.l_pos]
      have h6 : r * (1038 / 1000 * (1 - r) - g) + g ≤ r * (3 / 5) := by
        have g1 := mul_le_mul_of_nonneg_right hq (sub_nonneg.2 B.r_le)
        have g2 := mul_nonneg hr.le (sub_nonneg.2 hc)
        linarith
      have h7 := mul_le_mul_of_nonneg_right h6 hw.le
      have h8 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h5 hw.le)) hr.le
      refine le_of_mul_le_mul_left ?_ hr
      linarith
  · have hqN : q * N ≤ k * M := by have := mul_le_mul_of_nonneg_right h0 hN.le; rw [hp]; linarith
    have hη := η_nonneg B hqN
    have := mul_le_mul_of_nonneg_right (show k - l - q ≤ 3 / 5 by linarith [B.l_pos]) hw.le
    linarith

private theorem z_ge' (B : NeedleBounds N M L l r q h k w x ν η z y) {p : ℝ} (hp : M = p * N) (hp1 : p ≤ 1)
    (hl : l ≤ 79 / 1000 * r) (hD : k - q ≤ 10505 / 10000 * (l + r)) (hy : 0 ≤ y) : 9 / 10 ≤ z := by
  have hN := N_pos B
  have hw := B.w_pos
  have hh : 0 ≤ h := by linarith [B.h_ge]
  have hr : 0 < r := by linarith [B.r_ge]
  have ha : 0 < l + r := by linarith [B.l_pos]
  have hu : 0 ≤ 1 - p := sub_nonneg.2 hp1
  have hq : q - k * p ≤ 79 / 1000 * r := by
    refine le_of_mul_le_mul_right ?_ hN
    have := B.q_le; rw [hp] at this; linarith
  have h1 : w * (1 - z) ≤ h * (l * ((1 - p) * N)) := by
    have := mul_le_mul_of_nonneg_left (show L - M ≤ l * ((1 - p) * N) by rw [hp]; linarith [hp ▸ B.L_le]) hh
    linarith [B.z_ge]
  have h2 : r * (l + r) * N ≤ w := by
    have := mul_nonneg hy hw.le; linarith [B.rN_le]
  have h3 : r * (l + r) * (1 - z) ≤ h * l * (1 - p) := by
    refine le_of_mul_le_mul_left ?_ hw
    have g1 := mul_le_mul_of_nonneg_left h1 (mul_pos hr ha).le
    have g2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hh B.l_pos.le) hu)
    linarith
  have h4 : h * l * (1 - p) ≤ 79 / 1000 * r * (k * (1 - p)) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul B.h_le hl B.l_pos.le (by linarith [B.k_ge])) hu
    linarith
  have h5 : (l + r) * (1 - z) ≤ 79 / 1000 * (k * (1 - p)) := by
    refine le_of_mul_le_mul_left ?_ hr; linarith
  have h6 : (l + r) * (1 - z) ≤ (l + r) * (1 / 10) := by linarith [B.l_pos]
  linarith [le_of_mul_le_mul_left h6 ha]

/-- **`NeedleBounds` and the sharper ranges give `ConeBounds`.** -/
theorem coneBounds_of_needleBounds (B : NeedleBounds N M L l r q h k w x ν η z y) (S : Sharp N M l r q h k w z) :
    ConeBounds N M L l r q h k w ν η z y := by
  have hN := N_pos B
  have hl0 := B.l_pos
  have hw := B.w_pos
  have hr : 0 < r := by linarith [B.r_ge]
  have ha : 0 < l + r := by linarith
  have hk0 := B.k_ge
  obtain ⟨p, hp⟩ : ∃ p, M = p * N := ⟨M / N, (div_mul_cancel₀ _ hN.ne').symm⟩
  have hrp : r ≤ p := le_of_mul_le_mul_right (hp ▸ rN_le_M B) hN
  have hp1 : p ≤ 1 := le_of_mul_le_mul_right (by have := B.M_le; rw [hp] at this; linarith) hN
  have hDl : l ≤ k - q := by linarith [B.lq_le]
  have hw47 : w ≤ 447 / 10000 := by rcases S.w_le with h | ⟨-, -, h⟩ | ⟨-, h⟩ <;> linarith
  have hD := D_le_of B (δ := 10505 / 10000) hw47 (by norm_num) (by norm_num)
  have e : ∀ X : ℝ, k * p - q ≤ X → k - q - k * (1 - p) ≤ X := fun X hX => by linarith
  have hcase : (w ≤ 1 / 28 ∧ k - q ≤ 104 / 100 * (l + r) ∧
      k - q - k * (1 - p) ≤ 3206 / 10000 * ((l + r) * (k - q - l) ^ 2)) ∨
      (1 ≤ k ∧ w ≤ 447 / 10000 ∧ k - q ≤ 10505 / 10000 * (l + r) ∧
      k - q - k * (1 - p) ≤ 2862 / 10000 * ((l + r) * (k - q - l) ^ 2)) ∨
      (949 / 1000 ≤ k ∧ w ≤ 43 / 1000 ∧ k - q ≤ 10485 / 10000 * (l + r) ∧
      k - q - k * (1 - p) ≤ 3009 / 10000 * ((l + r) * (k - q - l) ^ 2)) := by
    rcases S.w_le with h | ⟨h1, -, h⟩ | ⟨h1, h⟩
    · exact Or.inl ⟨h, D_le_of B h (by norm_num) (by norm_num),
        e _ (G_le B hp S.h_ge h (by norm_num) hk0 (by norm_num) (by norm_num) (by norm_num))⟩
    · exact Or.inr (Or.inl ⟨h1, h, hD, e _ (G_le B hp S.h_ge h (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num))⟩)
    · exact Or.inr (Or.inr ⟨h1, h, D_le_of B h (by norm_num) (by norm_num),
        e _ (G_le B hp S.h_ge h (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num))⟩)
  have hX : 0 ≤ (l + r) * (k - q - l) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  have hG : k - q - k * (1 - p) ≤ 3206 / 10000 * ((l + r) * (k - q - l) ^ 2) := by
    rcases hcase with ⟨-, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ <;> linarith
  have hq : q ≤ k * p + 79 / 1000 * r := by
    refine le_of_mul_le_mul_right ?_ hN
    have := B.q_le; rw [hp] at this; linarith
  have hD6 := D_le B.k_le hr B.r_le hrp hp1 hl0 S.l_le_r (by linarith [B.q_nonneg]) hD hG
  have hAC := D_le_two B.k_le B.r_le hp1 hl0 S.l_le_r hDl hD6 hG
  have hpl := p_lb hk0 hrp hp1 S.l_le_r hD (by linarith)
  have hmr := mr_lb hk0 B.r_le hrp hl0 S.l_le_r hDl hG
    (hcase.imp (fun h => h.2.1) (Or.imp (fun h => ⟨h.1, h.2.2⟩) (fun h => ⟨h.1, h.2.2⟩)))
  have hgap := gap_lb (by linarith) B.k_le S.r_ge B.r_le hl0 S.l_le (by linarith) hp1 hDl hD6
    (hcase.imp (fun h => h.2) (Or.imp (fun h => h.2.2) (fun h => h.2.2)))
  have hy := y_nonneg B S.r_ge
  have hS : 0 < M + 2 * N := by linarith [B.M_pos]
  have hηw := B.η_ge
  refine ⟨hl0, by linarith [S.l_le_r], B.r_ge, B.r_le, hN, ?_, B.M_le, B.M_le_L, B.L_le, hw, hw47, S.w_le_r, ?_,
    by linarith [B.h_ge], B.h_le_one, B.h_le, by linarith, by linarith [B.k_le], by linarith [B.lq_le, B.k_le],
    by linarith, ?_, hD6, B.ν_nonpos, ν_ge B hp hrp S.l_le_r hD hD6, by linarith, ?_,
    z_ge' B hp hp1 S.l_le_r hD hy, S.z_lt, hy, ?_, by linarith [B.y_le], ?_, ?_, ?_, ?_⟩
  · rw [hp]; exact mul_le_mul_of_nonneg_right (by linarith) hN.le
  · have h1 := mul_nonneg hy hw.le
    have h2 := mul_pos (mul_pos hr hl0) hN
    linarith [B.rN_le]
  · rw [hp]; have := mul_le_mul_of_nonneg_right hAC hN.le; linarith
  · have := mul_le_mul_of_nonneg_right (show k - l - q ≤ 3 / 5 by linarith) hw.le
    linarith [B.η_le]
  · have := mul_pos hr (hw.trans_le B.w_le_x); linarith [B.ν_lt_y]
  · have h1 := mul_le_mul_of_nonneg_left B.y_le_w hr.le
    have h2 := mul_pos hl0 hw
    linarith
  · have h1 := depth_gap (r := r) (q := q) (show 0 ≤ k by linarith) B.L_le
    have h2 := mul_nonneg hgap hN.le
    rw [hp] at h1 ⊢
    linarith
  · have h1 := mul_le_mul_of_nonneg_left B.M_le_L (show 0 ≤ k by linarith)
    have h2 := mul_le_mul_of_nonneg_right hq (show 0 ≤ (2 + p) * N by positivity)
    have h3 := mul_nonneg (mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ p by linarith))
      (mul_nonneg (sub_nonneg.2 hp1) hN.le)
    have h4 := mul_nonneg hr.le (show 0 ≤ (2 + p) * N by positivity)
    have h5 := mul_nonneg hl0.le (show 0 ≤ (2 + p) * N by positivity)
    rw [hp] at h1 ⊢
    linarith
  · intro lam h1 h2
    exact T3_aux hk0 B.k_le B.r_le hrp hl0 S.l_le_r S.l_le hD6 (by ring) hw
      (hcase.imp id (Or.imp (fun h => ⟨h.2.1, h.1⟩) (fun h => ⟨h.2.1, h.1⟩))) h2

/-- For `w ≤ 1/28` the number `q` is not small. -/
theorem q_lb (B : NeedleBounds N M L l r q h k w x ν η z y) (S : Sharp N M l r q h k w z) (hw : w ≤ 1 / 28) :
    364 / 1000 ≤ q := by
  have hN := N_pos B
  have hk0 := B.k_ge
  obtain ⟨p, hp⟩ : ∃ p, M = p * N := ⟨M / N, (div_mul_cancel₀ _ hN.ne').symm⟩
  have hrp : r ≤ p := le_of_mul_le_mul_right (hp ▸ rN_le_M B) hN
  have hD6 := (coneBounds_of_needleBounds B S).kq
  have hG := G_le B hp S.h_ge hw (by norm_num) hk0 (by norm_num) (show (0 : ℝ) ≤ 3206 / 10000 by norm_num) (by norm_num)
  have := D_le_linear hk0 B.r_le hrp B.l_pos S.l_le_r hD6
    (D_le_of B hw (by norm_num) (by norm_num)) (by linarith)
  linarith

/-- The row `0 ≤ (A - Z)·(k O - h A)` gives a lower bound for `h`, also for `k` a little more than `1`. -/
theorem h_ge_of_row (B : NeedleBounds N M L l r q h k w x ν η z y)  (hl : l ≤ 79 / 1000 * r)
    (hw : w ≤ 447 / 10000) (hk1 : k ≤ 10255 / 10000)
    (hAZ : ((l + q) * x + (1 - k) * w) * (k * z - h * η) ≤ h * (k - q) * ((l + q) * N + (1 - k) * M))
    (hqN : q * N ≤ k * M) : 97 / 100 * (k * M) ≤ h * N := by
  have hN := N_pos B
  have hw0 := B.w_pos
  have hh : 0 < h := by linarith [B.h_ge]
  have hl0 := B.l_pos
  have hM := B.M_pos
  have ha : 0 < l + r := by linarith
  have hη := η_nonneg B hqN
  have hD : 0 < k - q := by linarith [B.lq_le]
  obtain ⟨p, hp⟩ : ∃ p, M = p * N := ⟨M / N, (div_mul_cancel₀ _ hN.ne').symm⟩
  have hrp : r ≤ p := le_of_mul_le_mul_right (hp ▸ rN_le_M B) hN
  have hp1 : p ≤ 1 := le_of_mul_le_mul_right (by have := B.M_le; rw [hp] at this; linarith) hN
  have hDa := D_le_of B (δ := 10505 / 10000) hw (by norm_num) (by norm_num)
  obtain ⟨s, hs⟩ : ∃ s, s = k - q - l := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith [B.lq_le]
  -- `s ≤ 1 - 0.8246 (1 - p)`
  have key : s ≤ 1753 / 10000 + 8246 / 10000 * p := by
    rcases le_total p (76 / 100) with hc | hc
    · linarith
    · by_contra hcon
      push Not at hcon
      have h1 := B.kM_sub_le
      rw [show k - l - q = s by linarith] at h1
      have h2 := mul_le_mul_of_nonneg_left B.M_lb (sq_nonneg s)
      have h3 : (l + r) * M ≤ 1079 / 1000 * N :=
        mul_le_mul (by linarith [B.r_le]) B.M_le hM.le (by norm_num)
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg s)
      have h5 : k * p - q ≤ 7 / 10 * s ^ 2 := by
        refine le_of_mul_le_mul_right ?_ hN
        have := mul_nonneg (sq_nonneg s) hN.le
        rw [hp] at h1 h2 h4
        linarith
      have h6 := mul_le_mul_of_nonneg_right hk1 (sub_nonneg.2 hp1)
      have h7 : s ≤ 10255 / 10000 := by linarith [B.q_nonneg]
      nlinarith [mul_nonneg (show 0 ≤ s - 802 / 1000 by linarith) (sub_nonneg.2 h7)]
  have ht : 0 < l + q + (1 - k) := by linarith
  have hz : 0 ≤ z - η := by
    have h1 := mul_nonneg (sub_nonneg.2 B.h_le) (sub_nonneg.2 B.M_le_L)
    exact nonneg_of_mul_nonneg_left (show 0 ≤ (z - η) * w by linarith [B.OA, mul_pos hD hM]) hw0
  have hk0 : 0 < k := by linarith [B.k_ge]
  have a1 : (l + q + (1 - k)) * w ≤ (l + q) * x + (1 - k) * w := by
    have := mul_le_mul_of_nonneg_left B.w_le_x (show 0 ≤ l + q by linarith [B.q_nonneg]); linarith
  have a2 : k * (z - η) ≤ k * z - h * η := by have := mul_nonneg (sub_nonneg.2 B.h_le) hη; linarith
  have a3 := (mul_le_mul a1 a2 (mul_nonneg hk0.le hz) ((mul_pos ht hw0).le.trans a1)).trans hAZ
  have a4 : (k - q) * M ≤ (z - η) * w := by
    have h1 := mul_nonneg (sub_nonneg.2 B.h_le) (sub_nonneg.2 B.M_le_L); linarith [B.OA]
  have a5 := mul_le_mul_of_nonneg_left a4 (mul_pos ht hk0).le
  have a6 : (l + q + (1 - k)) * (k * M) ≤ h * ((l + q) * N + (1 - k) * M) := by
    refine le_of_mul_le_mul_left ?_ hD; linarith
  refine le_of_mul_le_mul_left ?_ ht
  have hNM : 0 ≤ h * (N - M) := mul_nonneg hh.le (sub_nonneg.2 B.M_le)
  have a7 : 97 / 100 * (h * ((l + q) * N + (1 - k) * M)) ≤ (l + q + (1 - k)) * (h * N) := by
    rcases le_total k 1 with hc | hc
    · have := mul_nonneg (sub_nonneg.2 hc) hNM
      have := mul_pos ht (mul_pos hh hN)
      linarith
    · have b1 : 97 / 100 * ((k - 1) * (1 - p)) ≤ 3 / 100 * (l + q + (1 - k)) := by
        have := mul_le_mul_of_nonneg_right (show k - 1 ≤ 255 / 10000 by linarith) (sub_nonneg.2 hp1)
        linarith
      have b2 := mul_le_mul_of_nonneg_right b1 (mul_pos hh hN).le
      rw [hp]
      linarith
  linarith

end rows

end Minimality.H29.NeedleMotion
