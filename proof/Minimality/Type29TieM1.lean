module

public import Mathlib.Tactic

/-!
# Type 29: `m = 1` tie (`m1 = (1 + c - k) * (1 - b) - e * (a - h) = 0`) (`HT480a`/`HT480b`)

Pure real-algebra lemmas proving that at the exact tie `m1 = 0` (i.e., `g * (1 - b) = e * (a - h)`
with `g = 1 + c - k`), using `x6F7 : (s - 1) * e < t * g`:

* `tip_gt_neg_eg`: `r = (t - E) / (A - s) > -e / g` (where `A = a / h`, `E = e * (a - h) / (g * h)`).
* `F_upper_pos`: `F(ν, A * ν + E) = (a * α / h) * (H - K * ν) * (e / g + ν) > 0` on `(-e / g, b / a)`.
* `G_upper_pos`: `G(ν, A * ν + E)` is affine in `ν`, with `G(-e / g, -e / g) = a * α * (e / g)² > 0`
  and `G(0, E) = a * α * H * e / (g * h) > 0`, hence `G(ν, A * ν + E) > 0` on `[-e / g, 0]`.
* `neg_of_F0t`: proves `RegionPlanar.neg` **in full** from `0 < F(0, t)` (when `t < E`) and `x6F7`.
* `F00_pos_of_kge1`: for `1 ≤ k`, `0 < F(0, 0)` unconditionally, so `F0t_pos_of_kge1` gives `0 < F(0, t)`
  for all `0 ≤ t ≤ E` (hence `neg_of_kge1` proves `RegionPlanar.neg` unconditionally for `1 ≤ k`).
* `pos_of_concave`: for `c ≤ k * s` (and `t < E → 0 < F(0, t)`), proves `RegionPlanar.pos` **in full**.

No `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.TieM1

section defs
/-- `RegionPlanar.pos` margin `F(ν, v) = a (H - K ν) (e + c ν + (1 - k) v) - c (1 - b - h v + a ν) (b - a ν)`. -/
def Fmar (a b h c e k ν v : ℝ) : ℝ :=
  a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)) -
    c * ((1 - b - h * v + a * ν) * (b - a * ν))

/-- `RegionPlanar.neg` margin `G(ν, v) = F(ν, v) - a α ν (e + c ν - k v)`. -/
def Gmar (a b h c e k ν v : ℝ) : ℝ :=
  Fmar a b h c e k ν v - a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v))
end defs

section lemmas
variable {a b h c e k s t ν v : ℝ}

/-- At `m1 = 0`, `g * (1 - b) = e * (a - h)`, so `1 - b = h * E` where `E = e * (a - h) / (g * h)`. -/
lemma F_upper_id (hh : h ≠ 0) (hg : 1 + c - k ≠ 0)
    (hm1 : (1 + c - k) * (1 - b) = e * (a - h)) (ν : ℝ) :
    Fmar a b h c e k ν ((a * ν + e * (a - h) / (1 + c - k)) / h) =
      (a * (h * c + a * (1 - k)) / h) * (k * b + h * e - (k * a - h * c) * ν) *
        (e / (1 + c - k) + ν) := by
  unfold Fmar
  have h1b : 1 - b = e * (a - h) / (1 + c - k) := by field_simp [hg]; linarith only [hm1]
  rw [h1b]
  field_simp [hh, hg]
  ring

/-- At `m1 = 0`, `F(ν, A * ν + E) > 0` for all `ν ∈ (-e / g, b / a)`. -/
lemma F_upper_pos (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (he : 0 < e)
    (hg : 0 < 1 + c - k) (hK : 0 < k * a - h * c) (hal : 0 < h * c + a * (1 - k))
    (hm1 : (1 + c - k) * (1 - b) = e * (a - h))
    (hlo : -(e / (1 + c - k)) < ν) (hhi : a * ν < b) :
    0 < Fmar a b h c e k ν ((a * ν + e * (a - h) / (1 + c - k)) / h) := by
  rw [F_upper_id hh.ne' hg.ne' hm1]
  have hH : 0 < k * b + h * e - (k * a - h * c) * ν := by
    have hM : 0 < a * e + b * c := add_pos (mul_pos ha he) (mul_pos hb hc)
    have hid : a * (k * b + h * e - (k * a - h * c) * ν) =
        h * (a * e + b * c) + (k * a - h * c) * (b - a * ν) := by ring
    exact pos_of_mul_pos_right (by rw [hid]; exact add_pos (mul_pos hh hM) (mul_pos hK (by linarith))) ha.le
  exact mul_pos (mul_pos (div_pos (mul_pos ha hal) hh) hH) (by linarith only [hlo])

/-- At `m1 = 0`, `G(ν, A * ν + E)` is **affine** in `ν` (`-K * ν²` cancels!), interpolated directly
    between `ν = -e / g` (value `a * α * (e / g)²`) and `ν = 0` (value `a * α * H * e / (g * h)`). -/
lemma G_upper_id (hh : h ≠ 0) (hg : 1 + c - k ≠ 0)
    (hm1 : (1 + c - k) * (1 - b) = e * (a - h)) (ν : ℝ) :
    (e / (1 + c - k)) * Gmar a b h c e k ν ((a * ν + e * (a - h) / (1 + c - k)) / h) =
      (ν + e / (1 + c - k)) * (a * (h * c + a * (1 - k)) / h * (k * b + h * e) * (e / (1 + c - k))) +
      (-ν) * (a * (h * c + a * (1 - k)) * (e / (1 + c - k)) ^ 2) := by
  unfold Gmar
  rw [F_upper_id hh hg hm1]
  field_simp [hh, hg]
  ring

/-- At `m1 = 0`, `G(ν, A * ν + E) > 0` for ALL `ν ∈ [-e / g, 0]`. -/
lemma G_upper_pos (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (he : 0 < e) (hk : 0 < k)
    (hg : 0 < 1 + c - k) (hal : 0 < h * c + a * (1 - k))
    (hm1 : (1 + c - k) * (1 - b) = e * (a - h))
    (hlo : -(e / (1 + c - k)) ≤ ν) (hhi : ν ≤ 0) :
    0 < Gmar a b h c e k ν ((a * ν + e * (a - h) / (1 + c - k)) / h) := by
  have he_g : 0 < e / (1 + c - k) := div_pos he hg
  have hH : 0 < k * b + h * e := add_pos (mul_pos hk hb) (mul_pos hh he)
  have h0 : 0 < a * (h * c + a * (1 - k)) / h * (k * b + h * e) * (e / (1 + c - k)) :=
    mul_pos (mul_pos (div_pos (mul_pos ha hal) hh) hH) he_g
  have hu : 0 < a * (h * c + a * (1 - k)) * (e / (1 + c - k)) ^ 2 :=
    mul_pos (mul_pos ha hal) (sq_pos_of_pos he_g)
  have hpos : 0 < (ν + e / (1 + c - k)) * (a * (h * c + a * (1 - k)) / h * (k * b + h * e) * (e / (1 + c - k))) +
      (-ν) * (a * (h * c + a * (1 - k)) * (e / (1 + c - k)) ^ 2) := by
    rcases hlo.lt_or_eq with hlt | heq
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [hlt]) h0)
        (mul_nonneg (by linarith only [hhi]) hu.le)
    · rw [← heq]
      linarith [mul_pos he_g hu]
  exact pos_of_mul_pos_right (by rw [G_upper_id hh.ne' hg.ne' hm1 ν]; exact hpos) he_g.le

/-- **Tip bound from `x6F7`**: `(s - 1) * e < t * g` implies `r = (t - E) / (A - s) > -e / g`. -/
lemma tip_gt_neg_eg (hh : 0 < h) (hg : 0 < 1 + c - k)
    (hAs : h * s < a) (h6F7 : (s - 1) * e < t * (1 + c - k)) :
    -(e / (1 + c - k)) < (t - e * (a - h) / ((1 + c - k) * h)) / (a / h - s) := by
  have hA_s : 0 < a / h - s := by
    have : h * (a / h - s) = a - h * s := by field_simp [hh.ne']
    exact pos_of_mul_pos_right (by linarith only [this, hAs]) hh.le
  rw [lt_div_iff₀ hA_s]
  have hid : (1 + c - k) * h * ((t - e * (a - h) / ((1 + c - k) * h)) -
      (-(e / (1 + c - k))) * (a / h - s)) = h * (t * (1 + c - k) - (s - 1) * e) := by
    field_simp [hh.ne', hg.ne']; ring
  have hpos : 0 < h * (t * (1 + c - k) - (s - 1) * e) :=
    mul_pos hh (by linarith only [h6F7])
  linarith [pos_of_mul_pos_right (by rw [hid]; exact hpos) (mul_pos hg hh).le]

/-- At `m1 = 0`, `G(ν, s * ν + t)` is **affine** in `ν` (its `ν²` coefficient vanishes!). -/
lemma G_lower_affine {r : ℝ} :
    (0 - r) * Gmar a b h c e k ν (s * ν + t) =
      (ν - r) * Gmar a b h c e k 0 t +
      (0 - ν) * Gmar a b h c e k r (s * r + t) := by
  unfold Gmar Fmar; ring

/-- **`RegionPlanar.neg` in full at `m1 = 0`**, given `0 < F(0, t)` (when `t < E`) and `x6F7`. -/
theorem neg_of_F0t (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (he : 0 < e) (hk : 0 < k)
    (hg : 0 < 1 + c - k) (hal : 0 < h * c + a * (1 - k))
    (hm1 : (1 + c - k) * (1 - b) = e * (a - h))
    (hAs : h * s < a)
    (h6F7 : (s - 1) * e < t * (1 + c - k))
    (hF0t : t * (1 + c - k) * h < e * (a - h) → 0 < Fmar a b h c e k 0 t)
    (hν : ν ≤ 0) (hUY : s * ν + t ≤ v)
    (hYT : (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h)) :
    0 < Gmar a b h c e k ν v := by
  set g : ℝ := 1 + c - k with hg_def
  set E : ℝ := e * (a - h) / (g * h) with hE_def
  have hv_le : v ≤ (a * ν + e * (a - h) / g) / h := by
    have : h * g * v ≤ h * g * ((a * ν + e * (a - h) / g) / h) := by
      have hid : h * g * ((a * ν + e * (a - h) / g) / h) = g * a * ν + e * (a - h) := by
        field_simp [hh.ne', hg.ne']
      linarith only [hYT, hid]
    exact le_of_mul_le_mul_left this (mul_pos hh hg)
  have hlo_ν : -(e / g) < ν := by
    have h1 : g * h * (s * ν + t) ≤ g * a * ν + e * (a - h) := by
      linarith only [mul_le_mul_of_nonneg_left hUY (mul_pos hg hh).le, hYT]
    have h2 : (a - h * s) * (g * ν + e) = (g * a * ν + e * (a - h)) - g * h * (s * ν + t) +
        h * (t * g - (s - 1) * e) := by ring
    have hpos : 0 < (a - h * s) * (g * ν + e) := by
      linarith only [h1, h2, mul_pos hh (by linarith only [h6F7] : 0 < t * g - (s - 1) * e)]
    have hge : 0 < g * ν + e := pos_of_mul_pos_right hpos (by linarith only [hAs])
    rw [neg_lt_iff_pos_add, show ν + e / g = (g * ν + e) / g by field_simp [hg.ne']]
    exact div_pos hge hg
  have hG_hi : 0 < Gmar a b h c e k ν ((a * ν + e * (a - h) / g) / h) :=
    G_upper_pos ha hb hh he hk hg hal hm1 hlo_ν.le hν
  set r : ℝ := (t - E) / (a / h - s) with hr_def
  have hA_s : 0 < a / h - s := by
    have : h * (a / h - s) = a - h * s := by field_simp [hh.ne']
    exact pos_of_mul_pos_right (by linarith only [this, hAs]) hh.le
  have hr_le : r ≤ ν := by
    rw [hr_def, div_le_iff₀ hA_s]
    have h1 : g * h * (s * ν + t) ≤ g * a * ν + e * (a - h) := by
      linarith only [mul_le_mul_of_nonneg_left hUY (mul_pos hg hh).le, hYT]
    have h2 : g * h * (t - E - ν * (a / h - s)) = g * h * (s * ν + t) - (g * a * ν + e * (a - h)) := by
      dsimp only [E]; field_simp [hh.ne', hg.ne']; ring
    linarith [nonpos_of_mul_nonpos_right (by rw [h2]; linarith only [h1]) (mul_pos hg hh)]
  have hG_lo : 0 < Gmar a b h c e k ν (s * ν + t) := by
    rcases (hr_le.trans hν).lt_or_eq with hrlt | hreq
    · have htE : t * g * h < e * (a - h) := by
        have h1 : t - E < 0 := by
          have := (div_lt_iff₀ hA_s).1 hrlt; linarith only [this]
        have h2 : g * h * (t - E) = t * g * h - e * (a - h) := by
          dsimp only [E]; field_simp [hh.ne', hg.ne']
        linarith only [h2, mul_neg_of_pos_of_neg (mul_pos hg hh) h1]
      have hG0 : 0 < Gmar a b h c e k 0 t := by
        have : Gmar a b h c e k 0 t = Fmar a b h c e k 0 t := by unfold Gmar; ring
        rw [this]; exact hF0t htE
      have hr_gt : -(e / g) < r := tip_gt_neg_eg hh hg hAs h6F7
      have hvr : s * r + t = (a * r + e * (a - h) / g) / h := by
        have hr_mul : r * (a - h * s) = h * (t - E) := by
          have : r * (a / h - s) = t - E := div_mul_cancel₀ _ hA_s.ne'
          calc r * (a - h * s) = h * (r * (a / h - s)) := by field_simp [hh.ne']
            _ = h * (t - E) := by rw [this]
        apply mul_left_cancel₀ (mul_pos (mul_pos hh hg) (by linarith only [hAs] : 0 < a - h * s)).ne'
        have hE_mul : g * h * E = e * (a - h) := by
          have hg_ne : g ≠ 0 := hg.ne'
          dsimp only [E]; field_simp [hh.ne', hg_ne]
        have hL : h * g * (a - h * s) * (s * r + t) =
            g * h * s * (r * (a - h * s)) + g * h * t * (a - h * s) := by ring
        have hR : h * g * (a - h * s) * ((a * r + e * (a - h) / g) / h) =
            g * a * (r * (a - h * s)) + e * (a - h) * (a - h * s) := by
          field_simp [hh.ne', hg.ne']
        rw [hL, hR, hr_mul]
        linear_combination (a - h * s) * hE_mul
      have hGr : 0 < Gmar a b h c e k r (s * r + t) := by
        rw [hvr]; exact G_upper_pos ha hb hh he hk hg hal hm1 hr_gt.le hrlt.le
      have haff := G_lower_affine (a := a) (b := b) (h := h) (c := c) (e := e) (k := k)
        (s := s) (t := t) (ν := ν) (r := r)
      have hpos : 0 < (ν - r) * Gmar a b h c e k 0 t + (0 - ν) * Gmar a b h c e k r (s * r + t) := by
        rcases hr_le.lt_or_eq with hlt | heq
        · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [hlt]) hG0)
            (mul_nonneg (by linarith only [hν]) hGr.le)
        · rw [← heq]
          exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith only [hr_le]) hG0.le)
            (mul_pos (by linarith only [hrlt]) hGr)
      exact pos_of_mul_pos_right (by rw [haff]; exact hpos) (by linarith only [hrlt])
    · have hν0 : ν = 0 := le_antisymm hν (by linarith only [hr_le, hreq])
      have hv0 : s * ν + t = (a * ν + e * (a - h) / g) / h := by
        rw [hν0]; dsimp only [r, E] at hreq
        have htE : t = e * (a - h) / (g * h) := by
          have := (div_eq_zero_iff.1 hreq).resolve_right hA_s.ne'; linarith only [this]
        rw [htE]; simp only [mul_zero, zero_add]
        field_simp [hh.ne', hg.ne']
      rw [hv0]; exact hG_hi
  -- Affine interpolation in v between s * ν + t and A * ν + E
  set vhi : ℝ := (a * ν + e * (a - h) / g) / h with hvhi_def
  set vlo : ℝ := s * ν + t with hvlo_def
  rcases (hUY.trans hv_le).lt_or_eq with hlt | heq
  · have haff : (vhi - vlo) * Gmar a b h c e k ν v =
        (v - vlo) * Gmar a b h c e k ν vhi + (vhi - v) * Gmar a b h c e k ν vlo := by
      unfold Gmar Fmar; ring
    have hpos : 0 < (v - vlo) * Gmar a b h c e k ν vhi + (vhi - v) * Gmar a b h c e k ν vlo := by
      rcases hUY.lt_or_eq with h1 | h1
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [h1]) hG_hi)
          (mul_nonneg (by linarith only [hv_le]) hG_lo.le)
      · rw [← h1]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith only [hUY]) hG_hi.le)
          (mul_pos (by linarith only [hlt]) hG_lo)
    exact pos_of_mul_pos_right (by rw [haff]; exact hpos) (by linarith only [hlt])
  · have : v = vhi := le_antisymm hv_le (by linarith only [hUY, heq])
    rw [this]; exact hG_hi

/-- For `1 ≤ k` and `m1 = 0`, `F(0, 0) > 0` unconditionally. -/
lemma F00_pos_of_kge1 (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (he : 0 < e) (hk : 1 ≤ k)
    (hg : 0 < 1 + c - k) (hck : k ≤ c)
    (hm1 : (1 + c - k) * (1 - b) = e * (a - h)) :
    0 < Fmar a b h c e k 0 0 := by
  have hid : (1 + c - k) * Fmar a b h c e k 0 0 =
      e * (a * b * (k - 1) * (c - k) + a * (1 + c - k) * h * e + c * b * h) := by
    unfold Fmar
    have h1 : (1 + c - k) * (a * ((k * b + h * e) * e) - c * ((1 - b) * b)) =
        a * (1 + c - k) * (k * b + h * e) * e - c * b * ((1 + c - k) * (1 - b)) := by ring
    simp only [mul_zero, sub_zero, add_zero]
    rw [h1, hm1]; ring
  have h1 : 0 ≤ a * b * (k - 1) * (c - k) := by
    exact mul_nonneg (mul_nonneg (mul_pos ha hb).le (by linarith only [hk])) (by linarith only [hck])
  have h2 : 0 < a * (1 + c - k) * h * e :=
    mul_pos (mul_pos (mul_pos ha hg) hh) he
  have h3 : 0 < c * b * h := mul_pos (mul_pos (by linarith only [hk, hck]) hb) hh
  exact pos_of_mul_pos_right (by rw [hid]; exact mul_pos he (by linarith only [h1, h2, h3])) hg.le

/-- For `1 ≤ k` and `m1 = 0`, `F(0, t) > 0` for ALL `0 < t ≤ E` (by affinity between `0` and `E`). -/
lemma F0t_pos_of_kge1 (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (he : 0 < e) (hk : 1 ≤ k)
    (hg : 0 < 1 + c - k) (hck : k ≤ c) (hal : 0 < h * c + a * (1 - k))
    (hm1 : (1 + c - k) * (1 - b) = e * (a - h))
    (ht0 : 0 < t) (htE : t * (1 + c - k) * h < e * (a - h)) :
    0 < Fmar a b h c e k 0 t := by
  set g : ℝ := 1 + c - k with hg_def
  set E : ℝ := e * (a - h) / (g * h) with hE_def
  have hE : 0 < E := by
    have : 0 < e * (a - h) := lt_trans (mul_pos (mul_pos ht0 hg) hh) htE
    exact div_pos this (mul_pos hg hh)
  have ht_lt : t < E := (lt_div_iff₀ (mul_pos hg hh)).2 (by linarith only [htE])
  have hF0 : 0 < Fmar a b h c e k 0 0 := F00_pos_of_kge1 ha hb hh he hk hg hck hm1
  have hFE : 0 < Fmar a b h c e k 0 E := by
    have : E = (a * 0 + e * (a - h) / g) / h := by
      dsimp only [E]; simp only [mul_zero, zero_add]; field_simp [hh.ne', hg.ne']
    rw [this, F_upper_id hh.ne' hg.ne' hm1]
    have hH : 0 < k * b + h * e := add_pos (mul_pos (by linarith only [hk]) hb) (mul_pos hh he)
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_pos (mul_pos (div_pos (mul_pos ha hal) hh) hH) (div_pos he hg)
  have haff : E * Fmar a b h c e k 0 t = t * Fmar a b h c e k 0 E + (E - t) * Fmar a b h c e k 0 0 := by
    unfold Fmar; ring
  exact pos_of_mul_pos_right (by
    rw [haff]; exact add_pos (mul_pos ht0 hFE) (mul_pos (sub_pos.2 ht_lt) hF0)) hE.le

/-- Derivative of `ν ↦ Fmar a b h c e k ν (s * ν + t)`. -/
def Fderiv (a b h c e k s t ν : ℝ) : ℝ :=
  a * (k * b + h * e - (k * a - h * c) * ν) * (c + (1 - k) * s) -
    a * (k * a - h * c) * (e + c * ν + (1 - k) * (s * ν + t)) -
    c * (a - h * s) * (b - a * ν) +
    c * a * (1 - b - h * (s * ν + t) + a * ν)

/-- Exact Taylor expansion of the quadratic `ν ↦ Fmar a b h c e k ν (s * ν + t)` around `ν0`. -/
lemma F_lower_taylor (ν0 ν : ℝ) :
    Fmar a b h c e k ν (s * ν + t) =
      Fmar a b h c e k ν0 (s * ν0 + t) +
      Fderiv a b h c e k s t ν0 * (ν - ν0) +
      a * (h * c + a * (1 - k)) * (c - k * s) * (ν - ν0) ^ 2 := by
  unfold Fmar Fderiv; ring

/-- At `m1 = 0`, `F'(r, s*r + t)` is bounded below by `lb(r)` when `k * a - h * c ≤ h * s`. -/
lemma Fderiv_at_r_ge_lb (hh : 0 < h) (ha : 0 < a) (hg : 0 < 1 + c - k)
    (hal : 0 < h * c + a * (1 - k)) (hAs : h * s < a) (hsK : k * a - h * c ≤ h * s)
    (hm1 : (1 + c - k) * (1 - b) = e * (a - h)) (h6F7 : (s - 1) * e < t * (1 + c - k)) :
    let g := 1 + c - k
    let E := e * (a - h) / (g * h)
    let r := (t - E) / (a / h - s)
    a * (c - s * (k - 1)) * (k * b + h * e - (k * a - h * c) * r) -
      a * (h * c + a * (1 - k)) * s * (e / g + r) -
      (a - h * s) * c * (b - a * r) ≤
    Fderiv a b h c e k s t r := by
  intro g E r
  have hA_s : 0 < a / h - s := by
    have : h * (a / h - s) = a - h * s := by field_simp [hh.ne']
    exact pos_of_mul_pos_right (by linarith only [this, hAs]) hh.le
  have hr_gt : -(e / g) < r := tip_gt_neg_eg hh hg hAs h6F7
  have hvr : s * r + t = (a * r + e * (a - h) / g) / h := by
    have hr_mul : r * (a - h * s) = h * (t - E) := by
      have : r * (a / h - s) = t - E := div_mul_cancel₀ _ hA_s.ne'
      calc r * (a - h * s) = h * (r * (a / h - s)) := by field_simp [hh.ne']
        _ = h * (t - E) := by rw [this]
    apply mul_left_cancel₀ (mul_pos (mul_pos hh hg) (by linarith only [hAs] : 0 < a - h * s)).ne'
    have hE_mul : g * h * E = e * (a - h) := by
      have hg_ne : g ≠ 0 := hg.ne'
      dsimp only [E]; field_simp [hh.ne', hg_ne]
    have hL : h * g * (a - h * s) * (s * r + t) =
        g * h * s * (r * (a - h * s)) + g * h * t * (a - h * s) := by ring
    have hR : h * g * (a - h * s) * ((a * r + e * (a - h) / g) / h) =
        g * a * (r * (a - h * s)) + e * (a - h) * (a - h * s) := by
      have hg_ne : g ≠ 0 := hg.ne'
      field_simp [hh.ne', hg_ne]
    rw [hL, hR, hr_mul]
    linear_combination (a - h * s) * hE_mul
  have h1b : 1 - b = e * (a - h) / g := by
    have hg_ne : g ≠ 0 := hg.ne'
    field_simp [hg_ne]; linarith only [hm1]
  have hid : Fderiv a b h c e k s t r -
      (a * (c - s * (k - 1)) * (k * b + h * e - (k * a - h * c) * r) -
        a * (h * c + a * (1 - k)) * s * (e / g + r) -
        (a - h * s) * c * (b - a * r)) =
      a * ((h * c + a * (1 - k)) / h) * (h * s - (k * a - h * c)) * (e / g + r) := by
    have hb_eq : b = 1 - e * (a - h) / g := by linarith only [h1b]
    unfold Fderiv
    rw [hvr, hb_eq]
    have hg_ne : g ≠ 0 := hg.ne'
    field_simp [hh.ne', hg_ne]
    dsimp only [g]
    ring
  have hrhs : 0 ≤ a * ((h * c + a * (1 - k)) / h) * (h * s - (k * a - h * c)) * (e / g + r) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha.le (div_pos hal hh).le) (by linarith only [hsK]))
      (by linarith only [hr_gt])
  linarith only [hid, hrhs]

/-- At `m1 = 0`, `1 ≤ k`, `c > k * s`, `K ≤ h * s < a`, `x6F7`, the lower boundary derivative
    `F'(r, s*r + t)` is **strictly positive** for all `r < b / a`. -/
lemma Fderiv_at_r_pos_of_kge1 (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (he : 0 < e)
    (hk : 1 ≤ k) (hck : k ≤ c) (hal : 0 < h * c + a * (1 - k))
    (hs0 : 0 < s) (hAs : h * s < a) (hsK : k * a - h * c ≤ h * s) (hcks : k * s < c)
    (hm1 : (1 + c - k) * (1 - b) = e * (a - h)) (h6F7 : (s - 1) * e < t * (1 + c - k))
    (hr_hi : (t - e * (a - h) / ((1 + c - k) * h)) / (a / h - s) < b / a) :
    0 < Fderiv a b h c e k s t ((t - e * (a - h) / ((1 + c - k) * h)) / (a / h - s)) := by
  set g : ℝ := 1 + c - k with hg_def
  have hg : 0 < g := by linarith only [hck]
  have hc : 0 < c := by linarith only [hk, hck]
  have hk_pos : 0 < k := by linarith only [hk]
  set E : ℝ := e * (a - h) / (g * h) with hE_def
  set r : ℝ := (t - E) / (a / h - s) with hr_def
  have hr_gt : -(e / g) < r := tip_gt_neg_eg hh hg hAs h6F7
  let lb : ℝ → ℝ := fun x =>
    a * (c - s * (k - 1)) * (k * b + h * e - (k * a - h * c) * x) -
      a * (h * c + a * (1 - k)) * s * (e / g + x) -
      (a - h * s) * c * (b - a * x)
  have hlb_lo : 0 < lb (-(e / g)) := by
    have hid : g * lb (-(e / g)) =
        (k - 1) * g * a * (c - k * s) + e * h * s * (h * c + a * (1 - k)) + h * s * c * g := by
      dsimp only [lb]
      have hb_eq : g * b = g - e * (a - h) := by linarith only [hm1]
      have h1 : g * (k * b + h * e - (k * a - h * c) * -(e / g)) = k * (g * b) + g * h * e + e * (k * a - h * c) := by
        field_simp [hg.ne']; ring
      have h2 : g * (e / g + -(e / g)) = 0 := by ring
      have h3 : g * (b - a * -(e / g)) = g * b + a * e := by field_simp [hg.ne']; ring
      calc g * lb (-(e / g))
          = a * (c - s * (k - 1)) * (g * (k * b + h * e - (k * a - h * c) * -(e / g))) -
            a * (h * c + a * (1 - k)) * s * (g * (e / g + -(e / g))) -
            (a - h * s) * c * (g * (b - a * -(e / g))) := by dsimp only [lb]; ring
        _ = a * (c - s * (k - 1)) * (k * (g * b) + g * h * e + e * (k * a - h * c)) -
            (a - h * s) * c * (g * b + a * e) := by rw [h1, h2, h3]; ring
        _ = (k - 1) * g * a * (c - k * s) + e * h * s * (h * c + a * (1 - k)) + h * s * c * g := by
            rw [hb_eq]; dsimp only [g]; ring
    have ht1 : 0 ≤ (k - 1) * g * a * (c - k * s) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hk]) hg.le) ha.le) (by linarith only [hcks])
    have ht2 : 0 < e * h * s * (h * c + a * (1 - k)) := mul_pos (mul_pos (mul_pos he hh) hs0) hal
    have ht3 : 0 < h * s * c * g := mul_pos (mul_pos (mul_pos hh hs0) hc) hg
    exact pos_of_mul_pos_right (by rw [hid]; linarith only [ht1, ht2, ht3]) hg.le
  have hlb_hi : 0 < lb (b / a) := by
    have hid : k * g * lb (b / a) =
        c * a * g * (k - 1) +
        (c - k * s) * (g * h * (k - 1) * (a * e + b * c) + (h * c + a * (1 - k)) * (a * e + b * g)) := by
      dsimp only [lb]
      have h1 : a * (k * b + h * e - (k * a - h * c) * (b / a)) = h * (a * e + b * c) := by
        field_simp [ha.ne']; ring
      have h2 : a * g * (e / g + b / a) = a * e + b * g := by
        field_simp [ha.ne', hg.ne']
      have h3 : b - a * (b / a) = 0 := by field_simp [ha.ne']; ring
      have h4 : k * g * lb (b / a) =
          k * g * (c - s * (k - 1)) * (a * (k * b + h * e - (k * a - h * c) * (b / a))) -
          k * (h * c + a * (1 - k)) * s * (a * g * (e / g + b / a)) -
          k * g * (a - h * s) * c * (b - a * (b / a)) := by dsimp only [lb]; ring
      rw [h4, h1, h2, h3]
      linear_combination c * a * (k - 1) * (by linarith only [hm1] : e * (a - h) + b * g - g = 0)
    have ht1 : 0 ≤ c * a * g * (k - 1) :=
      mul_nonneg (mul_nonneg (mul_pos hc ha).le hg.le) (by linarith only [hk])
    have ht2a : 0 ≤ g * h * (k - 1) * (a * e + b * c) :=
      mul_nonneg (mul_nonneg (mul_pos hg hh).le (by linarith only [hk]))
        (add_pos (mul_pos ha he) (mul_pos hb hc)).le
    have ht2b : 0 < (h * c + a * (1 - k)) * (a * e + b * g) :=
      mul_pos hal (add_pos (mul_pos ha he) (mul_pos hb hg))
    have ht2 : 0 < (c - k * s) * (g * h * (k - 1) * (a * e + b * c) + (h * c + a * (1 - k)) * (a * e + b * g)) :=
      mul_pos (by linarith only [hcks]) (by linarith only [ht2a, ht2b])
    exact pos_of_mul_pos_right (by rw [hid]; linarith only [ht1, ht2]) (mul_pos hk_pos hg).le
  have hlen : 0 < b / a - -(e / g) := by linarith only [hr_gt, hr_hi]
  have haff : (b / a - -(e / g)) * lb r =
      (r - -(e / g)) * lb (b / a) + (b / a - r) * lb (-(e / g)) := by
    dsimp only [lb]; ring
  have hlb_r : 0 < lb r :=
    pos_of_mul_pos_right (by
      rw [haff]
      exact add_pos (mul_pos (by linarith only [hr_gt]) hlb_hi)
        (mul_pos (by linarith only [hr_hi]) hlb_lo)) hlen.le
  exact lt_of_lt_of_le hlb_r (Fderiv_at_r_ge_lb hh ha hg hal hAs hsK hm1 h6F7)

/-- **`RegionPlanar.neg` unconditionally for `1 ≤ k` at `m1 = 0`.** -/
theorem neg_of_kge1 (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (he : 0 < e)
    (hk : 1 ≤ k) (hck : k ≤ c) (hal : 0 < h * c + a * (1 - k))
    (hm1 : (1 + c - k) * (1 - b) = e * (a - h))
    (hAs : h * s < a) (ht0 : 0 < t) (h6F7 : (s - 1) * e < t * (1 + c - k))
    (hν : ν ≤ 0) (hUY : s * ν + t ≤ v)
    (hYT : (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h)) :
    0 < Gmar a b h c e k ν v :=
  neg_of_F0t ha hb hh he (by linarith only [hk]) (by linarith only [hck]) hal hm1 hAs h6F7
    (F0t_pos_of_kge1 ha hb hh he hk (by linarith only [hck]) hck hal hm1 ht0)
    hν hUY hYT

/-- **`RegionPlanar.pos` unconditionally for `1 ≤ k` at `m1 = 0`.** -/
theorem pos_of_kge1 (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (he : 0 < e)
    (hk : 1 ≤ k) (hck : k ≤ c) (hal : 0 < h * c + a * (1 - k))
    (hs0 : 0 < s) (hAs : h * s < a) (hsK : k * a - h * c ≤ h * s)
    (ht0 : 0 < t) (h6F7 : (s - 1) * e < t * (1 + c - k))
    (hm1 : (1 + c - k) * (1 - b) = e * (a - h))
    (hν0 : 0 ≤ ν) (hνb : a * ν < b) (hUY : s * ν + t ≤ v)
    (hYT : (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h)) :
    0 < Fmar a b h c e k ν v := by
  set g : ℝ := 1 + c - k with hg_def
  have hg : 0 < g := by linarith only [hck]
  have hc : 0 < c := by linarith only [hk, hck]
  have hk_pos : 0 < k := by linarith only [hk]
  set E : ℝ := e * (a - h) / (g * h) with hE_def
  set vhi : ℝ := (a * ν + e * (a - h) / g) / h with hvhi_def
  set vlo : ℝ := s * ν + t with hvlo_def
  have hv_le : v ≤ vhi := by
    have : h * g * v ≤ h * g * vhi := by
      have hid : h * g * vhi = g * a * ν + e * (a - h) := by
        dsimp only [vhi]; field_simp [hh.ne', hg.ne']
      linarith only [hYT, hid]
    exact le_of_mul_le_mul_left this (mul_pos hh hg)
  have hF_hi : 0 < Fmar a b h c e k ν vhi := by
    have hlo : -(e / g) < ν := lt_of_lt_of_le (neg_neg_of_pos (div_pos he hg)) hν0
    have hid : a * (k * b + h * e - (k * a - h * c) * ν) =
        h * (a * e + b * c) + (k * a - h * c) * (b - a * ν) := by ring
    have hHν : 0 < k * b + h * e - (k * a - h * c) * ν := by
      have hM : 0 < a * e + b * c := add_pos (mul_pos ha he) (mul_pos hb hc)
      rcases le_or_gt 0 (k * a - h * c) with hK | hK
      · exact pos_of_mul_pos_right (by
          rw [hid]
          exact add_pos_of_pos_of_nonneg (mul_pos hh hM)
            (mul_nonneg hK (by linarith only [hνb]))) ha.le
      · have : 0 < k * b + h * e := add_pos (mul_pos hk_pos hb) (mul_pos hh he)
        nlinarith [this, hν0, hK]
    rw [hvhi_def, F_upper_id hh.ne' hg.ne' hm1]
    exact mul_pos (mul_pos (div_pos (mul_pos ha hal) hh) hHν) (by linarith only [hlo])
  set r : ℝ := (t - E) / (a / h - s) with hr_def
  have hA_s : 0 < a / h - s := by
    have : h * (a / h - s) = a - h * s := by field_simp [hh.ne']
    exact pos_of_mul_pos_right (by linarith only [this, hAs]) hh.le
  have hr_le : r ≤ ν := by
    rw [hr_def, div_le_iff₀ hA_s]
    have h1 : g * h * (s * ν + t) ≤ g * a * ν + e * (a - h) := by
      linarith only [mul_le_mul_of_nonneg_left hUY (mul_pos hg hh).le, hYT]
    have h2 : g * h * (t - E - ν * (a / h - s)) = g * h * (s * ν + t) - (g * a * ν + e * (a - h)) := by
      dsimp only [E]; field_simp [hh.ne', hg.ne']; ring
    linarith [nonpos_of_mul_nonpos_right (by rw [h2]; linarith only [h1]) (mul_pos hg hh)]
  have hν_lt_ba : ν < b / a := (lt_div_iff₀ ha).2 (by linarith only [hνb])
  have hr_hi : r < b / a := lt_of_le_of_lt hr_le hν_lt_ba
  set lo : ℝ := max 0 r with hlo_def
  have hlo_le : lo ≤ ν := max_le hν0 hr_le
  have hlo_lt_ba : lo < b / a := lt_of_le_of_lt hlo_le hν_lt_ba
  have hF_lo_pt : 0 < Fmar a b h c e k lo (s * lo + t) := by
    rcases le_or_gt r 0 with hr0 | hr0
    · have hlo0 : lo = 0 := max_eq_left hr0
      rw [hlo0]; simp only [mul_zero, zero_add]
      rcases hr0.lt_or_eq with hrlt | hreq
      · have htE : t * g * h < e * (a - h) := by
          have h1 : t - E < 0 := by have := (div_lt_iff₀ hA_s).1 hrlt; linarith only [this]
          have h2 : g * h * (t - E) = t * g * h - e * (a - h) := by
            dsimp only [E]; field_simp [hh.ne', hg.ne']
          linarith only [h2, mul_neg_of_pos_of_neg (mul_pos hg hh) h1]
        exact F0t_pos_of_kge1 ha hb hh he hk hg hck hal hm1 ht0 htE
      · have htE : t = E := by
          have := (div_eq_zero_iff.1 hreq).resolve_right hA_s.ne'; linarith only [this]
        have : t = (a * 0 + e * (a - h) / g) / h := by
          rw [htE]; dsimp only [E]; simp only [mul_zero, zero_add]; field_simp [hh.ne', hg.ne']
        rw [this, F_upper_id hh.ne' hg.ne' hm1]
        have hH : 0 < k * b + h * e := add_pos (mul_pos hk_pos hb) (mul_pos hh he)
        simp only [mul_zero, sub_zero, add_zero]
        exact mul_pos (mul_pos (div_pos (mul_pos ha hal) hh) hH) (div_pos he hg)
    · have hlor : lo = r := max_eq_right hr0.le
      rw [hlor]
      have hvr : s * r + t = (a * r + e * (a - h) / g) / h := by
        have hr_mul : r * (a - h * s) = h * (t - E) := by
          have : r * (a / h - s) = t - E := div_mul_cancel₀ _ hA_s.ne'
          calc r * (a - h * s) = h * (r * (a / h - s)) := by field_simp [hh.ne']
            _ = h * (t - E) := by rw [this]
        apply mul_left_cancel₀ (mul_pos (mul_pos hh hg) (by linarith only [hAs] : 0 < a - h * s)).ne'
        have hE_mul : g * h * E = e * (a - h) := by
          have hg_ne : g ≠ 0 := hg.ne'
          dsimp only [E]; field_simp [hh.ne', hg_ne]
        have hL : h * g * (a - h * s) * (s * r + t) =
            g * h * s * (r * (a - h * s)) + g * h * t * (a - h * s) := by ring
        have hR : h * g * (a - h * s) * ((a * r + e * (a - h) / g) / h) =
            g * a * (r * (a - h * s)) + e * (a - h) * (a - h * s) := by field_simp [hh.ne', hg.ne']
        rw [hL, hR, hr_mul]
        linear_combination (a - h * s) * hE_mul
      rw [hvr, F_upper_id hh.ne' hg.ne' hm1]
      have hrb : a * r < b := by linarith only [(lt_div_iff₀ ha).1 hr_hi]
      have hid : a * (k * b + h * e - (k * a - h * c) * r) =
          h * (a * e + b * c) + (k * a - h * c) * (b - a * r) := by ring
      have hHr : 0 < k * b + h * e - (k * a - h * c) * r := by
        have hM : 0 < a * e + b * c := add_pos (mul_pos ha he) (mul_pos hb hc)
        rcases le_or_gt 0 (k * a - h * c) with hK | hK
        · exact pos_of_mul_pos_right (by
            rw [hid]
            exact add_pos_of_pos_of_nonneg (mul_pos hh hM)
              (mul_nonneg hK (by linarith only [hrb]))) ha.le
        · have : 0 < k * b + h * e := add_pos (mul_pos hk_pos hb) (mul_pos hh he)
          nlinarith [this, hr0, hK]
      exact mul_pos (mul_pos (div_pos (mul_pos ha hal) hh) hHr) (by linarith only [hr0, div_pos he hg])
  have hF_lo : 0 < Fmar a b h c e k ν vlo := by
    rcases le_or_gt c (k * s) with hconc | hconv
    · -- Concave case: positive at both endpoints `lo` and `b/a`
      have hF_ba : 0 < Fmar a b h c e k (b / a) (s * (b / a) + t) := by
        set vba_hi : ℝ := (a * (b / a) + e * (a - h) / g) / h
        have hvba_le : s * (b / a) + t ≤ vba_hi := by
          have hr_mul : r * (a - h * s) = h * (t - E) := by
            have : r * (a / h - s) = t - E := div_mul_cancel₀ _ hA_s.ne'
            calc r * (a - h * s) = h * (r * (a / h - s)) := by field_simp [hh.ne']
              _ = h * (t - E) := by rw [this]
          have hE_mul : g * h * E = e * (a - h) := by
            have hg_ne : g ≠ 0 := hg.ne'
            dsimp only [E]; field_simp [hh.ne', hg_ne]
          have hdiff : h * g * (a - h * s) * (vba_hi - (s * (b / a) + t)) =
              g * (a - h * s) ^ 2 * (b / a - r) := by
            have hL : h * g * (a - h * s) * vba_hi =
                g * a * (b / a) * (a - h * s) + e * (a - h) * (a - h * s) := by
              have hg_ne : g ≠ 0 := hg.ne'
              dsimp only [vba_hi]; field_simp [hh.ne', hg_ne]
            have hR : h * g * (a - h * s) * (s * (b / a) + t) =
                g * h * s * (b / a) * (a - h * s) + g * h * t * (a - h * s) := by ring
            rw [mul_sub, hL, hR]
            linear_combination g * (a - h * s) * hr_mul - (a - h * s) * hE_mul
          have hrhs : 0 < g * (a - h * s) ^ 2 * (b / a - r) :=
            mul_pos (mul_pos hg (sq_pos_of_pos (by linarith only [hAs]))) (by linarith only [hr_hi])
          have hpos : 0 < vba_hi - (s * (b / a) + t) :=
            pos_of_mul_pos_right (by rw [hdiff]; exact hrhs)
              (mul_pos (mul_pos hh hg) (by linarith only [hAs])).le
          linarith only [hpos]
        have hF_ba_hi : 0 < Fmar a b h c e k (b / a) vba_hi := by
          rw [show vba_hi = (a * (b / a) + e * (a - h) / g) / h from rfl,
              F_upper_id hh.ne' hg.ne' hm1]
          have hHba : 0 < k * b + h * e - (k * a - h * c) * (b / a) := by
            have hid : a * (k * b + h * e - (k * a - h * c) * (b / a)) = h * (a * e + b * c) := by
              field_simp [ha.ne']; ring
            exact pos_of_mul_pos_right (by rw [hid]; exact mul_pos hh (add_pos (mul_pos ha he) (mul_pos hb hc))) ha.le
          exact mul_pos (mul_pos (div_pos (mul_pos ha hal) hh) hHba)
            (add_pos (div_pos he hg) (div_pos hb ha))
        have hdiff : Fmar a b h c e k (b / a) (s * (b / a) + t) - Fmar a b h c e k (b / a) vba_hi =
            h * (a * e + b * c) * (k - 1) * (vba_hi - (s * (b / a) + t)) := by
          unfold Fmar; field_simp [ha.ne']; ring
        have hnn : 0 ≤ h * (a * e + b * c) * (k - 1) * (vba_hi - (s * (b / a) + t)) :=
          mul_nonneg (mul_nonneg (mul_pos hh (add_pos (mul_pos ha he) (mul_pos hb hc))).le
            (by linarith only [hk])) (by linarith only [hvba_le])
        linarith only [hF_ba_hi, hdiff, hnn]
      have hlen : 0 < b / a - lo := by linarith only [hlo_lt_ba]
      have hid : (b / a - lo) * Fmar a b h c e k ν (s * ν + t) =
          (b / a - ν) * Fmar a b h c e k lo (s * lo + t) +
          (ν - lo) * Fmar a b h c e k (b / a) (s * (b / a) + t) +
          (b / a - lo) * (a * (h * c + a * (1 - k)) * (k * s - c) * ((ν - lo) * (b / a - ν))) := by
        unfold Fmar; ring
      have hq : 0 ≤ (b / a - lo) * (a * (h * c + a * (1 - k)) * (k * s - c) * ((ν - lo) * (b / a - ν))) :=
        mul_nonneg hlen.le (mul_nonneg (mul_nonneg (mul_pos ha hal).le (by linarith only [hconc]))
          (mul_nonneg (by linarith only [hlo_le]) (by linarith only [hν_lt_ba])))
      have hend : 0 < (b / a - ν) * Fmar a b h c e k lo (s * lo + t) +
          (ν - lo) * Fmar a b h c e k (b / a) (s * (b / a) + t) :=
        add_pos_of_pos_of_nonneg (mul_pos (by linarith only [hν_lt_ba]) hF_lo_pt)
          (mul_nonneg (by linarith only [hlo_le]) hF_ba.le)
      exact pos_of_mul_pos_right (by rw [hid]; linarith only [hend, hq]) hlen.le
    · -- Convex case: F'(r) > 0 and C2 > 0 => F'(lo) > 0 => F(ν) ≥ F(lo) > 0
      have hFr_pos : 0 < Fderiv a b h c e k s t r :=
        Fderiv_at_r_pos_of_kge1 ha hb hh he hk hck hal hs0 hAs hsK hconv hm1 h6F7 hr_hi
      have hFlo_d : 0 < Fderiv a b h c e k s t lo := by
        have hid : Fderiv a b h c e k s t lo = Fderiv a b h c e k s t r +
            2 * a * (h * c + a * (1 - k)) * (c - k * s) * (lo - r) := by
          unfold Fderiv; ring
        have hnn : 0 ≤ 2 * a * (h * c + a * (1 - k)) * (c - k * s) * (lo - r) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [ha]) hal.le)
            (by linarith only [hconv])) (by linarith only [le_max_right 0 r])
        linarith only [hFr_pos, hid, hnn]
      have htay := F_lower_taylor (a := a) (b := b) (h := h) (c := c) (e := e) (k := k)
        (s := s) (t := t) lo ν
      have ht1 : 0 ≤ Fderiv a b h c e k s t lo * (ν - lo) :=
        mul_nonneg hFlo_d.le (by linarith only [hlo_le])
      have ht2 : 0 ≤ a * (h * c + a * (1 - k)) * (c - k * s) * (ν - lo) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_pos ha hal).le (by linarith only [hconv])) (sq_nonneg _)
      linarith only [htay, hF_lo_pt, ht1, ht2]
  -- Affine interpolation in v between vlo and vhi
  rcases (hUY.trans hv_le).lt_or_eq with hlt | heq
  · have haff : (vhi - vlo) * Fmar a b h c e k ν v =
        (v - vlo) * Fmar a b h c e k ν vhi + (vhi - v) * Fmar a b h c e k ν vlo := by
      unfold Fmar; ring
    have hpos : 0 < (v - vlo) * Fmar a b h c e k ν vhi + (vhi - v) * Fmar a b h c e k ν vlo := by
      rcases hUY.lt_or_eq with h1 | h1
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [h1]) hF_hi)
          (mul_nonneg (by linarith only [hv_le]) hF_lo.le)
      · rw [← h1]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith only [hUY]) hF_hi.le)
          (mul_pos (by linarith only [hlt]) hF_lo)
    exact pos_of_mul_pos_right (by rw [haff]; exact hpos) (by linarith only [hlt])
  · have : v = vhi := le_antisymm hv_le (by linarith only [hUY, heq])
    rw [this]; exact hF_hi

/-- **`HT480f`: at `m1 = 0`, `FarFails` implies `h < K = k * a - h * c` strictly**
    for `1 ≤ k`, **without** assuming `h4` (`h * (1 + c) ≤ k * a`). -/
theorem hK_of_m1_eq_zero_kge1 (hh : 0 < h) (he : 0 < e) (hk : 1 ≤ k) (hhk : h < k)
    (hg : 0 < 1 + c - k) (hm1 : (1 + c - k) * (1 - b) = e * (a - h))
    (hfar : ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) ≤
      (a - h) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c))) :
    h < k * a - h * c := by
  by_contra hle
  push Not at hle
  set g : ℝ := 1 + c - k
  have hk_pos : 0 < k := by linarith only [hk]
  have h1 : g * (k * b + h * e) + e * (k * a - h * c) = k * g + e * h := by
    have hb_eq : g * b = g - e * (a - h) := by linarith only [hm1]
    calc g * (k * b + h * e) + e * (k * a - h * c)
        = k * (g * b) + g * h * e + e * (k * a - h * c) := by ring
      _ = k * (g - e * (a - h)) + g * h * e + e * (k * a - h * c) := by rw [hb_eq]
      _ = k * g + e * h := by dsimp only [g]; ring
  have h2 : g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c) = h * (g + e) := by
    calc g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)
        = g * h * (1 + e) - k * (g * (1 - b)) + e * (k * a - h * c) := by ring
      _ = g * h * (1 + e) - k * (e * (a - h)) + e * (k * a - h * c) := by rw [hm1]
      _ = h * (g + e) := by dsimp only [g]; ring
  rw [h1, h2] at hfar
  have hkah : k * (a - h) ≤ h * g := by dsimp only [g]; linarith only [hle]
  have hkal : h * g ≤ k * (h * c + a * (1 - k)) := by
    have hid : k * (h * c + a * (1 - k)) = h * g + (k - 1) * (h - (k * a - h * c)) := by
      dsimp only [g]; ring
    linarith only [hid, mul_nonneg (by linarith only [hk] : 0 ≤ k - 1) (by linarith only [hle] : 0 ≤ h - (k * a - h * c))]
  have hpos_kg : 0 < k * g + e * h := add_pos (mul_pos hk_pos hg) (mul_pos he hh)
  have hstrict : h * (g + e) < k * g + e * h := by
    have : (k * g + e * h) - h * (g + e) = (k - h) * g := by ring
    linarith only [this, mul_pos (by linarith only [hhk] : 0 < k - h) hg]
  have i1 : (k * g + e * h) * (h * g) ≤ (k * g + e * h) * (k * (h * c + a * (1 - k))) :=
    mul_le_mul_of_nonneg_left hkal hpos_kg.le
  have i2 : h * (g + e) * (k * (a - h)) ≤ h * (g + e) * (h * g) :=
    mul_le_mul_of_nonneg_left hkah (mul_pos hh (add_pos hg he)).le
  have i3 : h * (g + e) * (h * g) < (k * g + e * h) * (h * g) :=
    mul_lt_mul_of_pos_right hstrict (mul_pos hh hg)
  have hfar_k : (k * g + e * h) * (k * (h * c + a * (1 - k))) ≤ h * (g + e) * (k * (a - h)) := by
    have := mul_le_mul_of_nonneg_left hfar hk_pos.le
    linarith only [this]
  linarith only [i1, i2, i3, hfar_k]

/-- **`HT480f` (bonus): at `m1 = 0`, `FarFails` also implies `h < K` strictly for `k < 1`**,
    without assuming `h4`. -/
theorem hK_of_m1_eq_zero_klt1 (hh : 0 < h) (he : 0 < e) (hhk : h < k)
    (hg : 0 < 1 + c - k) (hal : 0 < h * c + a * (1 - k))
    (hm1 : (1 + c - k) * (1 - b) = e * (a - h))
    (hfar : h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))) ≤
      k * (a - h) * ((h * c + a * (1 - k)) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)))) :
    h < k * a - h * c := by
  set g : ℝ := 1 + c - k
  have h1 : g * (k * b + h * e) + e * (k * a - h * c) = k * g + e * h := by
    have hb_eq : g * b = g - e * (a - h) := by linarith only [hm1]
    calc g * (k * b + h * e) + e * (k * a - h * c)
        = k * (g * b) + g * h * e + e * (k * a - h * c) := by ring
      _ = k * (g - e * (a - h)) + g * h * e + e * (k * a - h * c) := by rw [hb_eq]
      _ = k * g + e * h := by dsimp only [g]; ring
  have h2 : g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c) = h * (g + e) := by
    calc g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)
        = g * h * (1 + e) - k * (g * (1 - b)) + e * (k * a - h * c) := by ring
      _ = g * h * (1 + e) - k * (e * (a - h)) + e * (k * a - h * c) := by rw [hm1]
      _ = h * (g + e) := by dsimp only [g]; ring
  rw [h1, h2] at hfar
  have hcancel : h * g * (k * g + e * h) ≤ k * (a - h) * (h * (g + e)) :=
    le_of_mul_le_mul_right (by linarith only [hfar]) hal
  have hdiff : h * g ^ 2 * (k - h) ≤ h * (g + e) * (k * a - h * c - h) := by
    have hid : h * (g + e) * (k * a - h * c - h) - h * g ^ 2 * (k - h) =
        k * (a - h) * (h * (g + e)) - h * g * (k * g + e * h) := by dsimp only [g]; ring
    linarith only [hid, hcancel]
  have hpos : 0 < h * g ^ 2 * (k - h) :=
    mul_pos (mul_pos hh (sq_pos_of_pos hg)) (by linarith only [hhk])
  have hpos2 : 0 < h * (g + e) * (k * a - h * c - h) := lt_of_lt_of_le hpos hdiff
  linarith [pos_of_mul_pos_right hpos2 (mul_pos hh (add_pos hg he)).le]

end lemmas

end Minimality.H29.TieM1
