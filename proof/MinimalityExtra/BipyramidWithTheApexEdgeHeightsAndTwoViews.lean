module

public import MinimalityExtra
public import MinimalityExtra.RowsOfABipyramidOutline
public import MinimalityExtra.ApexEdgeHeights

/-!
# A bipyramid over a pentagon: the heights along an apex edge and two views

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`.

Proof of `BipyramidWithTheApexEdgeHeightsAndTwoViewsIsLocallyRupert`. `scalars` derives the inequalities of that theorem from a set of inequalities in the letters of the faces.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace ApexEdgeHeightsAndTwoViews

/-- The inequalities of the theorem, from inequalities in the letters of the faces. Put `r = m / b`, `q = (1 - J - k) / c`. -/
theorem scalars {a b m i d f J c k H s0 s1 : ℝ} (b0 : 0 < b) (i0 : 0 < i) (d0 : 0 < d) (c0 : 0 < c) (k0 : 0 < k) (iJ : i < J)
    (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k)
    (s01 : s1 < s0) (s11 : s1 < 1) (R1 : 1 - J < c * s1 + k) (mb : b * s1 < m) (di : d < i * b)
    (A4 : b * (J + c + k - 1) < c * (a - 1 + b - m)) (A2 : 1 - c - k + J * (m - b) < 0) (km : J * m < k) (Jk : J + k < 1)
    (b1 : b < 1) (mle : m ≤ b) (Hs : H ≤ s0) (fd : 1 + d ≤ i + f) (bf : f * (a - 1) ≤ (1 - i) * m)
    (short : b ^ 2 * s1 * (1 - i) ≤ d * (m - b * s1)) (tie : 1 ≤ c + k ∨ m = b * s0) :
    1 < a ∧ b * s0 < H ∧ 1 - c - k < b * J ∧ m < a - 1 + b ∧ 1 - f < i * (a - m) ∧ i * b - d < b * (1 - f) ∧ b * (1 - f) < d := by
  have J0 : 0 < J := i0.trans iJ
  have j0 : 0 < 1 - i := by linarith
  obtain ⟨r, hr⟩ : ∃ r, b * r = m := ⟨m / b, mul_div_cancel₀ _ b0.ne'⟩
  obtain ⟨h, hh⟩ : ∃ h, b * h = d := ⟨d / b, mul_div_cancel₀ _ b0.ne'⟩
  obtain ⟨q, hq⟩ : ∃ q, c * q = 1 - J - k := ⟨_, mul_div_cancel₀ _ c0.ne'⟩
  obtain ⟨t, ht⟩ : ∃ t, c * t = J := ⟨_, mul_div_cancel₀ _ c0.ne'⟩
  obtain ⟨z, hz⟩ : ∃ z, c * z = k := ⟨_, mul_div_cancel₀ _ c0.ne'⟩
  have q0 : 0 < q := pos_of_mul_pos_right (by linarith : 0 < c * q) c0.le
  have z0 : 0 < z := pos_of_mul_pos_right (by linarith : 0 < c * z) c0.le
  have t0 : 0 < t := pos_of_mul_pos_right (by linarith : 0 < c * t) c0.le
  have qs : q < s1 := lt_of_mul_lt_mul_left (by linarith) c0.le
  have sr : s1 < r := lt_of_mul_lt_mul_left (by linarith) b0.le
  have s00 : 0 < s0 := by linarith
  have rq : 0 < r - q := by linarith
  have rs : 0 < r - s1 := by linarith
  have r0 : 0 < r := by linarith
  have r1 : r ≤ 1 := le_of_mul_le_mul_left (by linarith) b0
  have hi : h < i := lt_of_mul_lt_mul_left (by linarith) b0.le
  have h0 : 0 < h := pos_of_mul_pos_right (by linarith : 0 < b * h) b0.le
  have β : b * (r - q) < a - 1 := by
    have e : c * (b * (r - q)) = c * m - b * (1 - J - k) := by rw [← hr, ← hq]; ring
    refine lt_of_mul_lt_mul_left ?_ c0.le
    rw [e]; linear_combination A4
  have β0 : 0 < a - 1 := (mul_pos b0 rq).trans β
  have jf : 1 - i < f := by linarith
  have f0 : 0 < f := j0.trans jf
  have βm : a - 1 < m := by
    have h1 := mul_lt_mul_of_pos_left jf (show 0 < m by rw [← hr]; exact mul_pos b0 r0)
    exact lt_of_mul_lt_mul_left (by linear_combination bf + h1 : f * (a - 1) < f * m) f0.le
  have fr : f * (r - q) < (1 - i) * r := by
    have h1 := mul_lt_mul_of_pos_left β f0
    refine lt_of_mul_lt_mul_left ?_ b0.le
    rw [← hr] at bf
    linear_combination h1 + bf
  have sh : (1 - i) * s1 ≤ h * (r - s1) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos b0 b0)
    have e : b * b * (h * (r - s1)) = d * (m - b * s1) := by rw [← hh, ← hr]; ring
    rw [e]; linear_combination short
  have jq : (r - q) * (f - (1 - i)) < (1 - i) * q := by linear_combination fr
  have fj : f - (1 - i) < h := by
    have h1 := mul_lt_mul_of_pos_right jq rs
    have h2 : q * (r - s1) ≤ s1 * (r - q) := by linarith [mul_nonneg r0.le (sub_nonneg.2 qs.le)]
    have h3 := mul_le_mul_of_nonneg_left h2 j0.le
    have h4 := mul_le_mul_of_nonneg_right sh rq.le
    have h5 : (f - (1 - i)) * ((r - q) * (r - s1)) < h * ((r - q) * (r - s1)) := by linear_combination h1 + h3 + h4
    exact lt_of_mul_lt_mul_right h5 (mul_pos rq rs).le
  have f1 : 0 < 1 - f := by linarith
  have H0 : 0 < H := by
    have h1 := mul_pos d0 s00
    exact pos_of_mul_pos_right (by linarith : 0 < i * H) i0.le
  have s0le : s0 ≤ 1 := by
    rcases tie with ck | tie
    · refine le_of_mul_le_mul_left (?_ : c * s0 ≤ c * 1) c0
      linarith [mul_pos J0 H0]
    · have : s0 = r := mul_left_cancel₀ b0.ne' (tie ▸ hr.symm)
      exact this ▸ r1
  have bs1' : b * s0 < 1 := lt_of_le_of_lt (mul_le_of_le_one_right b0.le s0le) b1
  have v1 : i * b - d < b * (1 - f) := by
    have h1 := mul_lt_mul_of_pos_left fj b0
    linear_combination h1 + hh
  have Hb : b * s0 < H := by
    have h1 := mul_le_mul_of_nonneg_left bs1'.le (sub_pos.2 di).le
    have e : i * (H - b * s0) = (1 - f) - (i * b - d) * s0 := by linear_combination e2
    have h2 : (i * b - d) * s0 < 1 - f := by
      have h3 := mul_lt_mul_of_pos_left bs1' (show 0 < i - h by linarith)
      have h4 : (i * b - d) * s0 = (i - h) * (b * s0) := by rw [← hh]; ring
      linarith
    have h5 : 0 < i * (H - b * s0) := by rw [e]; linarith
    exact sub_pos.1 (pos_of_mul_pos_right h5 i0.le)
  have H1 : H < 1 := by
    have h1 := mul_lt_mul_of_pos_left (qs.trans s01) c0
    exact lt_of_mul_lt_mul_left (by linarith : J * H < J * 1) J0.le
  have key : H * (r - q) ≤ (r + z) * (1 - H) := by
    rcases tie with ck | tie
    · have qt : q + t ≤ 1 := le_of_mul_le_mul_left (by linarith : c * (q + t) ≤ c * 1) c0
      have tH : t * H + s0 = q + t := mul_left_cancel₀ c0.ne' (by linear_combination e1 + (H - 1) * ht - hq)
      have H2 : H * (2 - q) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left (show t ≤ 1 - q by linarith) (sub_pos.2 H1).le
        linear_combination h1 + tH + Hs
      have h1 : H * (2 * r - q) ≤ r := by
        refine le_of_mul_le_mul_right ?_ (show 0 < 2 - q by linarith)
        have h2 := mul_le_mul_of_nonneg_right H2 (show 0 ≤ 2 * r - q by linarith)
        have h3 := mul_le_mul_of_nonneg_left r1 q0.le
        linear_combination h2 + h3
      have h4 := mul_le_mul_of_nonneg_right H1.le z0.le
      linear_combination h1 + h4
    · have e : s0 = r := mul_left_cancel₀ b0.ne' (tie ▸ hr.symm)
      have tH : t * (1 - H) = r - q := mul_left_cancel₀ c0.ne' (by linear_combination (1 - H) * ht + hq - e1 + c * e)
      have tH' : t * H ≤ r + z := by
        rcases le_or_gt r (1 / 2) with r2 | r2
        · have h1 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - H by linarith) t0.le
          have h2 := mul_le_mul_of_nonneg_left (show H ≤ r by linarith) t0.le
          have h3 := mul_le_mul_of_nonneg_right (show t ≤ 2 * (r - q) by linarith) r0.le
          have h4 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ 2 * (r - q) by linarith)
          linarith
        · have I : t - (1 - q) < t * (b * (1 - r)) := by
            refine lt_of_mul_lt_mul_left ?_ c0.le
            have e3 : c * (t - (1 - q)) = 1 - c - k := by linear_combination ht + hq
            have e4 : c * (t * (b * (1 - r))) = J * (b - m) := by rw [← ht, ← hr]; ring
            rw [e3, e4]; linarith
          have h1 := mul_le_mul_of_nonneg_left (show b * (1 - r) ≤ b * r from mul_le_mul_of_nonneg_left (by linarith) b0.le) t0.le
          have h2 : t * (b * r) < z := by
            refine lt_of_mul_lt_mul_left ?_ c0.le
            have e3 : c * (t * (b * r)) = J * m := by rw [← ht, ← hr]; ring
            rw [e3, hz]; exact km
          linarith
      have h1 := mul_le_mul_of_nonneg_left tH' (sub_pos.2 H1).le
      linear_combination h1 - H * tH
  have hiH : i * H < h := by
    have h1 : (1 - i) * (s1 - q) = (q + z) * (f - (1 - i) - d * s1) := by
      refine mul_left_cancel₀ c0.ne' ?_
      have e3 : c * (q + z) = 1 - J := by linear_combination hq + hz
      linear_combination es - (1 - i) * hq - (f - (1 - i) - d * s1) * e3
    have h2 : i * (1 - H) ≤ f - (1 - i) - d * s1 := by
      have := mul_le_mul_of_nonneg_left s01.le d0.le
      linarith
    have h3 : i * (1 - H) ≤ f - (1 - i) := by
      have := mul_pos d0 s00
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ q + z by linarith)
    have h5 := mul_le_mul_of_nonneg_left h3 rq.le
    have h6 := mul_le_mul_of_nonneg_left key i0.le
    have h7 := mul_le_mul_of_nonneg_left (show r - s1 ≤ r - q by linarith) (mul_pos i0 H0).le
    exact lt_of_mul_lt_mul_right (by linarith : i * H * (r - s1) < h * (r - s1)) rs.le
  have dh : b * (1 - f) < d := by
    have h1 := mul_lt_mul_of_pos_left hiH b0
    have h2 := mul_pos d0 s00
    have h3 : 1 - f < i * H := by linarith
    have h4 := mul_lt_mul_of_pos_left h3 b0
    linarith
  have v0 : 1 - f < i * (a - m) := by
    have h1 := mul_nonneg (sub_pos.2 H1).le (sub_pos.2 bs1').le
    have h2 := mul_le_mul_of_nonneg_left (show b * s0 ≤ 1 - H + b * H * s0 by linear_combination h1) i0.le
    have h3 : b * i * H * s0 < d * s0 := by
      have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hiH b0) s00
      rw [hh] at this; linear_combination this
    have h4 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (qs.trans s01) b0) i0
    have h5 : m - (a - 1) < b * q := by linear_combination β - hr
    have h6 := mul_lt_mul_of_pos_left h5 i0
    linarith
  have mlt : m < a - 1 + b := by
    have h1 := mul_lt_mul_of_pos_left (qs.trans s11) b0
    linear_combination β + h1 - hr
  have Ib : 1 - c - k < b * J := by
    have := mul_nonneg J0.le (show 0 ≤ m by rw [← hr]; exact mul_nonneg b0.le r0.le)
    linarith
  exact ⟨by linarith, Hb, Ib, mlt, v0, v1, dh⟩

/-- The hypotheses of `scalars` are consistent. -/
example : ∃ a b m i d f J c k H s0 s1 : ℝ, 0 < b ∧ 0 < i ∧ 0 < d ∧ 0 < c ∧ 0 < k ∧ i < J ∧ J < 1 ∧ J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧ s1 < s0 ∧ s1 < 1 ∧ 1 - J < c * s1 + k ∧ b * s1 < m ∧ d < i * b ∧
    b * (J + c + k - 1) < c * (a - 1 + b - m) ∧ 1 - c - k + J * (m - b) < 0 ∧ J * m < k ∧ J + k < 1 ∧ b < 1 ∧ m ≤ b ∧ H ≤ s0 ∧ 1 + d ≤ i + f ∧
    f * (a - 1) ≤ (1 - i) * m ∧ b ^ 2 * s1 * (1 - i) ≤ d * (m - b * s1) ∧ (1 ≤ c + k ∨ m = b * s0) := by
  refine ⟨285 / 233, 72 / 257, 72 / 257, 63 / 211, 23 / 275, 103 / 117, 93 / 143, 9 / 11, 43 / 236, 108550849 / 194963848, 12704801725 / 22810770216, 412426619 / 1381856346, by norm_num⟩

end ApexEdgeHeightsAndTwoViews

namespace ApexEdgeHeightsAndTwoViews

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view small view_pos view_neg ne_zero_of_pos)
open SweepThroughAFace (ValuesAnyG)
open BipyramidOutlineRows (form row_lim back faces)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N : ℝ}

/-- The view `p - b e`, a limit of views with the outline `0 6 3 4`: the direction from `6` to `3` rises. -/
theorem rows_apex (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (s10 : 0 < s1) (R1 : 1 < R) (b1 : b < 1) (ma : m < a) (bs : b * s0 < H) (Ib : 1 - c - k < b * J) :
    0 ≤ ⟪view x 1 (-b) 0, view x 0 0 (-1)⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have G1 := Vs.G1
  have s00 : 0 < s0 := s10.trans Vs.ss
  have s01 := Vs.s01
  have ss := Vs.ss
  have bs1 : b * s1 < 1 := by
    have := mul_lt_mul_of_pos_left (ss.trans s01) b0
    linarith
  have Ib' : (1 - c - k) / J < b := by rwa [div_lt_iff₀ J0]
  have key := row_lim (r := ![0, 6, 3, 4]) (by decide) hL ![![J, c, k], ![0, 0, 1], ![0, 0, 0], ![0, 1, 0]] (fun j => ?_)
    (u0 := fun _ => 1) (u1 := fun ε => -b - ε) (u2 := fun ε => -ε) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form]) (z0 := 0) (z1 := 0) (z2 := -1) (fun j => ?_)
  · simpa using key
  · fin_cases j <;> simp [view, W.hA]
  · have eb : (-b) / b = -1 := by rw [neg_div, div_self b0.ne']
    have p0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < R * 1 + s1 * (-b - ε) + -ε := small (by fun_prop) (by simp; linarith)
    have p1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 + (m * G + 1 - a) / b * (-b - ε) + G * -ε := small (by fun_prop) (by
      have e : (m * G + 1 - a) / b * (-b) = -(m * G + 1 - a) := by field_simp
      simp only [sub_zero, neg_zero, mul_zero, add_zero, e]
      have := mul_lt_mul_of_pos_left G1 m0
      linarith)
    have p4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 + (-b - ε) + (1 - J - c) / k * -ε := small (by fun_prop) (by simp; linarith)
    have p5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * 1 + s0 * (-b - ε) + -ε := small (by fun_prop) (by simp; linarith)
    have p6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * 1 + (N + m - a) / b * (-b - ε) + -ε := small (by fun_prop) (by
      have e : (N + m - a) / b * (-b) = -(N + m - a) := by field_simp
      simp only [sub_zero, neg_zero, add_zero, mul_one, e]
      linarith)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -((1 - c - k) / J * 1 + (-b - ε) + -ε) := small (by fun_prop) (by simp; linarith)
    filter_upwards [p0, p1, p4, p5, p6, p9, self_mem_nhdsWithin] with ε q0 q1 q4 q5 q6 q9 (ε0 : 0 < ε)
    have v2 : 0 < -(m / b) * (-b - ε) - -ε := by
      have := mul_pos (div_pos m0 b0) (show 0 < b + ε by linarith)
      linarith
    have v7 : 0 < -1 - (-b - ε) / b := by
      have e : -1 - (-b - ε) / b = ε / b := by field_simp; ring
      rw [e]; exact div_pos ε0 b0
    have v8 : -(1 : ℝ) < 0 := by norm_num
    have P0 := view_pos Vs.u0 (vp := 1) (ve := -b - ε) (vg := -ε) q0
    refine outline_of W (ne_zero_of_pos P0) _ ![5, 7, 3, 4] ![9, 8, 8, 9] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.v0 q5, view_pos Vs.v2 v7, view_pos Vs.u3 (by linarith), view_pos Vs.u4 q4]
    · fin_cases j
      exacts [view_neg Vs.v4 (by linarith), view_neg Vs.v3 v8, view_neg Vs.v3 v8, view_neg Vs.v4 (by linarith)]
  · fin_cases j <;> simp [form] <;> linarith

/-- The view `e`, a limit of views with the outline `1 2 5 4 6`: the direction `(x 1 - x 6) + ρ (x 6 - x 2)` turns no corner the other way. -/
theorem rows_base (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (s10 : 0 < s1) (R1 : 1 < R) (G0 : 0 < G) (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (uu : 0 ≤ m * G + 1 - a) (vv : (N + m - a) / b < 0)
    (M0 : m < a - 1 + b) (D0 : 1 + d ≤ i + f) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (ρl : (a - 1 + b - m) * (1 - f - ρ) ≤ m * (i + f - d - 1)) :
    0 ≤ ⟪view x 0 1 0, view x (i - ρ / a) (-(d - b * ρ / a)) (-(1 - f - ρ + m * ρ / a))⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have G1 := Vs.G1
  have s00 : 0 < s0 := s10.trans Vs.ss
  have key := row_lim (r := ![1, 2, 5, 4, 6]) (by decide) hL ![![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun ε => ε) (u1 := fun _ => 1) (u2 := fun ε => ε) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 2
    (by simp [form]) (z0 := i - ρ / a) (z1 := -(d - b * ρ / a)) (z2 := -(1 - f - ρ + m * ρ / a)) (fun j => ?_)
  · simpa using key
  · fin_cases j
    · simp [view, W.hB, sub_eq_add_neg]; abel
    · exact back W
    · simp [view]
    · simp [view]
    · simp [view]
  · have u0' : 0 ≤ (m * G + 1 - a) / b := div_nonneg uu b0.le
    have p4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε + 1 + (1 - J - c) / k * ε := small (by fun_prop) (by simp)
    have p5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * ε + s0 * 1 + ε := small (by fun_prop) (by simp; linarith)
    have p6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(N * ε + (N + m - a) / b * 1 + ε) := small (by fun_prop) (by simp; linarith)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * ε + 1 + ε := small (by fun_prop) (by simp)
    filter_upwards [p4, p5, p6, p9, self_mem_nhdsWithin] with ε q4 q5 q6 q9 (ε0 : 0 < ε)
    have v0 : 0 < R * ε + s1 * 1 + ε := by
      have := mul_pos (one_pos.trans R1) ε0
      linarith
    have v1 : 0 < ε + (m * G + 1 - a) / b * 1 + G * ε := by
      have := mul_pos G0 ε0
      linarith
    have v2 : -(m / b) * 1 - ε < 0 := by
      have := div_pos m0 b0
      linarith
    have v3 : -ε < 0 := by linarith
    have v7 : -ε - 1 / b < 0 := by
      have := one_div_pos.2 b0
      linarith
    have P0 := view_pos Vs.u0 (vp := ε) (ve := 1) (vg := ε) v0
    refine outline_of W (ne_zero_of_pos P0) _ ![1, 1, 4, 9, 5] ![6, 2, 3, 8, 6] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u1 v1, view_pos Vs.u1 v1, view_pos Vs.u4 q4, view_pos Vs.v4 q9, view_pos Vs.v0 q5]
    · fin_cases j
      exacts [view_neg Vs.v1 (by linarith), view_neg Vs.u2 v2, view_neg Vs.u3 v3, view_neg Vs.v3 v3, view_neg Vs.v1 (by linarith)]
  · have d0 := W.d0
    fin_cases j
    · have e : form ![![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 0 (i - ρ / a) (-(d - b * ρ / a)) (-(1 - f - ρ + m * ρ / a))
          = (1 - ρ) * form ![![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 0 i (-d) (f - 1) := by
        simp [form]; field_simp; ring
      have h : 0 ≤ form ![![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 0 i (-d) (f - 1) := by
        have e' : form ![![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 0 i (-d) (f - 1)
            = (b * f - d * m) * (1 - G) / a := by
          simp [form]; field_simp; linear_combination a * hG
        rw [e']; exact div_nonneg (mul_nonneg L0.le (sub_pos.2 G1).le) a0.le
      exact le_of_le_of_eq (mul_nonneg (sub_nonneg.2 ρ1) h) e.symm
    · have e : form ![![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 1 (i - ρ / a) (-(d - b * ρ / a)) (-(1 - f - ρ + m * ρ / a))
          = (m * (i + f - d - 1) - (a - 1 + b - m) * (1 - f - ρ)) / a := by
        simp [form]; field_simp; ring
      exact le_of_le_of_eq (div_nonneg (sub_nonneg.2 ρl) a0.le) e.symm
    · have e : form ![![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 2 (i - ρ / a) (-(d - b * ρ / a)) (-(1 - f - ρ + m * ρ / a))
          = (i + f - d - 1) + ρ * (a - 1 + b - m) / a := by
        simp [form]; field_simp; ring
      exact le_of_le_of_eq (add_nonneg (by linarith) (div_nonneg (mul_nonneg ρ0 (by linarith)) a0.le)) e.symm
    · have e : form ![![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 3 (i - ρ / a) (-(d - b * ρ / a)) (-(1 - f - ρ + m * ρ / a))
          = ρ * (i + f - d - 1 + i * (a - 1 + b - m)) / a := by
        simp [form]; field_simp; ring
      exact le_of_le_of_eq (div_nonneg (mul_nonneg ρ0 (add_nonneg (by linarith) (mul_nonneg i0.le (by linarith)))) a0.le) e.symm
    · have e : form ![![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 4 (i - ρ / a) (-(d - b * ρ / a)) (-(1 - f - ρ + m * ρ / a))
          = 0 := by
        simp [form]; field_simp; ring
      exact e.symm.le

/-- The theorem for one solid, without the linear map. -/
theorem solid (W : Ring x U V a b m i d f J c k) (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 < s1) (mb : b * s1 < m) (K : 0 < b * (1 - i) - d * (a - 1))
    (b1 : b < 1) (a1 : 1 ≤ a) (bs : b * s0 < H) (Ib : 1 - c - k < b * J) (M0 : m < a - 1 + b) (uu : (a - 1) * f ≤ (1 - i) * m)
    (v0 : 1 - f < i * (a - m)) (D0 : 1 + d ≤ i + f) (h1 : i * b - d < b * (1 - f)) (h2 : b * (1 - f) < d) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have j0 : 0 < 1 - i := by linarith [W.iJ]
  have ma : m < a := by linarith
  have v1 : 1 - f - i * (a - m) < (i * b - d) * s1 := by
    have := mul_pos (sub_pos.2 di) s10
    linarith
  -- the numbers of the faces
  obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨(f - d * s1) / (1 - i), by field_simp⟩
  obtain ⟨G, hG⟩ : ∃ G, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  obtain ⟨N, hN⟩ : ∃ N, N * (i * b - d) = b * (1 - f) + d * (m - a) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 di).ne'⟩
  obtain ⟨R1, Vs, -⟩ := faces W es hR hH hA hG hN
  have G0 : 0 < G := pos_of_mul_pos_left (hG ▸ K) L0.le
  have vv : (N + m - a) / b < 0 := by
    have e : (i * b - d) * (N + m - a) = b * (1 - f - i * (a - m)) := by linear_combination hN
    have h := neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg b0 (sub_neg.2 v0)) (sub_pos.2 di).le
    exact div_neg_of_neg_of_pos h b0
  have uG : 0 ≤ m * G + 1 - a := by
    have e : (b * f - d * m) * (m * G + 1 - a) = b * (m * (1 - i) - (a - 1) * f) := by linear_combination m * hG
    exact nonneg_of_mul_nonneg_right (e ▸ mul_nonneg b0.le (by linarith)) L0
  -- the number `ρ`
  have M0' : 0 < a - 1 + b - m := by linarith
  obtain ⟨l, hl⟩ : ∃ l, (a - 1 + b - m) * l = i + f - d - 1 := ⟨(i + f - d - 1) / (a - 1 + b - m), mul_div_cancel₀ _ M0'.ne'⟩
  have l0 : 0 ≤ l := nonneg_of_mul_nonneg_right (hl ▸ by linarith : 0 ≤ (a - 1 + b - m) * l) M0'
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = max 0 (1 - f - m * l) := ⟨_, rfl⟩
  have f1 : 0 ≤ 1 - f := by
    have h : 0 < b * (1 - f) := (sub_pos.2 (show d < i * b from di)).trans h1
    exact (pos_of_mul_pos_right h b0.le).le
  have ρ0 : 0 ≤ ρ := hρ ▸ le_max_left _ _
  have ρf : ρ ≤ 1 - f := hρ ▸ max_le f1 (by linarith [mul_nonneg m0.le l0])
  have ρ1 : ρ ≤ 1 := by
    have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
    linarith
  have ρl : (a - 1 + b - m) * (1 - f - ρ) ≤ m * (i + f - d - 1) := by
    have h : 1 - f - ρ ≤ m * l := by
      have := hρ ▸ le_max_right 0 (1 - f - m * l)
      linarith
    have := mul_le_mul_of_nonneg_left h M0'.le
    rw [← hl]; linear_combination this
  -- the rows
  have r1 := rows_apex W hL Vs s10 R1 b1 ma bs Ib
  have r2 := rows_base W hL Vs s10 R1 G0 hG uG vv M0 D0 ρ0 ρ1 ρl
  -- the heights
  have Δg : x 6 - x 3 ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  have W0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := real_inner_self_pos.2 Δg
  obtain ⟨X, hX⟩ : ∃ X, ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ W0.ne').symm⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, ⟪x 2 - x 3, x 6 - x 3⟫ = Z * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ W0.ne').symm⟩
  obtain ⟨S, hS⟩ : ∃ S, ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ W0.ne').symm⟩
  obtain ⟨-, aX, -, -, sS, -, pe⟩ := ApexEdgeHeights.heights W ⟨hA, hH, es, s10, mb, v1, K⟩ hL hX hZ hS
  have S0 : 0 < S := s10.trans_le sS
  simp only [view] at r1 r2
  generalize x 5 - x 3 = p at r1 r2 hX pe
  generalize x 6 - x 3 = g at r1 r2 hX hS pe W0
  generalize x 4 - x 3 = e at r1 r2 hS pe
  -- Cauchy-Schwarz
  have CS : S ^ 2 * ⟪g, g⟫ ≤ ⟪e, e⟫ := by
    have h : 0 ≤ ⟪e - S • g, e - S • g⟫ := real_inner_self_nonneg
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm e g] at h
    rw [hS] at h
    linear_combination h
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p e] at r1 r2
  generalize ⟪g, g⟫ = Q at hX hS pe W0 CS r1 r2
  generalize ⟪e, e⟫ = E at r2 CS
  have XS : X ≤ b * S := by
    have h : 0 ≤ (b * S - X) * Q := by
      rw [hX] at r1; rw [hS] at r1; linear_combination r1
    linarith [nonneg_of_mul_nonneg_left h W0]
  have aXm : a * X ≤ m := by linarith
  have d' : 0 ≤ d - b * ρ / a := by
    have h : b * ρ ≤ d * a := by
      have h3 : b * ρ ≤ d := (mul_le_mul_of_nonneg_left ρf b0.le).trans h2.le
      exact h3.trans (le_mul_of_one_le_right d0.le a1)
    rw [sub_nonneg, div_le_iff₀ a0]; exact h
  have main : 0 ≤ (i - ρ / a) * X - (d - b * ρ / a) * S - (1 - f - ρ + m * ρ / a) := by
    have h : 0 ≤ S * Q * ((i - ρ / a) * X - (d - b * ρ / a) * S - (1 - f - ρ + m * ρ / a)) := by
      have αe : (i - ρ / a) * ⟪e, p⟫ ≤ (i - ρ / a) * (S * X * Q) := by
        have α0 : 0 ≤ i - ρ / a := by
          have h3 : ρ / a ≤ ρ := div_le_self ρ0 a1
          have h4 : 1 - f < i := lt_of_mul_lt_mul_left (h2.trans (by rw [mul_comm b i]; exact di)) b0.le
          linarith
        exact mul_le_mul_of_nonneg_left (pe.trans_eq (by rw [hX]; ring)) α0
      rw [real_inner_comm p e] at αe
      have h3 := mul_le_mul_of_nonneg_left CS d'
      rw [hS] at r2
      linear_combination r2 + αe + h3
    exact nonneg_of_mul_nonneg_right h (mul_pos S0 W0)
  have h3 : (d - b * ρ / a) * (X / b) ≤ (d - b * ρ / a) * S :=
    mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ b0]; linarith) d'
  have δ0 : 0 < i - d / b := by rw [sub_pos, div_lt_iff₀ b0]; exact di
  have δf : i - d / b < 1 - f := by
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ b0]; linear_combination h1
  have e1 : (i - ρ / a) * X - (d - b * ρ / a) * (X / b) = (i - d / b) * X := by field_simp; ring
  have e2 : (i - d / b) * X ≤ (i - d / b) * (m / a) := mul_le_mul_of_nonneg_left (by rw [le_div_iff₀ a0]; linarith) δ0.le
  have e3 : 1 - f - ρ + m * ρ / a - (1 - f) * (m / a) = (1 - f - ρ) * (1 - m / a) := by field_simp; ring
  have e4 : 0 ≤ (1 - f - ρ) * (1 - m / a) := mul_nonneg (by linarith) (by rw [sub_nonneg, div_le_one a0]; exact ma.le)
  have e5 := mul_lt_mul_of_pos_right δf (div_pos m0 a0)
  linarith

end ApexEdgeHeightsAndTwoViews

open ApexEdgeHeightsAndTwoViews StoppedWall in
theorem bipyramidWithTheApexEdgeHeightsAndTwoViewsIsLocallyRupert : BipyramidWithTheApexEdgeHeightsAndTwoViewsIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 s1 U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 mb K b1 a1 bs Ib M0 uu v0 D0 h1 h2 A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact solid (W.map A) e1 e2 es s10 mb K b1 a1 bs Ib M0 uu v0 D0 h1 h2

/-- **An example**: `a = 7 / 6`, `b = 2 / 7`, `m = 3 / 11`, `i = 1 / 3`, `d = 1 / 11`, `f = 8 / 9`, `J = 2 / 3`, `c = 9 / 11`, `k = 1 / 5`. Here `x 3 = 0` and `p`, `e`, `g` are the unit vectors. -/
private theorem bipyramidWithTheApexEdgeHeightsAndTwoViewsExample :
    let x : Fin 7 → ℝ³ := ![!₂[2 / 3, 9 / 11, 1 / 5], !₂[1 / 3, -(1 / 11), 8 / 9], !₂[6 / 7, -(12 / 49), 18 / 77], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j)) := by
  intro x
  have face : ∀ (t : Finset (Fin 7)) (n0 n1 n2 v : ℝ),
      (∀ j : Fin 7, (j ∈ t → n0 * x j 0 + n1 * x j 1 + n2 * x j 2 = v) ∧ (j ∉ t → n0 * x j 0 + n1 * x j 1 + n2 * x j 2 < v)) →
      IsOuterNormal x t !₂[n0, n1, n2] := by
    intro t n0 n1 n2 v h
    refine PairOfOutlines.isOuterNormal v fun j => ?_
    have e : ⟪!₂[n0, n1, n2], x j⟫ = n0 * x j 0 + n1 * x j 1 + n2 * x j 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
    rw [e]; exact h j
  have vec : ∀ (p q : ℝ³), p 0 = q 0 → p 1 = q 1 → p 2 = q 2 → p = q := fun p q h0 h1 h2 => by
    ext j; fin_cases j
    exacts [h0, h1, h2]
  refine bipyramidWithTheApexEdgeHeightsAndTwoViewsIsLocallyRupert x
    ![!₂[123 / 95, 242 / 855, 1], !₂[1, 770 / 5241, 2673 / 3494], !₂[0, -(21 / 22), -1], !₂[0, 0, -1], !₂[1, 1, -(80 / 33)]]
    ![!₂[27 / 55, 26 / 45, 1], !₂[-(755 / 66), -(259 / 6), 1], !₂[-1, -(7 / 2), 0], !₂[-1, 0, 0], !₂[-(3 / 110), 1, 1]]
    (7 / 6) (2 / 7) (3 / 11) (1 / 3) (1 / 11) (8 / 9) (2 / 3) (9 / 11) (1 / 5) (27 / 55) (26 / 45) (242 / 855)
    (face _ _ _ _ (123 / 95) ?_)
    (face _ _ _ _ (1) ?_)
    (face _ _ _ _ (0) ?_)
    (face _ _ _ _ (0) ?_)
    (face _ _ _ _ (1) ?_)
    (face _ _ _ _ (1) ?_)
    (face _ _ _ _ (1) ?_)
    (face _ _ _ _ (0) ?_)
    (face _ _ _ _ (0) ?_)
    (face _ _ _ _ (1) ?_)
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  iterate 10
    · intro j; fin_cases j <;> simp [x] <;> norm_num
  iterate 3
    · refine vec _ _ ?_ ?_ ?_ <;> norm_num [x]

end MinimalityExtra
