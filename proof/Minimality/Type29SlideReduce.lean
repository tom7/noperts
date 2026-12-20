module

public import Minimality.Type29PlanarEC

/-!
# Type 29: SlidePerp facing reduction (`HT473a`, `A180.txt` §2)

On the main cell with `d = (1 - R) * m1 / (g * h) < 1` (i.e. `m1 * (1 - R) < g * h`,
equivalently `g * (1 - b - h) < a * e`) and `P8 : k * U > (Z - 1) * R` (equivalently
`ffp ... (-(a/h)) (-(e/k)) 1 8 > 0`), ALL 29 other fields of `RegionSlidePerpL`
follow from elementary pure real algebra!

* `slidePerp_fields_of`: proves `h3 → RegionSlidePerpL a b h c e k s t`.

No `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.SlideReduce
open Minimality.H29.SlidePerp Minimality.H29.QuadView Minimality.ArcView

/-- **HT473a (`A180.txt` §2)**: on the main cell with `d < 1` (i.e. `g * (1 - b - h) < a * e`),
    `Z > 1` (i.e. `h < k * a - h * c`), `0 < U` (i.e. `0 < (1 - t) * a * g + s * (e * (a - h) - h * g)`),
    and `P8`, all 29 other fields of `RegionSlidePerpL` follow by pure real algebra. -/
theorem slidePerp_fields_of {a b h c e k s t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (he : 0 < e) (hk : 0 < k)
    (hs : 1 < s) (ht0 : 0 < t) (ht1 : t < 1)
    (hck : k ≤ c) (hhk : h < k) (hha : h < a) (hh1 : h ≤ 1)
    (hK_gt : h < k * a - h * c)
    (hq : a * (1 - k) - c * (1 - h) < 0)
    (hal : 0 < h * c + a * (1 - k))
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (hd1 : (1 + c - k) * (1 - b - h) < a * e)
    (hord : (1 - t) * (k * a - h * c) < s * (h * (1 + e) - k * (1 - b)))
    (hu : 0 ≤ (1 - t) * a * (1 + c - k) + s * (e * (a - h) - h * (1 + c - k)))
    (hx2F3 : 0 < a * e + a * (1 - k) - c * (1 - b - h))
    (hx0F8 : 0 < (1 - t) * a - s * b - s * h + s)
    (hx2F7 : 0 < t * (1 + c - k) - (s - 1) * e)
    (hP8_raw : 0 < ffp a b h c e k s t (-(a / h)) (-(gL c e k * (1 + c - k) / k)) 1 8)
    (h3 : s * uf s t (a / h) (gL c e k * (a / h - 1)) *
        (1 + Fval (nf s t c k (gL c e k * (1 + c - k) / k)) (vf s t (a / h) (gL c e k * (1 + c - k) / k))
          (vf s t (Rr a b h c e k) (gL c e k * (Rr a b h c e k - 1))))
      < (s - 1) * uf s t (Rr a b h c e k) (gL c e k * (Rr a b h c e k - 1))) :
    RegionSlidePerpL a b h c e k s t := by
  set g := 1 + c - k with hg_def
  have hg_ge : 1 ≤ g := by dsimp [g]; linarith only [hck]
  have hg : 0 < g := by linarith only [hg_ge]
  have hge : 0 < g + e := by linarith only [hg, he]
  have hD_pos : 0 < a - h := sub_pos.2 hha
  set l := gL c e k with hl_def
  have hl_eq : l = e / g := rfl
  have hl_pos : 0 < l := div_pos he hg
  set A := a / h with hA_def
  have hA_gt : 1 < A := by dsimp [A]; rwa [one_lt_div hh]
  have hA_pos : 0 < A := by linarith only [hA_gt]
  set E := l * g / k with hE_def
  have hE_eq : E = e / k := by
    have hg' : 1 + c - k ≠ 0 := hg.ne'
    dsimp [E, l, gL]; field_simp [hg', hk.ne']; exact hg_def
  have hE_pos : 0 < E := by rw [hE_eq]; exact div_pos he hk
  set JA := l * (A - 1) with hJA_def
  set T := Rr a b h c e k with hT_def
  set JT := l * (T - 1) with hJT_def
  -- Basic scalar fields
  have hk_lt : k < 1 + c := by linarith only [hck]
  have hAk : h * (1 + c) < a * k := by linarith only [hK_gt]
  have hgd : 0 < l + dl a b h := by
    dsimp [l, gL, dl]
    have hnum : 0 < e * a + g * (b + h - 1) := by linarith only [hd1]
    have : e / g + (b + h - 1) / a = (e * a + g * (b + h - 1)) / (g * a) := by
      field_simp [hg.ne', ha.ne']
    rw [this]; exact div_pos hnum (mul_pos hg ha)
  have hT_gt_A : A < T := by
    dsimp [T, Rr, A, l, gL, dl]
    have hden_pos : 0 < e / g + (b + h - 1) / a := hgd
    rw [lt_div_iff₀ hden_pos]
    have hnum : (1 + e / g) - (a / h) * (e / g + (b + h - 1) / a) =
        (g * (1 - b) - e * (a - h)) / (g * h) := by
      field_simp [hg.ne', hh.ne', ha.ne']; dsimp [g]; ring
    have : 0 < (g * (1 - b) - e * (a - h)) / (g * h) := div_pos hm1 (mul_pos hg hh)
    linarith only [hnum, this]
  have hT_gt_1 : 1 < T := lt_trans hA_gt hT_gt_A
  have hT_pos : 0 < T := by linarith only [hT_gt_1]
  have hJA_gt_E : E < JA := by
    have : JA - E = e * (k * a - h * c - h) / (g * k * h) := by
      dsimp [JA, E, A, l, gL]; field_simp [hg.ne', hk.ne', hh.ne']; dsimp [g]; ring
    have hpos : 0 < e * (k * a - h * c - h) / (g * k * h) :=
      div_pos (mul_pos he (sub_pos.2 hK_gt)) (mul_pos (mul_pos hg hk) hh)
    linarith only [this, hpos]
  have hJT_gt_JA : JA < JT := by
    dsimp [JT, JA]; nlinarith only [hl_pos, hT_gt_A]
  have hE_lt_JT : E < JT := lt_trans hJA_gt_E hJT_gt_JA
  have hJT_pos : 0 < JT := lt_trans hE_pos hE_lt_JT
  have hJA_pos : 0 < JA := lt_trans hE_pos hJA_gt_E
  -- Key identity: e * (r - 1) - g * (l * (r - 1)) = 0, and (1 - b - h) * (-T) + a * (JT - 1) = 0
  have hT3_zero : ffp a b h c e k s t (-T) (-JT) 1 3 = 0 := by
    rw [ffp_3]
    have hRe : T * (l + dl a b h) = 1 + l := by dsimp [T, Rr, l]; exact div_mul_cancel₀ _ hgd.ne'
    have hdl : dl a b h * a = b + h - 1 := by dsimp [dl]; field_simp [ha.ne']
    have h1 : JT = l * (T - 1) := rfl
    rw [h1]; linear_combination a * hRe - T * hdl
  have hK_pos : 0 < k * a - h * c := lt_trans hh hK_gt
  have hH_pos : 0 < k * b + h * e := add_pos (mul_pos hk hb) (mul_pos hh he)
  -- P, Q, T facet 0: M - A * H = -(k*a - h*c)*b/h < 0, and monotone decreasing in r, w
  have hP0 : ffp a b h c e k s t (-A) (-E) 1 0 < 0 := by
    rw [ffp_0]
    have h_eq : -A * (k * b - h * -e) + -E * (h * -c - k * -a) + 1 * (-a * -e - -c * b) =
        -(k * a - h * c) * b / h - E * (k * a - h * c) := by
      dsimp [A]; field_simp [hh.ne']; ring
    rw [h_eq]
    have t1 : 0 < (k * a - h * c) * b / h := div_pos (mul_pos hK_pos hb) hh
    have t2 : 0 < E * (k * a - h * c) := mul_pos hE_pos hK_pos
    have : -(k * a - h * c) * b / h = -((k * a - h * c) * b / h) := by ring
    linarith only [this, t1, t2]
  have hQ0 : ffp a b h c e k s t (-A) (-JA) 1 0 < 0 := by
    rw [ffp_0] at hP0 ⊢; nlinarith only [hP0, hJA_gt_E, hK_pos]
  have hT0 : ffp a b h c e k s t (-T) (-JT) 1 0 < 0 := by
    rw [ffp_0] at hQ0 ⊢; nlinarith only [hQ0, hT_gt_A, hH_pos, hJT_gt_JA, hK_pos]
  -- T facet 1: a - T * h < 0
  have hT1 : ffp a b h c e k s t (-T) (-JT) 1 1 < 0 := by
    rw [ffp_1]
    have : a < T * h := by rw [← div_lt_iff₀ hh]; exact hT_gt_A
    linarith only [this]
  -- P, Q, T facet 2: use I + l*q = (1-k)*h*N/(1-R) and M - l*q = c*h*N/(1-R)
  have hQ2 : ffp a b h c e k s t (-A) (-JA) 1 2 < 0 := by
    rw [ffp_2]
    have h_eq : -A * (b * (1 - k) - -e * (1 - h)) + -JA * (-c * (1 - h) - -a * (1 - k)) - 1 * (-a * -e - -c * b) =
        -(g * b + e * (a + 1 - h)) * (h * c + a * (1 - k)) / (g * h) := by
      dsimp [A, JA, l, gL]; field_simp [hg.ne', hh.ne']; dsimp [g]; ring
    rw [h_eq]
    have hfac : 0 < g * b + e * (a + 1 - h) := add_pos (mul_pos hg hb) (mul_pos he (by linarith only [hha]))
    have hnum : 0 < (g * b + e * (a + 1 - h)) * (h * c + a * (1 - k)) := mul_pos hfac hal
    have hden : 0 < g * h := mul_pos hg hh
    have hpos : 0 < (g * b + e * (a + 1 - h)) * (h * c + a * (1 - k)) / (g * h) := div_pos hnum hden
    have hneg : -(g * b + e * (a + 1 - h)) * (h * c + a * (1 - k)) / (g * h) =
        -((g * b + e * (a + 1 - h)) * (h * c + a * (1 - k)) / (g * h)) := by ring
    linarith only [hpos, hneg]
  have hP2 : ffp a b h c e k s t (-A) (-E) 1 2 < 0 := by
    rw [ffp_2] at hQ2 ⊢
    have : 0 < (JA - E) * (-(a * (1 - k) - c * (1 - h))) := mul_pos (sub_pos.2 hJA_gt_E) (neg_pos.2 hq)
    linarith only [hQ2, this]
  have hT2 : ffp a b h c e k s t (-T) (-JT) 1 2 < 0 := by
    rw [ffp_2]
    have h_eq : -T * (b * (1 - k) - -e * (1 - h)) + -JT * (-c * (1 - h) - -a * (1 - k)) - 1 * (-a * -e - -c * b) =
        -(g * b + e * (a + 1 - h)) * (a * e + a * (1 - k) - c * (1 - b - h)) / (e * a + g * (b + h - 1)) := by
      have hden_ne : e * a + g * (b + h - 1) ≠ 0 := by linarith only [hd1]
      have hgd_eq : l + dl a b h = (e * a + g * (b + h - 1)) / (g * a) := by
        dsimp [l, gL, dl]; have hg' : 1 + c - k ≠ 0 := hg.ne'; field_simp [hg', ha.ne']; dsimp [g]; ring
      have hT_eq : T = a * (g + e) / (e * a + g * (b + h - 1)) := by
        dsimp [T, Rr]; rw [hgd_eq]; dsimp [l, gL]; have hg' : 1 + c - k ≠ 0 := hg.ne'
        field_simp [hg', ha.ne', hden_ne]; dsimp [g]; ring
      have hT_mul : T * (e * a + g * (b + h - 1)) = a * (g + e) := by
        rw [hT_eq, div_mul_cancel₀ _ hden_ne]
      have hJT_mul : JT * (e * a + g * (b + h - 1)) = e * (a - b - h + 1) := by
        have h1 : (T - 1) * (e * a + g * (b + h - 1)) = g * (a - b - h + 1) := by
          nlinarith only [hT_mul]
        have h2 : JT * (e * a + g * (b + h - 1)) = (e / g) * ((T - 1) * (e * a + g * (b + h - 1))) := by
          dsimp [JT, l, gL]; ring
        rw [h2, h1]; field_simp [hg.ne']
      refine mul_right_cancel₀ hden_ne ?_
      rw [div_mul_cancel₀ _ hden_ne]
      have hsub : (-T * (b * (1 - k) - -e * (1 - h)) + -JT * (-c * (1 - h) - -a * (1 - k)) - 1 * (-a * -e - -c * b)) *
            (e * a + g * (b + h - 1)) =
          -(b * (1 - k) - -e * (1 - h)) * (T * (e * a + g * (b + h - 1))) +
            -(-c * (1 - h) - -a * (1 - k)) * (JT * (e * a + g * (b + h - 1))) -
              (-a * -e - -c * b) * (e * a + g * (b + h - 1)) := by ring
      rw [hsub, hT_mul, hJT_mul]; dsimp [g]; ring
    rw [h_eq]
    have hfac : 0 < g * b + e * (a + 1 - h) := add_pos (mul_pos hg hb) (mul_pos he (by linarith only [hha]))
    have hnum : 0 < (g * b + e * (a + 1 - h)) * (a * e + a * (1 - k) - c * (1 - b - h)) := mul_pos hfac hx2F3
    have hden : 0 < e * a + g * (b + h - 1) := by linarith only [hd1]
    have hpos : 0 < (g * b + e * (a + 1 - h)) * (a * e + a * (1 - k) - c * (1 - b - h)) / (e * a + g * (b + h - 1)) :=
      div_pos hnum hden
    have hneg : -(g * b + e * (a + 1 - h)) * (a * e + a * (1 - k) - c * (1 - b - h)) / (e * a + g * (b + h - 1)) =
        -((g * b + e * (a + 1 - h)) * (a * e + a * (1 - k) - c * (1 - b - h)) / (e * a + g * (b + h - 1))) := by ring
    linarith only [hpos, hneg]
  -- P, Q facet 3: affine along J(r), zero at T, slope = a*l - (1-b-h) > 0
  have hQ3 : ffp a b h c e k s t (-A) (-JA) 1 3 < 0 := by
    rw [ffp_3] at hT3_zero ⊢
    have h_diff : (-A * (1 - b - h) + a * (JA - 1)) - (-T * (1 - b - h) + a * (JT - 1)) =
        (A - T) * ((a * e + g * (b + h - 1)) / g) := by
      dsimp [JA, JT, l, gL]; field_simp [hg.ne']; ring
    have hslope : 0 < (a * e + g * (b + h - 1)) / g := div_pos (by linarith only [hd1]) hg
    have hneg : (A - T) * ((a * e + g * (b + h - 1)) / g) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.2 hT_gt_A) hslope
    linarith only [hT3_zero, h_diff, hneg]
  have hP3 : ffp a b h c e k s t (-A) (-E) 1 3 < 0 := by
    rw [ffp_3] at hQ3 ⊢; nlinarith only [hQ3, hJA_gt_E, ha]
  -- Q, T facet 4: e - k*w < 0 (since w > E = e/k)
  have hQ4 : ffp a b h c e k s t (-A) (-JA) 1 4 < 0 := by
    rw [ffp_4]
    have : e < k * JA := by
      have := mul_lt_mul_of_pos_left hJA_gt_E hk
      rw [hE_eq, mul_div_cancel₀ _ hk.ne'] at this; exact this
    linarith only [this]
  have hT4 : ffp a b h c e k s t (-T) (-JT) 1 4 < 0 := by
    rw [ffp_4] at hQ4 ⊢; nlinarith only [hQ4, hJT_gt_JA, hk]
  -- P facet 6: e*(A - 1) - g*E = g*(JA - E) > 0
  have hP6 : 0 < ffp a b h c e k s t (-A) (-E) 1 6 := by
    rw [ffp_6]
    have : (-A + 1) * -e + -E * (1 - -c - k) = g * (JA - E) := by
      dsimp [JA, l, gL]; field_simp [hg.ne']; dsimp [g]; ring
    rw [this]; exact mul_pos hg (sub_pos.2 hJA_gt_E)
  -- P, Q, T facet 7: (r - 1)*(t - (s - 1)*l) > 0
  have htl : 0 < t - (s - 1) * l := by
    dsimp [l, gL]; rw [sub_pos, mul_div_assoc', div_lt_iff₀ hg]; linarith only [hx2F7]
  have hQ7 : 0 < ffp a b h c e k s t (-A) (-JA) 1 7 := by
    rw [ffp_7]
    have : -JA * (s - 1) - (-A + 1) * t = (A - 1) * (t - (s - 1) * l) := by dsimp [JA]; ring
    rw [this]; exact mul_pos (sub_pos.2 hA_gt) htl
  have hP7 : 0 < ffp a b h c e k s t (-A) (-E) 1 7 := by
    rw [ffp_7] at hQ7 ⊢; nlinarith only [hQ7, hJA_gt_E, hs]
  have hT7 : 0 < ffp a b h c e k s t (-T) (-JT) 1 7 := by
    rw [ffp_7]
    have : -JT * (s - 1) - (-T + 1) * t = (T - 1) * (t - (s - 1) * l) := by dsimp [JT]; ring
    rw [this]; exact mul_pos (sub_pos.2 hT_gt_1) htl
  -- Q, T facet 8: follows from P8 (since JA > E and T > A)
  have hQ8 : 0 < ffp a b h c e k s t (-A) (-JA) 1 8 := by
    rw [ffp_8] at hP8_raw ⊢
    have h1 : 0 < s * (JA - E) := mul_pos (by linarith only [hs]) (sub_pos.2 hJA_gt_E)
    have hP8' : 0 < -A * (t - 1) - (-E + 1) * s := by
      convert hP8_raw using 1
    linarith only [hP8', h1]
  have hT8 : 0 < ffp a b h c e k s t (-T) (-JT) 1 8 := by
    rw [ffp_8] at hQ8 ⊢
    have h1 : 0 < (1 - t) * (T - A) := mul_pos (sub_pos.2 ht1) (sub_pos.2 hT_gt_A)
    have h2 : 0 < s * (JT - JA) := mul_pos (by linarith only [hs]) (sub_pos.2 hJT_gt_JA)
    linarith only [hQ8, h1, h2]
  -- C fields at (-s, 1 - t, 0)
  have hC0 : ffp a b h c e k s t (-s) (1 - t) 0 0 ≤ 0 := by
    rw [ffp_0]
    have hkap_lt : h * (1 + e) - k * (1 - b) < k * b + h * e := by linarith only [hhk]
    have h1 : (1 - t) * (k * a - h * c) < s * (k * b + h * e) :=
      lt_trans hord (mul_lt_mul_of_pos_left hkap_lt (by linarith only [hs]))
    linarith only [h1]
  have hC1 : ffp a b h c e k s t (-s) (1 - t) 0 1 < 0 := by
    rw [ffp_1]; nlinarith only [hs, hh]
  have hC2 : ffp a b h c e k s t (-s) (1 - t) 0 2 ≤ 0 := by
    rw [ffp_2]
    -- Need: -s * I + (1 - t) * q ≤ 0  <=>  (1 - t) * q ≤ s * I
    rcases le_or_gt k 1 with hk1 | hk1
    · have hI_nn : 0 ≤ b * (1 - k) + e * (1 - h) := by
        have h1h : 0 ≤ 1 - h := by linarith only [hhk, hk1]
        have h1k : 0 ≤ 1 - k := sub_nonneg.2 hk1
        positivity
      have h1 : (1 - t) * (a * (1 - k) - c * (1 - h)) < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.2 ht1) hq
      have h2 : 0 ≤ s * (b * (1 - k) + e * (1 - h)) := mul_nonneg (by linarith only [hs]) hI_nn
      linarith only [h1, h2]
    · -- k > 1: exact identity using u ≥ 0, h ≤ 1, m1 > 0, al > 0
      have hA180 : a * g * (s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) =
          (-(a * (1 - k) - c * (1 - h))) * ((1 - t) * a * g + s * (e * (a - h) - h * g)) +
            s * ((g + e) * (h * c + a * (1 - k)) * (1 - h) + a * (k - 1) * (g * (1 - b) - e * (a - h))) := by
        dsimp [g]; ring
      have hterm1 : 0 ≤ (-(a * (1 - k) - c * (1 - h))) * ((1 - t) * a * g + s * (e * (a - h) - h * g)) :=
        mul_nonneg (neg_nonneg.2 hq.le) hu
      have h1h : 0 ≤ 1 - h := sub_nonneg.2 hh1
      have hterm2 : 0 ≤ s * ((g + e) * (h * c + a * (1 - k)) * (1 - h) +
          a * (k - 1) * (g * (1 - b) - e * (a - h))) :=
        mul_nonneg (by linarith only [hs])
          (add_nonneg (mul_nonneg (mul_nonneg hge.le hal.le) h1h)
            (mul_nonneg (mul_nonneg ha.le (sub_pos.2 hk1).le) hm1.le))
      have hpos_ag : 0 < a * g := mul_pos ha hg
      have : 0 ≤ s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) :=
        nonneg_of_mul_nonneg_right (by linarith only [hA180, hterm1, hterm2]) hpos_ag
      linarith only [this]
  have hC3 : ffp a b h c e k s t (-s) (1 - t) 0 3 < 0 := by
    rw [ffp_3]; linarith only [hx0F8]
  have hC4 : 0 < ffp a b h c e k s t (-s) (1 - t) 0 4 := by
    rw [ffp_4]; nlinarith only [hk, ht1]
  have hC6 : 0 < ffp a b h c e k s t (-s) (1 - t) 0 6 := by
    rw [ffp_6]; nlinarith only [hs, he, ht1, hg]
  have hC7 : 0 < ffp a b h c e k s t (-s) (1 - t) 0 7 := by
    rw [ffp_7]; nlinarith only [hs, ht0, ht1]
  exact {
    hs := hs, hk := hk_lt, hAk := hAk, hgd := hgd, hAR := hT_gt_A,
    P0 := hP0, P2 := hP2, P3 := hP3, P6 := hP6, P7 := hP7, P8 := hP8_raw,
    Q0 := hQ0, Q2 := hQ2, Q3 := hQ3, Q4 := hQ4, Q7 := hQ7, Q8 := hQ8,
    T0 := hT0, T1 := hT1, T2 := hT2, T4 := hT4, T7 := hT7, T8 := hT8,
    C0 := hC0, C1 := hC1, C2 := hC2, C3 := hC3, C4 := hC4, C6 := hC6, C7 := hC7,
    h3 := h3
  }

/-- The field `P8` of `RegionSlidePerpL`. -/
def SPP8 (a b h c e k s t : ℝ) : Prop := 0 < ffp a b h c e k s t (-(a / h)) (-(gL c e k * (1 + c - k) / k)) 1 8

/-- The field `h3` of `RegionSlidePerpL`. -/
def SPh3 (a b h c e k s t : ℝ) : Prop :=
  s * uf s t (a / h) (gL c e k * (a / h - 1)) *
      (1 + Fval (nf s t c k (gL c e k * (1 + c - k) / k)) (vf s t (a / h) (gL c e k * (1 + c - k) / k))
        (vf s t (Rr a b h c e k) (gL c e k * (Rr a b h c e k - 1))))
    < (s - 1) * uf s t (Rr a b h c e k) (gL c e k * (Rr a b h c e k - 1))

section wall
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK Minimality.H29.Coverage2 Minimality.H29.PlanarEC
variable {x : Fin 7 → ℝ³}

/-- **Wall SP** (A180 section 2; Lean by Hydrogen): on the main side off the ties, with `g n < a e` (that is `d < 1`) and the field
`P8`, the field `h3` of SlidePerp fails (all its other fields hold, so `¬ RegionSlidePerp` leaves only `h3`). -/
def WallSPN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 →
    (1 - N.t) * (1 + -N.a2) + N.s * -N.b2 ≠ N.s * N.h2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) ≠ N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) →
        (1 + -N.a2 - N.h2) * (1 - N.b0 - N.h0) < -N.a0 * -N.b2 → SPP8 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t →
          ¬ SPh3 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem wallSP_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hSP : ¬ RegionSlidePerp N) (hA : ChamberHA.WallHAN N) (hO : WallOrdN N) (hM : WallMN N) (h4 : WallH4N N) (hU : WallUN N)
    (hCK : WallCKN N) (hK2 : WallK2N N) : WallSPN N := by
  intro hs hq hJ htie hne hm1 hot hd1 hP8 h3
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hha := hA.ha (by linarith) hhk
  have o := hO hs.le hq hJ hm1
  have o' := lt_of_le_of_ne o hot
  have hck := hCK hs hq
  have h4' := h4 hs hq hJ htie hne
  have hu := hU hs hq hJ htie hne
  have hm := hM hs hq hJ hm1 hck h4' hu htie
  have hm' : 0 < (1 + -N.a2 - N.h2) * (1 - N.b0) - -N.b2 * (-N.a0 - N.h0) := by linarith
  have hal : 0 < N.h0 * -N.a2 + -N.a0 * (1 - N.h2) := by linarith
  have hu' : 0 ≤ (1 - N.t) * -N.a0 * (1 + -N.a2 - N.h2) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) := by linarith
  exact hSP (slidePerp_fields_of H.ha H.hb H.hh H.he H.hk hs H.ht ht hck hhk hha h1 (hK2 hs hq hJ htie hne hm1 hot).1 hq hal hm' hd1 o' hu'
    H.x2F3 H.x0F8 H.x2F7 hP8 h3)

/-- The open statement `PlanarEC.StageGOpen29Q46` with one more hypothesis, the wall `WallSPN`. -/
def StageGOpen29Q47 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCK.WallCKN N → WallHKN x N → Coverage2.WallK2N N → PlanarEC.WallECN N → WallSPN N → False

theorem stageGOpen29Q46_of_Q47 (hQ : StageGOpen29Q47) : PlanarEC.StageGOpen29Q46 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC
    (wallSP_of N hI hD ht hR hWA hOr hWMm hWH4 hWU hWC hWK2)

end wall

end Minimality.H29.SlideReduce
