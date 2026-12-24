module

public import MathlibSubset
public import Minimality.Type29.ChamberJ
public import Minimality.Type29.Edge23
public import Minimality.Type29.PerpRim
public import Minimality.Type29.RimV

/-!
# Type 29: the wall `J < 0` on the tie `t c = s e` (piece P2a of the cases off the main side)

Letters `a = -a0, b = b0, h = h0, c = -a2, e = -b2, k = h2, s, t`; `J = a (k - 1) - h c`, `K = k a - h c`, `H = k b + h e`,
`L = s H - (1 - t) K`.  For `1 ≤ s`, `0 ≤ J` and `t c = s e` (write `c = s m`, `e = t m`):

* `J = 0`: the region `Edge23.WallJ23` holds (`g1`, `g2` below), so `wallJ23_false` closes.
* `0 < J`, `L ≤ 0`: as in `ChamberJ.wallJ_of`, the rim 0143 at `D` gives `⟪D, Q⟫ < 0` and the rim 1235 at `Q` gives `0 ≤ ⟪D, Q⟫`.
* `0 < J`, `0 < L`: the region `RimV.RegionW3` holds up to the closure `F0 ≥ 0` of its field `hF0` (`F0 ≥ 0` is
  `ChamberHA.y2_le`, the edge cell E02a; `L < s k` comes from `F1 ≥ 0`, the edge cell E24).  `RegionW3c` is `RegionW3` with
  `hF0` closed; its proof is `RimV.w3_false` with the facet 023 of the rim 0143 at the line of 023 and 346 lex-tilted (`row_Drc`).

Scalar identities on the tie (all `ring`): `K3 = -(a t + b s) J`, `F4 = t (m F0 + (1 + d) (m t h + b k))` with `d = m - k`,
`m s (k - 1) (t k a - t h m - (s - 1) k (1 - b)) = (s - 1) k (k - 1) x5F2 + m (t k J + s t h m) + (s - 1) k (k - 1) J`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

namespace Minimality.H29.WallJTie
open Minimality.H29.Edge34 Minimality.H29.RimCerts12 Minimality.H29.RimW Minimality.H29.RimV


/-- `RimV.RegionW3` with the field `hF0` closed. -/
structure RegionW3c (a b h c e k s t : ℝ) : Prop where
  hJ : h * c < a * (k - 1)
  hu1 : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hu2 : (1 - s) * (k * b + h * e) - t * (k * a - h * c) ≤ 0
  hK3 : s * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + t * (a * (a * (1 - k) - c * (1 - h))) < 0
  hm1 : s * (k * b + h * e) - (1 - t) * (k * a - h * c) < s * k
  hm2 : (s - 1) * k + (1 - s) * (k * b + h * e) - t * (k * a - h * c) ≤ 0
  hF0 : t * (1 + c - k) - (s - 1) * e ≤ t * a + (s - 1) * b - t * h + t
  hF4 : 0 < k * (t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h)))) +
    e * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))

section scalar
variable {a b h c e k s t m : ℝ}

/-- **`RegionW3c` on the tie** `c = s m`, `e = t m`, for `1 ≤ s`, `0 < J`, `0 < L`, `F0 ≥ 0` (E02a) and `F1 ≥ 0` (E24). -/
private theorem w3c_of_tie (H : Cvx a b h c e k s t) (ht1 : t < 1) (hs1 : 1 ≤ s) (hc : c = s * m) (he : e = t * m) (hah : h < a)
    (hJ : h * c < a * (k - 1)) (hu1 : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hF0 : t * (1 + c - k) - (s - 1) * e ≤ t * a + (s - 1) * b - t * h + t)
    (hE24 : 0 ≤ (1 + c) * (1 - b - h) + a * (k - e)) : RegionW3c a b h c e k s t := by
  have ha := H.ha
  have hb := H.hb
  have hh := H.hh
  have hk := H.hk
  have hs := H.hs
  have ht := H.ht
  have hK := H.x0F4
  have h08 := H.x0F8
  have h27 := H.x2F7
  have h52 := H.x5F2
  have hm : 0 < m := by
    have := H.hc; rw [hc] at this; exact pos_of_mul_pos_right this hs.le
  have hk1 : 1 < k := by
    by_contra hk1; push Not at hk1
    linarith only [mul_nonneg ha.le (sub_nonneg.2 hk1), mul_pos hh H.hc, hJ, ha, hk1, hh]
  subst hc he
  have hH : 0 < k * b + h * (t * m) := add_pos (mul_pos hk hb) (mul_pos hh (mul_pos ht hm))
  have hd1 : 0 < 1 + m - k := by
    have e1 : t * (1 + s * m - k) - (s - 1) * (t * m) = t * (1 + m - k) := by ring
    rw [e1] at h27; exact pos_of_mul_pos_right h27 ht.le
  have hJ' := sub_pos.2 hJ
  refine ⟨hJ, hu1, ?_, ?_, ?_, ?_, hF0, ?_⟩
  · linarith only [mul_nonneg (sub_nonneg.2 hs1) hH.le, mul_pos ht hK, hs1, hH, ht, hK]
  · -- `K3 = -(a t + b s) J`
    have e1 : s * (h * (a * (t * m) + b * (s * m)) + a * (b * (1 - k) + t * m * (1 - h))) + t * (a * (a * (1 - k) - s * m * (1 - h))) =
        -((a * t + b * s) * (a * (k - 1) - h * (s * m))) := by ring
    rw [e1]
    have := mul_pos (add_pos (mul_pos ha ht) (mul_pos hb hs)) hJ'
    linarith
  · -- `(1 + s m) (s k - L) = s k F1 + a k (1 - t) + s d (k a - h (1 + s m))`; for `d < 0`, `s k - L = k x0F8 - s h d`
    have hX : 0 < k * a - h * (1 + s * m) := by linarith only [hah, hJ]
    rcases le_or_gt k m with hd | hd
    · have e1 : (1 + s * m) * (s * k - (s * (k * b + h * (t * m)) - (1 - t) * (k * a - h * (s * m)))) =
          s * k * ((1 + s * m) * (1 - b - h) + a * (k - t * m)) + a * k * (1 - t) + s * (m - k) * (k * a - h * (1 + s * m)) := by ring
      have p1 := mul_nonneg (mul_pos hs hk).le hE24
      have p2 := mul_pos (mul_pos ha hk) (sub_pos.2 ht1)
      have p3 := mul_nonneg (mul_nonneg hs.le (sub_nonneg.2 hd)) hX.le
      have p4 : 0 < 1 + s * m := by positivity
      have : 0 < (1 + s * m) * (s * k - (s * (k * b + h * (t * m)) - (1 - t) * (k * a - h * (s * m)))) := by rw [e1]; linarith
      have := pos_of_mul_pos_right this p4.le
      linarith
    · have e1 : s * k - (s * (k * b + h * (t * m)) - (1 - t) * (k * a - h * (s * m))) =
          k * ((1 - t) * a - s * b - s * h + s) - s * h * (m - k) := by ring
      have p1 := mul_pos hk h08
      have p2 := mul_pos (mul_pos hs hh) (sub_pos.2 hd)
      linarith
  · -- `m s (k - 1) T = (s - 1) k (k - 1) x5F2 + m (t k J + s t h m) + (s - 1) k (k - 1) J`, `T = -(m2)`
    have e1 : m * s * (k - 1) * (-((s - 1) * k + (1 - s) * (k * b + h * (t * m)) - t * (k * a - h * (s * m)))) =
        (s - 1) * k * (k - 1) * ((a * (t * m) + b * (s * m)) + (a * (1 - k) - s * m * (1 - h))) +
          m * (t * k * (a * (k - 1) - h * (s * m)) + s * t * h * m) + (s - 1) * k * (k - 1) * (a * (k - 1) - h * (s * m)) := by ring
    have hk1' := sub_pos.2 hk1
    have p1 := mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) hk.le) hk1'.le
    have p2 := mul_nonneg p1 h52.le
    have p3 := mul_nonneg p1 hJ'.le
    have p4 := mul_pos hm (add_pos (mul_pos (mul_pos ht hk) hJ') (mul_pos (mul_pos (mul_pos hs ht) hh) hm))
    have q : 0 < m * s * (k - 1) := mul_pos (mul_pos hm hs) hk1'
    have : 0 < m * s * (k - 1) * (-((s - 1) * k + (1 - s) * (k * b + h * (t * m)) - t * (k * a - h * (s * m)))) := by rw [e1]; linarith
    have := pos_of_mul_pos_right this q.le
    linarith
  · -- `F4 = t (m F0 + (1 + d) (m t h + b k))`
    have e1 : k * (t * ((a * (t * m) + b * (s * m)) + (b * (1 - k) + t * m * (1 - h)))) +
        t * m * ((s - 1) * (b * (1 - k) + t * m * (1 - h)) + t * (a * (1 - k) - s * m * (1 - h))) =
        t * (m * ((t * a + (s - 1) * b - t * h + t) - (t * (1 + s * m - k) - (s - 1) * (t * m))) + (1 + m - k) * (m * t * h + b * k)) := by ring
    rw [e1]
    have p1 := mul_nonneg hm.le (sub_nonneg.2 hF0)
    have p2 := mul_pos hd1 (add_pos (mul_pos (mul_pos hm ht) hh) (mul_pos hb hk))
    exact mul_pos ht (by linarith)

/-- **`Edge23.WallJ23` at `J = 0` on the tie.** -/
private theorem j23_of_tie (H : Cvx a b h c e k s t) (hc : c = s * m) (he : e = t * m) (hah : h < a)
    (hMH : k * b + h * e < a * e + b * c) (hJ : a * (k - 1) = h * c) : Edge23.WallJ23 a b h c e k s t := by
  have ha := H.ha
  have hb := H.hb
  have hh := H.hh
  have hk := H.hk
  have hs := H.hs
  have ht := H.ht
  have h52 := H.x5F2
  have hm : 0 < m := by
    have := H.hc; rw [hc] at this; exact pos_of_mul_pos_right this hs.le
  have hk1 : 1 < k := by
    by_contra hk1; push Not at hk1
    linarith only [mul_nonneg ha.le (sub_nonneg.2 hk1), mul_pos hh H.hc, hJ, ha, hk1, hh]
  subst hc he
  have h27 := H.x2F7
  have hd1 : 0 < 1 + m - k := by
    have e1 : t * (1 + s * m - k) - (s - 1) * (t * m) = t * (1 + m - k) := by ring
    rw [e1] at h27; exact pos_of_mul_pos_right h27 ht.le
  -- `x5F2 = m (t a - s (1 - b)) - J`
  have hta : 0 < t * a - s * (1 - b) := by
    have e1 : (a * (t * m) + b * (s * m)) + (a * (1 - k) - s * m * (1 - h)) = m * (t * a - s * (1 - b)) - (a * (k - 1) - h * (s * m)) := by ring
    rw [e1, hJ, sub_self, sub_zero] at h52
    exact pos_of_mul_pos_right h52 hm.le
  refine ⟨hJ.symm.le, hah, hMH, ?_, ?_⟩
  · have e1 : h * ((1 - t) * (s * m) + s * (t * m) - s * k + s) - (k - 1) * ((1 - t) * a - s * b - s * h + s) =
        s * (t * (h * m) - (k - 1) * (1 - b)) - (1 - t) * (a * (k - 1) - h * (s * m)) := by ring
    have e2 : (k - 1) * (t * a - s * (1 - b)) = s * (t * (h * m) - (k - 1) * (1 - b)) + t * (a * (k - 1) - h * (s * m)) := by ring
    rw [hJ, sub_self, mul_zero, add_zero] at e2
    rw [hJ, sub_self, mul_zero, sub_zero] at e1
    have := mul_pos (sub_pos.2 hk1) hta
    linarith
  · have e1 : ((t * a + (s - 1) * b - t * h + t) - (s + t - 1)) * ((1 - t) * (s * m) + s * (t * m) - s * k + s) -
        (t * (1 + s * m - k) - (s - 1) * (t * m)) * ((1 - t) * a - s * b - s * h + s) = (1 + m - k) * (s + t - 1) * (t * a - s * (1 - b)) := by ring
    have := mul_pos (mul_pos hd1 (by linarith [H.hst] : 0 < s + t - 1)) hta
    linarith

end scalar

section geom
variable {x : Fin 7 → ℝ³}

/-- The row 1, 4 of the rim 0143 at the line of the facets 023 and 346. -/
private theorem row_Drc (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hD : D3 a b h c e k s t < 0)
    (hr2 : (s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) < 0)
    (T6 : 0 < s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c))
    (hF0 : t * (1 + c - k) - (s - 1) * e ≤ t * a + (s - 1) * b - t * h + t)
    (hF4 : 0 < k * (t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h)))) +
      e * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))) :
    0 ≤ ⟪x 1 - x 4, Y N (-(t * (a * (1 - k) - c * (1 - h))) + (a * e + b * c) * (s - 1)) (t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h))))
      ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))⟫ := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hmu := H.x4F2
  have g0 := mul_nonneg hM.le (sub_nonneg.2 hF0)
  have gd := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have g3 := mul_pos H.x5F2 H.x0F7
  have g6 := mul_pos hmu H.x2F7
  have g8 := mul_pos hsg T6
  have g7 := H.x0F7
  unfold D3 at hD
  set v : Fin 3 → ℝ := ![-(t * (a * (1 - k) - c * (1 - h))) + (a * e + b * c) * (s - 1),
    t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h))),
    (s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))] with hvd
  have r := row_gen N hN ha2 hb0 L 0 (v := v) (d := ![a + 1, -b, -h]) (fun i => ?_) 1
  · exact r
  · fin_cases i
    all_goals first
      | (left; simp [rimSgn, ffp, hvd]; linarith only [hD, g3, hF4, hr2, g6, g8])
      | (right; constructor
         · refine le_of_eq ?_; simp [rimSgn, ffp, hvd]; ring
         · simp [rimSgn, ffp]; linarith)
      | (right; constructor
         · simp [rimSgn, ffp, hvd]; linarith
         · simp [rimSgn, ffp]; linarith)

/-- **`0 ≤ (1 - t) ⟪B, B⟫ + t ⟪B, C⟫`**, i.e. `0 ≤ ⟪x1 - x4, x4 - x6⟫`: the row 1, 4 of the rim 0143 at the line of the facets 023 and 346. -/
private theorem row_Dc (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (hD : D3 a b h c e k s t < 0)
    (hr2 : (s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) < 0)
    (T6 : 0 < s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c))
    (hF0 : t * (1 + c - k) - (s - 1) * e ≤ t * a + (s - 1) * b - t * h + t)
    (hF4 : 0 < k * (t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h)))) +
      e * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))) :
    0 ≤ (1 - t) * ⟪x 4 - x 6, x 4 - x 6⟫ + t * ⟪x 4 - x 6, x 5 - x 6⟫ := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  refine bound_BC N hOB L H ht1 (by linarith) (by simp [ffp]; ring) ?_ (row_Drc N hN ha2 hb0 L H hD hr2 T6 hF0 hF4)
  have g8 := mul_pos hsg T6
  simp [ffp]; linarith

theorem w3c_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hg : k ≤ 1 + c) (hb : b - 1 < a - h)
    (T6 : 0 < s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c))
    (R : RegionW3c a b h c e k s t) : False := by
  obtain ⟨hJ, hu1, hu2, hK3, hm1, hm2, hF0, hF4⟩ := R
  have ha := H.ha
  have hc := H.hc
  have he := H.he
  have hh := H.hh
  have hs := H.hs
  have ht := H.ht
  have hk0 := H.hk
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hhc := mul_pos hh hc
  have hch := mul_nonneg hc.le (sub_nonneg.2 h1)
  have hk1 : 1 < k := by
    by_contra hk
    push Not at hk
    linarith [mul_nonneg ha.le (sub_nonneg.2 hk)]
  have hq : a * (1 - k) - c * (1 - h) < 0 := by linarith
  have hL : h < a := by
    have p := mul_le_mul_of_nonneg_left (by linarith : k - 1 ≤ c) ha.le
    exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hJ p) hc.le
  have hZ := H.x0F4
  have hH : 0 < k * b + h * e := add_pos (mul_pos hk0 H.hb) (mul_pos hh he)
  have hD := Triangle.D3_neg H hL h1 hb hJ.le
  have hr2 : (s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) < 0 := by
    have b1 := mul_pos H.hb (sub_pos.2 hk1)
    have b2 := mul_pos he hh
    have b3 := mul_nonneg he.le (sub_nonneg.2 h1)
    have b4 := mul_pos ht (sub_pos.2 hJ)
    have b6 := mul_pos ht hhc
    rcases le_total 1 s with hs1 | hs1
    · have c1 := mul_nonneg (sub_nonneg.2 hs1) (by linarith : 0 ≤ e - (b * (1 - k) + e * (1 - h)))
      have c2 := H.x2F7
      have c3 := mul_pos ht (sub_pos.2 hk1)
      linarith
    · have c1 : (1 - s) * b < t * a := by
        have d1 := mul_nonneg (sub_nonneg.2 hs1) (mul_pos hh he).le
        exact lt_of_mul_lt_mul_left (by linarith : k * ((1 - s) * b) < k * (t * a)) hk0.le
      have c2 := mul_pos (sub_pos.2 c1) (sub_pos.2 hk1)
      have c3 := mul_nonneg (sub_nonneg.2 hs1) b3
      have c4 := mul_nonneg ht.le hch
      linarith
  have hC := row12_C N hN ha2 hb0 L H ht1 h1 hg hq hu1.le
  have hDB := row_Dc N hN hOB ha2 hb0 L H ht1 hD hr2 T6 hF0 hF4
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  -- the failure at `vW`
  have hv21 : ⟪x 2, Y N (k * a - h * c) (-(k * b + h * e)) 0⟫ ≤ ⟪x 1, Y N (k * a - h * c) (-(k * b + h * e)) 0⟫ := by
    by_contra hcon
    push Not at hcon
    exact core_false N hN hOB ha2 hb0 L H h1 hg hb T6 hJ hu1 hu2 hcon hK3
  obtain ⟨al, hal⟩ : ∃ al, al = (1 - t) * (1 + c - k) + s * e := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be, be = t * (1 + c - k) - (s - 1) * e := ⟨_, rfl⟩
  have hbe0 : 0 < be := by rw [hbe]; exact H.x2F7
  have hg0 : 0 ≤ 1 + c - k := by linarith
  have hal0 : 0 < al := by
    have := mul_nonneg (sub_pos.2 ht1).le hg0
    have := mul_pos hs he
    linarith
  obtain ⟨u1, hu1d⟩ : ∃ u1, u1 = s * (k * b + h * e) - (1 - t) * (k * a - h * c) := ⟨_, rfl⟩
  obtain ⟨u2, hu2d⟩ : ∃ u2, u2 = (1 - s) * (k * b + h * e) - t * (k * a - h * c) := ⟨_, rfl⟩
  rw [← hu1d] at hu1 hm1
  have hu2' : u2 ≤ 0 := by rw [hu2d]; exact hu2
  have hYv : (s + t - 1) • Y N (k * a - h * c) (-(k * b + h * e)) 0 = -(u1 • (x 4 - x 6) + u2 • (x 5 - x 6)) := by
    have hY := frame_Y N L (k * a - h * c) (-(k * b + h * e)) 0
    have e8 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e)) 0 8 = u1 := by rw [hu1d]; simp [ffp]; ring
    have e7 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e)) 0 7 = u2 := by rw [hu2d]; simp [ffp]; ring
    rw [e8, e7, mul_zero, zero_smul, zero_add] at hY
    exact hY
  have hYw : (s + t - 1) • Y N (1 + c - k) e 0 = al • (x 4 - x 6) + be • (x 5 - x 6) := by
    have hY := frame_Y N L (1 + c - k) e 0
    have e8 : ffp a b h c e k s t (1 + c - k) e 0 8 = -al := by rw [hal]; simp [ffp]; ring
    have e7 : ffp a b h c e k s t (1 + c - k) e 0 7 = -be := by rw [hbe]; simp [ffp]; ring
    rw [e8, e7, mul_zero, zero_smul, zero_add] at hY
    rw [hY]; module
  -- the rim 02465 at `w`
  have hm := modesV N hN L (v := ![1 + c - k, e, 0]) (d := ![0, 0, 1]) (fun i => by
    have p0 := mul_nonneg hH.le hg0
    have p0' := mul_pos hZ he
    have p1 := mul_nonneg hh.le hg0
    have p2 := mul_pos (sub_pos.2 hk1) H.x4F2
    have p3 := mul_pos (sub_pos.2 hk1) (by linarith : 0 < a + 1 - b - h)
    have p3' := H.x2F3
    have p4 := mul_pos hk0 he
    have p7 := H.x2F7
    have p8 := mul_nonneg (sub_pos.2 ht1).le hg0
    have p8' := mul_pos hs he
    fin_cases i
    · left; simp [upV, ffp]; linarith
    · right; constructor
      · simp [upV, ffp]; linarith
      · simp [upV, ffp]; exact ha
    · left; simp [upV, ffp]; linarith
    · left; simp [upV, ffp]; linarith
    · left; simp [upV, ffp]; linarith
    · right; constructor <;> simp [upV, ffp]
    · right; constructor
      · refine le_of_eq ?_; simp [upV, ffp]; ring
      · simp [upV, ffp]; exact he
    · left; simp [upV, ffp]; linarith
    · left; simp [upV, ffp]; linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hm
  obtain ⟨Yv, hYvd⟩ : ∃ Yv, Yv = Y N (k * a - h * c) (-(k * b + h * e)) 0 := ⟨_, rfl⟩
  obtain ⟨Yw, hYwd⟩ : ∃ Yw, Yw = Y N (1 + c - k) e 0 := ⟨_, rfl⟩
  rw [← hYvd] at hYv hv21
  rw [← hYwd] at hYw hm
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
  have h0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by simpa [rimCpt] using coord N L 0
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have v14 : (s + t - 1) • (x 1 - x 4) = (1 - t) • (x 4 - x 6) + t • (x 5 - x 6) := by
    rw [h46, h56, show x 1 - x 4 = -(x 4 - x 1) by abel]; module
  have v50 : ((s + t - 1) * k) • (x 5 - x 0) = -(((s + t - 1) * h) • (x 2 - x 1)) + (-(s * k - u1)) • (x 4 - x 6) +
      ((s - 1) * k + u2) • (x 5 - x 6) := by
    rw [h46, h56, show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, h0, h2, hu1d, hu2d]; module
  -- `x2 - x1` at `-w`
  have b12 : 0 ≤ u1 * ⟪x 2 - x 1, x 4 - x 6⟫ + u2 * ⟪x 2 - x 1, x 5 - x 6⟫ := by
    have e1 : (s + t - 1) * ⟪x 2 - x 1, Yv⟫ = -(u1 * ⟪x 2 - x 1, x 4 - x 6⟫ + u2 * ⟪x 2 - x 1, x 5 - x 6⟫) := by
      rw [← real_inner_smul_right, hYv, inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have e2 : ⟪x 2 - x 1, Yv⟫ ≤ 0 := by rw [inner_sub_left]; linarith
    linarith [mul_nonneg hsg.le (neg_nonneg.2 e2)]
  have c12 : 0 ≤ ⟪x 2 - x 1, x 5 - x 6⟫ := by rw [← neg_sub (x 1) (x 2), inner_neg_left]; linarith
  have w12 : 0 ≤ ⟪x 2 - x 1, Yw⟫ := by
    have e1 : (s + t - 1) * ⟪x 2 - x 1, Yw⟫ = al * ⟪x 2 - x 1, x 4 - x 6⟫ + be * ⟪x 2 - x 1, x 5 - x 6⟫ := by
      rw [← real_inner_smul_right, hYw, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have p1 := mul_nonneg hal0.le b12
    have p2 := mul_nonneg (mul_pos hbe0 hu1).le c12
    have p3 := mul_nonneg (mul_nonneg hal0.le (neg_nonneg.2 hu2')) c12
    have p4 : 0 ≤ (u1 * (s + t - 1)) * ⟪x 2 - x 1, Yw⟫ := by
      rw [mul_assoc, e1]; linarith
    exact nonneg_of_mul_nonneg_right p4 (mul_pos hu1 hsg)
  -- `t w = be (x1 - x4) + e (x4 - x6)`
  have htw : (t * (s + t - 1)) • Yw = (be * (s + t - 1)) • (x 1 - x 4) + (e * (s + t - 1)) • (x 4 - x 6) := by
    rw [mul_smul, hYw, mul_smul be, v14, hal, hbe]; module
  have hDBx : 0 ≤ ⟪x 4 - x 6, x 1 - x 4⟫ := by
    have e1 : (s + t - 1) * ⟪x 4 - x 6, x 1 - x 4⟫ = (1 - t) * ⟪x 4 - x 6, x 4 - x 6⟫ + t * ⟪x 4 - x 6, x 5 - x 6⟫ := by
      rw [← real_inner_smul_right, v14, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact nonneg_of_mul_nonneg_right (by rw [e1]; exact hDB) hsg
  have hPB : 0 < ⟪x 4 - x 6, Yw⟫ := by
    have e1 : (t * (s + t - 1)) * ⟪x 4 - x 6, Yw⟫ = (be * (s + t - 1)) * ⟪x 4 - x 6, x 1 - x 4⟫ + (e * (s + t - 1)) * ⟪x 4 - x 6, x 4 - x 6⟫ := by
      rw [← real_inner_smul_right, htw, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    refine (mul_pos_iff_of_pos_left (mul_pos ht hsg)).1 ?_
    rw [e1]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos hbe0 hsg).le hDBx) (mul_pos (mul_pos he hsg) hBB)
  have hP14 : 0 < ⟪x 1 - x 4, Yw⟫ := by
    have hDD : 0 < ⟪x 1 - x 4, x 1 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    have e1 : (t * (s + t - 1)) * ⟪x 1 - x 4, Yw⟫ = (be * (s + t - 1)) * ⟪x 1 - x 4, x 1 - x 4⟫ + (e * (s + t - 1)) * ⟪x 1 - x 4, x 4 - x 6⟫ := by
      rw [← real_inner_smul_right, htw, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [real_inner_comm (x 4 - x 6) (x 1 - x 4)] at e1
    refine (mul_pos_iff_of_pos_left (mul_pos ht hsg)).1 ?_
    rw [e1]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hbe0 hsg) hDD) (mul_nonneg (mul_pos he hsg).le hDBx)
  rcases hm with hm | hm | ⟨hm, hm'⟩
  · rw [inner_sub_left] at hPB; linarith
  · rw [inner_sub_left] at hP14 w12; linarith
  · have hPC : 0 ≤ ⟪x 5 - x 6, Yw⟫ := by rw [inner_sub_left]; linarith
    have e1 : ((s + t - 1) * k) * ⟪x 5 - x 0, Yw⟫ = -((s + t - 1) * h * ⟪x 2 - x 1, Yw⟫) + (-(s * k - u1)) * ⟪x 4 - x 6, Yw⟫ +
        ((s - 1) * k + u2) * ⟪x 5 - x 6, Yw⟫ := by
      rw [← real_inner_smul_left, v50, inner_add_left, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    have p0 : 0 ≤ ⟪x 5 - x 0, Yw⟫ := by rw [inner_sub_left]; linarith
    have p1 := mul_nonneg (mul_pos hsg hk0).le p0
    have p2 := mul_nonneg (mul_pos hsg hh).le w12
    have p3 := mul_pos (sub_pos.2 hm1) hPB
    have p4 := mul_nonneg (by rw [hu2d]; linarith : 0 ≤ -((s - 1) * k + u2)) hPC
    linarith
/-- **The wall `J < 0` on the tie `t c = s e`**, for `1 ≤ s` (P2a). -/
def WallJTieN (N : NF29 x) : Prop :=
  1 ≤ N.s → N.h0 * -N.a2 ≤ -N.a0 * (N.h2 - 1) → N.t * -N.a2 = N.s * -N.b2 → False

theorem wallJTie_of (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht1 : N.t < 1)
    (hMH : ChamberMH.WallMHN N) : WallJTieN N := by
  intro hs1 hJ htie
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have H := cvx_of N hD.ha2 hD.hb0
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hhc := mul_pos H.hh H.hc
  have hk1 : 1 < N.h2 := by
    by_contra hk; push Not at hk
    nlinarith [mul_nonneg H.ha.le (sub_nonneg.2 hk)]
  have hhk : N.h0 < N.h2 := by linarith
  have hq : -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) := by nlinarith [H.hc]
  have hg : 0 < 1 + -N.a2 - N.h2 := by
    refine pos_of_mul_pos_right (a := N.t) ?_ H.ht.le
    linarith [H.x2F7, mul_nonneg (sub_nonneg.2 hs1) H.he.le]
  have hah : N.h0 < -N.a0 := by
    have p := mul_lt_mul_of_pos_left (show N.h2 - 1 < -N.a2 by linarith) H.hh
    nlinarith [mul_pos H.hh (sub_pos.2 hk1)]
  have hM := hMH hs1 hq hhk
  have hM' : N.h2 * N.b0 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by linarith
  have hsne : N.s ≠ 0 := H.hs.ne'
  have hcm : -N.a2 = N.s * (-N.a2 / N.s) := by field_simp
  have hem : -N.b2 = N.t * (-N.a2 / N.s) := by
    rw [mul_div_assoc', htie]; field_simp
  rcases hJ.lt_or_eq with hJ' | hJ'
  · obtain ⟨r0, r4, r34⟩ := ChamberJ.rowsD N hN hD.ha2 hD.hb0 L H hg hah hJ
    have hb := ChamberJ.belowJ N L H hM' r0 r4 r34
    have hNn : 0 < N.t * (N.h2 * -N.a0 - N.h0 * -N.a2) + (N.s - 1) * (N.h2 * N.b0 + N.h0 * -N.b2) :=
      add_pos_of_pos_of_nonneg (mul_pos H.ht H.x0F4)
        (mul_nonneg (sub_nonneg.2 hs1) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)).le)
    rcases le_or_gt (N.s * (N.h2 * N.b0 + N.h0 * -N.b2) - (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2)) 0 with hL | hL
    · exact absurd (ChamberJ.rowsQ N hN hD.ha2 hD.hb0 L H hg hhk hNn hL) (not_le.2 hb)
    · have hF0 := ChamberHA.y2_le N hN hD hhk
      have hY : Y N (1 + -N.a2) (-N.b2) (-N.h2) = x 2 - x 4 := by
        simp only [Y]; rw [N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have hE24 : 0 ≤ (1 + -N.a2) * (1 - N.b0 - N.h0) + -N.a0 * (N.h2 - -N.b2) := by
        by_contra hneg
        push Not at hneg
        refine (edgeTieResid N hN hD).live.2.2.1 ⟨?_, ?_⟩
        · rw [← hY, QuadView.inner_N_Y L]
          refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_
          simp [ffp]; linarith only [hah, hJ']
        · rw [← hY, QuadView.inner_N_Y L]
          refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_
          simp [ffp]; linarith
      have i1 := inside N L (i := 2) (j := 3) (p := 6) (by decide) (by decide)
      simp [ffp, rimCpt] at i1
      exact w3c_false N hN hD.hOB hD.ha2 hD.hb0 L H ht1 h1 (by linarith) (by linarith [N.t345_0]) (by linarith)
        (w3c_of_tie H ht1 hs1 hcm hem hah hJ' hL hF0 hE24)
  · exact Edge23.wallJ23_false N hN hD.ha2 hD.hb0 hD.hOB h1 (j23_of_tie H hcm hem hah hM' hJ'.symm)

end geom

end Minimality.H29.WallJTie
