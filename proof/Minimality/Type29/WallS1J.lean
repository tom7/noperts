module

public import MathlibSubset
public import Minimality.Type29.Chamber
public import Minimality.Type29.TieKC
public import Minimality.Type29.WallJTie

/-!
# Type 29: the wall `J ≤ 0` for `s < 1` (piece P2b of the cases off the main side)

Letters `a = -a0, b = b0, h = h0, c = -a2, e = -b2, k = h2, s, t`; `J = a (k - 1) - h c`, `K = k a - h c`, `H = k b + h e`,
`M = a e + b c`, `Nj = t K + (s - 1) H`, `L = s H - (1 - t) K`, `F0 = t (a - h - c + k) + (s - 1) (b + e)`.
For `s < 1` and `0 < J` (so `1 < k`, `h < k`, `q < 0`, `h < a`, `H < M` by `ChamberHA.WallHAN`, `k < 1 + c` by `TieKC`):

* `Nj ≤ 0` (tie or not): `F0 < 0`, against `ChamberHA.y2_le` (the edge cell E02a).  With `G = t (c - k) + (1 - s) e`:
  `H G = t k (M - H) - e Nj > 0` and `k F0 = Nj - (k - h) G`.
* `0 < Nj`, so (by the hypothesis) `t c = s e`:
  - `L ≤ 0`: `ChamberJ.rowsD`/`belowJ` give `⟪D, Q⟫ < 0`, `ChamberJ.rowsQ` gives `0 ≤ ⟪D, Q⟫`.
  - `0 < L`: `WallJTie.RegionW3c` holds (`w3c_of_tie_lt`, the `s < 1` twin of `WallJTie.w3c_of_tie`; `hu2` is `0 ≤ Nj`,
    `hm2` is `(s - 1) k - Nj ≤ 0`, `1 + m - k > 1 + c - k > 0` for `c = s m`), and `WallJTie.w3c_false` closes.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

namespace Minimality.H29.WallS1J
open Minimality.H29.Edge34 Minimality.H29.RimCerts12 Minimality.H29.RimW Minimality.H29.RimV Minimality.H29.WallJTie

section scalar
variable {a b h c e k s t m : ℝ}

/-- **`Nj ≤ 0` forces `F0 < 0`** (for `h < k`, `H < M`; no sign of `s - 1`, `a` or `J` is needed). -/
private theorem f0_neg_of_nj (hb : 0 < b) (hh : 0 < h) (he : 0 < e) (hk : 0 < k) (ht : 0 < t)
    (hhk : h < k) (hM : k * b + h * e < a * e + b * c)
    (hNj : t * (k * a - h * c) + (s - 1) * (k * b + h * e) ≤ 0) :
    t * (a - h - c + k) + (s - 1) * (b + e) < 0 := by
  have hH : 0 < k * b + h * e := add_pos (mul_pos hk hb) (mul_pos hh he)
  have e1 : (k * b + h * e) * (t * (c - k) + (1 - s) * e) =
      t * k * ((a * e + b * c) - (k * b + h * e)) - e * (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) := by ring
  have p1 := mul_pos (mul_pos ht hk) (sub_pos.2 hM)
  have p2 := mul_nonpos_iff.2 (Or.inl ⟨he.le, hNj⟩)
  have hG : 0 < t * (c - k) + (1 - s) * e := by
    have : 0 < (k * b + h * e) * (t * (c - k) + (1 - s) * e) := by rw [e1]; linarith
    exact pos_of_mul_pos_right this hH.le
  have e2 : k * (t * (a - h - c + k) + (s - 1) * (b + e)) =
      (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) - (k - h) * (t * (c - k) + (1 - s) * e) := by ring
  have p3 := mul_pos (sub_pos.2 hhk) hG
  have : k * (t * (a - h - c + k) + (s - 1) * (b + e)) < 0 := by rw [e2]; linarith
  exact neg_of_mul_neg_right this hk.le

/-- **`RegionW3c` on the tie** `c = s m`, `e = t m`, for `s < 1`, `0 < J`, `0 < Nj`, `0 < L`, `F0 ≥ 0` (E02a), `F1 ≥ 0` (E24). -/
private theorem w3c_of_tie_lt (H : Cvx a b h c e k s t) (ht1 : t < 1) (hs1 : s < 1) (hc : c = s * m) (he : e = t * m) (hah : h < a)
    (hg : 0 < 1 + c - k) (hJ : h * c < a * (k - 1))
    (hNj : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e))
    (hu1 : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hF0 : t * (1 + c - k) - (s - 1) * e ≤ t * a + (s - 1) * b - t * h + t)
    (hE24 : 0 ≤ (1 + c) * (1 - b - h) + a * (k - e)) : RegionW3c a b h c e k s t := by
  have ha := H.ha
  have hb := H.hb
  have hh := H.hh
  have hk := H.hk
  have hs := H.hs
  have ht := H.ht
  have h08 := H.x0F8
  have hm : 0 < m := by
    have := H.hc; rw [hc] at this; exact pos_of_mul_pos_right this hs.le
  have hk1 : 1 < k := by
    by_contra hk1; push Not at hk1
    linarith only [mul_nonneg ha.le (sub_nonneg.2 hk1), mul_pos hh H.hc, hJ, ha, hk1, hh]
  subst hc he
  have hd1 : 0 < 1 + m - k := by linarith only [mul_pos hm (sub_pos.2 hs1), hg, hm, hs1]
  have hJ' := sub_pos.2 hJ
  refine ⟨hJ, hu1, ?_, ?_, ?_, ?_, hF0, ?_⟩
  · linarith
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
  · -- `(s - 1) k - Nj ≤ 0`
    have := mul_pos (sub_pos.2 hs1) hk
    linarith
  · -- `F4 = t (m F0 + (1 + d) (m t h + b k))`
    have e1 : k * (t * ((a * (t * m) + b * (s * m)) + (b * (1 - k) + t * m * (1 - h)))) +
        t * m * ((s - 1) * (b * (1 - k) + t * m * (1 - h)) + t * (a * (1 - k) - s * m * (1 - h))) =
        t * (m * ((t * a + (s - 1) * b - t * h + t) - (t * (1 + s * m - k) - (s - 1) * (t * m))) + (1 + m - k) * (m * t * h + b * k)) := by ring
    rw [e1]
    have p1 := mul_nonneg hm.le (sub_nonneg.2 hF0)
    have p2 := mul_pos hd1 (add_pos (mul_pos (mul_pos hm ht) hh) (mul_pos hb hk))
    exact mul_pos ht (by linarith)

end scalar

section geom
variable {x : Fin 7 → ℝ³}

/-- **The wall `J ≤ 0` for `s < 1`** (P2b): `s < 1`, `0 < J` and (`t c = s e` or `Nj ≤ 0`) is empty. -/
def WallS1JN (N : NF29 x) : Prop :=
  N.s < 1 → N.h0 * -N.a2 < -N.a0 * (N.h2 - 1) →
    (N.t * -N.a2 = N.s * -N.b2 ∨
      N.t * (N.h2 * -N.a0 - N.h0 * -N.a2) + (N.s - 1) * (N.h2 * N.b0 + N.h0 * -N.b2) ≤ 0) → False

private theorem wallS1J_of (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht1 : N.t < 1)
    (hHA : ChamberHA.WallHAN N) : WallS1JN N := by
  intro hs1 hJ hor
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have H := cvx_of N hD.ha2 hD.hb0
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hhc := mul_pos H.hh H.hc
  have hk1 : 1 < N.h2 := by
    by_contra hk; push Not at hk
    nlinarith [mul_nonneg H.ha.le (sub_nonneg.2 hk)]
  have hhk : N.h0 < N.h2 := by linarith
  have hq : -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) := by nlinarith [H.hc]
  have hg : 0 < 1 + -N.a2 - N.h2 := by linarith [TieKC.wallKC_of N hN hD ht1 hHA hs1]
  have hah : N.h0 < -N.a0 := by
    have p := mul_lt_mul_of_pos_left (show N.h2 - 1 < -N.a2 by linarith) H.hh
    nlinarith [mul_pos H.hh (sub_pos.2 hk1)]
  have hM := hHA.hM hs1 hq hhk
  have hM' : N.h2 * N.b0 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by linarith
  have hF0 := ChamberHA.y2_le N hN hD hhk
  rcases le_or_gt (N.t * (N.h2 * -N.a0 - N.h0 * -N.a2) + (N.s - 1) * (N.h2 * N.b0 + N.h0 * -N.b2)) 0 with hNj | hNn
  · have := f0_neg_of_nj H.hb H.hh H.he H.hk H.ht hhk hM' hNj
    linarith
  have htie : N.t * -N.a2 = N.s * -N.b2 := hor.resolve_right (not_le.2 hNn)
  have hsne : N.s ≠ 0 := H.hs.ne'
  have hcm : -N.a2 = N.s * (-N.a2 / N.s) := by field_simp
  have hem : -N.b2 = N.t * (-N.a2 / N.s) := by
    rw [mul_div_assoc', htie]; field_simp
  obtain ⟨r0, r4, r34⟩ := ChamberJ.rowsD N hN hD.ha2 hD.hb0 L H hg hah hJ.le
  have hb := ChamberJ.belowJ N L H hM' r0 r4 r34
  rcases le_or_gt (N.s * (N.h2 * N.b0 + N.h0 * -N.b2) - (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2)) 0 with hL | hL
  · exact absurd (ChamberJ.rowsQ N hN hD.ha2 hD.hb0 L H hg hhk hNn hL) (not_le.2 hb)
  · have hY : Y N (1 + -N.a2) (-N.b2) (-N.h2) = x 2 - x 4 := by
      simp only [Y]; rw [N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have hE24 : 0 ≤ (1 + -N.a2) * (1 - N.b0 - N.h0) + -N.a0 * (N.h2 - -N.b2) := by
      by_contra hneg
      push Not at hneg
      refine (edgeTieResid N hN hD).live.2.2.1 ⟨?_, ?_⟩
      · rw [← hY, QuadView.inner_N_Y L]
        refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_
        simp [ffp]; linarith only [hJ, hah]
      · rw [← hY, QuadView.inner_N_Y L]
        refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_
        simp [ffp]; linarith
    have i1 := inside N L (i := 2) (j := 3) (p := 6) (by decide) (by decide)
    simp [ffp, rimCpt] at i1
    exact w3c_false N hN hD.hOB hD.ha2 hD.hb0 L H ht1 h1 (by linarith) (by linarith [N.t345_0]) (by linarith)
      (w3c_of_tie_lt H ht1 hs1 hcm hem hah (by linarith) hJ hNn hL hF0 hE24)

/-- **P2b in the shape of `Type29.Final.openP2b`**: `s < 1`, `q < 0`, `J ≥ 0` is empty, given the root walls `Chamber.WallsN`
(`J = 0` needs `1 < s` by `WallsN.hs`), `ChamberHA.WallHAN` and `ChamberJ.WallJN` (`J > 0` gives the tie or `Nj ≤ 0`; its middle
case `a2 + h2 = 1` is killed by `TieKC.wallKC_of`). -/
theorem openP2b_of (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hs : N.s < 1) (hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0) (hJ : N.h0 * -N.a2 ≤ -N.a0 * (N.h2 - 1))
    (hWs : Chamber.WallsN N) (hHA : ChamberHA.WallHAN N) (hWJ : ChamberJ.WallJN N) : False := by
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have H := cvx_of N hD.ha2 hD.hb0
  have hhk : N.h0 < N.h2 := Edge34.hk_of H h1 hq
  have hqle : -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) := by linarith only [hq]
  have hah := hHA.ha hqle hhk
  have hM := hHA.hM hs hqle hhk
  rcases hJ.lt_or_eq with hJ' | hJ0
  · refine wallS1J_of N hN hD ht hHA hs hJ' ?_
    rcases hWJ hqle hhk hJ with htie | ⟨_, hkc⟩ | hNj
    · exact Or.inl htie
    · have := TieKC.wallKC_of N hN hD ht hHA hs; linarith only [this, hkc]
    · exact Or.inr hNj
  · have := hWs.hs hah hM (by linarith only [hJ0]) hqle
    linarith only [this, hs]

end geom

end Minimality.H29.WallS1J
