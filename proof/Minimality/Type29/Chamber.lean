module

public import MathlibSubset
public import Minimality.Type29.TieHK

/-!
# Type 29: walls of the chamber

Simple inequalities that hold on the whole open region.  They follow from the cells, the edge cells and the rows at the edge 34.
Letters: `a = -a0`, `b = b0`, `h = h0`, `c = -a2`, `e = -b2`, `k = h2`;  `q = a (1 - k) - c (1 - h)`,  `J = a (k - 1) - h c`,  `H = b k + h e`,  `M = a e + b c`.

* `q ≤ 0` unless `s = 1`: cell V for `s < 1`, the edge cell `E15a2` for `1 < s`.
* `h < k` unless `s = 1` or `h = k = 1`: `k q = (1 - k) (k a - h c) + c (h - k)`.
* `1 < s` if `J ≤ 0`, `q ≤ 0`, `h < a`, `H < M` (`s_le_one_false`).  For `s ≤ 1` the common direction of the facets 015 and 023 is in the closed cone of the rim 0143, which gives the row
  `3, 4` there.  In both cases of the exchange of 3 and 4 a combination with the row of `x0, x5` or of `x2, x0` is refuted by `OB6`.
* `h ≤ a` if `0 ≤ J`: `h c ≤ a (k - 1) ≤ a c`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

namespace Minimality.H29.Chamber
open Minimality.H29.Edge34 Minimality.EdgeTie

/-- **The walls of the chamber.** -/
structure Walls (a b h c e k s : ℝ) : Prop where
  hq : s ≠ 1 → a * (1 - k) ≤ c * (1 - h)
  hk : s ≠ 1 → h < k ∨ h = 1 ∧ k = 1
  hs : h < a → b * k + h * e < a * e + b * c → a * (k - 1) ≤ h * c → a * (1 - k) ≤ c * (1 - h) → 1 < s
  ha : h * c ≤ a * (k - 1) → h ≤ a

section geom
variable {x : Fin 7 → ℝ³}

/-- `Walls` in the letters of the normal form. -/
def WallsN (N : NF29 x) : Prop := Walls (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s

/-- **`1 < s`** for `a (k - 1) ≤ h c`, `q ≤ 0`, `h < a`, `H < M`, `h < k`.  The view is the common direction of the facets 015 and 023. -/
theorem s_le_one_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hhk : h < k) (hL : h < a) (hM : b * k + h * e < a * e + b * c)
    (hq : a * (1 - k) - c * (1 - h) ≤ 0) (hJ : a * (k - 1) ≤ h * c) (hs : s ≤ 1) : False := by
  have hM0 : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hX := H.x5F2
  have r8 : 0 < (1 - t) * a - s * b - s * h + s := H.x0F8
  have hs' := sub_nonneg.2 hs
  have hq' := neg_nonneg.2 hq
  have i6 := mul_nonneg H.x24.le (sub_nonneg.2 hJ)
  have f4 : 0 < (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) * k + h * (a * (1 - k) - c * (1 - h)) * e := by
    refine (mul_pos_iff_of_pos_left (mul_pos hM0 H.x4F2)).1 ?_
    linarith [mul_pos (mul_pos H.he H.x4F2) (mul_pos H.x0F4 hM0), mul_nonneg (mul_pos (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)) hM0).le i6]
  have f8 : 0 < -((1 - t) * (a * (a * (1 - k) - c * (1 - h)))) + s * ((h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + h * (a * (1 - k) - c * (1 - h))) := by
    refine (mul_pos_iff_of_pos_left (mul_pos H.ha H.hh)).1 ?_
    linarith [mul_pos (mul_pos H.hs H.hh) (mul_pos H.ha H.x2F3), mul_nonneg (mul_pos H.ha r8).le (mul_nonneg H.hh.le hq')]
  have f7 : 0 ≤ (1 - s) * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) - (a - h) * t * (a * (1 - k) - c * (1 - h)) := by
    linarith [mul_nonneg hs' (add_pos_of_pos_of_nonneg (mul_pos H.ha H.he) (mul_nonneg H.hb.le (sub_nonneg.2 hJ))).le,
      mul_nonneg (mul_pos (sub_pos.2 hL) H.ht).le hq']
  have r : 0 ≤ ⟪x 3 - x 4, Y N (-(a * (a * (1 - k) - c * (1 - h)))) (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) (h * (a * (1 - k) - c * (1 - h)))⟫ := by
    rcases hq.lt_or_eq with hq0 | hq0
    · refine row_gen N hN ha2 hb0 L 0 (v := ![-(a * (a * (1 - k) - c * (1 - h))), h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)), h * (a * (1 - k) - c * (1 - h))])
        (d := ![0, 0, -1]) ?_ 3
      facing_lex [rimSgn] [mul_pos H.x0F4 hM0, mul_pos H.ha H.x2F3, mul_pos H.hh (neg_pos.2 hq0), H.ha, H.he, mul_pos (mul_pos (sub_pos.2 hL) H.ht) (neg_pos.2 hq0),
        mul_nonneg hs' (add_pos_of_pos_of_nonneg (mul_pos H.ha H.he) (mul_nonneg H.hb.le (sub_nonneg.2 hJ))).le]
    · have hv : 0 < h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)) := by
        rw [hq0, mul_zero, zero_mul, add_zero] at f4; exact pos_of_mul_pos_left f4 H.hk.le
      have hk1 : 0 ≤ 1 - k := nonneg_of_mul_nonneg_right (a := a) (by linarith [mul_nonneg H.hc.le (sub_nonneg.2 h1)]) H.ha
      have hla := sub_pos.2 hL
      rw [hq0]
      refine row_gen N hN ha2 hb0 L 0 (v := ![-(a * 0), h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)), h * 0]) (d := ![2 * a, 0, -(a + h)]) ?_ 3
      have z := mul_eq_zero_of_right (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) hq0
      generalize hv' : h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)) = v at hv z ⊢
      facing_lex [rimSgn] [mul_pos H.x0F4 hv, mul_pos H.ha hv, mul_pos H.hk hv, mul_pos H.hs hv, mul_nonneg hs' hv.le, mul_nonneg hk1 hv.le, mul_pos H.hc hv,
        H.ha, H.hh, mul_pos H.ha hla, mul_pos hM0 hla, mul_pos H.ht hla]
  rcases cases34 N hN hOB L hL hM with ⟨hC, h05, -⟩ | ⟨hC, h20, -⟩
  · -- the direction with `F8 = 0`
    have hβ : 0 ≤ s * ((a * e + b * c) + (a * (1 - k) - c * (1 - h))) - (a * (1 - k) - c * (1 - h)) * ((1 - t) * a - s * b - s * h + s) := by
      linarith [mul_pos H.hs hX, mul_nonneg hq' r8.le]
    have p := mul_pos H.hh (mul_pos H.hs hX)
    refine no_row34 N hOB L H (cone_row N one_pos r8.le hβ r h05 (one_mul _) (one_mul _) (one_mul _)) (by linarith) (by linarith) (Or.inl (by linarith)) (mul_nonneg ?_ hC)
    linarith [mul_nonneg hX.le (mul_nonneg (sub_pos.2 H.hst).le (by linarith [mul_nonneg H.hh.le hs'] : 0 ≤ a - h * s))]
  · -- the horizontal direction of the facets 1456 and 023
    have p8 := mul_pos H.x0F4 (F0_pos H ht1 h1 hhk hq)
    refine no_row34 N hOB L H (cone_row N one_pos (sub_pos.2 hhk).le (mul_nonneg hq' H.hh.le) r h20 (one_mul _) (one_mul _) (one_mul _)) (by linarith) (by linarith) (Or.inr (by linarith))
      (mul_nonneg_of_nonpos_of_nonpos ?_ hC)
    have a7 : 0 ≤ (1 - s) * (b * (1 - k) + e * (1 - h)) - t * (a * (1 - k) - c * (1 - h)) := by
      rcases le_or_gt 0 (b * (1 - k) + e * (1 - h)) with hp | hp
      · linarith [mul_nonneg hs' hp, mul_nonneg H.ht.le hq']
      · refine nonneg_of_mul_nonneg_right (a := 1 - t) ?_ (sub_pos.2 ht1)
        linarith [mul_pos H.ht (F0_pos H ht1 h1 hhk hq), mul_pos (sub_pos.2 H.hst) (neg_pos.2 hp)]
    linarith [mul_nonneg H.x0F4.le a7]

/-- `q ≤ 0` off the plane `s = 1`. -/
theorem g5_nonpos (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (hC : ¬ CellV N) (ht1 : N.t < 1)
    (h1 : N.h0 ≤ 1) (hg : N.a2 + N.h2 ≤ 1) (hs : N.s ≠ 1) : g5 N ≤ 0 := by
  by_contra hq
  push Not at hq
  have hq' := hq
  unfold g5 at hq'
  have hgl : N.a2 + N.h2 < 1 := by
    refine lt_of_le_of_ne hg fun h => ?_
    rw [show 1 - N.h2 = N.a2 by linarith] at hq'
    nlinarith [mul_nonneg (neg_pos.2 hD.ha2).le (sub_nonneg.2 h1), mul_pos (neg_pos.2 N.ha0) (neg_pos.2 hD.ha2)]
  rcases lt_or_gt_of_ne hs with h | h
  · exact hC ⟨h, ht1, hq, hgl⟩
  · refine (Minimality.EdgeStrata.no_edge_cell_live_of_nopert N hN hD).2.2.2.2.2.2 ⟨?_, ?_⟩
    · rw [facing_eq, slk15_2]; exact mul_pos (stageG_D2pos N) hq
    · rw [facing_eq, slk15_7]; exact mul_pos (stageG_D2pos N) (sub_pos.2 h)

theorem walls_of (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (hC : ¬ CellV N) (ht1 : N.t < 1)
    (hg : N.a2 + N.h2 ≤ 1) : WallsN N := by
  have h1 := Minimality.EdgeStrata.h0_le_one N hN hD
  have H := cvx_of N hD.ha2 hD.hb0
  have hq5 := g5_nonpos N hN hD hC ht1 h1 hg
  unfold g5 at hq5
  unfold WallsN
  have hq : N.s ≠ 1 → -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) := fun h => by linarith [hq5 h]
  have hg' : N.h2 - 1 ≤ -N.a2 := by linarith
  have hs1 : N.h0 < -N.a0 → N.b0 * N.h2 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 → -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) →
      -N.a0 * (N.h2 - 1) ≤ N.h0 * -N.a2 → N.s ≤ 1 → False := fun x1 x2 x3 =>
    s_le_one_false N hN hD.hOB hD.ha2 hD.hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ H ht1 h1 (TieHK.hk_lt N hN hD (by linarith)) x1 x2 (by linarith)
  clear hq5 hg hN hD hC
  generalize -N.a0 = a, N.b0 = b, N.h0 = h, -N.a2 = c, -N.b2 = e, N.h2 = k, N.s = s, N.t = t at *
  refine ⟨hq, fun h' => ?_, fun hL hM hJ hq' => ?_, fun hJ => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨hkh, hne⟩ := hc
    have q := mul_le_mul_of_nonneg_left (hq h') H.hk.le
    have i1 := mul_nonneg (sub_nonneg.2 (hkh.trans h1)) H.x0F4.le
    have i2 := mul_nonneg H.hc.le (sub_nonneg.2 hkh)
    have z1 : (1 - k) * (k * a - h * c) = 0 := by linarith
    have z2 : c * (h - k) = 0 := by linarith
    have k1 : k = 1 := by
      rcases mul_eq_zero.1 z1 with z | z
      · linarith
      · exact absurd z H.x0F4.ne'
    have k2 : h = k := by
      rcases mul_eq_zero.1 z2 with z | z
      · exact absurd z H.hc.ne'
      · linarith
    exact hne (k2.trans k1) k1
  · by_contra hs
    exact hs1 hL hM hq' hJ (not_lt.1 hs)
  · exact le_of_mul_le_mul_right (hJ.trans (mul_le_mul_of_nonneg_left hg' H.ha.le)) H.hc

end geom

end Minimality.H29.Chamber
