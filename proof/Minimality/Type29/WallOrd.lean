module

public import MathlibSubset
public import Minimality.Type29.TieHK
public import Minimality.Type29.ChamberHA

/-!
# Type 29: the order wall `(1 - t) K < s κ`

`K = k a - h c`, `κ = h (1 + e) - k (1 - b)`, `P = x3 - x4`.  Suppose `s κ ≤ (1 - t) K` on the main side (`1 ≤ s`, `q ≤ 0`, `J < 0`, `h < a`, `H < M`).

* `cellIII_of`: the part `(s - 1) κ + t K < 0` is in the cell III.
* Case B of the exchange (`order_false`): its two rows add up to the row at `(K, -κ, 0)`, which `OB6` refutes.  At the tie `s κ = (1 - t) K` all of these rows are zero,
  so case A holds as well.
* Case A (`caseA_false`), with `D = (1 - b)(1 + c - k) - (a - h) e`.  For `D ≤ 0` the common direction of 015 and 234 is in the closed cone of the rim 0143; its row is `≤ 0`, so the
  tilt towards `x4 - x5` has a row `0 ≤`, which `OB6` refutes.  For `0 < D` a row of the rim 1435 gives the row at `(a, 1 - b - h, 0)` or at `x6 - x4 = (s - 1, t, 0)`,
  and `OB6` refutes both.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

namespace Minimality.H29.WallOrd
open Minimality.H29.Edge34

/-- The part `(s - 1) κ + t K < 0` is in the cell III. -/
theorem cellIII_of {a b h c e k s t : ℝ} (H : Cvx a b h c e k s t) (hs : 1 ≤ s) (n7 : (s - 1) * (h * (1 + e) - k * (1 - b)) + t * (k * a - h * c) < 0) :
    k < 1 ∧ 0 < (1 + c - k) * (1 - b - h) - a * e := by
  have hK := H.x0F4
  have hs0 := sub_nonneg.2 hs
  have hA : 0 < k * (1 - b) - h * (1 + e) := by
    by_contra h'
    push Not at h'
    linarith [mul_nonneg hs0 (neg_nonneg.2 h'), mul_pos H.ht hK]
  have i1 : t * (k * a - h * c) < (s - 1) * (k * (1 - b) - h * (1 + e)) := by linarith
  have hs1 : 0 < s - 1 := pos_of_mul_pos_left ((mul_pos H.ht hK).trans i1) hA.le
  have hk1 : k < 1 := by
    by_contra h'
    push Not at h'
    have j1 : c * (k * (1 - b) - h * (1 + e)) < (e - (k - 1)) * (k * a - h * c) := by linarith [mul_pos H.hk H.x2F3]
    have j2 : 0 < e - (k - 1) := pos_of_mul_pos_left ((mul_pos H.hc hA).trans j1) hK.le
    have j3 : t * c * (k * a - h * c) < (s - 1) * (e - (k - 1)) * (k * a - h * c) := by
      linarith [mul_lt_mul_of_pos_left i1 H.hc, mul_lt_mul_of_pos_left j1 hs1]
    have j4 := lt_of_mul_lt_mul_right j3 hK.le
    linarith [H.x2F7, mul_nonneg hs1.le (sub_nonneg.2 h'), mul_nonneg H.ht.le (sub_nonneg.2 h')]
  refine ⟨hk1, ?_⟩
  have hg : 0 < 1 + c - k := by linarith [H.hc]
  have j1 : t * (e * (k * a - h * c)) < t * ((1 + c - k) * (k * (1 - b) - h * (1 + e))) := by
    linarith [mul_lt_mul_of_pos_left i1 H.he, mul_lt_mul_of_pos_right H.x2F7 hA]
  have j2 := lt_of_mul_lt_mul_left j1 H.ht.le
  refine pos_of_mul_pos_right (a := k) ?_ H.hk.le
  linarith [mul_pos (mul_pos H.hh (sub_pos.2 hk1)) (add_pos hg H.he)]

section geom
variable {x : Fin 7 → ℝ³}

/-- **Case A of the exchange is impossible** for `a (k - 1) < h c`, `h < a`, `1 ≤ s` and `K' < K`. -/
theorem caseA_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hJ : a * (k - 1) < h * c) (hL : h < a) (hk : h ≤ k) (hs1 : 1 ≤ s)
    (hq : a * (1 - k) - c * (1 - h) ≤ 0) (h1 : h ≤ 1) (hg : 0 < 1 + c - k) (hF4 : k * b + h * e - k + h < k * a - h * c)
    (hC : 0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫) (r1 : 0 ≤ ⟪x 3 - x 4, Y N (-a) (b - 1) h⟫) (r2 : 0 ≤ ⟪x 3 - x 4, Y N (c - a) (b + e) (h - k)⟫) : False := by
  have hLp := sub_pos.2 hL
  have hs' := sub_nonneg.2 hs1
  have hJ' := sub_pos.2 hJ
  have hsg := sub_pos.2 H.hst
  have hcr := mul_pos H.hh H.x2F3
  have hF := mul_pos hg (sub_pos.2 hF4)
  have han : 0 < a + (1 - b - h) := by rw [L.ha, L.hb, L.hh]; linarith [N.t345_0]
  rcases le_or_gt ((1 - b) * (1 + c - k)) ((a - h) * e) with hD | hD
  · -- the line of 015 and 234, in the cone of 0143, with a tilt towards `x4 - x5`
    have hD' := sub_nonneg.2 hD
    have hZh : 0 < k * a - h * c - h := pos_of_mul_pos_right (a := (1 + c - k) + e) (by linarith [mul_nonneg H.hk.le hD']) (add_pos hg H.he).le
    have y1 : ⟪x 3 - x 4, Y N 0 1 0⟫ ≤ 0 := by
      by_contra hc
      exact no_row34 N hOB L H (not_le.1 hc).le le_rfl (by linarith [H.hs]) (Or.inr (by linarith [H.hs])) (mul_nonneg (by linarith) hC)
    have rv : ⟪x 3 - x 4, Y N (a * (1 + c - k)) (e * (a - h)) (-(h * (1 + c - k)))⟫ ≤ 0 := by
      rw [show Y N (a * (1 + c - k)) (e * (a - h)) (-(h * (1 + c - k))) = -((1 + c - k) • Y N (-a) (b - 1) h) + ((a - h) * e - (1 - b) * (1 + c - k)) • Y N 0 1 0 by
        unfold Y; module, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right]
      linarith [mul_nonneg hg.le r1, mul_nonneg hD' (neg_nonneg.2 y1)]
    refine no_row34 N hOB L H (w0 := -1) (w1 := 1) (w2 := 0) (row_lex N hN ha2 hb0 L 0 (v := ![a * (1 + c - k), e * (a - h), -(h * (1 + c - k))]) (d := ![-1, 1, 0])
      (d' := ![0, 0, 0]) ?_ 3 rv) le_rfl (by linarith) (Or.inr (by linarith)) (mul_nonneg (by linarith) hC)
    facing_lex [rimSgn] [mul_pos (add_pos (mul_pos hg H.hb) (mul_pos H.he hLp)) H.x0F4, mul_pos H.x4F2 hJ', mul_nonneg H.ha.le hD', mul_pos H.he hZh,
      mul_pos H.hh hg, mul_pos hLp H.x2F7, mul_pos hg H.x0F8, mul_nonneg H.hs.le hD', H.hh, H.he, H.hk, H.hst, han]
  · have hD' := sub_pos.2 hD
    have rB := cone_row N one_pos (sub_nonneg.2 hk) H.hh.le r1 r2 (w0 := -(k * a - h * c)) (w1 := k * b + h * e - k + h) (w2 := 0) (by ring) (by ring) (by ring)
    -- the row at `x6 - x4`, and the row at the common direction of 035 and 1456
    have row6 : ¬ 0 ≤ ⟪x 3 - x 4, Y N (s - 1) t 0⟫ := fun r =>
      no_row34 N hOB L H r le_rfl (by linarith) (Or.inr (by linarith)) (by rw [show (s - 1) * t - t * (s - 1 + 0) = 0 by ring, zero_mul])
    have flat : ¬ 0 ≤ ⟪x 3 - x 4, Y N a (1 - b - h) 0⟫ := fun r => by
      rcases lt_or_ge ((s - 1) * (1 - b - h)) (t * a) with h7 | h7
      · have hw : 0 ≤ (s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c) := by
          refine nonneg_of_mul_nonneg_right (a := a) ?_ H.ha
          linarith [mul_nonneg hs' hcr.le, mul_nonneg H.x0F4.le (sub_pos.2 h7).le]
        exact row6 (cone_row N hcr hw (sub_pos.2 h7).le r rB (by ring) (by ring) (by ring))
      · exact no_row34 N hOB L H r le_rfl (by linarith [H.x0F8]) (Or.inr (by linarith [H.x0F8])) (mul_nonneg (by linarith) hC)
    rcases lt_or_ge ((1 - b - h) * (1 + c - k)) (a * e) with hf | hf
    · have hf' := sub_pos.2 hf
      have hb1 : 0 < 1 - b := pos_of_mul_pos_left ((mul_pos hLp H.he).trans hD) hg.le
      have q0 := add_pos (mul_pos hD' (by linarith only [mul_nonneg (sub_nonneg.2 hk) H.ha.le, hcr, hk, H.ha] : 0 < (k * b + h * e) * a + (k * a - h * c) * (1 - b - h))) (mul_pos hf' H.x0F4)
      have q2 := add_pos_of_nonneg_of_pos (mul_nonneg hD'.le (mul_nonneg (sub_nonneg.2 h1) H.x2F3.le)) (mul_pos hf' H.x5F2)
      have q4 : 0 < a + (1 - b - h) - (a * e + a * (1 - k) - c * (1 - b - h)) := by linarith only [mul_pos H.hh hg, mul_pos H.hh H.he, hF4, hD]
      have f0 : 0 < a * (e + (1 + c - k)) * (k * b + h * e) + e * (a + 1 - b - h) * (k * a - h * c) + ((1 - b - h) * (1 + c - k) - a * e) * (a * e + b * c) :=
        pos_of_mul_pos_right (a := h) (by linarith) H.hh.le
      have f2 : 0 < a * (e + (1 + c - k)) * (b * (1 - k) + e * (1 - h)) + e * (a + 1 - b - h) * (a * (1 - k) - c * (1 - h)) -
          ((1 - b - h) * (1 + c - k) - a * e) * (a * e + b * c) := pos_of_mul_pos_right (a := h) (by linarith) H.hh.le
      have r : 0 ≤ ⟪x 3 - x 4, Y N (a * (e + (1 + c - k))) (e * (a + 1 - b - h)) ((1 - b - h) * (1 + c - k) - a * e)⟫ := by
        refine row_gen N hN ha2 hb0 L 2 (v := ![a * (e + (1 + c - k)), e * (a + 1 - b - h), (1 - b - h) * (1 + c - k) - a * e]) (d := ![0, 0, -1]) ?_ 2
        facing_lex [rimSgn] [mul_pos H.ha hD', mul_pos H.he q4, mul_pos han H.x2F7, mul_pos (add_pos H.he hg) H.x0F8, H.ha, H.he, H.hh]
      exact flat (cone_row N hD' H.hh.le hf'.le r r1 (by ring) (by ring) (by ring))
    · have hn : 0 < 1 - b - h := pos_of_mul_pos_left ((mul_pos H.ha H.he).trans_le hf) hg.le
      have h1h : 0 < 1 - h := by linarith [H.hb]
      have p2 := mul_pos h1h H.x2F3
      rcases lt_or_ge ((s - 1) * (1 - b - h)) (t * a) with h7 | h7
      · refine flat (row_gen N hN ha2 hb0 L 2 (v := ![a, 1 - b - h, 0]) (d := ![0, 0, -1]) ?_ 2)
        facing_lex [rimSgn] [H.ha, H.he, hcr, mul_nonneg (sub_nonneg.2 hk) H.ha.le, mul_pos H.hh H.ha, p2, mul_pos H.hk hn, H.x0F8]
      · have hs'' : 0 < s - 1 := pos_of_mul_pos_left ((mul_pos H.ht H.ha).trans_le h7) hn.le
        have f2 : 0 < (s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) := by
          refine pos_of_mul_pos_right (a := a) ?_ H.ha.le
          linarith [mul_pos hs'' p2, mul_nonneg hs''.le (mul_nonneg hn.le (neg_nonneg.2 hq)), mul_nonneg (sub_nonneg.2 h7) (neg_nonneg.2 hq)]
        refine row6 (row_gen N hN ha2 hb0 L 2 (v := ![s - 1, t, 0]) (d := ![2, 0, -1]) ?_ 2)
        facing_lex [rimSgn] [H.ha, H.hst, H.ht, mul_pos (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)) hs'', mul_pos H.x0F4 H.ht, mul_pos H.hh hs'',
          mul_pos H.hk H.ht, H.x2F7]

/-- **The order wall**: `(1 - t) K < s κ` on the main side, where `0 ≤ (s - 1) κ + t K`. -/
theorem order_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hJ : a * (k - 1) < h * c) (hL : h < a) (hM : b * k + h * e < a * e + b * c) (hk : h < k)
    (hs1 : 1 ≤ s) (hq : a * (1 - k) - c * (1 - h) ≤ 0) (h1 : h ≤ 1)
    (h8 : s * (k * b + h * e - k + h) ≤ (1 - t) * (k * a - h * c)) (h7 : 0 ≤ (s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c)) : False := by
  have hsK := mul_pos (sub_pos.2 H.hst) H.x0F4
  have hF4 : k * b + h * e - k + h < k * a - h * c := lt_of_mul_lt_mul_left (by linarith) H.hs.le
  have hg : 0 < 1 + c - k := pos_of_mul_pos_right (a := a) (by linarith [mul_pos H.hc (sub_pos.2 hL)]) H.ha.le
  have hA := caseA_false N hN hOB ha2 hb0 L H hJ hL hk.le hs1 hq h1 hg hF4
  rcases cases34 N hN hOB L hL hM with ⟨hC, r1, r2⟩ | ⟨hC, r2, r1⟩
  · exact hA hC r1 r2
  have rB := cone_row N one_pos (sub_pos.2 hk).le H.hh.le r1 r2 (w0 := k * a - h * c) (w1 := -(k * b + h * e - k + h)) (w2 := 0) (by ring) (by ring) (by ring)
  rcases h8.lt_or_eq with h8 | h8
  · exact no_row34 N hOB L H rB le_rfl (by linarith) (Or.inr (by linarith)) (mul_nonneg_of_nonpos_of_nonpos (by linarith) hC)
  · -- the tie: both rows are zero
    have hκ := sub_pos.2 hF4
    have eP := frame_P N L (k * a - h * c) (-(k * b + h * e - k + h)) 0
    have eC : (s + t - 1) * ⟪x 3 - x 4, Y N (k * a - h * c) (-(k * b + h * e - k + h)) 0⟫ =
        (k * a - h * c - (k * b + h * e - k + h)) * ⟪x 5 - x 6, x 3 - x 4⟫ := by
      linear_combination eP + (⟪x 5 - x 6, x 3 - x 4⟫ - ⟪x 4 - x 6, x 3 - x 4⟫) * h8
    have hC0 : ⟪x 5 - x 6, x 3 - x 4⟫ = 0 :=
      le_antisymm hC (nonneg_of_mul_nonneg_right (eC ▸ mul_nonneg (sub_pos.2 H.hst).le rB) hκ)
    rw [hC0, mul_zero] at eC
    have z := (mul_eq_zero.1 eC).resolve_left (sub_pos.2 H.hst).ne'
    rw [show Y N (k * a - h * c) (-(k * b + h * e - k + h)) 0 = (k - h) • Y N a (1 - b) (-h) + h • Y N (a - c) (-b - e) (k - h) by unfold Y; module,
      inner_add_right, real_inner_smul_right, real_inner_smul_right] at z
    have p1 := mul_nonneg (sub_pos.2 hk).le r1
    have p2 := mul_nonneg H.hh.le r2
    refine hA hC0.ge ?_ ?_
    · rw [show Y N (-a) (b - 1) h = -Y N a (1 - b) (-h) by unfold Y; module, inner_neg_right,
        (mul_eq_zero.1 (by linarith : (k - h) * ⟪x 3 - x 4, Y N a (1 - b) (-h)⟫ = 0)).resolve_left (sub_pos.2 hk).ne', neg_zero]
    · rw [show Y N (c - a) (b + e) (h - k) = -Y N (a - c) (-b - e) (k - h) by unfold Y; module, inner_neg_right,
        (mul_eq_zero.1 (by linarith : h * ⟪x 3 - x 4, Y N (a - c) (-b - e) (k - h)⟫ = 0)).resolve_left H.hh.ne', neg_zero]

/-- **The order wall**: `(1 - t) K < s κ` on the main side. -/
def WallOrdSN (N : NF29 x) : Prop :=
  1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0))

theorem wallOrdS_of (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1) (hC : ¬ CellIII N)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) : WallOrdSN N := by
  intro hs hq hJ
  by_contra hcon
  push Not at hcon
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.EdgeStrata.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := TieHK.hk_lt N hN hD hq
  rcases le_or_gt 0 ((N.s - 1) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) + N.t * (N.h2 * -N.a0 - N.h0 * -N.a2)) with h7 | h7
  · exact order_false N hN hD.hOB hD.ha2 hD.hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ H hJ (hA.ha (by linarith) hhk) (hMH hs (by linarith) hhk) hhk hs hq h1
      (by linarith) (by linarith)
  · obtain ⟨hk, hc⟩ := cellIII_of H hs h7
    have hg : 0 < gH N := by unfold gH; linarith [H.hc]
    refine hC ⟨?_, hg, hk, ?_⟩
    · unfold M2A; exact add_pos (mul_pos (sub_pos.2 ht) hg) (mul_pos H.hs H.he)
    · unfold gH; linarith

end geom

end Minimality.H29.WallOrd
