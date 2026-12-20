module

public import Minimality.Type29Chamber

/-!
# Type 29: the wall `M > H` for `1 ≤ s`

Letters as in `Type29Chamber`.  Suppose `M ≤ H`, `1 ≤ s`, `q ≤ 0` and `h < k`.  Then `c < k`, because `M - H = b (c - k) + e (a - h)` and `h c < k a`; so `s e ≤ t c` by the wall `P1456N`.
With `n = 1 - b - h` and `bt = t a - (s - 1) n`:
* if `0 < bt`, the shape is in `RegionW9`;
* if `bt ≤ 0`, the shape is in cell III: `(1 + c - k) n > a e`, and then `0 < a e + a (1 - k) - c n` gives `k < 1`.
No new view is used.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.ChamberMH
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH

section scalar
variable {a b h c e k s t : ℝ}

theorem c_lt_k (H : Cvx a b h c e k s t) (hM : a * e + b * c ≤ b * k + h * e) : c < k := by
  by_contra hc
  push Not at hc
  have i1 := mul_nonneg H.hb.le (sub_nonneg.2 hc)
  have i2 : a ≤ h := by
    by_contra hh
    push Not at hh
    linarith [mul_pos H.he (sub_pos.2 hh)]
  linarith [H.x0F4, mul_le_mul i2 hc H.hk.le H.hh.le]

theorem w9_of (H : Cvx a b h c e k s t) (ht1 : t < 1) (han : 0 < a + (1 - b - h)) (hs : 1 ≤ s)
    (hM : a * e + b * c ≤ b * k + h * e) (hq : a * (1 - k) ≤ c * (1 - h)) (hE : s * e ≤ t * c)
    (hbt : 0 < t * a - (s - 1) * (1 - b - h)) : RegionW9 a b h c e k s t := by
  have hck := c_lt_k H hM
  have hs1 := sub_nonneg.2 hs
  have i1 := mul_pos H.ht (sub_pos.2 hck)
  have i2 := mul_nonneg hs1 H.hk.le
  have i3 := mul_nonneg hs1 H.he.le
  have hte : e < t * k := by linarith
  have hn : b + h ≤ 1 → 0 ≤ 1 - b - h := fun h => by linarith
  refine ⟨by linarith, by linarith, ?_, hte, hbt, ?_, ?_, fun hn1 => ?_, fun hs' => absurd hs (not_le.2 hs')⟩
  · have j1 := mul_pos H.ha (sub_pos.2 hte)
    rcases le_or_gt 0 (1 - b - h) with hn0 | hn0
    · linarith [mul_nonneg hn0 H.hc.le, mul_pos (mul_pos H.ha H.hk) (sub_pos.2 ht1)]
    · have j2 := mul_pos (neg_pos.2 hn0) (sub_pos.2 hck)
      have j3 := mul_pos H.hk H.x0F8
      have j4 := mul_nonneg (mul_nonneg hs1 H.hk.le) (neg_pos.2 hn0).le
      linarith
  · have hH : 0 < b * k + h * e := add_pos (mul_pos H.hb H.hk) (mul_pos H.hh H.he)
    linarith [mul_nonneg (sub_nonneg.2 hM) hbt.le, mul_nonneg (mul_nonneg hH.le hs1) han.le, mul_pos (mul_pos H.x0F4 H.ht) han]
  · linarith [mul_pos H.x2F3 H.x0F7]
  · have h1 : h ≤ 1 := by linarith [H.hb]
    have j : 0 < a * (b * (1 - k) + e * (1 - h)) := by
      linarith [mul_pos H.hb H.x2F3, mul_nonneg (sub_nonneg.2 h1) H.x2F3.le, mul_nonneg (sub_nonneg.2 hq) (hn hn1), mul_nonneg H.x5F2.le (hn hn1)]
    exact (pos_of_mul_pos_right j H.ha.le).le

theorem cell3_of (H : Cvx a b h c e k s t) (han : 0 < a + (1 - b - h)) (hs : 1 ≤ s)
    (hbt : t * a - (s - 1) * (1 - b - h) ≤ 0) : k < 1 ∧ 0 < (1 + c - k) * (1 - b - h) - a * e := by
  have hs1 := sub_nonneg.2 hs
  have hta := mul_pos H.ht H.ha
  have hn : 0 < 1 - b - h := by
    by_contra hn
    push Not at hn
    linarith [mul_nonneg hs1 (neg_nonneg.2 hn)]
  have hK : 0 < (1 + c - k) * (1 - b - h) - a * e := by
    have j : 0 < t * ((1 + c - k) * (1 - b - h) - a * e) := by
      linarith [mul_pos hn H.x2F7, mul_nonneg H.he.le (neg_nonneg.2 hbt)]
    exact pos_of_mul_pos_right j H.ht.le
  refine ⟨?_, hK⟩
  have j : 0 < (a + (1 - b - h)) * (1 - k) := by linarith [H.x2F3]
  linarith [pos_of_mul_pos_right j han.le]

end scalar

section geom
variable {x : Fin 7 → ℝ³}

/-- **Wall MH**: `H < M` for `1 ≤ s` (and `q ≤ 0`, `h < k`). -/
def WallMHN (N : NF29 x) : Prop :=
  1 ≤ N.s → -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) → N.h0 < N.h2 → N.b0 * N.h2 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2

theorem wallMH_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hC : ¬ StageGCells N) (ht1 : N.t < 1)
    (hg : N.a2 + N.h2 ≤ 1) (hP : P1456N N) : WallMHN N := by
  intro hs hq hhk
  by_contra hM
  push Not at hM
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have H := cvx_of N hD.ha2 hD.hb0
  have han : 0 < -N.a0 + (1 - N.b0 - N.h0) := by linarith [N.t345_0]
  have hck := c_lt_k H hM
  have hE : N.s * -N.b2 ≤ N.t * -N.a2 := hP (by linarith) hhk (by nlinarith [mul_nonneg (sub_nonneg.2 hs) H.hk.le])
  rcases lt_or_ge 0 (N.t * -N.a0 - (N.s - 1) * (1 - N.b0 - N.h0)) with hb | hb
  · exact regionW9_false N hN hD.ha2 hD.hb0 hD.hOB ht1 h1 hg (w9_of H ht1 han hs hM hq hE hb)
  · obtain ⟨k1, hK⟩ := cell3_of H han hs hb
    have hgH : 0 < gH N := by unfold gH; linarith [hD.ha2]
    refine hC (Or.inr (Or.inr (Or.inl ⟨?_, hgH, k1, ?_⟩)))
    · unfold M2A
      exact add_pos (mul_pos (sub_pos.2 ht1) hgH) (mul_pos H.hs H.he)
    · unfold gH; linarith

end geom

/-- The open statement `Chamber.StageGOpen29Q24` with one more hypothesis, the wall `WallMHN`. -/
def StageGOpen29Q25 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → WallMHN N → False

theorem stageGOpen29Q24_of_Q25 (hQ : StageGOpen29Q25) : Chamber.StageGOpen29Q24 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs
    (wallMH_of N hI hD hC ht ha hP1)

end Minimality.H29.ChamberMH
