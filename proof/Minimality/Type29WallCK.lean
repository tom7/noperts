module

public import Minimality.Type29WallFar

/-!
# Type 29: the order wall `(1 - t) K ≤ s κ`

`K = k a - h c`, `κ = h (1 + e) - k (1 - b)`.  On the main side (`1 ≤ s`, `q < 0`, `J < 0`, `h < a`, `H < M`) the inequality
`s κ < (1 - t) K` is impossible off `m = 1`: the region W5 is exactly the part with `0 ≤ (s - 1) κ + t K`, and the rest is in the cell III.
It gives `0 < κ` and `0 < L = s H - (1 - t) K`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.WallCK
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.H29.TieKC Minimality.H29.WallOrd

section scalar

/-- **`w9_of_ck`** (Hydrogen HT469c'): on `c < k` with `s e ≤ t c` and `bt > 0` the region W9 holds.  Key identities:
`t c (s H + t Z - M) = (t c - s e)(b (s k - c) + t Z) + e (s b + t a)(s k - c)` and
`s g0 = x0F8 ((s - 1) M + t Z) + a (s + t - 1)(s H + t Z - M)`. -/
theorem w9_of_ck {a b h c e k s t : ℝ}
    (H : Edge34.Cvx a b h c e k s t) (ht1 : t < 1) (hs : 1 ≤ s)
    (hq : a * (1 - k) ≤ c * (1 - h)) (hck : c < k) (hE : s * e ≤ t * c)
    (hbt : 0 < t * a - (s - 1) * (1 - b - h)) : RimH.RegionW9 a b h c e k s t := by
  have hs1 : 0 ≤ s - 1 := sub_nonneg.2 hs
  have hsg : 0 < s + t - 1 := by linarith only [H.hst]
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hskc : 0 < s * k - c := by nlinarith only [hs1, H.hk, hck]
  have hte : e < t * k := by
    have : s * e < s * (t * k) := by
      have i1 := mul_pos H.ht (sub_pos.2 hck)
      have i2 := mul_nonneg hs1 (mul_pos H.ht H.hk).le
      linarith only [hE, i1, i2]
    exact lt_of_mul_lt_mul_left this H.hs.le
  have hbe : 0 < s * k - (1 - t) * c - s * e := by
    linarith only [hE, sub_pos.2 hck, mul_nonneg hs1 H.hk.le]
  have hga : 0 < t * (k - c) - (1 - s) * e := by
    linarith only [mul_pos H.ht (sub_pos.2 hck), mul_nonneg hs1 H.he.le]
  have hF3 : a * e - (1 - b - h) * c - a * k < 0 := by
    have j1 := mul_pos H.ha (sub_pos.2 hte)
    rcases le_or_gt 0 (1 - b - h) with hn0 | hn0
    · linarith only [j1, mul_nonneg hn0 H.hc.le, mul_pos (mul_pos H.ha H.hk) ht0]
    · have j2 := mul_pos (neg_pos.2 hn0) (sub_pos.2 hck)
      have j3 := mul_pos H.hk H.x0F8
      have j4 := mul_nonneg (mul_nonneg hs1 H.hk.le) (neg_pos.2 hn0).le
      linarith only [j1, j2, j3, j4]
  have hg0 : 0 < (k * b + h * e) * (a * (s + t - 1)) + (k * a - h * c) * (t * (a + (1 - b - h))) -
      (a * e + b * c) * (t * a - (s - 1) * (1 - b - h)) := by
    have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
    have hZ : 0 < k * a - h * c := H.x0F4
    have hcomb : 0 < s * (k * b + h * e) + t * (k * a - h * c) - (a * e + b * c) := by
      have id2 : t * c * (s * (k * b + h * e) + t * (k * a - h * c) - (a * e + b * c)) =
          (t * c - s * e) * (b * (s * k - c) + t * (k * a - h * c)) +
            e * (s * b + t * a) * (s * k - c) := by ring
      have p1 : 0 ≤ (t * c - s * e) * (b * (s * k - c) + t * (k * a - h * c)) :=
        mul_nonneg (sub_nonneg.2 hE) (add_pos (mul_pos H.hb hskc) (mul_pos H.ht hZ)).le
      have p2 : 0 < e * (s * b + t * a) * (s * k - c) :=
        mul_pos (mul_pos H.he (add_pos (mul_pos H.hs H.hb) (mul_pos H.ht H.ha))) hskc
      exact pos_of_mul_pos_right (by linarith only [id2, p1, p2]) (mul_pos H.ht H.hc).le
    have id1 : s * ((k * b + h * e) * (a * (s + t - 1)) + (k * a - h * c) * (t * (a + (1 - b - h))) -
        (a * e + b * c) * (t * a - (s - 1) * (1 - b - h))) =
        ((1 - t) * a - s * b - s * h + s) * ((s - 1) * (a * e + b * c) + t * (k * a - h * c)) +
          a * (s + t - 1) * (s * (k * b + h * e) + t * (k * a - h * c) - (a * e + b * c)) := by ring
    -- Note: x0F8 is (1-t)a - sb - sh + s = (1-t)a + s*(1-b-h)
    have h08 : 0 < (1 - t) * a - s * b - s * h + s := H.x0F8
    have p1 : 0 < ((1 - t) * a - s * b - s * h + s) *
        ((s - 1) * (a * e + b * c) + t * (k * a - h * c)) :=
      mul_pos h08 (add_pos_of_nonneg_of_pos (mul_nonneg hs1 hM.le) (mul_pos H.ht hZ))
    have p2 : 0 < a * (s + t - 1) *
        (s * (k * b + h * e) + t * (k * a - h * c) - (a * e + b * c)) :=
      mul_pos (mul_pos H.ha hsg) hcomb
    exact pos_of_mul_pos_right (by linarith only [id1, p1, p2]) H.hs.le
  have hg2 : 0 < (b * (1 - k) + e * (1 - h)) * (a * (s + t - 1)) +
      (a * (1 - k) - c * (1 - h)) * (t * (a + (1 - b - h))) +
      (a * e + b * c) * (t * a - (s - 1) * (1 - b - h)) := by
    have : 0 < (a * e + a * (1 - k) - c * (1 - b - h)) * (t * a + (s - 1) * b - t * h + t) :=
      mul_pos H.x2F3 H.x0F7
    linarith only [this]
  have hp : b + h ≤ 1 → 0 ≤ b * (1 - k) + e * (1 - h) := by
    intro hn1
    have hn0 : 0 ≤ 1 - b - h := by linarith only [hn1]
    have h1 : h ≤ 1 := by linarith only [hn1, H.hb]
    have j : 0 < a * (b * (1 - k) + e * (1 - h)) := by
      linarith only [mul_pos H.hb H.x2F3, mul_nonneg (sub_nonneg.2 h1) H.x2F3.le,
        mul_nonneg (sub_nonneg.2 hq) hn0, mul_nonneg H.x5F2.le hn0]
    exact (pos_of_mul_pos_right j H.ha.le).le
  exact ⟨hbe, hga, hF3, hte, hbt, hg0, hg2, hp, fun hs' => absurd hs (not_le.2 hs')⟩


end scalar

section wall
variable {x : Fin 7 → ℝ³}

/-- **Wall CK**: `k ≤ c` on the main side (`1 < s`, `q < 0`).  The other side: `P1456N` gives `s e ≤ t c`; then W9, or cell III. -/
def WallCKN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → N.h2 ≤ -N.a2

theorem wallCK_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1) (hC : ¬ StageGCells N)
    (hP : P1456N N) (hW9 : ¬ RegionW9N N) : WallCKN N := by
  intro hs hq
  by_contra hck
  push Not at hck
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hE := hP hq.le hhk (by nlinarith [H.hk])
  rcases lt_or_ge 0 (N.t * -N.a0 - (N.s - 1) * (1 - N.b0 - N.h0)) with hbt | hbt
  · exact hW9 (w9_of_ck H ht hs.le (by linarith) hck hE hbt)
  · have han : 0 < -N.a0 + (1 - N.b0 - N.h0) := by linarith [N.t345_0]
    obtain ⟨hk, hc⟩ := ChamberMH.cell3_of H han hs.le hbt
    have hg : 0 < gH N := by unfold gH; linarith [H.hc]
    refine hC (Or.inr (Or.inr (Or.inl ⟨?_, hg, hk, ?_⟩)))
    · unfold M2A; exact add_pos (mul_pos (sub_pos.2 ht) hg) (mul_pos H.hs H.he)
    · unfold gH; linarith

/-- The open statement `WallFar.StageGOpen29Q42` with one more hypothesis, the wall `WallCKN`. -/
def StageGOpen29Q43 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCKN N → False

/-- `WallCKN` from the domain, `t < 1`, `a2 + h2 ≤ 1`, no cell, and `P1456N` (W9 is excluded by `regionW9_false`). -/
theorem wallCKN_of {N : NF29 x} (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (ha : N.a2 + N.h2 ≤ 1) (hC : ¬ StageGCells N) (hP : P1456N N) : WallCKN N :=
  wallCK_of N hN hD ht hC hP
    (fun R => regionW9_false N hN hD.ha2 hD.hb0 hD.hOB ht (Minimality.SlabH0.h0_le_one N hN hD) ha R)

theorem stageGOpen29Q42_of_Q43 (hQ : StageGOpen29Q43) : WallFar.StageGOpen29Q42 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF
    (wallCKN_of hI hD ht ha hC hP1)

end wall

end Minimality.H29.WallCK
