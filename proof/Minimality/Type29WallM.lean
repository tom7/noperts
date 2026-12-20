module

public import Minimality.Type29TieS1c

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

namespace Minimality.H29.WallM
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.EdgeTie Minimality.H29.TieKC Minimality.H29.WallOrd

section scalar
variable {a b h c e k s t : ℝ}

/-- The last condition of `RegionTr` holds on the whole chamber:
`s p - (1 - t) q = (k - 1) x0F8 + (1 - h) x2F8` with the two facet inequalities of `Cvx`. -/
theorem hii_of (H : Cvx a b h c e k s t) (ht : t < 1) (h1 : h ≤ 1) (hq : a * (1 - k) - c * (1 - h) < 0) :
    0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
  have hb := H.hb; have he := H.he; have hs := H.hs
  rcases le_or_gt k 1 with hk | hk
  · nlinarith [mul_nonneg hb.le (sub_nonneg.2 hk), mul_nonneg he.le (sub_nonneg.2 h1), mul_pos (sub_pos.2 ht) (neg_pos.2 hq),
      mul_nonneg hs.le (add_nonneg (mul_nonneg hb.le (sub_nonneg.2 hk)) (mul_nonneg he.le (sub_nonneg.2 h1)))]
  · have e1 : s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) =
        (k - 1) * ((1 - t) * a - s * b - s * h + s) + (1 - h) * ((1 - t) * c + s * e - s * k + s) := by ring
    rw [e1]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) H.x0F8) (mul_nonneg (by linarith) H.x2F8.le)

end scalar

section wall
variable {x : Fin 7 → ℝ³}

/-- **Wall M**: `m < 1`, i.e. `g (1 - b) > e (a - h)`, on the main side (`1 < s`, `q < 0`, `J < 0`), given the guards
`k ≤ c`, `h (1 + c) ≤ k a`, `u ≥ 0` and off the ties `m = 1`, `t c = s e`.  The other side is `RegionTr`. -/
def WallMN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 → N.h2 ≤ -N.a2 → N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) →
        N.t * -N.a2 ≠ N.s * -N.b2 →
          (1 + -N.a2 - N.h2) * (N.b0 - 1) + -N.b2 * (-N.a0 - N.h0) < 0

theorem wallM_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hTr : ¬ Transport.RegionTrN N) (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hO : WallOrdN N) : WallMN N := by
  intro hs hq hJ hm1 hck h4 hu htie
  by_contra hm
  push Not at hm
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hah := hA.ha (by linarith) hhk
  have hHM := hMH hs.le (by linarith) hhk
  have o := hO hs.le hq hJ hm1
  have hp := ord_pos H ht hhk o
  refine hTr ⟨⟨hs, ht, by linarith, hhk, hah, by linarith [hHM, mul_comm N.b0 N.h2], hck, h4, by linarith, hu⟩, hp.2, Or.inl hm,
    Or.inr ⟨htie, hii_of H ht h1 hq⟩⟩

/-- The open statement `TieS1c.StageGOpen29Q38` with one more hypothesis, the wall `WallMN`. -/
def StageGOpen29Q39 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallMN N → False

theorem stageGOpen29Q38_of_Q39 (hQ : StageGOpen29Q39) : TieS1c.StageGOpen29Q38 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1
    (wallM_of N hI hD ht hTr hWM hWA hOr)

end wall

end Minimality.H29.WallM
