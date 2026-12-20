module

public import Minimality.Type29WallH4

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

namespace Minimality.H29.WallU
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallH4

section scalar
variable {a b h c e k s t : ℝ}

/-- `u ≥ 0` from `h (1 + c) ≤ k a` and the plane wall `P356N` (Hydrogen, HT469b):
`h s (g + e) - a P + (a - h)(P - k (s + t - 1)) = (s + t - 1)(h (1 + c) - k a)`, `P = e s + g (1 - t)`. -/
theorem u_of_h4 (hah : h < a) (hst : 1 < s + t) (h4 : h * (1 + c) ≤ k * a)
    (hP : a * (e * s + (1 + c - k) * (1 - t)) < h * s * ((1 + c - k) + e) → k * (s + t - 1) ≤ e * s + (1 + c - k) * (1 - t)) :
    0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)) := by
  by_contra hu
  push Not at hu
  have hlt : a * (e * s + (1 + c - k) * (1 - t)) < h * s * ((1 + c - k) + e) := by linarith
  have id : h * s * ((1 + c - k) + e) - a * (e * s + (1 + c - k) * (1 - t)) + (a - h) * (e * s + (1 + c - k) * (1 - t) - k * (s + t - 1)) =
      (s + t - 1) * (h * (1 + c) - k * a) := by ring
  nlinarith [mul_nonneg (sub_pos.2 hah).le (sub_nonneg.2 (hP hlt)), mul_nonneg (sub_pos.2 hst).le (sub_nonneg.2 h4)]

end scalar

section wall
variable {x : Fin 7 → ℝ³}

/-- **Wall U**: `u = (1 - t) a g + s (e (a - h) - h g) ≥ 0` on the main side, off the two ties of `WallH4N`. -/
def WallUN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 →
    (1 - N.t) * (1 + -N.a2) + N.s * -N.b2 ≠ N.s * N.h2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2))

theorem wallU_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hP : P356N N)
    (hA : ChamberHA.WallHAN N) (h4 : WallH4N N) : WallUN N := by
  intro hs hq hJ htie hne
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  exact u_of_h4 (hA.ha (by linarith) hhk) H.hst (by linarith [h4 hs hq hJ htie hne]) (fun h => hP hs (by rw [← mul_assoc]; exact h))

/-- The open statement `WallH4.StageGOpen29Q40` with one more hypothesis, the wall `WallUN`. -/
def StageGOpen29Q41 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallUN N → False

theorem stageGOpen29Q40_of_Q41 (hQ : StageGOpen29Q41) : WallH4.StageGOpen29Q40 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4
    (wallU_of N hI hD hP2 hWA hWH4)

end wall

end Minimality.H29.WallU
