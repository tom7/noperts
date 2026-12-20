module

public import Minimality.Type29WallU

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

namespace Minimality.H29.WallFar
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU

/-- The far pentagon fails: the negation of the inequality of `FarRegion.RegionFar.hx` (strict order side).
`W = (g H + e K) α`, `κ = h (1 + e) - k (1 - b)`. -/
def FarFails (a b h c e k : ℝ) : Prop :=
  (k < 1 → h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))) ≤
      k * (a - h) * ((h * c + a * (1 - k)) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) +
        (1 - k) * (k * a - h * c) * ((1 + c - k) * (1 - b) - e * (a - h)))) ∧
  (1 ≤ k → ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) ≤
      (a - h) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)))

section wall
variable {x : Fin 7 → ℝ³}

/-- **Wall Far**: on the main side, with the guard `k ≤ c`, off the ties (`t c = s e`, `x2` on the plane of 356, `m = 1`,
and the order tie `(1 - t) K = s κ`), the far pentagon fails: one polynomial inequality in the letters. -/
def WallFarN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 →
    (1 - N.t) * (1 + -N.a2) + N.s * -N.b2 ≠ N.s * N.h2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 → N.h2 ≤ -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) ≠ N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) →
        FarFails (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2

theorem wallFar_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hF : ¬ FarRegion.RegionFarN N) (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hO : WallOrdN N)
    (hM : WallMN N) (h4 : WallH4N N) (hU : WallUN N) : WallFarN N := by
  intro hs hq hJ htie hne hm1 hck hot
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have o := hO hs.le hq hJ hm1
  have o' : (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) := lt_of_le_of_ne o hot
  have hp := ord_pos H ht hhk o
  have h4' := h4 hs hq hJ htie hne
  have hu := hU hs hq hJ htie hne
  have hm := hM hs hq hJ hm1 hck h4' hu htie
  have hHM := hMH hs.le (by linarith) hhk
  constructor
  · intro hk
    by_contra hc
    push Not at hc
    exact hF ⟨⟨hs, ht, by linarith, hhk, hA.ha (by linarith) hhk, by linarith [hHM, mul_comm N.b0 N.h2], hck, h4', by linarith, hu⟩,
      hp.2, by linarith, by linarith, h1, htie, fun _ => Or.inl ⟨hk, hc⟩, fun h => absurd h (not_le.2 o')⟩
  · intro hk
    by_contra hc
    push Not at hc
    exact hF ⟨⟨hs, ht, by linarith, hhk, hA.ha (by linarith) hhk, by linarith [hHM, mul_comm N.b0 N.h2], hck, h4', by linarith, hu⟩,
      hp.2, by linarith, by linarith, h1, htie, fun _ => Or.inr ⟨hk, hc⟩, fun h => absurd h (not_le.2 o')⟩

/-- The open statement `WallU.StageGOpen29Q41` with one more hypothesis, the wall `WallFarN`. -/
def StageGOpen29Q42 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFarN N → False

theorem stageGOpen29Q41_of_Q42 (hQ : StageGOpen29Q42) : WallU.StageGOpen29Q41 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU
    (wallFar_of N hI hD ht hFR hWM hWA hOr hWMm hWH4 hWU)

end wall

end Minimality.H29.WallFar
