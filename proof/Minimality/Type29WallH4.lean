module

public import Minimality.Type29WallM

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

namespace Minimality.H29.WallH4
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.EdgeTie Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM

section scalar

/-- **`h4_or_tie`** (Hydrogen HT469a): pure real algebra from `b < 1`, `h < a`, `1 < s + t`, `V < 0`,
    `E24a2`, and `P356N`.
    Two one-line identities drive the proof when `a * k < h * (1 + c)`:
    1. `h * (n * (1 + c) + a * (k - e)) = a * (-V) + (h * (1 + c) - a * k) * (1 + a - b - h) > 0`,
       which fires `E24a2` to give `P ≤ k * (s + t - 1)`.
    2. `h * s * (g + e) - a * P = (s + t - 1) * (h * (1 + c) - a * k) + (a - h) * (k * (s + t - 1) - P) > 0`,
       which fires `P356N` to give `k * (s + t - 1) ≤ P`. -/
theorem h4_or_tie {a b h c e k s t : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hb1 : b < 1) (hah : h < a) (hst : 1 < s + t)
    (hV : h * (1 + c + e) - k * (1 + a - b) < 0)
    (hE24a2 : a * k < h * (1 + c) → 0 < (1 - b - h) * (1 + c) + a * (k - e) →
      (1 - t) * (1 + c) + s * e ≤ s * k)
    (hP356N : a * (e * s + (1 + c - k) * (1 - t)) < h * s * ((1 + c - k) + e) →
      k * (s + t - 1) ≤ e * s + (1 + c - k) * (1 - t)) :
    h * (1 + c) ≤ k * a ∨ (1 - t) * (1 + c) + s * e = s * k := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hka, hne⟩ := hnot
  have hka' : a * k < h * (1 + c) := by linarith only [hka]
  have hn_pos : 0 < (1 - b - h) * (1 + c) + a * (k - e) := by
    have id1 : h * ((1 - b - h) * (1 + c) + a * (k - e)) =
        a * (-(h * (1 + c + e) - k * (1 + a - b))) +
          (h * (1 + c) - a * k) * ((1 - b) + (a - h)) := by ring
    have p1 : 0 < a * (-(h * (1 + c + e) - k * (1 + a - b))) := mul_pos ha (neg_pos.2 hV)
    have p2 : 0 < (h * (1 + c) - a * k) * ((1 - b) + (a - h)) :=
      mul_pos (sub_pos.2 hka') (add_pos (sub_pos.2 hb1) (sub_pos.2 hah))
    exact pos_of_mul_pos_right (by linarith only [id1, p1, p2]) hh.le
  have hPle : e * s + (1 + c - k) * (1 - t) ≤ k * (s + t - 1) := by
    have h1 := hE24a2 hka' hn_pos
    linarith only [h1]
  have hP356_hyp : a * (e * s + (1 + c - k) * (1 - t)) < h * s * ((1 + c - k) + e) := by
    have id2 : h * s * ((1 + c - k) + e) - a * (e * s + (1 + c - k) * (1 - t)) =
        (s + t - 1) * (h * (1 + c) - a * k) +
          (a - h) * (k * (s + t - 1) - (e * s + (1 + c - k) * (1 - t))) := by ring
    have p1 : 0 < (s + t - 1) * (h * (1 + c) - a * k) :=
      mul_pos (sub_pos.2 hst) (sub_pos.2 hka')
    have p2 : 0 ≤ (a - h) * (k * (s + t - 1) - (e * s + (1 + c - k) * (1 - t))) :=
      mul_nonneg (sub_pos.2 hah).le (sub_nonneg.2 hPle)
    linarith only [id2, p1, p2]
  have hPge : k * (s + t - 1) ≤ e * s + (1 + c - k) * (1 - t) := hP356N hP356_hyp
  exact hne (by linarith only [hPle, hPge])

end scalar

section wall
variable {x : Fin 7 → ℝ³}

/-- **Wall H4**: `h (1 + c) ≤ k a` on the main side, off the ties `t c = s e` and `(1 - t)(1 + c) + s e = s k`
(the plane of 356 through `x2`).  The other side is the edge cell `E24a2` with the plane wall `P356N`. -/
def WallH4N (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 →
    (1 - N.t) * (1 + -N.a2) + N.s * -N.b2 ≠ N.s * N.h2 → N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0

theorem wallH4_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hP : P356N N)
    (hA : ChamberHA.WallHAN N) (hB : ChamberB.WallBN N) : WallH4N N := by
  intro hs hq hJ htie hne
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hb := (hB hs (by linarith) hhk hJ htie).1
  have hV : N.h0 * (1 + -N.a2 + -N.b2) - N.h2 * (1 + -N.a0 - N.b0) < 0 := by
    have := hD.hV
    unfold NF29.V at this
    linarith
  have hE : ¬ LiveE24a2 N := (Minimality.EdgeStrata.no_edge_cell_live_of_nopert N hN hD).2.2.2.2.1
  have hE' : -N.a0 * N.h2 < N.h0 * (1 + -N.a2) → 0 < (1 - N.b0 - N.h0) * (1 + -N.a2) + -N.a0 * (N.h2 - -N.b2) →
      (1 - N.t) * (1 + -N.a2) + N.s * -N.b2 ≤ N.s * N.h2 := by
    intro h4 hn
    by_contra hc
    push Not at hc
    refine hE ⟨?_, ?_, ?_⟩
    · rw [facing_eq, slk_015, slk_015]; exact mul_pos (stageG_D2pos N) (by simp; linarith)
    · rw [facing_eq, slk_035, slk_035]; exact mul_pos (stageG_D2pos N) (by simp; linarith)
    · rw [facing_eq, slk_356, slk_356]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) (by simp; linarith)
  rcases h4_or_tie H.ha H.hh hb (hA.ha (by linarith) hhk) H.hst hV hE' (fun h => hP hs (by rw [← mul_assoc]; exact h)) with h | h
  · linarith
  · exact (hne (by linarith)).elim

/-- The open statement `WallM.StageGOpen29Q39` with one more hypothesis, the wall `WallH4N`. -/
def StageGOpen29Q40 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4N N → False

theorem stageGOpen29Q39_of_Q40 (hQ : StageGOpen29Q40) : WallM.StageGOpen29Q39 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm
    (wallH4_of N hI hD hP2 hWA hWB)

end wall

end Minimality.H29.WallH4
