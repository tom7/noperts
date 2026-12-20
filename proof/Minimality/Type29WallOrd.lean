module

public import Minimality.Type29TieKC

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

namespace Minimality.H29.WallOrd
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie Minimality.H29.TieKC

section scalar
variable {a b h c e k s t : ℝ}

/-- The part `(s - 1) κ + t K < 0` is in the cell III. -/
theorem cellIII_of (H : Cvx a b h c e k s t) (hs : 1 ≤ s) (n7 : (s - 1) * (h * (1 + e) - k * (1 - b)) + t * (k * a - h * c) < 0) :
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

end scalar

section wall
variable {x : Fin 7 → ℝ³}

/-- **The order wall**: `(1 - t) K ≤ s κ` on the main side, off `m = 1`. -/
def WallOrdN (N : NF29 x) : Prop :=
  1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) ≤ N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0))

theorem wallOrd_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1) (hC : ¬ StageGCells N)
    (h5 : ¬ PRows.RegionW5N N) (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) : WallOrdN N := by
  intro hs hq hJ hm
  by_contra hcon
  push Not at hcon
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  rcases le_or_gt 0 ((N.s - 1) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) + N.t * (N.h2 * -N.a0 - N.h0 * -N.a2)) with h7 | h7
  · exact h5 ⟨hJ, hA.ha (by linarith) hhk, by linarith [hMH hs (by linarith) hhk], hq, hs, hm, by linarith, by linarith⟩
  · obtain ⟨hk, hc⟩ := cellIII_of H hs h7
    have hc0 := H.hc
    have hg : 0 < gH N := by unfold gH; linarith
    refine hC (Or.inr (Or.inr (Or.inl ⟨?_, hg, hk, ?_⟩)))
    · unfold M2A; exact add_pos (mul_pos (sub_pos.2 ht) hg) (mul_pos H.hs H.he)
    · unfold gH; linarith

/-- The order wall gives `0 < κ` and `0 < L`. -/
theorem ord_pos {a b h c e k s t : ℝ} (H : Cvx a b h c e k s t) (ht : t < 1) (hhk : h < k)
    (o : (1 - t) * (k * a - h * c) ≤ s * (h * (1 + e) - k * (1 - b))) :
    0 < h * (1 + e) - k * (1 - b) ∧ 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c) :=
  ⟨pos_of_mul_pos_right ((mul_pos (sub_pos.2 ht) H.x0F4).trans_le o) H.hs.le, by linarith [mul_pos H.hs (sub_pos.2 hhk)]⟩

/-- The open statement `TieKC.StageGOpen29Q36` with one more hypothesis, the wall `WallOrdN`. -/
def StageGOpen29Q37 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → False

theorem stageGOpen29Q36_of_Q37 (hQ : StageGOpen29Q37) : TieKC.StageGOpen29Q36 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC
    (wallOrd_of N hI hD ht hC hW5 hWM hWA)

end wall

end Minimality.H29.WallOrd
