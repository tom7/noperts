module

public import Minimality.Type29ChamberB

/-!
# Type 29: the wall `J < 0`, off the tie `t c = s e`

Letters as in `Type29Transport`; `J = a (k - 1) - h c`, `N = t (k a - h c) + (s - 1) (k b + h e)` (positive for `1 ≤ s`).
Suppose `0 ≤ J`.  The rim 0143 is available at `D = x2 - x3` itself (`rowsD`): `z0 ≤ z1`, `z4 ≤ z1`, `z4 ≤ z3` there.  With
`b Q = H (x0 - x1) + h (M - H) (x4 - x1) - h H (x3 - x4)` this gives `⟪D, Q⟫ < 0` (`belowJ`), and `Transport.endgame` closes the shape if `0 < L`.
If `L ≤ 0`, the rim 1235 is available at `Q` (`rowsQ`) and gives `0 ≤ ⟪D, Q⟫`.  The proof is due to Astra (A175, 12-20).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.ChamberJ
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- The rim 0143 at `D = x2 - x3`, for `0 ≤ J`. -/
theorem rowsD (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (L : Lt N a b h c e k s t)
    (H : Cvx a b h c e k s t) (hg : 0 < 1 + c - k) (hah : h < a) (hq : a * (1 - k) - c * (1 - h) ≤ 0) (hJ : h * c ≤ a * (k - 1)) :
    ⟪x 0 - x 1, x 2 - x 3⟫ ≤ 0 ∧ ⟪x 4 - x 1, x 2 - x 3⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 4, x 2 - x 3⟫ := by
  have hk1 : 0 < k - 1 := pos_of_mul_pos_right ((mul_pos H.hh H.hc).trans_le hJ) H.ha.le
  have hMp := H.x4F2
  have hah' := sub_pos.2 hah
  have hY : Y N c e (-(k - 1)) = x 2 - x 3 := by
    simp only [Y]; rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
  set w := (a * e + b * c) + (b * (1 - k) + e * (1 - h)) with hw
  set w1 := w - (a * (1 - k) - c * (1 - h)) with hw1
  have hw1' : 0 < w1 := by linarith
  have key := row_gen N hN ha2 hb0 L 0 (v := ![c, e, -(k - 1)]) (d := ![w1, w, -w1]) (by
    intro i
    fin_cases i
    · left
      simp [rimSgn, ffp]; linarith [mul_pos H.ha H.he, mul_pos H.hb H.hc]
    · right
      constructor
      · simp [rimSgn, ffp]; linarith
      · simp [rimSgn, ffp]; linarith [mul_pos hw1' hah']
    · right
      constructor
      · simp [rimSgn, ffp]; exact le_of_eq (by ring)
      · simp [rimSgn, ffp]
        refine lt_of_lt_of_eq (mul_pos hMp hMp) ?_
        rw [hw1, hw]; ring
    · left
      simp [rimSgn, ffp]; linarith [H.x2F3]
    · left
      simp [rimSgn, ffp]; linarith [H.he]
    · left
      simp [rimSgn, ffp]; linarith
    · right
      constructor
      · simp [rimSgn, ffp]; exact le_of_eq (by ring)
      · simp [rimSgn, ffp]; linarith [mul_pos hMp hg]
    · left
      simp [rimSgn, ffp]; linarith [H.x2F7]
    · left
      simp [rimSgn, ffp]; linarith [H.x2F8])
  have r0 := key 0
  have r1 := key 1
  have r3 := key 3
  simp only [rimPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hY] at r0 r1 r3
  refine ⟨?_, ?_, r3⟩
  · rw [← neg_sub (x 1) (x 0), inner_neg_left]; linarith
  · rw [← neg_sub (x 1) (x 4), inner_neg_left]; linarith

/-- `b Q` in the depths of the rim 0143. -/
theorem QQ_b (N : NF29 x) (L : Lt N a b h c e k s t) : b • QQ x h k = (k * b + h * e) • (x 0 - x 1) +
    (h * ((a * e + b * c) - (k * b + h * e))) • (x 4 - x 1) - (h * (k * b + h * e)) • (x 3 - x 4) := by
  unfold QQ
  rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x2, N.x3, N.x4]; simp only [nfP]; module

/-- **`x2` is below `x3` at `Q`**, for `0 ≤ J`. -/
theorem belowJ (N : NF29 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hM : k * b + h * e < a * e + b * c)
    (h0 : ⟪x 0 - x 1, x 2 - x 3⟫ ≤ 0) (h4 : ⟪x 4 - x 1, x 2 - x 3⟫ ≤ 0) (h34 : 0 ≤ ⟪x 3 - x 4, x 2 - x 3⟫) :
    ⟪x 2 - x 3, QQ x h k⟫ < 0 := by
  have hJ : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have c4 := mul_pos H.hh (sub_pos.2 hM)
  have c3 := mul_pos H.hh hJ
  have f := congrArg (fun y => ⟪y, x 2 - x 3⟫) (QQ_b N L)
  simp only [inner_add_left, inner_sub_left (_ • _ + _ • _) (_ • _), real_inner_smul_left] at f
  rw [real_inner_comm]
  by_contra hn
  push Not at hn
  have i0 := mul_nonneg hJ.le (neg_nonneg.2 h0)
  have i4 := mul_nonneg c4.le (neg_nonneg.2 h4)
  have i3 := mul_nonneg c3.le h34
  have iq := mul_nonneg H.hb.le hn
  have z0 := (mul_eq_zero.1 (show (k * b + h * e) * -⟪x 0 - x 1, x 2 - x 3⟫ = 0 by linarith)).resolve_left hJ.ne'
  have z4 := (mul_eq_zero.1 (show (h * ((a * e + b * c) - (k * b + h * e))) * -⟪x 4 - x 1, x 2 - x 3⟫ = 0 by linarith)).resolve_left c4.ne'
  have z3 := (mul_eq_zero.1 (show (h * (k * b + h * e)) * ⟪x 3 - x 4, x 2 - x 3⟫ = 0 by linarith)).resolve_left c3.ne'
  have r0 : x 0 - x 1 = h • (x 3 - x 4) - (a - h) • (x 4 - x 1) + b • (x 5 - x 1) := by
    rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have r2 : x 2 - x 3 = (k - 1) • (x 3 - x 4) + (k - 1 - c) • (x 4 - x 1) - e • (x 5 - x 1) := by
    rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have g0 := congrArg (fun y => ⟪y, x 2 - x 3⟫) r0
  have g2 := congrArg (fun y => ⟪y, x 2 - x 3⟫) r2
  simp only [inner_add_left, inner_sub_left (_ • _) (_ • _), inner_sub_left (_ • _ + _ • _) (_ • _), real_inner_smul_left] at g0 g2
  have z4' : ⟪x 4 - x 1, x 2 - x 3⟫ = 0 := by linarith
  have z0' : ⟪x 0 - x 1, x 2 - x 3⟫ = 0 := by linarith
  rw [z3, z4', z0'] at g0
  have z5 := (mul_eq_zero.1 (show b * ⟪x 5 - x 1, x 2 - x 3⟫ = 0 by linarith)).resolve_left H.hb.ne'
  rw [z3, z4', z5] at g2
  have := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (show (2 : Fin 7) ≠ 3 by decide)))
  linarith

/-- The rim 1235 at `Q`, for `L ≤ 0`. -/
theorem rowsQ (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (L : Lt N a b h c e k s t)
    (H : Cvx a b h c e k s t) (hg : 0 < 1 + c - k) (hhk : h < k)
    (hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e)) (hL : s * (k * b + h * e) - (1 - t) * (k * a - h * c) ≤ 0) :
    0 ≤ ⟪x 2 - x 3, QQ x h k⟫ := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hK := H.x0F4
  have hJ : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hkh := sub_pos.2 hhk
  have hF3 : 0 < (k * a - h * c) * (1 - b - h) + (k * b + h * e) * a := by linarith [mul_pos H.hh H.x2F3, mul_pos hkh H.ha]
  have hY : Y N (k * a - h * c) (-(k * b + h * e)) 0 = QQ x h k := by
    rw [QQ_eq N L]; simp only [Y]; module
  set Nn := t * (k * a - h * c) + (s - 1) * (k * b + h * e) with hNn'
  have hMS := mul_pos hM hsg
  set w := (a * e + b * c) * (s + t - 1) + s * Nn with hw
  have key := row_gen N hN ha2 hb0 L 1 (v := ![k * a - h * c, -(k * b + h * e), 0]) (d := ![w * (s - 1), w * t, -(Nn * (s + t - 1))]) (by
    intro i
    fin_cases i
    · right
      constructor
      · simp [rimSgn, ffp]; exact le_of_eq (by ring)
      · simp [rimSgn, ffp]
        refine sub_pos.1 (lt_of_lt_of_eq (mul_pos (mul_pos H.hs hNn) hNn) ?_)
        rw [hw, hNn']; ring
    · left
      simp [rimSgn, ffp]; linarith [mul_pos H.hh hK]
    · left
      simp [rimSgn, ffp]; linarith [mul_pos hkh hM]
    · left
      simp [rimSgn, ffp]; linarith
    · left
      simp [rimSgn, ffp]; linarith [mul_pos H.hk hJ]
    · right
      constructor
      · simp [rimSgn, ffp]
      · simp [rimSgn, ffp]; linarith [mul_pos hNn hsg]
    · left
      simp [rimSgn, ffp]; linarith [mul_pos hK H.he, mul_pos hJ hg]
    · left
      simp [rimSgn, ffp]; linarith
    · right
      constructor
      · simp [rimSgn, ffp]; linarith
      · simp [rimSgn, ffp]
        refine sub_pos.1 (lt_of_lt_of_eq (mul_pos hMS hsg) ?_)
        rw [hw]; ring)
  have r1 := key 1
  simp only [rimPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hY] at r1
  exact r1

/-- The second endgame guard holds in the whole domain. -/
theorem hF0_of (H : Cvx a b h c e k s t) (h1 : h ≤ 1) (hhk : h < k) (hq : a * (1 - k) - c * (1 - h) ≤ 0) :
    0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
  refine pos_of_mul_pos_right (a := a) ?_ H.ha.le
  have i1 := mul_nonneg H.x0F8.le (neg_nonneg.2 hq)
  have i2 := mul_nonneg H.hs.le (mul_nonneg (sub_nonneg.2 h1) H.x5F2.le)
  rcases h1.lt_or_eq with h' | h'
  · linarith [mul_pos H.hs (mul_pos (sub_pos.2 h') H.x5F2)]
  · have j : a * (1 - k) - c * (1 - h) < 0 := by rw [h']; linarith [mul_pos H.ha (show 0 < k - 1 by linarith)]
    linarith [mul_pos H.x0F8 (neg_pos.2 j)]

/-- **The wall `J < 0`**, up to the tie `t c = s e`, and for `s < 1` the tie `k = 1 + c` and the case `N ≤ 0`. -/
def WallJN (N : NF29 x) : Prop :=
  -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) → N.h0 < N.h2 → N.h0 * -N.a2 ≤ -N.a0 * (N.h2 - 1) →
    N.t * -N.a2 = N.s * -N.b2 ∨ (N.s < 1 ∧ N.a2 + N.h2 = 1) ∨ N.t * (N.h2 * -N.a0 - N.h0 * -N.a2) + (N.s - 1) * (N.h2 * N.b0 + N.h0 * -N.b2) ≤ 0

theorem wallJ_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht1 : N.t < 1) (hgl : N.a2 + N.h2 ≤ 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) : WallJN N := by
  intro hq hhk hJ
  by_contra hne
  push Not at hne
  obtain ⟨hne, hk1, hNn⟩ := hne
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have H := cvx_of N hD.ha2 hD.hb0
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hah := hA.ha hq hhk
  have hM : N.h2 * N.b0 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by
    rcases lt_or_ge N.s 1 with hs | hs
    · linarith [hA.hM hs hq hhk]
    · linarith [hMH hs hq hhk]
  have hq' : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 := by linarith
  have hg : 0 < 1 + -N.a2 - N.h2 := by
    rcases le_or_gt 1 N.s with hs | hs
    · refine pos_of_mul_pos_right (a := N.t) ?_ H.ht.le
      linarith [H.x2F7, mul_nonneg (sub_nonneg.2 hs) H.he.le]
    · linarith [lt_of_le_of_ne hgl (hk1 hs)]
  obtain ⟨r0, r4, r34⟩ := rowsD N hN hD.ha2 hD.hb0 L H hg hah hq' hJ
  have hb := belowJ N L H hM r0 r4 r34
  rcases lt_or_ge 0 (N.s * (N.h2 * N.b0 + N.h0 * -N.b2) - (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2)) with hL | hL
  · exact endgame N hN hD.hOB hD.ha2 hD.hb0 L H hNn ht1 hg hhk hL hb (Or.inr ⟨hne, hF0_of H h1 hhk hq'⟩)
  · exact absurd (rowsQ N hN hD.ha2 hD.hb0 L H hg hhk hNn hL) (not_le.2 hb)

end geom

/-- The open statement `ChamberB.StageGOpen29Q30` with one more hypothesis, the wall `WallJN`. -/
def StageGOpen29Q31 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ RegionTrN N → ChamberB.WallBN N → WallJN N → False

theorem stageGOpen29Q30_of_Q31 (hQ : StageGOpen29Q31) : ChamberB.StageGOpen29Q30 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB
    (wallJ_of N hI hD ht ha hWM hWA)

end Minimality.H29.ChamberJ
