module

public import Minimality.Type29Transport

/-!
# Type 29: the wall `b < 1` for `1 < s`, off the tie `t c = s e`

Letters as in `Type29Transport`; `m = b + h w`, `h w = e (a - h) / g`, `J = a (k - 1) - h c < 0`.
* `1 < m` and `L ≤ 0` (`L_pos`): `x5` is below `x0` at `P = x3 - x4` unless `⟪C, P⟫ < 0`, so the exchange gives `⟪C, P⟫ ≤ 0` and `x2` not above `x0` (`exchT`).
  With `L ≤ 0` also `⟪Q, P⟫ ≤ 0`, that is `k x0 ≤ h x2`; but `x2` is above `x1` at `P`.  Contradiction.
* The other guards of `RegionTr` follow from the walls: `WallGAN` gives `k < c` and one of the two cases of the endgame (`hii_of`);
  for `1 ≤ b` the class inequality gives `h (1 + c) < k a`, and the facet 356 at `x0` gives `h s < (1 - t) a`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.ChamberB
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

section scalar
variable {a b h c e k s t : ℝ}

/-- The endgame guard, from the wall `WallGA`. -/
theorem hii_of (H : Cvx a b h c e k s t) (h1 : h ≤ 1) (hs : 1 < s) (ht1 : t < 1) (hhk : h < k) (hq : a * (1 - k) ≤ c * (1 - h))
    (hga : t * (k - c) - (1 - s) * e ≤ 0 ∨ k * s < c) (hne : t * c ≠ s * e) :
    (0 ≤ s * k - (1 - t) * c - s * e ∧ 0 ≤ t * (c - k) - (s - 1) * e ∧ 0 < (s * k - (1 - t) * c - s * e) + (t * (c - k) - (s - 1) * e)) ∨
      (t * c ≠ s * e ∧ 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hs1 := sub_pos.2 hs
  have h1' := sub_nonneg.2 h1
  rcases le_or_gt 0 (s * k - (1 - t) * c - s * e) with hbe | hbe
  · left
    have hva : 0 ≤ t * (c - k) - (s - 1) * e := by
      rcases hga with h' | h'
      · linarith
      · have j : 0 ≤ s * (t * (c - k) - (s - 1) * e) := by
          linarith [mul_pos H.ht (sub_pos.2 h'), mul_nonneg hs1.le (by linarith : 0 ≤ t * c - s * e)]
        exact nonneg_of_mul_nonneg_right j H.hs
    refine ⟨hbe, hva, lt_of_le_of_ne (add_nonneg hbe hva) fun h0 => hne ?_⟩
    have e1 : s * k - (1 - t) * c - s * e = 0 := by linarith
    have e2 : t * (c - k) - (s - 1) * e = 0 := by linarith
    have j : (s + t - 1) * (t * c - s * e) = 0 := by linear_combination t * e1 + s * e2
    linarith [(mul_eq_zero.1 j).resolve_left hsg.ne']
  · right
    refine ⟨hne, ?_⟩
    have j2 := mul_nonneg (sub_pos.2 ht1).le (sub_nonneg.2 hq)
    rcases lt_trichotomy k 1 with hk | hk | hk
    · linarith [mul_pos H.hs (mul_pos H.hb (sub_pos.2 hk)), mul_nonneg H.hs.le (mul_nonneg H.he.le h1')]
    · have : h < 1 := by linarith
      rw [hk] at j2 ⊢
      linarith [mul_pos H.hs (mul_pos H.he (sub_pos.2 this))]
    · linarith [mul_pos (sub_pos.2 hk) H.x0F8, mul_nonneg h1' (neg_pos.2 hbe).le, mul_nonneg H.hs.le h1']

end scalar

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- **The exchange at `P = x3 - x4`**: the 0143 comparison at `T` puts `x0` above `x5`. -/
theorem exchT (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (L : Lt N a b h c e k s t)
    (H : Cvx a b h c e k s t) (G : GuardT a b h c e k s t)
    (h3 : 0 < (1 + c - k) * (b - 1) + e * (a - h)) (hT : 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫) :
    ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0 := by
  obtain ⟨E1, E2, E3⟩ := Exchange.exchange N hN hOB (by linarith [L.ha, L.hh, G.hah])
    (by have := G.hHM; rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk] at this; linarith)
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hbp : ⟪x 4 - x 6, x 3 - x 4⟫ < 0 := by
    have e1 : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by module
    have j : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    rw [e1, inner_sub_right, real_inner_comm]; linarith [hOB.1]
  have r5 : (s + t - 1) • (x 5 - x 1) = (s - 1) • (x 5 - x 6) - s • (x 4 - x 6) := by
    rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have r0 : (1 + c - k) • (x 0 - x 5) = TT x a h c e k + ((1 + c - k) * (b - 1) + e * (a - h)) • (x 5 - x 1) := by
    unfold TT
    rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have up : 0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ → ⟪x 5, x 3 - x 4⟫ < ⟪x 0, x 3 - x 4⟫ := by
    intro hc
    have h5 := congrArg (fun y => ⟪y, x 3 - x 4⟫) r5
    simp only [inner_sub_left, real_inner_smul_left] at h5
    simp only [inner_sub_left] at hc hbp
    have j5 : 0 < ⟪x 5, x 3 - x 4⟫ - ⟪x 1, x 3 - x 4⟫ := by
      refine pos_of_mul_pos_right (a := s + t - 1) ?_ hsg.le
      linarith [mul_nonneg (sub_pos.2 G.hs).le hc, mul_pos H.hs (neg_pos.2 hbp)]
    have h0 := congrArg (fun y => ⟪y, x 3 - x 4⟫) r0
    simp only [inner_add_left, real_inner_smul_left] at h0
    rw [real_inner_comm (x 3 - x 4) (TT x a h c e k), inner_sub_left (x 0), inner_sub_left (x 5)] at h0
    have j0 : 0 < ⟪x 0, x 3 - x 4⟫ - ⟪x 5, x 3 - x 4⟫ := by
      refine pos_of_mul_pos_right (a := 1 + c - k) ?_ G.hg.le
      linarith [mul_pos h3 j5]
    linarith
  rw [inner_sub_left (x 2)]
  rcases lt_trichotomy ⟪x 5 - x 6, x 3 - x 4⟫ 0 with hc | hc | hc
  · exact ⟨hc.le, by linarith [E2 hc]⟩
  · refine ⟨hc.le, ?_⟩
    by_contra hn
    push Not at hn
    exact E3 hc ⟨up hc.ge, by linarith⟩
  · linarith [E1 hc, up hc.le]

/-- **`L > 0`** for `1 < m`. -/
theorem L_pos (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (G : GuardT a b h c e k s t) (h3 : 0 < (1 + c - k) * (b - 1) + e * (a - h)) (h34 : 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫) :
    0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
  by_contra hL
  push Not at hL
  obtain ⟨hc, hy⟩ := exchT N hN hOB L H G h3 h34
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hs1 := sub_pos.2 G.hs
  obtain ⟨hbp, -⟩ := signsP N hOB
  have hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e) :=
    add_pos (mul_pos H.ht H.x0F4) (mul_pos hs1 (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)))
  have h4 := sub_nonneg.2 G.h4
  have hF : 0 < (1 - t) * (1 + c - k) * (k * a - h * c) + s * e * (k * a - h * (1 + c)) :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos (sub_pos.2 G.ht1) G.hg) H.x0F4) (mul_nonneg (mul_pos H.hs H.he).le h4)
  have hG : 0 < t * (1 + c - k) * (k * a - h * c) - (s - 1) * e * (k * a - h * (1 + c)) := by
    linarith [mul_pos H.x0F4 H.x2F7, mul_pos (mul_pos hs1 H.he) H.hh]
  have f2 := congrArg (fun y => ⟪y, x 3 - x 4⟫) (frameT2 N L)
  have fQ := congrArg (fun y => ⟪y, x 3 - x 4⟫) (frameQ N L)
  simp only [inner_sub_left (_ • _ - _ • _) (_ • _), inner_sub_left (_ • _) (_ • _), real_inner_smul_left] at f2 fQ
  rw [real_inner_comm (x 3 - x 4) (TT x a h c e k)] at f2
  have hSg := mul_pos hsg (mul_pos H.hh G.hg)
  have h2 : 0 < ⟪x 2 - x 1, x 3 - x 4⟫ := by
    refine pos_of_mul_pos_right (a := (s + t - 1) * (h * (1 + c - k))) ?_ hSg.le
    linarith [mul_nonneg (mul_pos hsg H.hk).le h34, mul_pos hF (neg_pos.2 hbp), mul_nonneg hG.le (neg_nonneg.2 hc)]
  have hq : ⟪QQ x h k, x 3 - x 4⟫ ≤ 0 := by
    have j : 0 ≤ (s + t - 1) * -⟪QQ x h k, x 3 - x 4⟫ := by
      linarith [mul_nonneg (neg_nonneg.2 hL) (neg_pos.2 hbp).le, mul_nonneg hNn.le (neg_nonneg.2 hc)]
    linarith [nonneg_of_mul_nonneg_right j hsg]
  have e20 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by module
  rw [e20, inner_sub_left] at hy
  unfold QQ at hq
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hq
  linarith [mul_pos (sub_pos.2 G.hhk) h2, mul_nonneg H.hk.le (neg_nonneg.2 hy)]

/-- **The wall `b < 1`** (`1 < s`, `J < 0`, off the tie `t c = s e`), and `b + h w ≤ 1` where the guards at `T` hold. -/
def WallBN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) → N.h0 < N.h2 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 →
    N.b0 < 1 ∧ (N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) →
        (1 + -N.a2 - N.h2) * (N.b0 - 1) + -N.b2 * (-N.a0 - N.h0) ≤ 0)

theorem wallB_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht1 : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGA : ChamberGA.WallGAN N) : WallBN N := by
  intro hs hq hhk hJ hne
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have H := cvx_of N hD.ha2 hD.hb0
  have hah := hA.ha hq hhk
  have hM := hMH hs.le hq hhk
  have W := hGA hs.le hq hhk
  have hs1 := sub_pos.2 hs
  have hck : N.h2 < -N.a2 := by
    rcases W.hga with h' | h'
    · have j : 0 < N.t * (-N.a2 - N.h2) := by linarith [mul_pos hs1 H.he]
      linarith [pos_of_mul_pos_right j H.ht.le]
    · linarith [mul_pos hs1 H.hk]
  have hg : 0 < 1 + -N.a2 - N.h2 := by linarith
  have main : N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) →
        (1 + -N.a2 - N.h2) * (N.b0 - 1) + -N.b2 * (-N.a0 - N.h0) ≤ 0 := by
    intro h4 h8
    by_contra h3
    push Not at h3
    have G : GuardT (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t :=
      ⟨hs, ht1, hg, hhk, hah, by linarith, hck.le, h4, by linarith, h8⟩
    have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨-, -, h34⟩ := rowsT N hN hD.ha2 hD.hb0 L H G h3.le
    exact tr_false N hN hD.hOB hD.ha2 hD.hb0 L H
      ⟨G, L_pos N hN hD.hOB L H G h3 h34, Or.inl h3.le, hii_of H h1 hs ht1 hhk hq W.hga hne⟩
  refine ⟨?_, main⟩
  by_contra hb
  push Not at hb
  have hb1 := sub_nonneg.2 hb
  have hV : N.h0 * (1 + -N.a2 + -N.b2) < N.h2 * (1 + -N.a0 - N.b0) := by
    have := hD.hV
    unfold NF29.V at this
    linarith
  have h4 : N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 := by linarith [mul_pos H.hh H.he, mul_nonneg H.hk.le hb1]
  have hu : 0 < (1 - N.t) * -N.a0 - N.s * N.h0 := by linarith [H.x0F8, mul_nonneg H.hs.le hb1]
  have h5 := mul_pos H.he (sub_pos.2 hah)
  have := main h4 (by linarith [mul_pos hu hg, mul_pos H.hs h5])
  linarith [mul_nonneg hg.le hb1]

end geom

/-- The open statement `Transport.StageGOpen29Q29` with one more hypothesis, the wall `WallBN`. -/
def StageGOpen29Q30 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ RegionTrN N → WallBN N → False

theorem stageGOpen29Q29_of_Q30 (hQ : StageGOpen29Q30) : Transport.StageGOpen29Q29 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr
    (wallB_of N hI hD ht hWM hWA hWG)

end Minimality.H29.ChamberB
