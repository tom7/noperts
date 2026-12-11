module

public import Minimality.Chamber24
public import Minimality.OffBandShape
public import Minimality.HeadSelf
public import Minimality.SeamT1Closed
public import Minimality.TailLam2Split

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.ChamberRes

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.Corner
  Minimality.Frame Minimality.MidAssembly Minimality.TailSplit Minimality.T24.Sym

/-- Residual type-24 chamber: facts satisfied by every hole point (`CoreRestDomain`) that is not
Rupert.  The mirror fields are in terms of `x ∘ pi24` and the mirror facets `sym24 F`. -/
structure ChamberRes24 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  base : Chamber24 x s t
  sigmaTau : ¬ (0 < Minimality.OffBandWlog.sigma542 F ∧ 0 < Minimality.OffBandWlog.tau542 F)
  notSeam : ¬ Minimality.T24.SeamCarve.SeamC x
  lamD : 0 ≤ Minimality.TailFlipFacet.LamD (frameY x 1 0 2 6)
  lam2 : 0 ≤ Minimality.TailLam2Split.Lam2 x
  tailOpen : gdet x < 0 → Minimality.HeadMirror.OpenTailCtx x F
  mirTailOpen : gdet (x ∘ pi24) < 0 →
    Minimality.HeadMirror.OpenTailCtx (x ∘ pi24) (sym24 F)
  b3Tail : gdet x ≤ 0 → 1 < b3 x
  b3Mir : gdet (x ∘ pi24) ≤ 0 → 1 < b3 (x ∘ pi24)
  n2u : gdet (x ∘ pi24) < 0 → 0 < ⟪F.N 2, x 6 - x 3⟫

/-! ### Satisfiability (non-vacuity of the residual fields)
The residual fields are consequences of `not IsRupert`; the region they cut out is non-empty exactly as
long as the hole is, so only the scalar inequalities can be tested.  Float sampling (4e6 draws,
`samp.py`; ChamR + qa..qc + 1 < s+t + NoCell scalar items 1<=d+e .. L2<=L1, L2p<=L1p; the `det(NfH,NfI,NfC)`
and `QuadCond` items of NoCellIneqs9 NOT imposed) gave 82605 chamber points; of them 37371 satisfy
`0 <= LamD` and `0 <= Lam2` (31409 with `gdet < 0`, 5962 with `gdet >= 0`), and every sample with
`gdet < 0` has `b3 > 1` (field b3Tail).  Witness (tail, g<0), frame coordinates
(a3,b3,c3)=(7.046,9.103,7.720), (a4,b4,c4)=(3.0987,2.6208,3.1061), (a5,b5,c5)=(2.8196,2.8906,2.2037),
s=0.7044, t=2.5104: LamD=2.04, Lam2=6.32, g=-3.47.
The in-chamber point `x369` (section 3 of Chamber24) is a TAIL point with LamD = 19/4 * (-15/16) < 0 (so it is
closed by tail_lam_neg_rupert', it does not satisfy field lamD), Lam2 = 3789/256 > 0, g = -21/8 < 0. -/

theorem seamC_rupert {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (h : CoreRestDomain x F s t) (hS : Minimality.T24.SeamCarve.SeamC x) :
    IsRupert (univ.image x) := by
  obtain ⟨h0, h1, h2, h3⟩ := Minimality.OpenSeven.seamCells_of
    Minimality.SeamT1Closed.seamT1GeNeg'_proof
  exact Minimality.SeamT1Wire.seamCRupert_of_T1'
    (Minimality.SeamT1Wire.seamT1R6'_of_res h0 h1 h2 h3) x F s t h hS

theorem chamberRes24_of_dom {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (h : CoreRestDomain x F s t) (hR : ¬ IsRupert (univ.image x)) : ChamberRes24 x F s t := by
  have hd := h
  obtain ⟨_, hH, _, _, hs, ht, hx3, _⟩ := hd
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  have hdet := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  refine
    { base := chamber24_of_hole h
      sigmaTau := fun ⟨a, b⟩ => hnf (Minimality.OffBandShape.cell3_of_EF F hs ht hx3 a b)
      notSeam := fun hS => hR (seamC_rupert h hS)
      lamD := ?_
      lam2 := ?_
      tailOpen := ?_
      mirTailOpen := ?_
      b3Tail := fun hg => Minimality.TailWire.tail_b3_of_g F hH.1.1 hs ht hx3 hg
      b3Mir := ?_
      n2u := Minimality.OffBandShape.n2u_pos F }
  · by_contra hl
    exact hR (Minimality.TailLam2Neg.tail_lam_neg_rupert' F hs ht hx3 hdet (not_le.1 hl) hnf)
  · by_contra hl
    exact hR (Minimality.TailLam2Neg.tail_lam2_neg_rupert F hs ht hx3 hdet (not_le.1 hl) hnf)
  · intro hg
    by_contra hno
    exact hR (Minimality.TailSplit.tailCtx_of h hg |> fun C =>
      Minimality.HeadMirror.tailCtxRupert_of_ctx C hno)
  · intro hg
    by_contra hno
    exact hR (Minimality.HeadMirror.head_mirror_closed h hg hno)
  · intro hg
    rcases Minimality.HeadSelf.mirror_dom h with hR' | ⟨G, hd'⟩
    · exact absurd hR' hR
    obtain ⟨_, hH', _, _, hs', ht', hx3', _⟩ := hd'
    exact Minimality.TailWire.tail_b3_of_g G hH'.1.1 hs' ht' hx3' hg

theorem chamberRes24_of_hole {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    {s t : ℝ} (h : CoreRestDomain x (mkFac24 fs hh) s t) (hN : IsNopert (Finset.univ.image x)) :
    ChamberRes24 x (mkFac24 fs hh) s t :=
  chamberRes24_of_dom h (fun hR => hN.2 hR)


end Minimality.ChamberRes
