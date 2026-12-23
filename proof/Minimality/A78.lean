module

public import MathlibSubset
public import Minimality.A48b
public import Minimality.A59

/-!
# A78: Guard1b with the caller's facts `Residue236 F` and `P5 x <= 0`
-/

@[expose] public section

namespace Minimality.A78

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635
open Minimality.A59

variable {x : Fin 7 → ℝ³}

def Guard1bR : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → P5 x ≤ 0 →
    ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ →
    ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ →
    P4 x ≤ 0 → J8 F < 0 → ⟪x 3 - x 2, x 3 - x 6⟫ ≤ 0 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t → Guard x

theorem leafB_of' (hG : Guard1bR) (h : LeafBRest) : LeafB := by
  intro x F s t hCR hq hr hR hP4 hP5
  have hO : OB1 x := hCR.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have ho : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have e3 : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ :=
    fun e => hLx (A20.a20_lexAny F hO hHR hr' ho hR.1 hR.2.1 e)
  have e4 : ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ :=
    fun e => hLx (A20Mirror.a20_lexAny_mirror' F hO hHR hq' ho hR.1 hR.2.1 e)
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have nOr : ∀ {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}, CoreRestDomain x F s t →
      ¬ EdgeOrbitMirror.OrientA x s ∧ ¬ EdgeOrbitMirror.OrientB x t := by
    intro x F s t hCR
    have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
    have hst := Minimality.T24.TailHinge.s_add_t_gt_one F hCR.2.2.2.2.2.2.1
    have hor := fun (ho : EdgeOrbitMirror.OrientA x s ∨ EdgeOrbitMirror.OrientB x t) =>
      (EdgeOrbitMirror.cell1_edge_orbit F hCR.1 (ChainTails3.cbarIn_of_coreRestDomain hCR) hCR.2.2.2.2.1
        hCR.2.2.2.2.2.1 (by linarith) hCR.2.2.2.2.2.2.1 ho).elim hLx (A48b.noSplit_of_dom F hCR)
    exact ⟨fun ho => hor (Or.inl ho), fun ho => hor (Or.inr ho)⟩
  by_cases hJ : J8 F < 0
  · refine A48b.noSplit_of_dom F hCR (j8_split F hCR hq hr e3 hP4 hJ ?_)
    by_cases huv : 0 < ⟪x 3 - x 2, x 3 - x 6⟫
    · exact Or.inl huv
    · exact Or.inr (hG x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ (not_lt.1 huv) (nOr F hCR).1 (nOr F hCR).2)
  by_cases hJ' : J8 (Sym.sym24 F) < 0
  · refine A48b.noSplit_of_dom (Sym.sym24 F) hCR' (j8_split_mirror F hCR hq hr e4 hP5 hJ' ?_)
    by_cases huv : 0 < ⟪x 3 - x 6, x 3 - x 2⟫
    · exact Or.inl huv
    · exact Or.inr (hG (x ∘ Sym.pi24) (Sym.sym24 F) t s hCR' (by rw [y31]; exact hr)
        (by rw [y32]; exact hq) ((A20Mirror.residue236_iff_pi24 F).2 hR) (show P5 (x ∘ Sym.pi24) ≤ 0 from hP4) e4 e3 hP5 hJ' (not_lt.1 huv) (nOr _ hCR').1 (nOr _ hCR').2)
  have hst := Minimality.T24.TailHinge.s_add_t_gt_one F hCR.2.2.2.2.2.2.1
  have hor := fun (ho : EdgeOrbitMirror.OrientA x s ∨ EdgeOrbitMirror.OrientB x t) =>
    (EdgeOrbitMirror.cell1_edge_orbit F hO (ChainTails3.cbarIn_of_coreRestDomain hCR) hCR.2.2.2.2.1
      hCR.2.2.2.2.2.1 (by linarith) hCR.2.2.2.2.2.2.1 ho).elim hLx (A48b.noSplit_of_dom F hCR)
  exact h x F s t hCR hq hr hR hP4 hP5 (not_lt.1 hJ) (not_lt.1 hJ')
    (s_lt_one F hCR hq hr (not_lt.1 hJ)) (t_lt_one' F hCR hq hr (not_lt.1 hJ')) (fun ho => hor (Or.inl ho))
    (fun ho => hor (Or.inr ho))

end Minimality.A78
