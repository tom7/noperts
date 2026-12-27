module

public import Minimality.TailClassALits
public import Minimality.TailK2Closed
public import MathlibSubset
public import Minimality.SeamT1Neg
public import Minimality.SeamT1Pos
public import Minimality.MidG0SeamT1
public import Minimality.FaceTieBridge
public import Minimality.ResidueRows
public import Minimality.FaceCircleClosed
public import Minimality.SeamInstances
public import Minimality.SeamRouteFrame
public import Minimality.MidG0SeamS
public import Minimality.K02General
public import Minimality.SeamRouteLits
public import Minimality.SeamRowC05264
public import Minimality.SeamCovers
public import Minimality.Type24A1Tie
public import Minimality.MidG0SeamT1B
public import Minimality.Type24CornerOpen
public import Minimality.Type24HoleStatement
public import Minimality.EdgeTiltBD
public import Minimality.EdgeViewLink
import Mathlib.Topology.GDelta.MetrizableSpace
public import Minimality.TailSplit
public import Minimality.TailLam2Neg
public import Minimality.HeadMirrorMid

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandWlog

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly Minimality.T24
  Minimality.Frame Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.TailFlipFacet
  Minimality.T24.Corner Minimality.T24.Stmt Minimality.TailWire Minimality.TailSplit
  Minimality.TailK2Wire Minimality.TailK2Close Minimality.T24.Sym Minimality.TailMirror
    Minimality.HeadMirrorMid
  Minimality.T24.ChamberAssembly Minimality.T24.M4

/-- `mirror_or_hole` remembering that the mirror facet data is `sym24 F` as functions. -/
private theorem mirror_or_hole' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    HasInwardMotion (univ.image (x ∘ pi24)) ∨
      ∃ G : S0xFac 9 s0x_S24 (x ∘ pi24), (∀ t y, G.f t y = F.f (sig24 t) y) ∧ Hole24 (x ∘ pi24) G := by
  have hh : ∀ t i, (i ∈ s0x_S24 t → facAff532 (sym24 F) t ((x ∘ pi24) i) = 0) ∧
      (i ∉ s0x_S24 t → facAff532 (sym24 F) t ((x ∘ pi24) i) < 0) :=
    fun t i => ⟨fun hi => (sym24 F).zero t i hi, fun hi => (sym24 F).neg t i hi⟩
  rcases type24_rupert_or_hole (facAff532 (sym24 F) 0) (facAff532 (sym24 F) 1) (facAff532 (sym24 F) 5)
    (facAff532 (sym24 F) 7) (facAff532 (sym24 F) 4) (facAff532 (sym24 F) 2) (facAff532 (sym24 F) 3) (facAff532 (sym24 F) 6)
    (facAff532 (sym24 F) 8) (hh 0) (hh 1) (hh 5) (hh 7) (hh 4) (hh 2) (hh 3) (hh 6) (hh 8) with hR | ⟨_, hH⟩
  · exact Or.inl hR
  · exact Or.inr ⟨_, fun t y => by fin_cases t <;> rfl, hH⟩

theorem mirror_dom' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) :
    HasInwardMotion (univ.image x) ∨ ∃ G : S0xFac 9 s0x_S24 (x ∘ pi24),
      (∀ t y, G.f t y = F.f (sig24 t) y) ∧ CoreRestDomain (x ∘ pi24) G t s := by
  obtain ⟨hO, hH, _, _, hs, ht, hx3, _⟩ := hdom
  rcases mirror_or_hole' F with hR | ⟨G, hGf, hG⟩
  · exact Or.inl (hasInwardMotion_of_comp_pi24 hR)
  have hO' : H24K.SAT.OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 = t • ((x ∘ pi24) 4 - (x ∘ pi24) 0)
      + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simpa [pi24, add_comm] using hx3
  by_cases hL : Minimality.T24.Kenobi.LCTriAny G
  · exact Or.inl (hasInwardMotion_of_comp_pi24 (Minimality.T24.Kenobi.hasInwardMotion_of_LCTriAny G hL))
  by_cases hF : Gen.FreeAny (x ∘ pi24)
  · exact Or.inl (hasInwardMotion_of_comp_pi24 (Gen.freeAny_hasInwardMotion hF))
  by_cases hRup : HasInwardMotion (univ.image (x ∘ pi24))
  · exact Or.inl (hasInwardMotion_of_comp_pi24 hRup)
  · exact Or.inr ⟨G, hGf, hO', hG, hL, hF, ht, hs, hx3', hRup⟩

/-- Off band (`0 ≤ ⟪N2, x6 - x3⟫`) forces `g' ≤ 0`. -/
private theorem gdet_mirror_nonpos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h : 0 ≤ ⟪F.N 2, x 6 - x 3⟫) : gdet (x ∘ pi24) ≤ 0 := by
  have hE := frameE_det_ne_of_fac F
  have h0 := frameY_0 hE
  have h2 := frameY_2 hE
  have h6 := frameY_6 hE
  have h3 := frameY_eq_obl hE 3
  have h5 := frameY_eq_obl hE 5
  have hdet : (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det =
      (oblX0 x 5 + oblX2 x 5 - 1) * (oblX6 x 3 - 1) -
        oblX6 x 5 * (oblX0 x 3 + oblX2 x 3) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h0, h2, h6, h3, h5]
    simp; ring
  have ev3 := fac_eval F 2 3
  have ev5 := fac_eval F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev3 ev5
  rw [F.zero 2 5 (by decide)] at ev5
  have hid : oblX6 x 5 * ⟪F.N 2, x 6 - x 3⟫ = (-F.f 2 (x 1)) *
      (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det := by
    rw [hdet, F.inner_sub]
    linear_combination (oblX6 x 3 - 1) * ev5 - oblX6 x 5 * ev3
  have hc5 : 0 < oblX6 x 5 := (type24OfFac F).X6_pos (v := 5) (by decide)
  have hf1 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have hD : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hf1 hneg
    have h2' := mul_nonneg hc5.le h
    linarith
  rw [gdet_comp_pi24 hE]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply] at hD ⊢
  linarith

end Minimality.OffBandWlog
