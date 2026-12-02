module

public import Minimality.Type24OB1VE8D06
public import Minimality.Type24OB1VE8T7G
public import Minimality.Type24OB1VE8T7E

/-!
# Type24OB1VE8T7H

OB1 VE8 T7c: the rim ties 06, 50, 35 at v3 (apex germs (3,1,-), (0,2,-), (1,0,+); D06 for the tie-06 derivative), and ve8_t7_alone_of_tie63 = ve8_t7_alone with only the tie-63 case as the open hypothesis hT63 (it now also takes hO : OB1, through D06; hA is no longer needed). HR-REVIEW-1201 OB1 VE8 T7C DERIVATION.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236
open Minimality.T24.TwoCone

variable {x : Fin 7 → ℝ³}

/-- Tie 06, modulo tie 63. -/
theorem ve8_t7_tie06 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hO : H24K.SAT.OB1 x)
    (hA' : A236E (x ∘ Sym.pi24) (Sym.sym24 F)) (hV : OB1VRes x F)
    (hb3' : oblX2 (x ∘ Sym.pi24) 3 ≤ 1) (h4 : h236 x 4 < h236 x 0)
    (hT63 : ⟪x 6, a2v3 x F⟫ = ⟪x 3, a2v3 x F⟫ → ¬ WallE_cell0536_t7_32_62 x F)
    (h : ⟪x 0, a2v3 x F⟫ = ⟪x 6, a2v3 x F⟫) : ¬ WallE_cell0536_t7_32_62 x F := by
  by_cases h63 : ⟪x 6, a2v3 x F⟫ = ⟪x 3, a2v3 x F⟫
  · exact hT63 h63
  obtain ⟨hb3, hN3, -⟩ := id hV
  obtain ⟨lam, kap, hl, hk, K3⟩ := ve8_v3_depth_pos x F hb3 hN3 h4
  have K1 := ve8_v3_z3_le_z6 x F hC hA' hb3 hN3 hb3' h4
  obtain ⟨z36, z56⟩ := ve8_z_tie06 hl hk K1 K3 h h63
  exact not_wallE_c0536t7_apex31 F hb3 (faceV3_N3_E1 F hb3 hN3) (faceV3_N1_v3 F hb3 hN3)
    (ve8_N4_v3_pos x F hb3 hN3 h4) (ve8_v3_heights x F hb3 hN3).1 z36 z56 h.symm.le
    (fun _ => ve8_D06 x F hC hO hA' hb3')

/-- Tie 50 (no derivative; `hO` not needed). -/
theorem ve8_t7_tie50 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hA' : A236E (x ∘ Sym.pi24) (Sym.sym24 F)) (hV : OB1VRes x F)
    (hb3' : oblX2 (x ∘ Sym.pi24) 3 ≤ 1) (h4 : h236 x 4 < h236 x 0)
    (hT63 : ⟪x 6, a2v3 x F⟫ = ⟪x 3, a2v3 x F⟫ → ¬ WallE_cell0536_t7_32_62 x F)
    (h : ⟪x 5, a2v3 x F⟫ = ⟪x 0, a2v3 x F⟫) : ¬ WallE_cell0536_t7_32_62 x F := by
  by_cases h63 : ⟪x 6, a2v3 x F⟫ = ⟪x 3, a2v3 x F⟫
  · exact hT63 h63
  obtain ⟨hb3, hN3, -⟩ := id hV
  obtain ⟨lam, kap, hl, hk, K3⟩ := ve8_v3_depth_pos x F hb3 hN3 h4
  have K1 := ve8_v3_z3_le_z6 x F hC hA' hb3 hN3 hb3' h4
  obtain ⟨z03, z53, z36⟩ := ve8_z_tie50 hl hk K1 K3 h h63
  exact not_wallE_c0536t7_apex02 F hb3 (faceV3_N3_E1 F hb3 hN3) (faceV3_N1_v3 F hb3 hN3)
    (ve8_N4_v3_pos x F hb3 hN3 h4) (ve8_v3_heights x F hb3 hN3).2.1 z36 z03 z53

/-- Tie 35, modulo tie 63. -/
theorem ve8_t7_tie35 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hO : H24K.SAT.OB1 x)
    (hA' : A236E (x ∘ Sym.pi24) (Sym.sym24 F)) (hV : OB1VRes x F)
    (hb3' : oblX2 (x ∘ Sym.pi24) 3 ≤ 1) (h4 : h236 x 4 < h236 x 0)
    (hT63 : ⟪x 6, a2v3 x F⟫ = ⟪x 3, a2v3 x F⟫ → ¬ WallE_cell0536_t7_32_62 x F)
    (h : ⟪x 3, a2v3 x F⟫ = ⟪x 5, a2v3 x F⟫) : ¬ WallE_cell0536_t7_32_62 x F := by
  by_cases h63 : ⟪x 6, a2v3 x F⟫ = ⟪x 3, a2v3 x F⟫
  · exact hT63 h63
  obtain ⟨hb3, hN3, -⟩ := id hV
  obtain ⟨lam, kap, hl, hk, K3⟩ := ve8_v3_depth_pos x F hb3 hN3 h4
  have K1 := ve8_v3_z3_le_z6 x F hC hA' hb3 hN3 hb3' h4
  obtain ⟨z30, z50, z36⟩ := ve8_z_tie35 hk K1 K3 h h63
  have hh := ve8_v3_heights x F hb3 hN3
  have f3 := faceV3_N3_E1 F hb3 hN3
  have f1 := faceV3_N1_v3 F hb3 hN3
  have f4 := ve8_N4_v3_pos x F hb3 hN3 h4
  rcases lt_trichotomy (⟪x 0, a2v3 x F⟫) (⟪x 6, a2v3 x F⟫) with c | c | c
  · exact not_wallE_c0536t7_apex10 F hb3 f3 f1 f4 hh.2.2 c z30 z50
  · exact not_wallE_c0536t7_apex31 F hb3 f3 f1 f4 hh.1 z36 (by linarith) c.symm.le
      (fun _ => ve8_D06 x F hC hO hA' hb3')
  · exact not_wallE_c0536t7_apex31 F hb3 f3 f1 f4 hh.1 z36 (by linarith) c.le (fun e => absurd e c.ne)

/-- `ve8_t7_alone_of_tie` with the rim-tie hypothesis reduced to the tie-63 case only. -/
theorem ve8_t7_alone_of_tie63 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hO : H24K.SAT.OB1 x)
    (hA' : A236E (x ∘ Sym.pi24) (Sym.sym24 F)) (hV : OB1VRes x F)
    (hE : OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F)) (h4 : h236 x 4 < h236 x 0)
    (hT63 : ⟪x 6, a2v3 x F⟫ = ⟪x 3, a2v3 x F⟫ → ¬ WallE_cell0536_t7_32_62 x F) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  refine ve8_t7_alone_of_tie x F hC hA' hV hE h4 ?_
  intro htie
  rcases htie with h | h | h | h
  · exact ve8_t7_tie06 x F hC hO hA' hV hE.1 h4 hT63 h
  · exact hT63 h
  · exact ve8_t7_tie35 x F hC hO hA' hV hE.1 h4 hT63 h
  · exact ve8_t7_tie50 x F hC hA' hV hE.1 h4 hT63 h

end Minimality.T24.Cell
