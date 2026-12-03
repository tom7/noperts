module

public import Minimality.Type24OffOB1K0G1Wide

/-!
# Type24OffOB1K0G1V61b

K0 G1: V61 facet patterns P6 (+-+++-+-+, rim 0 1 2 3 6) and P7 (+++++-+-+, rim 1 2 3 6); facet-sign hypotheses are oracle signs at real in-region points (not vacuous); facet 8 handled at level 1 as in k0g1_V61_f8a/f8b.  RISK-OFFOB1-1201 K0 G1 LETTERS, PART 3.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}
def k0g1_V61_P6_Rim : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 6]

/-- pattern 6: facet signs +-+++-+-+, rim 01236, lex >><<<. -/
theorem k0g1_V61_P6 (F : S0xFac 9 s0x_S24 x)
    (f0 : 0 < ⟪F.N 0, vBCm x⟫)
    (f1 : ⟪F.N 1, vBCm x⟫ < 0)
    (f2 : 0 < ⟪F.N 2, vBCm x⟫)
    (f3 : 0 < ⟪F.N 3, vBCm x⟫)
    (f4 : 0 < ⟪F.N 4, vBCm x⟫)
    (f5 : ⟪F.N 5, vBCm x⟫ < 0)
    (f6 : 0 < ⟪F.N 6, vBCm x⟫)
    (f7 : ⟪F.N 7, vBCm x⟫ < 0)
    (l10 : LexLt3 (lexZ F a134L (vBCmFr x) 1) (lexZ F a134L (vBCmFr x) 0))
    (l21 : LexLt3 (lexZ F a134L (vBCmFr x) 2) (lexZ F a134L (vBCmFr x) 1))
    (l23 : LexLt3 (lexZ F a134L (vBCmFr x) 2) (lexZ F a134L (vBCmFr x) 3))
    (l36 : LexLt3 (lexZ F a134L (vBCmFr x) 3) (lexZ F a134L (vBCmFr x) 6))
    (l60 : LexLt3 (lexZ F a134L (vBCmFr x) 6) (lexZ F a134L (vBCmFr x) 0)) :
    Gen.LexAny F :=
  lexAny_of_view F a134L (vBCmFr x) k0g1_V61_P6_Rim ({0, 2, 3, 4, 6, 8} : Finset (Fin 9)) ({1, 5, 7} : Finset (Fin 9))
    [(0, 0, SignType.pos), (1, 0, SignType.neg), (2, 0, SignType.pos), (3, 0, SignType.pos), (4, 0, SignType.pos), (5, 0, SignType.neg), (6, 0, SignType.pos), (7, 0, SignType.neg), (8, 0, SignType.zero), (8, 1, SignType.pos)]
    ⟨f0, f1, f2, f3, f4, f5, f6, f7, k0g1_V61_f8a F, k0g1_V61_f8b F⟩ [] trivial [] trivial [[(1, 0)], [(2, 1)], [(2, 3)], [(3, 6)], [(6, 0)]]
    ⟨l10, l21, l23, l36, l60⟩ (by decide)

def k0g1_V61_P7_Rim : ZMod 4 → Fin 7 := ![1, 2, 3, 6]

/-- pattern 7: facet signs +++++-+-+, rim 1236, lex ><<<. -/
theorem k0g1_V61_P7 (F : S0xFac 9 s0x_S24 x)
    (f0 : 0 < ⟪F.N 0, vBCm x⟫)
    (f1 : 0 < ⟪F.N 1, vBCm x⟫)
    (f2 : 0 < ⟪F.N 2, vBCm x⟫)
    (f3 : 0 < ⟪F.N 3, vBCm x⟫)
    (f4 : 0 < ⟪F.N 4, vBCm x⟫)
    (f5 : ⟪F.N 5, vBCm x⟫ < 0)
    (f6 : 0 < ⟪F.N 6, vBCm x⟫)
    (f7 : ⟪F.N 7, vBCm x⟫ < 0)
    (l21 : LexLt3 (lexZ F a134L (vBCmFr x) 2) (lexZ F a134L (vBCmFr x) 1))
    (l23 : LexLt3 (lexZ F a134L (vBCmFr x) 2) (lexZ F a134L (vBCmFr x) 3))
    (l36 : LexLt3 (lexZ F a134L (vBCmFr x) 3) (lexZ F a134L (vBCmFr x) 6))
    (l61 : LexLt3 (lexZ F a134L (vBCmFr x) 6) (lexZ F a134L (vBCmFr x) 1)) :
    Gen.LexAny F :=
  lexAny_of_view F a134L (vBCmFr x) k0g1_V61_P7_Rim ({0, 1, 2, 3, 4, 6, 8} : Finset (Fin 9)) ({5, 7} : Finset (Fin 9))
    [(0, 0, SignType.pos), (1, 0, SignType.pos), (2, 0, SignType.pos), (3, 0, SignType.pos), (4, 0, SignType.pos), (5, 0, SignType.neg), (6, 0, SignType.pos), (7, 0, SignType.neg), (8, 0, SignType.zero), (8, 1, SignType.pos)]
    ⟨f0, f1, f2, f3, f4, f5, f6, f7, k0g1_V61_f8a F, k0g1_V61_f8b F⟩ [] trivial [] trivial [[(2, 1)], [(2, 3)], [(3, 6)], [(6, 1)]]
    ⟨l21, l23, l36, l61⟩ (by decide)

end Minimality.T24.OSpec
