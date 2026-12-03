module

public import Minimality.Type24ViewCell

/-!
# Type24OffOB1K0Cone

K0 cone cell (k0cone, type 24 off OB1, regime G1): the free view u with facets up {0, 4, 5} and down {2, 3, 7, 8}, rim cycle (0, 2, 6, 4) and depth chain x4 < x0 < x2 < x6 closes the face (lexAny_of_cells; facets 1 and 6 not needed).  k0cone_edge36: the same cell at u = rho (x0 - x4) + (x6 - x3), the edge view x6 - x3 tilted toward x0 - x4 (closes the region around shape #854 where the corner pencils and the landed letters fail).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.ViewCell


namespace Minimality.T24.K0Cone

/-- Levels: only level 0 (the free view u) is used by the facet and rim facts. -/
def k0coneL : Fin 3 → Lev := ![.free, .free, .free]

theorem k0cone_cell0264 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (f0 : 0 < ⟪F.N 0, u⟫)
    (f2 : ⟪F.N 2, u⟫ < 0) (f3 : ⟪F.N 3, u⟫ < 0) (f4 : 0 < ⟪F.N 4, u⟫) (f5 : 0 < ⟪F.N 5, u⟫)
    (f7 : ⟪F.N 7, u⟫ < 0) (f8 : ⟪F.N 8, u⟫ < 0) (d40 : ⟪x 4, u⟫ < ⟪x 0, u⟫) (d02 : ⟪x 0, u⟫ < ⟪x 2, u⟫)
    (d26 : ⟪x 2, u⟫ < ⟪x 6, u⟫) : Gen.LexAny F :=
  lexAny_of_cells F k0coneL (fun _ => u)
    [[[(0,0,.pos)]],[[(2,0,.neg)]],[[(3,0,.neg)]],[[(4,0,.pos)]],[[(5,0,.pos)]],[[(7,0,.neg)]],[[(8,0,.neg)]]]
    ⟨f0, f2, f3, f4, f5, f7, f8⟩
    [[(4,0,0,.neg)],[(0,2,0,.neg)],[(2,6,0,.neg)]]
    ⟨d40, d02, d26⟩ [] trivial [] trivial (by decide)

theorem k0cone_edge36 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (ρ : ℝ) (u : ℝ³)
    (hu : u = ρ • (x 0 - x 4) + (x 6 - x 3)) (f0 : 0 < ⟪F.N 0, u⟫)
    (f2 : ⟪F.N 2, u⟫ < 0) (f3 : ⟪F.N 3, u⟫ < 0) (f4 : 0 < ⟪F.N 4, u⟫) (f5 : 0 < ⟪F.N 5, u⟫)
    (f7 : ⟪F.N 7, u⟫ < 0) (f8 : ⟪F.N 8, u⟫ < 0) (d40 : ⟪x 4, u⟫ < ⟪x 0, u⟫) (d02 : ⟪x 0, u⟫ < ⟪x 2, u⟫)
    (d26 : ⟪x 2, u⟫ < ⟪x 6, u⟫) : Gen.LexAny F := by
  subst hu
  exact k0cone_cell0264 F _ f0 f2 f3 f4 f5 f7 f8 d40 d02 d26

end Minimality.T24.K0Cone
