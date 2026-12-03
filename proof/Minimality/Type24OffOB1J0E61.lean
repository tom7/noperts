module

public import Minimality.Type24OffOB1J0II2Strata

/-!
# Type24OffOB1J0E61

J0 II2 S1 sliver letter: a135_E61, view e61L = (x6 - x1, x6 - x5, N3), rim 0 1 2 3 4, from facet-sign and rim hypotheses (hfac, hrim).  The region hypotheses (j0s1_E61_hyp) are open: they need not-OB1 and hB1 (RISK-OFFOB1-1201 J0 REGIME II2 CLOSURE, PART 6).  TODO lint: hRA, hd, hs, ht0, hst, s, t unused (general form F hfac hrim).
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


def e61L : Fin 3 → Lev := ![Lev.pair 6 1, Lev.pair 6 5, Lev.nrm 3 true]
def e61Rim : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

theorem e61_lt (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) (h : ⟪x v, x 6 - x 1⟫ < ⟪x w, x 6 - x 1⟫) :
    LexLt3 (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) v) (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) w) :=
  Or.inl (sub_pos.2 h)

theorem a135_E61 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hfac : ⟪F.N 2, x 6 - x 1⟫ < 0 ∧ ⟪F.N 3, x 6 - x 1⟫ < 0 ∧ ⟪F.N 6, x 6 - x 1⟫ < 0)
    (hrim : ⟪x 3, x 6 - x 1⟫ < ⟪x 4, x 6 - x 1⟫ ∧ ⟪x 0, x 6 - x 1⟫ < ⟪x 4, x 6 - x 1⟫ ∧
      ⟪x 2, x 6 - x 1⟫ < ⟪x 3, x 6 - x 1⟫ ∧
      ((⟪x 0, x 6 - x 1⟫ < ⟪x 1, x 6 - x 1⟫ ∧ ⟪x 1, x 6 - x 1⟫ < ⟪x 2, x 6 - x 1⟫) ∨
       (⟪x 2, x 6 - x 1⟫ < ⟪x 1, x 6 - x 1⟫ ∧ ⟪x 1, x 6 - x 1⟫ < ⟪x 0, x 6 - x 1⟫))) :
    Gen.LexAny F := by
  obtain ⟨h2, h3, h6⟩ := hfac
  obtain ⟨r34, r04, r23, r1⟩ := hrim
  have g2 : SgnRel SignType.neg ⟪F.N 2, (e61L 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ := by
    simpa [e61L, Lev.vec, SgnRel] using h2
  have g3 : SgnRel SignType.neg ⟪F.N 3, (e61L 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ := by
    simpa [e61L, Lev.vec, SgnRel] using h3
  have g6 : SgnRel SignType.neg ⟪F.N 6, (e61L 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ := by
    simpa [e61L, Lev.vec, SgnRel] using h6
  have hff : FacFacts F e61L (![0, 0, 0] : Fin 3 → ℝ³) [(2, 0, SignType.neg), (3, 0, SignType.neg), (6, 0, SignType.neg)] :=
    ⟨g2, g3, g6⟩
  have e := e61_lt F (x := x)
  have c1 : LexLt3 (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 3) (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 4) := e 3 4 r34
  have c2 := e 0 4 r04
  have c3 := e 2 3 r23
  have k1 : LexLt3 (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 0) (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 1) ∨
      LexLt3 (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 2) (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 1) := by
    rcases r1 with ⟨a, _⟩ | ⟨a, _⟩
    · exact Or.inl (e _ _ a)
    · exact Or.inr (e _ _ a)
  have k2 : LexLt3 (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 0) (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 1) ∨
      LexLt3 (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 1) (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 0) := by
    rcases r1 with ⟨a, _⟩ | ⟨_, a⟩
    · exact Or.inl (e _ _ a)
    · exact Or.inr (e _ _ a)
  have k3 : LexLt3 (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 1) (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 2) ∨
      LexLt3 (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 2) (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 1) := by
    rcases r1 with ⟨_, a⟩ | ⟨a, _⟩
    · exact Or.inl (e _ _ a)
    · exact Or.inr (e _ _ a)
  have k4 : LexLt3 (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 1) (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 2) ∨
      LexLt3 (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 1) (lexZ F e61L (![0, 0, 0] : Fin 3 → ℝ³) 0) := by
    rcases r1 with ⟨_, a⟩ | ⟨_, a⟩
    · exact Or.inl (e _ _ a)
    · exact Or.inr (e _ _ a)
  exact lexAny_of_view F e61L (![0, 0, 0] : Fin 3 → ℝ³) e61Rim
    ({1, 4, 5, 7, 8} : Finset (Fin 9)) ({0, 2, 3, 6} : Finset (Fin 9))
    [(2, 0, SignType.neg), (3, 0, SignType.neg), (6, 0, SignType.neg)] hff [] trivial [] trivial
    [[(3, 4)], [(0, 4)], [(2, 3)], [(0, 1), (2, 1)], [(0, 1), (1, 0)], [(1, 2), (2, 1)], [(1, 2), (1, 0)]]
    ⟨c1, c2, c3, k1, k2, k3, k4⟩ (by decide)

end Minimality.T24.OSpec
