module

public import Minimality.Type24ViewCell

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell

namespace Minimality.OffBandT2Edge25

variable {x : Fin 7 → ℝ³}

/-- Edge-25 lex view `(x5 - x2, x2 - x3, x2 - x0)`. -/
def levE25 : Fin 3 → Lev := ![.pair 5 2, .pair 2 3, .pair 2 0]

private theorem e25_inner (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (a b : Fin 7) (fr : ℝ³) :
    ⟪F.N t, (Lev.pair a b).vec F fr⟫ = F.f t (x a) - F.f t (x b) := F.inner_sub t a b

private theorem e25_f1 (F : S0xFac 9 s0x_S24 x) (h : F.f 1 (x 5) < F.f 1 (x 2)) :
    ⟪F.N 1, (levE25 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ < 0 := by
  have := e25_inner F 1 5 2 0
  simp only [levE25, Matrix.cons_val_zero] at this ⊢
  rw [this]; linarith

private theorem e25_f8 (F : S0xFac 9 s0x_S24 x) (h : F.f 8 (x 2) = F.f 8 (x 5)) :
    ⟪F.N 8, (levE25 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ = 0 := by
  have := e25_inner F 8 5 2 0
  simp only [levE25, Matrix.cons_val_zero] at this ⊢
  rw [this]; linarith

private theorem e25_f4a (F : S0xFac 9 s0x_S24 x) (h : F.f 4 (x 5) < F.f 4 (x 2)) :
    ⟪F.N 4, (levE25 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ < 0 := by
  have := e25_inner F 4 5 2 0
  simp only [levE25, Matrix.cons_val_zero] at this ⊢
  rw [this]; linarith

private theorem e25_f4z (F : S0xFac 9 s0x_S24 x) (h : F.f 4 (x 5) = F.f 4 (x 2)) :
    ⟪F.N 4, (levE25 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ = 0 := by
  have := e25_inner F 4 5 2 0
  simp only [levE25, Matrix.cons_val_zero] at this ⊢
  rw [this]; linarith

private theorem e25_f4l1 (F : S0xFac 9 s0x_S24 x) (h : F.f 4 (x 2) ≤ F.f 4 (x 3)) :
    ⟪F.N 4, (levE25 1).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 1)⟫ ≤ 0 := by
  show ⟪F.N 4, x 2 - x 3⟫ ≤ 0
  rw [F.inner_sub]; linarith

/-- The facet-4 group: `f4 x5 ≤ f4 x2`, and at a tie `f4 x2 ≤ f4 x3`. -/
private theorem e25_f4 (F : S0xFac 9 s0x_S24 x)
    (h : F.f 4 (x 5) < F.f 4 (x 2) ∨ (F.f 4 (x 5) = F.f 4 (x 2) ∧ F.f 4 (x 2) ≤ F.f 4 (x 3))) :
    ⟪F.N 4, (levE25 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ < 0 ∨
      (⟪F.N 4, (levE25 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ = 0 ∧
        ⟪F.N 4, (levE25 1).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 1)⟫ < 0) ∨
      (⟪F.N 4, (levE25 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ = 0 ∧
        ⟪F.N 4, (levE25 1).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 1)⟫ = 0) := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (e25_f4a F h)
  · rcases (e25_f4l1 F h2).lt_or_eq with h3 | h3
    · exact Or.inr (Or.inl ⟨e25_f4z F h1, h3⟩)
    · exact Or.inr (Or.inr ⟨e25_f4z F h1, h3⟩)

/-- Level-0 closer on the edge-25 view: sigma tie `f8 x2 = f8 x5`, `f1 x5 < f1 x2`, facet 4 not up, R1, R4. -/
theorem lexAny_of_e25_lvl0 (F : S0xFac 9 s0x_S24 x)
    (hσ : F.f 8 (x 2) = F.f 8 (x 5)) (h1 : F.f 1 (x 5) < F.f 1 (x 2))
    (h4 : F.f 4 (x 5) < F.f 4 (x 2) ∨ (F.f 4 (x 5) = F.f 4 (x 2) ∧ F.f 4 (x 2) ≤ F.f 4 (x 3)))
    (hR1 : ⟪x 2, x 5 - x 2⟫ < ⟪x 0, x 5 - x 2⟫)
    (hR4 : ⟪x 0, x 5 - x 2⟫ < ⟪x 4, x 5 - x 2⟫ ∨ ⟪x 3, x 5 - x 2⟫ < ⟪x 4, x 5 - x 2⟫) :
    Gen.LexAny F :=
  lexAny_of_cells F levE25 ![0, 0, 0]
    [[[(1, 0, .neg)]], [[(8, 0, .zero)]],
      [[(4, 0, .neg)], [(4, 0, .zero), (4, 1, .neg)], [(4, 0, .zero), (4, 1, .zero)]]]
    ⟨e25_f1 F h1, e25_f8 F hσ, e25_f4 F h4⟩
    [[(2, 0, 0, .neg)], [(0, 4, 0, .neg), (3, 4, 0, .neg)]] ⟨hR1, hR4⟩ [] trivial [] trivial (by decide)

/-- Tie variant `z3 = z4` at level 0, `z3 < z4` at level 1; (B) a level-0 disjunction. -/
theorem lexAny_of_e25_z34 (F : S0xFac 9 s0x_S24 x)
    (hσ : F.f 8 (x 2) = F.f 8 (x 5)) (h1 : F.f 1 (x 5) < F.f 1 (x 2))
    (h4 : F.f 4 (x 5) < F.f 4 (x 2) ∨ (F.f 4 (x 5) = F.f 4 (x 2) ∧ F.f 4 (x 2) ≤ F.f 4 (x 3)))
    (hz : ⟪x 3 - x 4, x 5 - x 2⟫ = 0) (hp : 0 < ⟪x 3 - x 4, x 3 - x 2⟫)
    (hB : ⟪x 2, x 5 - x 2⟫ < ⟪x 0, x 5 - x 2⟫ ∨ ⟪x 2, x 5 - x 2⟫ < ⟪x 3, x 5 - x 2⟫ ∨
      ⟪x 4, x 5 - x 2⟫ < ⟪x 0, x 5 - x 2⟫) :
    Gen.LexAny F := by
  have e0 : ⟪x 3, x 5 - x 2⟫ = ⟪x 4, x 5 - x 2⟫ := by rw [inner_sub_left] at hz; linarith
  have e1 : ⟪x 3, x 2 - x 3⟫ < ⟪x 4, x 2 - x 3⟫ := by
    simp only [inner_sub_left, inner_sub_right] at hp ⊢; linarith
  exact lexAny_of_cells F levE25 ![0, 0, 0]
    [[[(1, 0, .neg)]], [[(8, 0, .zero)]],
      [[(4, 0, .neg)], [(4, 0, .zero), (4, 1, .neg)], [(4, 0, .zero), (4, 1, .zero)]]]
    ⟨e25_f1 F h1, e25_f8 F hσ, e25_f4 F h4⟩
    [[(3, 4, 0, .zero)], [(3, 4, 1, .neg)],
      [(2, 0, 0, .neg), (2, 3, 0, .neg), (4, 0, 0, .neg)]] ⟨e0, e1, hB⟩ [] trivial [] trivial (by decide)

/-- J52 variant: `z0 = z3 = z4` at level 0, R1, and Va at level 1. -/
theorem lexAny_of_e25_j52 (F : S0xFac 9 s0x_S24 x)
    (hσ : F.f 8 (x 2) = F.f 8 (x 5)) (h1 : F.f 1 (x 5) < F.f 1 (x 2))
    (h4 : F.f 4 (x 5) < F.f 4 (x 2) ∨ (F.f 4 (x 5) = F.f 4 (x 2) ∧ F.f 4 (x 2) ≤ F.f 4 (x 3)))
    (hz3 : ⟪x 3 - x 4, x 5 - x 2⟫ = 0) (hz0 : ⟪x 4 - x 0, x 5 - x 2⟫ = 0)
    (hR1 : ⟪x 2, x 5 - x 2⟫ < ⟪x 0, x 5 - x 2⟫)
    (hVa : ⟪x 0 - x 4, x 2 - x 3⟫ < 0 ∨ 0 < ⟪x 3 - x 4, x 3 - x 2⟫) :
    Gen.LexAny F := by
  have e3 : ⟪x 3, x 5 - x 2⟫ = ⟪x 4, x 5 - x 2⟫ := by rw [inner_sub_left] at hz3; linarith
  have e0 : ⟪x 0, x 5 - x 2⟫ = ⟪x 4, x 5 - x 2⟫ := by rw [inner_sub_left] at hz0; linarith
  have hV : ⟪x 0, x 2 - x 3⟫ < ⟪x 4, x 2 - x 3⟫ ∨ ⟪x 3, x 2 - x 3⟫ < ⟪x 4, x 2 - x 3⟫ := by
    rcases hVa with h | h
    · left; rw [inner_sub_left] at h; linarith
    · right
      simp only [inner_sub_left, inner_sub_right] at h ⊢; linarith
  exact lexAny_of_cells F levE25 ![0, 0, 0]
    [[[(1, 0, .neg)]], [[(8, 0, .zero)]],
      [[(4, 0, .neg)], [(4, 0, .zero), (4, 1, .neg)], [(4, 0, .zero), (4, 1, .zero)]]]
    ⟨e25_f1 F h1, e25_f8 F hσ, e25_f4 F h4⟩
    [[(3, 4, 0, .zero)], [(0, 4, 0, .zero)], [(2, 0, 0, .neg)],
      [(0, 4, 1, .neg), (3, 4, 1, .neg)]] ⟨e3, e0, hR1, hV⟩ [] trivial [] trivial (by decide)

end Minimality.OffBandT2Edge25
