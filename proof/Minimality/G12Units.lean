module

public import Minimality.G12Letter
public import Minimality.Type24ViewCell
public import Minimality.RCell24

@[expose] public section

set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# G12Units: the lex views U70 (cell C) and U63 (cells A, B) of the G12 residue (scratch)

Unit `(a, b)`: `u0 = N_a x N_b`, `v1 = <N_a,N_a> N_b - <N_a,N_b> N_a`, `v2 = N_a` (all with `F.N`).
-/

namespace Minimality.G12Units

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell

variable {x : Fin 7 → ℝ³}

/-- First tilt of the unit `(a, b)`. -/
noncomputable def unitV1 (F : S0xFac 9 s0x_S24 x) (a b : Fin 9) : ℝ³ :=
  ⟪F.N a, F.N a⟫ • F.N b - ⟪F.N a, F.N b⟫ • F.N a

/-- The three free vectors of the unit `(a, b)`: `(N_a x N_b, v1, 0)` (level 2 is `Lev.nrm a`). -/
noncomputable def unitFr (F : S0xFac 9 s0x_S24 x) (a b : Fin 9) : Fin 3 → ℝ³ :=
  ![cross (F.N a) (F.N b), unitV1 F a b, 0]

theorem inner_eq3_g12u (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

theorem inner_cross_self_sq (a b : ℝ³) :
    ⟪cross a b, cross a b⟫ = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := by
  rw [inner_eq3_g12u (cross a b), inner_eq3_g12u a, inner_eq3_g12u b, inner_eq3_g12u a b]
  simp [cross]; ring

theorem unit_n_a_zero (F : S0xFac 9 s0x_S24 x) (a b : Fin 9) : ⟪F.N a, cross (F.N a) (F.N b)⟫ = 0 := by
  rw [real_inner_comm]; exact inner_cross_left _ _

theorem unit_n_b_zero (F : S0xFac 9 s0x_S24 x) (a b : Fin 9) : ⟪F.N b, cross (F.N a) (F.N b)⟫ = 0 := by
  rw [real_inner_comm]; exact inner_cross_right _ _

theorem unit_na_v1 (F : S0xFac 9 s0x_S24 x) (a b : Fin 9) : ⟪F.N a, unitV1 F a b⟫ = 0 := by
  simp only [unitV1, inner_sub_right, inner_smul_right]; rw [real_inner_comm (F.N b)]; ring

/-- `<N_b, v1> > 0` as soon as `u0 = N_a x N_b` is nonzero (some `<N_t, u0> != 0`). -/
theorem unit_nb_v1 (F : S0xFac 9 s0x_S24 x) (a b t : Fin 9) (h : ⟪F.N t, cross (F.N a) (F.N b)⟫ ≠ 0) :
    0 < ⟪F.N b, unitV1 F a b⟫ := by
  have hne : cross (F.N a) (F.N b) ≠ 0 := fun h0 => h (by rw [h0, inner_zero_right])
  have hpos : 0 < ⟪cross (F.N a) (F.N b), cross (F.N a) (F.N b)⟫ := real_inner_self_pos.2 hne
  rw [inner_cross_self_sq] at hpos
  simp only [unitV1, inner_sub_right, inner_smul_right]
  rw [real_inner_comm (F.N a) (F.N b)]
  nlinarith

/-! ### U70: unit (7, 0) -/

/-- **U70** (unit `(7,0)`, chirality `(+,+)`): the lex view `(N7 x N0, q77 N0 - q70 N7, N7)`.
Hypotheses: level-0 facet signs of the six facets `1..6, 8`, and `z0 < z2 < z3` at `u0`
(rim `0-4-3-2`). -/
theorem u70_rupert (F : S0xFac 9 s0x_S24 x)
    (h1 : 0 < ⟪F.N 1, cross (F.N 7) (F.N 0)⟫) (h2 : ⟪F.N 2, cross (F.N 7) (F.N 0)⟫ < 0)
    (h3 : ⟪F.N 3, cross (F.N 7) (F.N 0)⟫ < 0) (h4 : 0 < ⟪F.N 4, cross (F.N 7) (F.N 0)⟫)
    (h5 : 0 < ⟪F.N 5, cross (F.N 7) (F.N 0)⟫) (h6 : ⟪F.N 6, cross (F.N 7) (F.N 0)⟫ < 0)
    (h8 : 0 < ⟪F.N 8, cross (F.N 7) (F.N 0)⟫)
    (r02 : ⟪x 0, cross (F.N 7) (F.N 0)⟫ < ⟪x 2, cross (F.N 7) (F.N 0)⟫)
    (r23 : ⟪x 2, cross (F.N 7) (F.N 0)⟫ < ⟪x 3, cross (F.N 7) (F.N 0)⟫) :
    IsRupert (Finset.univ.image x) := by
  have g70 := unit_n_a_zero F 7 0
  have g00 := unit_n_b_zero F 7 0
  have g71 := unit_na_v1 F 7 0
  have g01 := unit_nb_v1 F 7 0 1 h1.ne'
  refine Minimality.T24.RCell.lexAny_isRupert F ?_
  exact lexAny_of_cells F ![Lev.free, Lev.free, Lev.nrm 7 true] (unitFr F 7 0)
    [[[(7, 0, .zero)]], [[(7, 1, .zero)]], [[(0, 0, .zero)]], [[(0, 1, .pos)]], [[(1, 0, .pos)]],
      [[(2, 0, .neg)]], [[(3, 0, .neg)]], [[(4, 0, .pos)]], [[(5, 0, .pos)]], [[(6, 0, .neg)]],
      [[(8, 0, .pos)]]]
    ⟨g70, g71, g00, g01, h1, h2, h3, h4, h5, h6, h8⟩
    [[(0, 2, 0, .neg)], [(2, 3, 0, .neg)]] ⟨r02, r23⟩ [] trivial [] trivial (by decide)

/-! ### U63: unit (6, 3), chirality (-,-) -/

/-- Levels of U63 (`knm`): `(N6 x N3, -v1, -N6)`. -/
noncomputable def unitFrN (F : S0xFac 9 s0x_S24 x) (a b : Fin 9) : Fin 3 → ℝ³ :=
  ![cross (F.N a) (F.N b), -unitV1 F a b, 0]

def u63L : Fin 3 → Lev := ![Lev.free, Lev.free, Lev.nrm 6 false]

/-- U63 (chirality `(-,-)`) pattern 0: level-0 facet signs `+++0++0--` (facets 0..8), rim [0, 4, 6, 2, 5]. -/
theorem u63knm_p0 (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < ⟪F.N 0, cross (F.N 6) (F.N 3)⟫) (h1 : 0 < ⟪F.N 1, cross (F.N 6) (F.N 3)⟫) (h2 : 0 < ⟪F.N 2, cross (F.N 6) (F.N 3)⟫) (h4 : 0 < ⟪F.N 4, cross (F.N 6) (F.N 3)⟫) (h5 : 0 < ⟪F.N 5, cross (F.N 6) (F.N 3)⟫) (h7 : ⟪F.N 7, cross (F.N 6) (F.N 3)⟫ < 0) (h8 : ⟪F.N 8, cross (F.N 6) (F.N 3)⟫ < 0)
    (r04 : ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫) (r06 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫) (r26 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫) (r45 : ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫) (r56 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫) (rc : ⟪x 0, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫ ∨ ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫) :
    IsRupert (Finset.univ.image x) := by
  have g60 := unit_n_a_zero F 6 3
  have g30 := unit_n_b_zero F 6 3
  have g61 : ⟪F.N 6, -unitV1 F 6 3⟫ = 0 := by rw [inner_neg_right, unit_na_v1, neg_zero]
  have g31 : ⟪F.N 3, -unitV1 F 6 3⟫ < 0 := by
    have := unit_nb_v1 F 6 3 0 h0.ne'
    rw [inner_neg_right]; linarith
  refine Minimality.T24.RCell.lexAny_isRupert F ?_
  exact lexAny_of_cells F u63L (unitFrN F 6 3)
    [[[(6, 0, .zero)]], [[(6, 1, .zero)]], [[(3, 0, .zero)]], [[(3, 1, .neg)]], [[(0, 0, .pos)]], [[(1, 0, .pos)]], [[(2, 0, .pos)]], [[(4, 0, .pos)]], [[(5, 0, .pos)]], [[(7, 0, .neg)]], [[(8, 0, .neg)]]]
    ⟨g60, g61, g30, g31, h0, h1, h2, h4, h5, h7, h8⟩
    [[(0, 4, 0, .pos)], [(0, 6, 0, .pos)], [(2, 6, 0, .pos)], [(4, 5, 0, .neg)], [(5, 6, 0, .pos)], [(0, 5, 0, .neg), (2, 5, 0, .neg)]] ⟨r04, r06, r26, r45, r56, rc⟩ [] trivial [] trivial (by decide)

/-- U63 (chirality `(-,-)`) pattern 1: level-0 facet signs `+++0+-0--` (facets 0..8), rim [0, 4, 6, 1, 2, 5]. -/
theorem u63knm_p1 (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < ⟪F.N 0, cross (F.N 6) (F.N 3)⟫) (h1 : 0 < ⟪F.N 1, cross (F.N 6) (F.N 3)⟫) (h2 : 0 < ⟪F.N 2, cross (F.N 6) (F.N 3)⟫) (h4 : 0 < ⟪F.N 4, cross (F.N 6) (F.N 3)⟫) (h5 : ⟪F.N 5, cross (F.N 6) (F.N 3)⟫ < 0) (h7 : ⟪F.N 7, cross (F.N 6) (F.N 3)⟫ < 0) (h8 : ⟪F.N 8, cross (F.N 6) (F.N 3)⟫ < 0)
    (r01 : ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫) (r04 : ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫) (r06 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫) (r12 : ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫) (r14 : ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 1, cross (F.N 6) (F.N 3)⟫) (r15 : ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫) (r16 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 1, cross (F.N 6) (F.N 3)⟫) (r24 : ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫) (r26 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫) (r45 : ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫) (r56 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫) (rc : ⟪x 0, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫ ∨ ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫) :
    IsRupert (Finset.univ.image x) := by
  have g60 := unit_n_a_zero F 6 3
  have g30 := unit_n_b_zero F 6 3
  have g61 : ⟪F.N 6, -unitV1 F 6 3⟫ = 0 := by rw [inner_neg_right, unit_na_v1, neg_zero]
  have g31 : ⟪F.N 3, -unitV1 F 6 3⟫ < 0 := by
    have := unit_nb_v1 F 6 3 0 h0.ne'
    rw [inner_neg_right]; linarith
  refine Minimality.T24.RCell.lexAny_isRupert F ?_
  exact lexAny_of_cells F u63L (unitFrN F 6 3)
    [[[(6, 0, .zero)]], [[(6, 1, .zero)]], [[(3, 0, .zero)]], [[(3, 1, .neg)]], [[(0, 0, .pos)]], [[(1, 0, .pos)]], [[(2, 0, .pos)]], [[(4, 0, .pos)]], [[(5, 0, .neg)]], [[(7, 0, .neg)]], [[(8, 0, .neg)]]]
    ⟨g60, g61, g30, g31, h0, h1, h2, h4, h5, h7, h8⟩
    [[(0, 1, 0, .pos)], [(0, 4, 0, .pos)], [(0, 6, 0, .pos)], [(1, 2, 0, .neg)], [(1, 4, 0, .pos)], [(1, 5, 0, .neg)], [(1, 6, 0, .pos)], [(2, 4, 0, .pos)], [(2, 6, 0, .pos)], [(4, 5, 0, .neg)], [(5, 6, 0, .pos)], [(0, 5, 0, .neg), (2, 5, 0, .neg)]] ⟨r01, r04, r06, r12, r14, r15, r16, r24, r26, r45, r56, rc⟩ [] trivial [] trivial (by decide)

/-- U63 (chirality `(-,-)`) pattern 2: level-0 facet signs `+++0-+0--` (facets 0..8), rim [0, 5, 2, 6]. -/
theorem u63knm_p2 (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < ⟪F.N 0, cross (F.N 6) (F.N 3)⟫) (h1 : 0 < ⟪F.N 1, cross (F.N 6) (F.N 3)⟫) (h2 : 0 < ⟪F.N 2, cross (F.N 6) (F.N 3)⟫) (h4 : ⟪F.N 4, cross (F.N 6) (F.N 3)⟫ < 0) (h5 : 0 < ⟪F.N 5, cross (F.N 6) (F.N 3)⟫) (h7 : ⟪F.N 7, cross (F.N 6) (F.N 3)⟫ < 0) (h8 : ⟪F.N 8, cross (F.N 6) (F.N 3)⟫ < 0)
    (r02 : ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫) (r05 : ⟪x 5, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫) (r06 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫) (r25 : ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫) (r26 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫) (r56 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫) :
    IsRupert (Finset.univ.image x) := by
  have g60 := unit_n_a_zero F 6 3
  have g30 := unit_n_b_zero F 6 3
  have g61 : ⟪F.N 6, -unitV1 F 6 3⟫ = 0 := by rw [inner_neg_right, unit_na_v1, neg_zero]
  have g31 : ⟪F.N 3, -unitV1 F 6 3⟫ < 0 := by
    have := unit_nb_v1 F 6 3 0 h0.ne'
    rw [inner_neg_right]; linarith
  refine Minimality.T24.RCell.lexAny_isRupert F ?_
  exact lexAny_of_cells F u63L (unitFrN F 6 3)
    [[[(6, 0, .zero)]], [[(6, 1, .zero)]], [[(3, 0, .zero)]], [[(3, 1, .neg)]], [[(0, 0, .pos)]], [[(1, 0, .pos)]], [[(2, 0, .pos)]], [[(4, 0, .neg)]], [[(5, 0, .pos)]], [[(7, 0, .neg)]], [[(8, 0, .neg)]]]
    ⟨g60, g61, g30, g31, h0, h1, h2, h4, h5, h7, h8⟩
    [[(0, 2, 0, .pos)], [(0, 5, 0, .pos)], [(0, 6, 0, .pos)], [(2, 5, 0, .neg)], [(2, 6, 0, .pos)], [(5, 6, 0, .pos)]] ⟨r02, r05, r06, r25, r26, r56⟩ [] trivial [] trivial (by decide)

/-- U63 (chirality `(-,-)`) pattern 3: level-0 facet signs `+++0--0--` (facets 0..8), rim [0, 5, 2, 1, 6]. -/
theorem u63knm_p3 (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < ⟪F.N 0, cross (F.N 6) (F.N 3)⟫) (h1 : 0 < ⟪F.N 1, cross (F.N 6) (F.N 3)⟫) (h2 : 0 < ⟪F.N 2, cross (F.N 6) (F.N 3)⟫) (h4 : ⟪F.N 4, cross (F.N 6) (F.N 3)⟫ < 0) (h5 : ⟪F.N 5, cross (F.N 6) (F.N 3)⟫ < 0) (h7 : ⟪F.N 7, cross (F.N 6) (F.N 3)⟫ < 0) (h8 : ⟪F.N 8, cross (F.N 6) (F.N 3)⟫ < 0)
    (r01 : ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫) (r02 : ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫) (r06 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫) (r12 : ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫) (r15 : ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫) (r16 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 1, cross (F.N 6) (F.N 3)⟫) (r25 : ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫) (r26 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫) (r56 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫) :
    IsRupert (Finset.univ.image x) := by
  have g60 := unit_n_a_zero F 6 3
  have g30 := unit_n_b_zero F 6 3
  have g61 : ⟪F.N 6, -unitV1 F 6 3⟫ = 0 := by rw [inner_neg_right, unit_na_v1, neg_zero]
  have g31 : ⟪F.N 3, -unitV1 F 6 3⟫ < 0 := by
    have := unit_nb_v1 F 6 3 0 h0.ne'
    rw [inner_neg_right]; linarith
  refine Minimality.T24.RCell.lexAny_isRupert F ?_
  exact lexAny_of_cells F u63L (unitFrN F 6 3)
    [[[(6, 0, .zero)]], [[(6, 1, .zero)]], [[(3, 0, .zero)]], [[(3, 1, .neg)]], [[(0, 0, .pos)]], [[(1, 0, .pos)]], [[(2, 0, .pos)]], [[(4, 0, .neg)]], [[(5, 0, .neg)]], [[(7, 0, .neg)]], [[(8, 0, .neg)]]]
    ⟨g60, g61, g30, g31, h0, h1, h2, h4, h5, h7, h8⟩
    [[(0, 1, 0, .pos)], [(0, 2, 0, .pos)], [(0, 6, 0, .pos)], [(1, 2, 0, .neg)], [(1, 5, 0, .neg)], [(1, 6, 0, .pos)], [(2, 5, 0, .neg)], [(2, 6, 0, .pos)], [(5, 6, 0, .pos)]] ⟨r01, r02, r06, r12, r15, r16, r25, r26, r56⟩ [] trivial [] trivial (by decide)

/-- U63 (chirality `(-,-)`) pattern 4: level-0 facet signs `+-+0--0--` (facets 0..8), rim [0, 1, 2, 5]. -/
theorem u63knm_p4 (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < ⟪F.N 0, cross (F.N 6) (F.N 3)⟫) (h1 : ⟪F.N 1, cross (F.N 6) (F.N 3)⟫ < 0) (h2 : 0 < ⟪F.N 2, cross (F.N 6) (F.N 3)⟫) (h4 : ⟪F.N 4, cross (F.N 6) (F.N 3)⟫ < 0) (h5 : ⟪F.N 5, cross (F.N 6) (F.N 3)⟫ < 0) (h7 : ⟪F.N 7, cross (F.N 6) (F.N 3)⟫ < 0) (h8 : ⟪F.N 8, cross (F.N 6) (F.N 3)⟫ < 0)
    (r01 : ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫) (r02 : ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫) (r12 : ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫) (r15 : ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫) (r25 : ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫) :
    IsRupert (Finset.univ.image x) := by
  have g60 := unit_n_a_zero F 6 3
  have g30 := unit_n_b_zero F 6 3
  have g61 : ⟪F.N 6, -unitV1 F 6 3⟫ = 0 := by rw [inner_neg_right, unit_na_v1, neg_zero]
  have g31 : ⟪F.N 3, -unitV1 F 6 3⟫ < 0 := by
    have := unit_nb_v1 F 6 3 0 h0.ne'
    rw [inner_neg_right]; linarith
  refine Minimality.T24.RCell.lexAny_isRupert F ?_
  exact lexAny_of_cells F u63L (unitFrN F 6 3)
    [[[(6, 0, .zero)]], [[(6, 1, .zero)]], [[(3, 0, .zero)]], [[(3, 1, .neg)]], [[(0, 0, .pos)]], [[(1, 0, .neg)]], [[(2, 0, .pos)]], [[(4, 0, .neg)]], [[(5, 0, .neg)]], [[(7, 0, .neg)]], [[(8, 0, .neg)]]]
    ⟨g60, g61, g30, g31, h0, h1, h2, h4, h5, h7, h8⟩
    [[(0, 1, 0, .pos)], [(0, 2, 0, .pos)], [(1, 2, 0, .neg)], [(1, 5, 0, .neg)], [(2, 5, 0, .neg)]] ⟨r01, r02, r12, r15, r25⟩ [] trivial [] trivial (by decide)

def u63Lp : Fin 3 → Lev := ![Lev.free, Lev.free, Lev.nrm 6 true]

/-- U63 (chirality `(+,+)`): level-0 facet signs `+++0+-0--`, rim 1-2-3-4-6 (sampled: only at the mirror). -/
theorem u63m_p (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < ⟪F.N 0, cross (F.N 6) (F.N 3)⟫) (h1 : 0 < ⟪F.N 1, cross (F.N 6) (F.N 3)⟫) (h2 : 0 < ⟪F.N 2, cross (F.N 6) (F.N 3)⟫) (h4 : 0 < ⟪F.N 4, cross (F.N 6) (F.N 3)⟫) (h5 : ⟪F.N 5, cross (F.N 6) (F.N 3)⟫ < 0) (h7 : ⟪F.N 7, cross (F.N 6) (F.N 3)⟫ < 0) (h8 : ⟪F.N 8, cross (F.N 6) (F.N 3)⟫ < 0)
    (r12 : ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 1, cross (F.N 6) (F.N 3)⟫) (r13 : ⟪x 3, cross (F.N 6) (F.N 3)⟫ < ⟪x 1, cross (F.N 6) (F.N 3)⟫) (r14 : ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 1, cross (F.N 6) (F.N 3)⟫) (r16 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 1, cross (F.N 6) (F.N 3)⟫) (r23 : ⟪x 3, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫) (r24 : ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫) (r26 : ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫) (r34 : ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 3, cross (F.N 6) (F.N 3)⟫) (r36 : ⟪x 3, cross (F.N 6) (F.N 3)⟫ < ⟪x 6, cross (F.N 6) (F.N 3)⟫) (r46 : ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 6, cross (F.N 6) (F.N 3)⟫) :
    IsRupert (Finset.univ.image x) := by
  have g60 := unit_n_a_zero F 6 3
  have g30 := unit_n_b_zero F 6 3
  have g61 := unit_na_v1 F 6 3
  have g31 := unit_nb_v1 F 6 3 0 h0.ne'
  refine Minimality.T24.RCell.lexAny_isRupert F ?_
  exact lexAny_of_cells F u63Lp (unitFr F 6 3)
    [[[(6, 0, .zero)]], [[(6, 1, .zero)]], [[(3, 0, .zero)]], [[(3, 1, .pos)]], [[(0, 0, .pos)]], [[(1, 0, .pos)]], [[(2, 0, .pos)]], [[(4, 0, .pos)]], [[(5, 0, .neg)]], [[(7, 0, .neg)]], [[(8, 0, .neg)]]]
    ⟨g60, g61, g30, g31, h0, h1, h2, h4, h5, h7, h8⟩
    [[(1, 2, 0, .pos)], [(1, 3, 0, .pos)], [(1, 4, 0, .pos)], [(1, 6, 0, .pos)], [(2, 3, 0, .pos)], [(2, 4, 0, .pos)], [(2, 6, 0, .pos)], [(3, 4, 0, .pos)], [(3, 6, 0, .neg)], [(4, 6, 0, .neg)]] ⟨r12, r13, r14, r16, r23, r24, r26, r34, r36, r46⟩ [] trivial [] trivial (by decide)

def P_u70_rupert (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 1, cross (F.N 7) (F.N 0)⟫
  ∧ ⟪F.N 2, cross (F.N 7) (F.N 0)⟫ < 0
  ∧ ⟪F.N 3, cross (F.N 7) (F.N 0)⟫ < 0
  ∧ 0 < ⟪F.N 4, cross (F.N 7) (F.N 0)⟫
  ∧ 0 < ⟪F.N 5, cross (F.N 7) (F.N 0)⟫
  ∧ ⟪F.N 6, cross (F.N 7) (F.N 0)⟫ < 0
  ∧ 0 < ⟪F.N 8, cross (F.N 7) (F.N 0)⟫
  ∧ ⟪x 0, cross (F.N 7) (F.N 0)⟫ < ⟪x 2, cross (F.N 7) (F.N 0)⟫
  ∧ ⟪x 2, cross (F.N 7) (F.N 0)⟫ < ⟪x 3, cross (F.N 7) (F.N 0)⟫

theorem u70_rupert_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : P_u70_rupert x F) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, r02, r23⟩ := h
  exact u70_rupert F h1 h2 h3 h4 h5 h6 h8 r02 r23

def P_u63knm_p0 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, cross (F.N 6) (F.N 3)⟫
  ∧ 0 < ⟪F.N 1, cross (F.N 6) (F.N 3)⟫
  ∧ 0 < ⟪F.N 2, cross (F.N 6) (F.N 3)⟫
  ∧ 0 < ⟪F.N 4, cross (F.N 6) (F.N 3)⟫
  ∧ 0 < ⟪F.N 5, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪F.N 7, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪F.N 8, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫
  ∧ (⟪x 0, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫ ∨ ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫)

theorem u63knm_p0_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : P_u63knm_p0 x F) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨h0, h1, h2, h4, h5, h7, h8, r04, r06, r26, r45, r56, rc⟩ := h
  exact u63knm_p0 F h0 h1 h2 h4 h5 h7 h8 r04 r06 r26 r45 r56 rc

def P_u63knm_p1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, cross (F.N 6) (F.N 3)⟫
  ∧ 0 < ⟪F.N 1, cross (F.N 6) (F.N 3)⟫
  ∧ 0 < ⟪F.N 2, cross (F.N 6) (F.N 3)⟫
  ∧ 0 < ⟪F.N 4, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪F.N 5, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪F.N 7, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪F.N 8, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 1, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 1, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫
  ∧ (⟪x 0, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫ ∨ ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫)

theorem u63knm_p1_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : P_u63knm_p1 x F) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨h0, h1, h2, h4, h5, h7, h8, r01, r04, r06, r12, r14, r15, r16, r24, r26, r45, r56, rc⟩ := h
  exact u63knm_p1 F h0 h1 h2 h4 h5 h7 h8 r01 r04 r06 r12 r14 r15 r16 r24 r26 r45 r56 rc

def P_u63knm_p2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, cross (F.N 6) (F.N 3)⟫
  ∧ 0 < ⟪F.N 1, cross (F.N 6) (F.N 3)⟫
  ∧ 0 < ⟪F.N 2, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪F.N 4, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ 0 < ⟪F.N 5, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪F.N 7, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪F.N 8, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 5, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫

theorem u63knm_p2_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : P_u63knm_p2 x F) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨h0, h1, h2, h4, h5, h7, h8, r02, r05, r06, r25, r26, r56⟩ := h
  exact u63knm_p2 F h0 h1 h2 h4 h5 h7 h8 r02 r05 r06 r25 r26 r56

def P_u63knm_p3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, cross (F.N 6) (F.N 3)⟫
  ∧ 0 < ⟪F.N 1, cross (F.N 6) (F.N 3)⟫
  ∧ 0 < ⟪F.N 2, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪F.N 4, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪F.N 5, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪F.N 7, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪F.N 8, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 1, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫

theorem u63knm_p3_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : P_u63knm_p3 x F) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨h0, h1, h2, h4, h5, h7, h8, r01, r02, r06, r12, r15, r16, r25, r26, r56⟩ := h
  exact u63knm_p3 F h0 h1 h2 h4 h5 h7 h8 r01 r02 r06 r12 r15 r16 r25 r26 r56

def P_u63knm_p4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪F.N 1, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ 0 < ⟪F.N 2, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪F.N 4, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪F.N 5, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪F.N 7, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪F.N 8, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 0, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 1, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 5, cross (F.N 6) (F.N 3)⟫

theorem u63knm_p4_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : P_u63knm_p4 x F) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨h0, h1, h2, h4, h5, h7, h8, r01, r02, r12, r15, r25⟩ := h
  exact u63knm_p4 F h0 h1 h2 h4 h5 h7 h8 r01 r02 r12 r15 r25

def P_u63m_p (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, cross (F.N 6) (F.N 3)⟫
  ∧ 0 < ⟪F.N 1, cross (F.N 6) (F.N 3)⟫
  ∧ 0 < ⟪F.N 2, cross (F.N 6) (F.N 3)⟫
  ∧ 0 < ⟪F.N 4, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪F.N 5, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪F.N 7, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪F.N 8, cross (F.N 6) (F.N 3)⟫ < 0
  ∧ ⟪x 2, cross (F.N 6) (F.N 3)⟫ < ⟪x 1, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 3, cross (F.N 6) (F.N 3)⟫ < ⟪x 1, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 1, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 1, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 3, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 6, cross (F.N 6) (F.N 3)⟫ < ⟪x 2, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 3, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 3, cross (F.N 6) (F.N 3)⟫ < ⟪x 6, cross (F.N 6) (F.N 3)⟫
  ∧ ⟪x 4, cross (F.N 6) (F.N 3)⟫ < ⟪x 6, cross (F.N 6) (F.N 3)⟫

theorem u63m_p_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : P_u63m_p x F) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨h0, h1, h2, h4, h5, h7, h8, r12, r13, r14, r16, r23, r24, r26, r34, r36, r46⟩ := h
  exact u63m_p F h0 h1 h2 h4 h5 h7 h8 r12 r13 r14 r16 r23 r24 r26 r34 r36 r46

/-! ### Wiring to the cells of `G12Letter` -/

open Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.G13Corner7Proof Minimality.ChainTails3 Minimality.T24.Sym in
/-- **Cell C from U70 at the mirror**: the nine sign facts of `u70_rupert` at `(x o pi24, sym24 F)`
are the only thing missing. -/
theorem cellC_of_u70
    (h : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
      ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → H3_num (x ∘ pi24) ≤ 0 →
      P_u70_rupert (x ∘ pi24) (sym24 F)) : G12RemCellC := by
  intro x F s τ hG h1 h2 ho hH
  exact isRupert_of_comp_pi24 (u70_rupert_of (h x F s τ hG h1 h2 ho hH))

open Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.G13Corner7Proof Minimality.ChainTails3 Minimality.T24.Sym in
/-- The U63 closers: the five `knm` patterns at the mirror, the `(+,+)` pattern at the mirror, and
pattern 0 of `knm` at `x` itself. -/
def U63Any (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  P_u63knm_p0 (x ∘ pi24) (sym24 F) ∨ P_u63knm_p1 (x ∘ pi24) (sym24 F) ∨
  P_u63knm_p2 (x ∘ pi24) (sym24 F) ∨ P_u63knm_p3 (x ∘ pi24) (sym24 F) ∨
  P_u63knm_p4 (x ∘ pi24) (sym24 F) ∨ P_u63m_p (x ∘ pi24) (sym24 F) ∨ P_u63knm_p0 x F

open Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.G13Corner7Proof Minimality.ChainTails3 Minimality.T24.Sym in
theorem rupert_of_u63Any {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : U63Any x F) :
    IsRupert (Finset.univ.image x) := by
  rcases h with h | h | h | h | h | h | h
  · exact isRupert_of_comp_pi24 (u63knm_p0_of h)
  · exact isRupert_of_comp_pi24 (u63knm_p1_of h)
  · exact isRupert_of_comp_pi24 (u63knm_p2_of h)
  · exact isRupert_of_comp_pi24 (u63knm_p3_of h)
  · exact isRupert_of_comp_pi24 (u63knm_p4_of h)
  · exact isRupert_of_comp_pi24 (u63m_p_of h)
  · exact u63knm_p0_of h

open Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.G13Corner7Proof Minimality.ChainTails3 Minimality.T24.Sym in
theorem cellA_of_u63
    (h : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
      ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → 1 < omega3 x → U63Any x F) :
    G12RemCellA := by
  intro x F s τ hG h1 h2 ho
  exact rupert_of_u63Any (h x F s τ hG h1 h2 ho)

open Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.G13Corner7Proof Minimality.ChainTails3 Minimality.T24.Sym in
theorem cellB_of_u63
    (h : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
      ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → 0 < H3_num (x ∘ pi24) →
      U63Any x F) : G12RemCellB := by
  intro x F s τ hG h1 h2 ho hH
  exact rupert_of_u63Any (h x F s τ hG h1 h2 ho hH)

end Minimality.G12Units
