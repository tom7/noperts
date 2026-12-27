module

public import MathlibSubset
public import Minimality.Cell2Up025
public import Minimality.G10Core3
public import Minimality.LCCell
public import Minimality.TailK2Close
public import Minimality.HeadMirrorMid
public import Minimality.Type24CoverOB1

@[expose] public section

/-!
# u36t: the edge-23 view `b = x3 - x2` on the R16-tie `σ6 < 0` slice (Cell 1)

At the `pi24` mirror this is the bank view `m.view.u36` (`u = Y3 - Y6`, tilt `Y0 - Y6`): in the labels of `x`,
`b = x3 - x2`, tilt `d1 = x0 - x2`.  Facets `235`, `236` are edge-on at `b`.  Facet signs at `b` are metric-free
(`⟪N_t, x3 - x2⟫ = f_t(x3) - f_t(x2)`): `0345`, `346` UP, `012`, `025`, `126` DOWN, `016` UP iff `q < 1`
(lex UP at `q = 1` by the tilt), `235`, `236` lex DOWN by the tilt.  Rim `1-0-5-3-6`
(`U = {016, 0345, 346}`, `D = {012, 025, 126, 235, 236}`); `RobUni` needs `z0 < z5 < z3` and `z1 < z6` at `b`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.H24K.SAT
  Minimality.T24.Kenobi Minimality.Split

namespace Minimality.U36

variable {x : Fin 7 → ℝ³}

/-! ## Facet signs at `b = x3 - x2` -/

theorem nb_eq (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, x 3 - x 2⟫ = F.f t (x 3) - F.f t (x 2) := (F.hN t _ _).symm

theorem nd_eq (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, x 0 - x 2⟫ = F.f t (x 0) - F.f t (x 2) := (F.hN t _ _).symm

/-- `016` at `b`: `f_016(x3) - f_016(x2) = (1 - q) (-f_016(x2))`. -/
theorem n1_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 1, x 3 - x 2⟫ = (1 - oblX2 x 3) * -F.f 1 (x 2) := by
  have e := C2E36.f_rep F 1 3
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e
  rw [nb_eq]
  linear_combination e

/-- `016` lex UP at `(b, x0 - x2)` for `q ≤ 1`. -/
private theorem n1_lex (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1) :
    LexPos3 ⟪F.N 1, x 3 - x 2⟫ ⟪F.N 1, x 0 - x 2⟫ ⟪F.N 1, (0 : ℝ³)⟫ := by
  have h2 := F.neg 1 2 (by decide)
  rcases hq.lt_or_eq with hq | hq
  · left; rw [n1_eq]; exact mul_pos (by linarith) (by linarith)
  · right; refine ⟨by rw [n1_eq, hq]; ring, Or.inl ?_⟩
    rw [nd_eq, F.zero 1 0 (by decide)]; linarith

theorem n3_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 3 - x 2⟫ := by
  rw [nb_eq, F.zero 3 3 (by decide)]; linarith [F.neg 3 2 (by decide)]

theorem n8_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 3 - x 2⟫ := by
  rw [nb_eq, F.zero 8 3 (by decide)]; linarith [F.neg 8 2 (by decide)]

theorem n0_neg (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, x 3 - x 2⟫ < 0 := by
  rw [nb_eq, F.zero 0 2 (by decide)]; linarith [F.neg 0 3 (by decide)]

theorem n2_neg (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 3 - x 2⟫ < 0 := by
  rw [nb_eq, F.zero 2 2 (by decide)]; linarith [F.neg 2 3 (by decide)]

theorem n5_neg (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, x 3 - x 2⟫ < 0 := by
  rw [nb_eq, F.zero 5 2 (by decide)]; linarith [F.neg 5 3 (by decide)]

/-- `235`, `236` (`t = 6, 7`): edge-on at `b`, DOWN at the tilt `x0 - x2`. -/
private theorem nEdge_lex (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (h2 : 2 ∈ s0x_S24 t) (h3 : 3 ∈ s0x_S24 t)
    (h0 : 0 ∉ s0x_S24 t) :
    LexPos3 (-⟪F.N t, x 3 - x 2⟫) (-⟪F.N t, x 0 - x 2⟫) (-⟪F.N t, (0 : ℝ³)⟫) := by
  right
  refine ⟨by rw [nb_eq, F.zero t 3 h3, F.zero t 2 h2]; ring, Or.inl ?_⟩
  rw [nd_eq, F.zero t 2 h2]; linarith [F.neg t 0 h0]

/-! ## The rim `1-0-5-3-6` -/

/-- The rim `1 - 0 - 5 - 3 - 6`. -/
def c10536 : ZMod 5 → Fin 7 := ![1, 0, 5, 3, 6]

theorem c10536_inj : Function.Injective c10536 := by decide

theorem c10536_cyc : S0xCycUD s0x_S24 c10536 {1, 3, 8} {0, 2, 5, 6, 7} := by decide +kernel

/-! ## The closer -/

/-- **Edge-23 view** (`m.view.u36` at the `pi24` mirror): `q ≤ 1` and the three depth rows `z0 < z5`, `z5 < z3`,
`z1 < z6` at `b = x3 - x2` give `LexAny`. -/
theorem e23_lexAny (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1)
    (h05 : ⟪x 0, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫) (h53 : ⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫)
    (h16 : ⟪x 1, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num : 4 ≤ 5) c10536_inj c10536_cyc (x 3 - x 2) (x 0 - x 2) 0
    ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact n1_lex F hq
    · exact Or.inl (n3_pos F)
    · exact Or.inl (n8_pos F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 (n0_neg F))
    · exact Or.inl (neg_pos.2 (n2_neg F))
    · exact Or.inl (neg_pos.2 (n5_neg F))
    · exact nEdge_lex F 6 (by decide) (by decide) (by decide)
    · exact nEdge_lex F 7 (by decide) (by decide) (by decide)
  · -- c = 1, 0, 5, 3, 6: z(c1) = z0 < z(c2) = z5 < z(c3) = z3, z(c0) = z1 < z(c4) = z6
    exact C2Up025.robUni5_path h05 h53 h16

end Minimality.U36
