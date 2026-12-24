module

public import Minimality.WallEdges
public import Minimality.Edge02
public import Minimality.GenericCovector
public import Minimality.GenericOrthoFrame
public import Minimality.O38SubC

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.T24.Kenobi Minimality.B17 Minimality.LCCell Minimality.TailK2Close Minimality.T24.Corner
open Minimality.H24K.SAT (OB1)
open Minimality.WallEdges

namespace Minimality.A54

/-! # Shared pieces of the split closers on OB1

`cs_strict`: strict Cauchy-Schwarz from a facet functional.  `lp_ge`: a lex-positive triple from `0 <= a`, `0 < b`.
`patT4`, `cT4_ok`: the facet pattern (up `{0,2,3,6}`) of the rim `0-1-2-3-4` (`WallEdges.cT4`).  `rowsZ1`: the
index pairs that its split at corner `3` has to check. -/

/-- strict Cauchy-Schwarz from a facet functional vanishing on `A` but not on `B` -/
theorem cs_strict {A B N : ℝ³} (hNA : ⟪N, A⟫ = 0) (hNB : ⟪N, B⟫ ≠ 0) (hA : 0 < ⟪A, A⟫) :
    ⟪A, B⟫ ^ 2 < ⟪A, A⟫ * ⟪B, B⟫ := by
  have hv : ⟪A, A⟫ • B - ⟪A, B⟫ • A ≠ 0 := by
    intro h0
    have := congrArg (fun v => ⟪N, v⟫) h0
    simp only [inner_sub_right, real_inner_smul_right, hNA, inner_zero_right] at this
    exact hNB (by nlinarith [mul_pos hA hA])
  have hp := real_inner_self_pos.2 hv
  have hBA : ⟪B, A⟫ = ⟪A, B⟫ := real_inner_comm _ _
  have e : ⟪⟪A, A⟫ • B - ⟪A, B⟫ • A, ⟪A, A⟫ • B - ⟪A, B⟫ • A⟫ =
      ⟪A, A⟫ * (⟪A, A⟫ * ⟪B, B⟫ - ⟪A, B⟫ ^ 2) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hBA]; ring
  rw [e] at hp
  have := pos_of_mul_pos_right hp hA.le
  linarith

theorem lp_ge {a b c : ℝ} (h0 : 0 ≤ a) (h1 : 0 < b) : LexPos3 a b c := by
  rcases h0.lt_or_eq with h | h
  · exact Or.inl h
  · exact lp_tie h.symm h1

def patT4 : Fin 9 → Bool := fun t => decide (t = 0 ∨ t = 2 ∨ t = 3 ∨ t = 6)
theorem cT4_ok : S0xCycOK s0x_S24 cT4 patT4 := by unfold S0xCycOK; decide

private theorem rowsF1 : ∀ i j : Fin 5, i ≠ 1 → (j = i ∨ j = i + 1) → j ≠ 3 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := by decide
theorem rowsZ1 : ∀ i j : ZMod 5, i ≠ 1 → (j = i ∨ j = i + 1) → j ≠ 3 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := rowsF1

end Minimality.A54
