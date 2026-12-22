module

public import Minimality.SeamGe
public import Minimality.FaceCircleClosed

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.FaceTieBridge

namespace Minimality.SeamGeFCC

/-! ### Generic pieces -/

theorem zmod5_tab :
    ((0 : ZMod 5) + 1 = 1 ∧ (0 : ZMod 5) + 2 = 2 ∧ (0 : ZMod 5) + 3 = 3 ∧ (0 : ZMod 5) + 4 = 4) ∧
    ((1 : ZMod 5) + 1 = 2 ∧ (1 : ZMod 5) + 2 = 3 ∧ (1 : ZMod 5) + 3 = 4 ∧ (1 : ZMod 5) + 4 = 0) ∧
    ((2 : ZMod 5) + 1 = 3 ∧ (2 : ZMod 5) + 2 = 4 ∧ (2 : ZMod 5) + 3 = 0 ∧ (2 : ZMod 5) + 4 = 1) ∧
    ((3 : ZMod 5) + 1 = 4 ∧ (3 : ZMod 5) + 2 = 0 ∧ (3 : ZMod 5) + 3 = 1 ∧ (3 : ZMod 5) + 4 = 2) ∧
    ((4 : ZMod 5) + 1 = 0 ∧ (4 : ZMod 5) + 2 = 1 ∧ (4 : ZMod 5) + 3 = 2 ∧ (4 : ZMod 5) + 4 = 3) := by
  decide

theorem zmod4_tab :
    ((0 : ZMod 4) + 1 = 1 ∧ (0 : ZMod 4) + 2 = 2 ∧ (0 : ZMod 4) + 3 = 3) ∧
    ((1 : ZMod 4) + 1 = 2 ∧ (1 : ZMod 4) + 2 = 3 ∧ (1 : ZMod 4) + 3 = 0) ∧
    ((2 : ZMod 4) + 1 = 3 ∧ (2 : ZMod 4) + 2 = 0 ∧ (2 : ZMod 4) + 3 = 1) ∧
    ((3 : ZMod 4) + 1 = 0 ∧ (3 : ZMod 4) + 2 = 1 ∧ (3 : ZMod 4) + 3 = 2) := by
  decide

set_option hygiene false in
macro "rob5_tac" : tactic => `(tactic| (
  intro B b c d hb hbc hcd hdk
  have hb5 : b < 5 := by omega
  have hc5 : c < 5 := by omega
  have hd5 : d < 5 := by omega
  have hB : ∀ B : ZMod 5, B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by decide
  obtain ⟨⟨a01, a02, a03, a04⟩, ⟨a11, a12, a13, a14⟩, ⟨a21, a22, a23, a24⟩, ⟨a31, a32, a33, a34⟩,
    ⟨a41, a42, a43, a44⟩⟩ := zmod5_tab
  rcases hB B with rfl | rfl | rfl | rfl | rfl <;>
  · interval_cases b <;> interval_cases c <;> interval_cases d <;>
    · simp only [Nat.cast_one, Nat.cast_ofNat, a01, a02, a03, a04, a11, a12, a13, a14, a21, a22, a23,
        a24, a31, a32, a33, a34, a41, a42, a43, a44]
      rintro ⟨h1, h2, h3, h4⟩
      linarith))

set_option hygiene false in
macro "rob4_tac" : tactic => `(tactic| (
  intro B b c d hb hbc hcd hdk
  have hb5 : b < 4 := by omega
  have hc5 : c < 4 := by omega
  have hB : ∀ B : ZMod 4, B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 := by decide
  obtain ⟨⟨a01, a02, a03⟩, ⟨a11, a12, a13⟩, ⟨a21, a22, a23⟩, ⟨a31, a32, a33⟩⟩ := zmod4_tab
  rcases hB B with rfl | rfl | rfl | rfl <;>
  · interval_cases b <;> interval_cases c <;> interval_cases d <;>
    · simp only [Nat.cast_one, Nat.cast_ofNat, a01, a02, a03, a11, a12, a13, a21, a22, a23,
        a31, a32, a33]
      rintro ⟨h1, h2, h3, h4⟩
      linarith))

set_option hygiene false in
macro "cases9" : tactic => `(tactic| (
  intro t ht htf
  fin_cases t <;> first | (simp at ht; done) | exact absurd rfl htf | assumption))

/-! ### E0-A: facet `236`, `u0 = x2 + x6 - 2 x3`, rim `0 4 6 2 5` -/

def uA (x : Fin 7 → ℝ³) : ℝ³ := (x 2 - x 3) + (x 6 - x 3)
def cA : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
theorem cycA : S0xCycUD s0x_S24 cA {0, 1, 2, 4, 5} {3, 6, 7, 8} := by decide +kernel

/-! ### E0-B: quad `0345`, `u0 = 2 x0 - x3 - x5`, rim `0 4 6 2 5` -/

def uB (x : Fin 7 → ℝ³) : ℝ³ := (x 0 - x 3) + (x 0 - x 5)

/-! ### E0-C: facet `012`, `u0 = x0 + x2 - 2 x1`, rim `0 2 6 4` -/

def uC (x : Fin 7 → ℝ³) : ℝ³ := (x 0 - x 1) + (x 2 - x 1)
def cC : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
theorem cycC : S0xCycUD s0x_S24 cC {2, 3, 6, 7, 8} {0, 1, 4, 5} := by decide +kernel

/-! ### E1: quad `0345`, `u0 = (x0 - x3) - (x4 - x5)`, rim `1 2 3 4 6` -/

def uE (x : Fin 7 → ℝ³) : ℝ³ := (x 0 - x 3) - (x 4 - x 5)
def cE : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 6]
theorem cycE : S0xCycUD s0x_S24 cE {0, 1, 2, 3, 4, 6} {5, 7, 8} := by decide +kernel

/-! ### Satisfiability -/

end Minimality.SeamGeFCC

