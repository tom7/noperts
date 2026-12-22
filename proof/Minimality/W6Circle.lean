module

public import Minimality.W7Line
public import Minimality.RimBridge24

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# W6Circle: the facet-235 circle `w6(u) = (x3 - x2) - u (x5 - x2)` (A362)

Scratch file.  1 facing identities; 2 `z5 - z2 = <b,b> (alpha - u)`; 3 rim bridges and the main lemma on
`u in (0, 1)`; 4 the view `u = 0` (= `w7 (t6)`, both 235 and 236 edge-on).
-/

namespace Minimality.W6Circle

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line

open Minimality.RimBridge24

private theorem r04625_inj : Function.Injective (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) := by decide
private theorem r04625_a_mem : ∀ i : ZMod 5,
    (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![4, 4, 5, 2, 2] : ZMod 5 → Fin 9) i) ∧
    (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈
      s0x_S24 ((![4, 4, 5, 2, 2] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem r04625_b_mem : ∀ i : ZMod 5,
    (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![3, 8, 7, 6, 3] : ZMod 5 → Fin 9) i) ∧
    (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈
      s0x_S24 ((![3, 8, 7, 6, 3] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0625_inj : Function.Injective (![0, 6, 2, 5] : ZMod 4 → Fin 7) := by decide
private theorem r0625_a_mem : ∀ i : ZMod 4,
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![1, 5, 2, 2] : ZMod 4 → Fin 9) i) ∧
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![1, 5, 2, 2] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem r0625_b_mem : ∀ i : ZMod 4,
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![4, 7, 6, 3] : ZMod 4 → Fin 9) i) ∧
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![4, 7, 6, 3] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

variable {x : Fin 7 → ℝ³}

private theorem w6_p3_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

/-! ### 1. The line `w6(u)` and the facing identities -/

/-- The 235-circle line: `w6(u) = (x3 - x2) - u (x5 - x2)`. -/
noncomputable def w6 (x : Fin 7 → ℝ³) (u : ℝ) : ℝ³ := (x 3 - x 2) - u • (x 5 - x 2)

/-- Vertex coordinates of facet values: `f_t(x_i) - f_t(x_1)` in the frame `E0, E1, E2`. -/
theorem w6_fexp (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      Yf x i 0 * (F.f t (x 0) - F.f t (x 1)) + Yf x i 1 * (F.f t (x 2) - F.f t (x 1)) +
      Yf x i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have h := congrArg (fun v => ⟪F.N t, v⟫) (frame_vec F i)
  simp only [F.inner_sub, inner_add_right, real_inner_smul_right] at h
  linarith

private theorem w6_f4_21 (F : S0xFac 9 s0x_S24 x) :
    F.f 4 (x 2) - F.f 4 (x 1) = -omega4 x * (-F.f 4 (x 1)) := by
  have h4 := w6_fexp F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h4
  have hb := (ViewA.b4_pos F).ne'
  have ho4 := ViewA.omega4_mul_b F
  change omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 at ho4
  apply mul_left_cancel₀ hb
  linear_combination -h4 + (-F.f 4 (x 1)) * ho4

/-! ### 2. `[ID-W6-25]`: `z5 - z2 = <b,b> (alpha - u)` -/

/-! ### 3. Lex view `(w6 u, x2 - x1, x6 - x1)` and the rim bridges -/

/-! ### 3b. The main lemma on `u in (0, 1)` -/

/-! ### 4. The view `u = 0`: `w6 0 = x3 - x2 = p w7(t6)`, quadrant `(+N6, +N7)` -/

end Minimality.W6Circle
