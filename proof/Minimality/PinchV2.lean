module

public import Minimality.PEFree
public import Minimality.A585
public import Minimality.A5Dom

@[expose] public section

/-!
# PinchV2: A596 shrinks the named inputs of `pinch_Vneg_freeAny`

* `hdet` is `A585.aqbp_pos`;
* `h346` follows from `Q > 0` (`h346_id`, `h346_of_Q`); `Q > 0` is automatic for `c >= 1`, and stays the
  named input `c < 1 -> 0 < Q`;
* depth rows: `0 < z2`, `z6 < z2` (under `j <= X + i + k`), `z0 < 0`, `z4 < z3` are derived;
  the named remainder is `PEDepthRest` (seven rows) plus the metric facts `n2 < 0`, `j <= X + i + k`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter

namespace Minimality.PinchV2

open Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF
  Minimality.H24K.SAT Minimality.A5Dom Minimality.T24.Corner Minimality.T24.Kenobi
  Minimality.T24.Sym Minimality.T24.Z0 Minimality.TailK2Close Minimality.CoverOB1

/-! ### Pure algebra -/

/-- Satisfiability: exact instance of the hypotheses of `h346_of_Q`. -/
example : ∃ (p q r a b c d e f s t o5 U : ℝ),
    p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f ∧ f * o5 = d + e - 1 ∧
    (c - r) * U = p - a ∧ r < c ∧ 0 < t ∧ 0 < f ∧ 0 < c ∧ 0 < c * o5 - (a + b - 1) ∧
    0 < a * (1 - r) - p * (1 - c) :=
  ⟨59/80, 573/400, 51/80, 1/5, 1/20, 7/5, 17/20, 3/2, 9/20, 3/20, 19/20, 3, (59/80 - 1/5) / (7/5 - 51/80),
    by norm_num, by norm_num, by norm_num, by norm_num, by field_simp, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Vector layer -/

variable {x : Fin 7 → ℝ³}

theorem inner_rep (F : S0xFac 9 s0x_S24 x) (l : Fin 7) (α β γ : ℝ) :
    ⟪x l - x 1, α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)⟫ =
      ip (oblX0 x l) (oblX2 x l) (oblX6 x l) ⟪x 0 - x 1, x 0 - x 1⟫ ⟪x 2 - x 1, x 2 - x 1⟫
        ⟪x 6 - x 1, x 6 - x 1⟫ (-⟪x 0 - x 1, x 2 - x 1⟫) (-⟪x 0 - x 1, x 6 - x 1⟫)
        (-⟪x 2 - x 1, x 6 - x 1⟫) α β γ := by
  rw [Minimality.T24.Cell.w2oc_rep F l]
  have c01 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have c02 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have c12 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, c01, c02, c12]
  unfold ip; ring

/-- Gram facts at vertex `1` of the frame: `g > 0`, `X > 0`, `⟪E1,E2⟫² < X Y`. -/
theorem gram_facts (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪x 0 - x 1, x 0 - x 1⟫ ∧ 0 < ⟪x 2 - x 1, x 2 - x 1⟫ ∧
      ⟪x 2 - x 1, x 6 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫ <
        ⟪x 2 - x 1, x 2 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ := by
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, frameGram]
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have q1 := LC126Red.gm_quad F 1 0 0 (by simp)
  have q2 := LC126Red.gm_quad F 0 1 0 (by simp)
  rw [g00, g11, g22, g01, g02, g12] at q1 q2
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by linarith
  refine ⟨by linarith, hX, ?_⟩
  have q3 := LC126Red.gm_quad F 0 ⟪x 2 - x 1, x 6 - x 1⟫ (-⟪x 2 - x 1, x 2 - x 1⟫)
    (fun h => by have := h.2.2; linarith)
  rw [g00, g11, g22, g01, g02, g12] at q3
  have : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ * (⟪x 2 - x 1, x 2 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ -
      ⟪x 2 - x 1, x 6 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫) := by nlinarith
  have := pos_of_mul_pos_right this hX.le
  linarith

/-! ### Main composition with the shrunken inputs -/

theorem ob1_comp_pi24 (hO : OB1 x) : OB1 (x ∘ Minimality.T24.Sym.pi24) := by
  obtain ⟨h1, h2, h3⟩ := hO
  have c := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  refine ⟨?_, ?_, ?_⟩ <;> simp [Minimality.T24.Sym.pi24] <;> first | exact h1 | exact h2 | (rw [c]; exact h3)

end Minimality.PinchV2
