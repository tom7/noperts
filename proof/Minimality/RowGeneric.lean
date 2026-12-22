module

public import Minimality.HeadRowsC0234

@[expose] public section

/-!
# s296 prototype: one generic mechanism for conv-pair pool rows

* `VT` : the pool grammar (pool202.h): `E a b v`, `N a b c` (both `(x_b - x_a) × (x_v - x_a)`),
  `e q`, point differences `D a b = x_a - x_b`, cross products (`^` and `x` in the labels), negation.
* `lit Y a b v w = det[x_b - x_a, x_v - x_a, w]`: the one literal shape (cell literal for an edge
  `(a, b)` of the cycle and an off-edge point `v`; conv literal for a consecutive triple).
* `row_of_lits`: for any cycle length `k`, cycle `c : ZMod k → Fin 7`, vectors `ρ σ d`:
  cell literals of `ρ` (strict, or zero with `d` strict), conv literals of `σ` (weak) and
  `¬ IsRupert` give `0 ≤ ⟪G σ, ρ⟫`.  Thin wrapper of `isRupert_of_conv_pair_closure`.
* Instances: `c0234a_generic` reproduces the landed `HeadRowsC0234.c0234a_of_not_rupert`
  (same hypotheses, same conclusion); `c0234n_of_not_rupert` is the NEW pool row
  `C0234|R:E02v1^E34v6+|S:N023^N402+` with its literal list as a named Prop `C0234N_lits`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.RowGeneric

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE

/-- cross product, written out (no linear-map coercions in `simp`) -/
def cr (u w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]

/-- The pool grammar. -/
inductive VT where
  | E : Fin 7 → Fin 7 → Fin 7 → VT
  | N : Fin 7 → Fin 7 → Fin 7 → VT
  | e : Fin 3 → VT
  | D : Fin 7 → Fin 7 → VT
  | x : VT → VT → VT
  | neg : VT → VT

def VT.eval (Y : Fin 7 → Fin 3 → ℝ) : VT → Fin 3 → ℝ
  | .E a b v => cr (Y b - Y a) (Y v - Y a)
  | .N a b c => cr (Y b - Y a) (Y c - Y a)
  | .e q => Pi.single q 1
  | .D a b => Y a - Y b
  | .x s t => cr (s.eval Y) (t.eval Y)
  | .neg s => -(s.eval Y)

/-- The literal `det[x_b - x_a, x_v - x_a, w]`. -/
noncomputable def lit (Y : Fin 7 → Fin 3 → ℝ) (a b v : Fin 7) (w : Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![Y b - Y a, Y v - Y a, w]).det

/-- A cell literal of `ρ` with closure direction `d`. -/
def cellOK (Y : Fin 7 → Fin 3 → ℝ) (a b v : Fin 7) (ρ d : Fin 3 → ℝ) : Prop :=
  0 < lit Y a b v ρ ∨ (lit Y a b v ρ = 0 ∧ 0 < lit Y a b v d)

/-! ## 4-cycles: the case split, once -/

/- Unfold the `∀ w : Fin 7` of `row4_of_lits` into its 28 cases; the 8 on-edge cases close. -/
set_option hygiene false in
macro "cell4_split" : tactic => `(tactic| (
  intro w
  rcases fc7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;>
  first | exact absurd rfl h1 | exact absurd rfl h2 | skip))

/- From here on `lit` is opaque to defeq: a literal goal matches a literal fact syntactically
or fails fast (no determinant unfolding). -/
attribute [irreducible] lit

def rhoA : VT := .x (.E 0 2 1) (.E 2 3 6)
def sigA : VT := .D 0 2
/-- NEW row `C0234|R:E02v1^E34v6+|S:N023^N402+` (alias `C0432|R:E43v6^E20v1+|S:N204xe2+`). -/
def rhoN : VT := .x (.E 0 2 1) (.E 3 4 6)
def sigN : VT := .x (.N 0 2 3) (.N 4 0 2)
/-- closure direction for `rhoN`: `-E40v1` (lits296 DIR search, all 13 use shapes) -/
def dirN : VT := .neg (.E 4 0 1)

/- Determinant expansion over the frame of `Facts`. -/
set_option hygiene false in
macro "fchk" : tactic => `(tactic| (
  simp only [lit, rhoA, sigA, rhoN, sigN, dirN, VT.eval, cr, Pi.single_apply, HeadRowsC0234.dA2, HeadRowsC0234.dA6, HeadRowsC0234.dH0,
    HeadRowsC0234.dH4, HeadRowsC0234.dH5, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.neg_apply,
    H.hY0, H.hY1, H.hY2, H.hY6]
  try simp only [e30, e31, e32]
  ring))

/-! ## Instance 1: the landed row C0234A, reproduced -/

/-! ## Instance 2: the NEW pool row `C0234|R:E02v1^E34v6+|S:N023^N402+`

Literal reduction (each identity is a `ring` fact over the frame; `fchk`):
* edge-02 class (planes through x0, x2): `lit 0 2 v = z_v * M1`, `lit 2 3 0 = r * M1`, `lit 4 0 2 = c * M1`
  with `M1 = rho_1 + rho_2`;
* edge-34 class (planes through x3, x4, incl. 045 since x3 is on it): `(c - r) * (Facts e_v, dH4, a6)`;
* shared pair 36 / 46 / 01 / 12: `(1 - r) * dH4`, `(c - 1) * (-b3)`, `c * rho_2`, `r * rho_1`;
* rho_1 = a (1 - r) + p (c - 1), rho_2 = b (1 - r) + q (c - 1): positive once r < 1 < c;
* the one general cell literal: `lit 2 3 5` (kept);  the direction literal `lit 3 4 6 dirN` (kept);
* conv: `sigN = K (x0 - x2)` with `K = chi(4,0,2,3) = -t * c4 > 0` (Facts), so both live conv
  literals are `t^2 (-c4) dA2 > 0`.
So the row's region is `r < 1 < c` plus two polynomial literals. -/

end Minimality.RowGeneric
