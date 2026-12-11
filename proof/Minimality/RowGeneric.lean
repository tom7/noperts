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

/-- **Generic row.**  Any cycle length, any vectors: the literal list gives the Gram row. -/
theorem row_of_lits {k : ℕ} [NeZero k] (hk : 3 ≤ k) (Y : Fin 7 → Fin 3 → ℝ)
    (c : ZMod k → Fin 7) (hyc : Function.Injective fun i => Y (c i)) (ρ σ d : Fin 3 → ℝ)
    (hρ : ∀ i : ZMod k, ∀ w : Fin 7, w ≠ c i → w ≠ c (i + 1) → cellOK Y (c i) (c (i + 1)) w ρ d)
    (hσ : ∀ i : ZMod k, 0 ≤ lit Y (c i) (c (i + 1)) (c (i + 2)) σ)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ σ) ⬝ᵥ ρ := by
  set y : ZMod k → Fin 3 → ℝ := fun i => Y (c i) with hy
  have hyY : ∀ i, y i ∈ Finset.univ.image Y := fun i =>
    Finset.mem_image_of_mem Y (Finset.mem_univ _)
  obtain ⟨⟨q₀, hq₀⟩, hρc⟩ := mem_closure_cellSet_dir (Y := Finset.univ.image Y) (y := y)
    (ρ := ρ) (d := d) (by
      intro i v hv h1 h2
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv
      exact hρ i w (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h])))
  have hσc : σ ∈ closure (convSet y) :=
    CornerEQ.mem_closure_convSet (cellSet_subset_convSet hk hyc hyY hq₀) (fun i => hσ i)
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure hk E hE y hyc _ hyY hρc hσc hlt)

/-! ## 4-cycles: the case split, once -/

/-- `row_of_lits` for a 4-cycle `(c0 c1 c2 c3)`, with the 20 cell literals and 4 conv literals
listed explicitly (the `∀ i w` quantifier unfolded once and for all). -/
theorem row4_of_lits (Y : Fin 7 → Fin 3 → ℝ) (c0 c1 c2 c3 : Fin 7)
    (hyc : Function.Injective fun i => Y ((![c0, c1, c2, c3] : ZMod 4 → Fin 7) i))
    (ρ σ d : Fin 3 → ℝ)
    (hρ : ∀ w : Fin 7, (w ≠ c0 → w ≠ c1 → cellOK Y c0 c1 w ρ d) ∧
      (w ≠ c1 → w ≠ c2 → cellOK Y c1 c2 w ρ d) ∧ (w ≠ c2 → w ≠ c3 → cellOK Y c2 c3 w ρ d) ∧
      (w ≠ c3 → w ≠ c0 → cellOK Y c3 c0 w ρ d))
    (hσ : 0 ≤ lit Y c0 c1 c2 σ ∧ 0 ≤ lit Y c1 c2 c3 σ ∧ 0 ≤ lit Y c2 c3 c0 σ ∧
      0 ≤ lit Y c3 c0 c1 σ)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ σ) ⬝ᵥ ρ := by
  refine row_of_lits (by norm_num : 3 ≤ 4) Y ![c0, c1, c2, c3] hyc ρ σ d ?_ ?_ E hE hnot
  · intro i w h1 h2
    rcases zc4 i with rfl | rfl | rfl | rfl
    · exact (hρ w).1 h1 h2
    · exact (hρ w).2.1 h1 h2
    · exact (hρ w).2.2.1 h1 h2
    · exact (hρ w).2.2.2 h1 h2
  · intro i
    rcases zc4 i with rfl | rfl | rfl | rfl
    · exact hσ.1
    · exact hσ.2.1
    · exact hσ.2.2.1
    · exact hσ.2.2.2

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

lemma y4_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective fun i => Y ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i) := by
  have e : (fun i => Y ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i)) = HeadRowsC0234.y0234 Y := by
    funext i; rcases zc4 i with rfl | rfl | rfl | rfl <;> rfl
  rw [e]; exact HeadRowsC0234.y_inj H

/-! ## Instance 1: the landed row C0234A, reproduced -/

lemma rhoA_eval {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    rhoA.eval Y = ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] := by
  funext j; fin_cases j <;>
  simp [rhoA, VT.eval, cr, H.hY0, H.hY1, H.hY2, H.hY6] <;> ring

set_option maxHeartbeats 4000000 in
/-- Same statement as `HeadRowsC0234.c0234a_of_not_rupert`, through `row4_of_lits`. -/
theorem c0234a_generic {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * HeadRowsC0234.dA2 Y + Y 3 2 * HeadRowsC0234.dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * HeadRowsC0234.dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * HeadRowsC0234.dH5 Y +
      HeadRowsC0234.dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (HeadRowsC0234.dH0 Y - HeadRowsC0234.dH4 Y) <
      Y 4 2 * (HeadRowsC0234.dH0 Y - HeadRowsC0234.dH5 Y))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 2)) ⬝ᵥ ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] := by
  obtain ⟨e30, e31, e32⟩ := HeadRowsC0234.x3coords H
  have hd0 : 0 < HeadRowsC0234.dH0 Y := H.d0
  have hd4 : 0 < HeadRowsC0234.dH4 Y := H.d4
  have hd5 : 0 < HeadRowsC0234.dH5 Y := H.d5
  have ha2 : 0 < HeadRowsC0234.dA2 Y := H.a2
  rw [← rhoA_eval H]
  refine row4_of_lits Y 0 2 3 4 (y4_inj H) (rhoA.eval Y) (sigA.eval Y) ![0, -2, 1] ?_ ?_ E hE hnot
  · cell4_split
    -- the 20 live cells, in the order (w, edge): one identity + one sign each
    all_goals first
      | (exact Or.inr ⟨by fchk, by
          first
          | (have h : lit Y 0 2 1 ![0, -2, 1] = 1 := by fchk
             rw [h]; norm_num)
          | (have h : lit Y 2 3 6 ![0, -2, 1] = Y 3 0 := by fchk
             rw [h]; exact H.p30)⟩)
      | (exact Or.inl (by
          first
          | (have h : lit Y 0 2 3 (rhoA.eval Y) = Y 3 2 * HeadRowsC0234.dH0 Y := by fchk
             rw [h]; exact mul_pos H.p32 hd0)
          | (have h : lit Y 0 2 4 (rhoA.eval Y) = Y 4 2 * HeadRowsC0234.dH0 Y := by fchk
             rw [h]; exact mul_pos H.p42 hd0)
          | (have h : lit Y 0 2 5 (rhoA.eval Y) = Y 5 2 * HeadRowsC0234.dH0 Y := by fchk
             rw [h]; exact mul_pos H.p52 hd0)
          | (have h : lit Y 0 2 6 (rhoA.eval Y) = HeadRowsC0234.dH0 Y := by fchk
             rw [h]; exact hd0)
          | (have h : lit Y 2 3 0 (rhoA.eval Y) = Y 3 2 * HeadRowsC0234.dH0 Y := by fchk
             rw [h]; exact mul_pos H.p32 hd0)
          | (have h : lit Y 2 3 1 (rhoA.eval Y) = Y 3 0 * Y 3 2 := by fchk
             rw [h]; exact mul_pos H.p30 H.p32)
          | (have h : lit Y 2 3 4 (rhoA.eval Y) = Y 3 2 * HeadRowsC0234.dH4 Y := by fchk
             rw [h]; exact mul_pos H.p32 hd4)
          | (have h : lit Y 2 3 5 (rhoA.eval Y) = Y 3 2 * HeadRowsC0234.dH5 Y := by fchk
             rw [h]; exact mul_pos H.p32 hd5)
          | (have h : lit Y 3 4 0 (rhoA.eval Y) = t * ((1 - Y 3 2) * HeadRowsC0234.dA2 Y +
                Y 3 2 * HeadRowsC0234.dA6 Y) := by fchk
             rw [h]; exact mul_pos H.ht hLam)
          | (have h : lit Y 3 4 1 (rhoA.eval Y) =
                (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * HeadRowsC0234.dH4 Y := by fchk
             rw [h]; exact h31)
          | (have h : lit Y 3 4 2 (rhoA.eval Y) = Y 3 2 * HeadRowsC0234.dH4 Y := by fchk
             rw [h]; exact mul_pos H.p32 hd4)
          | (have h : lit Y 3 4 5 (rhoA.eval Y) = (Y 4 2 - Y 3 2) * HeadRowsC0234.dH5 Y +
                HeadRowsC0234.dH4 Y * (Y 3 2 - Y 5 2) := by fchk
             rw [h]; exact h35)
          | (have h : lit Y 3 4 6 (rhoA.eval Y) = HeadRowsC0234.dH4 Y * (Y 3 2 - 1) := by fchk
             rw [h]; exact mul_pos hd4 (sub_pos.mpr hr))
          | (have h : lit Y 4 0 1 (rhoA.eval Y) = Y 4 2 * (Y 3 1 + Y 3 2 - 1) := by fchk
             rw [h]; exact mul_pos H.p42 hW)
          | (have h : lit Y 4 0 2 (rhoA.eval Y) = Y 4 2 * HeadRowsC0234.dH0 Y := by fchk
             rw [h]; exact mul_pos H.p42 hd0)
          | (have h : lit Y 4 0 3 (rhoA.eval Y) = t * ((1 - Y 3 2) * HeadRowsC0234.dA2 Y +
                Y 3 2 * HeadRowsC0234.dA6 Y) := by fchk
             rw [h]; exact mul_pos H.ht hLam)
          | (have h : lit Y 4 0 5 (rhoA.eval Y) = Y 4 2 * (HeadRowsC0234.dH0 Y -
                HeadRowsC0234.dH5 Y) - Y 5 2 * (HeadRowsC0234.dH0 Y - HeadRowsC0234.dH4 Y) := by
               fchk
             rw [h]; linarith)
          | (have h : lit Y 4 0 6 (rhoA.eval Y) =
                (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * Y 3 0 := by fchk
             rw [h]; linarith)))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact le_of_eq (by fchk)
    · have h : lit Y 2 3 4 (sigA.eval Y) = t * HeadRowsC0234.dA2 Y := by fchk
      rw [h]; exact (mul_pos H.ht ha2).le
    · have h : lit Y 3 4 0 (sigA.eval Y) = t * HeadRowsC0234.dA2 Y := by fchk
      rw [h]; exact (mul_pos H.ht ha2).le
    · exact le_of_eq (by fchk)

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

/-- The literal list (validity region) of the new row, after reduction by `Facts`. -/
def C0234N_lits (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  Y 3 2 < 1 ∧ 1 < Y 4 2 ∧ 0 < lit Y 2 3 5 (rhoN.eval Y) ∧ 0 < lit Y 3 4 6 (dirN.eval Y)

set_option maxHeartbeats 4000000 in
theorem c0234n_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hL : C0234N_lits Y)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigN.eval Y) ⬝ᵥ rhoN.eval Y := by
  obtain ⟨hr, hc, h235, hdir⟩ := hL
  obtain ⟨e30, e31, e32⟩ := HeadRowsC0234.x3coords H
  have hd4 : 0 < HeadRowsC0234.dH4 Y := H.d4
  have ha2 : 0 < HeadRowsC0234.dA2 Y := H.a2
  have ha6 : 0 < HeadRowsC0234.dA6 Y := H.a6
  have r1 : 0 < Y 4 0 * (1 - Y 3 2) + Y 3 0 * (Y 4 2 - 1) :=
    add_pos (mul_pos H.p40 (by linarith)) (mul_pos H.p30 (by linarith))
  have r2 : 0 < Y 4 1 * (1 - Y 3 2) + Y 3 1 * (Y 4 2 - 1) :=
    add_pos (mul_pos H.p41 (by linarith)) (mul_pos H.p31 (by linarith))
  have m1 : 0 < (Y 4 0 * (1 - Y 3 2) + Y 3 0 * (Y 4 2 - 1)) +
      (Y 4 1 * (1 - Y 3 2) + Y 3 1 * (Y 4 2 - 1)) := add_pos r1 r2
  have cr0 : 0 < Y 4 2 - Y 3 2 := by linarith
  -- the 18 live cell literals, one identity each (the reduction of the docstring)
  have l023 : 0 < lit Y 0 2 3 (rhoN.eval Y) := by
    rw [show lit Y 0 2 3 (rhoN.eval Y) = Y 3 2 * ((Y 4 0 * (1 - Y 3 2) + Y 3 0 * (Y 4 2 - 1)) +
      (Y 4 1 * (1 - Y 3 2) + Y 3 1 * (Y 4 2 - 1))) by fchk]; exact mul_pos H.p32 m1
  have l024 : 0 < lit Y 0 2 4 (rhoN.eval Y) := by
    rw [show lit Y 0 2 4 (rhoN.eval Y) = Y 4 2 * ((Y 4 0 * (1 - Y 3 2) + Y 3 0 * (Y 4 2 - 1)) +
      (Y 4 1 * (1 - Y 3 2) + Y 3 1 * (Y 4 2 - 1))) by fchk]; exact mul_pos H.p42 m1
  have l025 : 0 < lit Y 0 2 5 (rhoN.eval Y) := by
    rw [show lit Y 0 2 5 (rhoN.eval Y) = Y 5 2 * ((Y 4 0 * (1 - Y 3 2) + Y 3 0 * (Y 4 2 - 1)) +
      (Y 4 1 * (1 - Y 3 2) + Y 3 1 * (Y 4 2 - 1))) by fchk]; exact mul_pos H.p52 m1
  have l026 : 0 < lit Y 0 2 6 (rhoN.eval Y) := by
    rw [show lit Y 0 2 6 (rhoN.eval Y) = (Y 4 0 * (1 - Y 3 2) + Y 3 0 * (Y 4 2 - 1)) +
      (Y 4 1 * (1 - Y 3 2) + Y 3 1 * (Y 4 2 - 1)) by fchk]; exact m1
  have l230 : 0 < lit Y 2 3 0 (rhoN.eval Y) := by
    rw [show lit Y 2 3 0 (rhoN.eval Y) = Y 3 2 * ((Y 4 0 * (1 - Y 3 2) + Y 3 0 * (Y 4 2 - 1)) +
      (Y 4 1 * (1 - Y 3 2) + Y 3 1 * (Y 4 2 - 1))) by fchk]; exact mul_pos H.p32 m1
  have l402 : 0 < lit Y 4 0 2 (rhoN.eval Y) := by
    rw [show lit Y 4 0 2 (rhoN.eval Y) = Y 4 2 * ((Y 4 0 * (1 - Y 3 2) + Y 3 0 * (Y 4 2 - 1)) +
      (Y 4 1 * (1 - Y 3 2) + Y 3 1 * (Y 4 2 - 1))) by fchk]; exact mul_pos H.p42 m1
  have l340 : 0 < lit Y 3 4 0 (rhoN.eval Y) := by
    rw [show lit Y 3 4 0 (rhoN.eval Y) =
      (Y 4 2 - Y 3 2) * (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det by fchk]
    exact mul_pos cr0 H.e0
  have l341 : 0 < lit Y 3 4 1 (rhoN.eval Y) := by
    rw [show lit Y 3 4 1 (rhoN.eval Y) =
      (Y 4 2 - Y 3 2) * (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det by fchk]
    exact mul_pos cr0 H.e1
  have l342 : 0 < lit Y 3 4 2 (rhoN.eval Y) := by
    rw [show lit Y 3 4 2 (rhoN.eval Y) =
      (Y 4 2 - Y 3 2) * (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det by fchk]
    exact mul_pos cr0 H.e2
  have l345 : 0 < lit Y 3 4 5 (rhoN.eval Y) := by
    rw [show lit Y 3 4 5 (rhoN.eval Y) =
      (Y 4 2 - Y 3 2) * (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det by fchk]
    exact mul_pos cr0 H.e5
  have l234 : 0 < lit Y 2 3 4 (rhoN.eval Y) := by
    rw [show lit Y 2 3 4 (rhoN.eval Y) = (Y 4 2 - Y 3 2) * HeadRowsC0234.dH4 Y by fchk]
    exact mul_pos cr0 hd4
  have l403 : 0 < lit Y 4 0 3 (rhoN.eval Y) := by
    rw [show lit Y 4 0 3 (rhoN.eval Y) =
      (Y 4 2 - Y 3 2) * (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det by fchk]
    exact mul_pos cr0 H.e0
  have l405 : 0 < lit Y 4 0 5 (rhoN.eval Y) := by
    rw [show lit Y 4 0 5 (rhoN.eval Y) = (Y 4 2 - Y 3 2) * HeadRowsC0234.dA6 Y by fchk]
    exact mul_pos cr0 ha6
  have l236 : 0 < lit Y 2 3 6 (rhoN.eval Y) := by
    rw [show lit Y 2 3 6 (rhoN.eval Y) = (1 - Y 3 2) * HeadRowsC0234.dH4 Y by fchk]
    exact mul_pos (by linarith) hd4
  have l406 : 0 < lit Y 4 0 6 (rhoN.eval Y) := by
    rw [show lit Y 4 0 6 (rhoN.eval Y) =
      (Y 4 2 - 1) * -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det by fchk]
    exact mul_pos (by linarith) (neg_pos.mpr H.b3)
  have l401 : 0 < lit Y 4 0 1 (rhoN.eval Y) := by
    rw [show lit Y 4 0 1 (rhoN.eval Y) =
      Y 4 2 * (Y 4 1 * (1 - Y 3 2) + Y 3 1 * (Y 4 2 - 1)) by fchk]
    exact mul_pos H.p42 r2
  have l231 : 0 < lit Y 2 3 1 (rhoN.eval Y) := by
    rw [show lit Y 2 3 1 (rhoN.eval Y) =
      Y 3 2 * (Y 4 0 * (1 - Y 3 2) + Y 3 0 * (Y 4 2 - 1)) by fchk]
    exact mul_pos H.p32 r1
  -- the two zero literals (ρ is the meet of their planes) and the direction
  have z021 : lit Y 0 2 1 (rhoN.eval Y) = 0 := by fchk
  have z346 : lit Y 3 4 6 (rhoN.eval Y) = 0 := by fchk
  have d021 : 0 < lit Y 0 2 1 (dirN.eval Y) := by
    rw [show lit Y 0 2 1 (dirN.eval Y) = Y 4 1 by fchk]; exact H.p41
  refine row4_of_lits Y 0 2 3 4 (y4_inj H) (rhoN.eval Y) (sigN.eval Y) (dirN.eval Y) ?_ ?_ E hE hnot
  · cell4_split
    -- w = 0: edges 23, 34
    · exact Or.inl l230
    · exact Or.inl l340
    -- w = 1: edges 02, 23, 34, 40
    · exact Or.inr ⟨z021, d021⟩
    · exact Or.inl l231
    · exact Or.inl l341
    · exact Or.inl l401
    -- w = 2: edges 34, 40
    · exact Or.inl l342
    · exact Or.inl l402
    -- w = 3: edges 02, 40
    · exact Or.inl l023
    · exact Or.inl l403
    -- w = 4: edges 02, 23
    · exact Or.inl l024
    · exact Or.inl l234
    -- w = 5: edges 02, 23, 34, 40
    · exact Or.inl l025
    · exact Or.inl h235
    · exact Or.inl l345
    · exact Or.inl l405
    -- w = 6: edges 02, 23, 34, 40
    · exact Or.inl l026
    · exact Or.inl l236
    · exact Or.inr ⟨z346, hdir⟩
    · exact Or.inl l406
  · have hK : 0 < t * -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 4 - Y 0]).det :=
      mul_pos H.ht (neg_pos.mpr H.c4)
    refine ⟨le_of_eq (by fchk), ?_, ?_, le_of_eq (by fchk)⟩
    · have h : lit Y 2 3 4 (sigN.eval Y) =
          (t * -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 4 - Y 0]).det) * (t * HeadRowsC0234.dA2 Y) := by
        fchk
      rw [h]; exact (mul_pos hK (mul_pos H.ht ha2)).le
    · have h : lit Y 3 4 0 (sigN.eval Y) =
          (t * -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 4 - Y 0]).det) * (t * HeadRowsC0234.dA2 Y) := by
        fchk
      rw [h]; exact (mul_pos hK (mul_pos H.ht ha2)).le

end Minimality.RowGeneric
