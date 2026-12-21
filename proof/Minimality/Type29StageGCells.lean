module

public import Minimality.Type29TwoMaskII
public import Minimality.Type29CapSandwich
public import Minimality.Type29CapSegmentScreen
public import Minimality.Oct9Par
public import Minimality.CornerHomothety

/-!
# T29W1: Stage G cells I/II (Astra A163 sec. 1) wired to the generic type-29 leaves

Shape quantities (Astra's `a,b,c,e,h,k` = `-a0, b0, -a2, -b2, h0, h2`), the two cells as Props
on `NF29`, the geometric corollaries `cellI_leaf` / `cellII_leaf` (seg14 OR linCH), and
`not_cells_of_chamber29Remaining` (the cells are empty inside `Chamber29Remaining`, hence inside
`CapSandwichHole29`).

Correction to A163 (8)-(10): the `L` coefficient is `A₂ = b r + t h J₄` (not `b r`), and
`A₀ + A₁ - A₂ = M P₀ + t J₄ - (b r + t h J₄) = J₄ P₀ > 0`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-! ### Shape quantities (A163 sec. 1a) in `NF29` coordinates -/

namespace StageG

/-- `d = 1+a-b-h`. -/
def d (N : NF29 x) : ℝ := 1 - N.a0 - N.b0 - N.h0
/-- `f = 1+c+e-k`. -/
def f (N : NF29 x) : ℝ := 1 - N.a2 - N.b2 - N.h2
/-- `S = s+t-1`. -/
def S (N : NF29 x) : ℝ := N.s + N.t - 1
/-- `M = ae+bc`. -/
def M (N : NF29 x) : ℝ := N.a0 * N.b2 - N.a2 * N.b0
/-- `P = bk+eh`. -/
def P (N : NF29 x) : ℝ := N.h2 * N.b0 - N.h0 * N.b2
/-- `Q = ak-ch`. -/
def Q (N : NF29 x) : ℝ := N.h0 * N.a2 - N.h2 * N.a0
/-- `g₄ = b(1-k)+e(1-h)`. -/
def g4 (N : NF29 x) : ℝ := N.b0 * (1 - N.h2) - N.b2 * (1 - N.h0)
/-- `g₅ = a(1-k)-c(1-h)`. -/
def g5 (N : NF29 x) : ℝ := N.a2 * (1 - N.h0) - N.a0 * (1 - N.h2)
/-- `J₄ = M+g₄`. -/
def J4 (N : NF29 x) : ℝ := M N + g4 N
/-- `J₅ = M+g₅`. -/
def J5 (N : NF29 x) : ℝ := M N + g5 N
/-- `R = M+s g₄+t g₅` (the `d023` slack of the cap). -/
def R (N : NF29 x) : ℝ := M N + N.s * g4 N + N.t * g5 N
/-- `P₀ = td+bS`. -/
def P0 (N : NF29 x) : ℝ := N.t * d N + N.b0 * S N
/-- `D₂ = tf-eS`. -/
def D2 (N : NF29 x) : ℝ := N.t * f N + N.b2 * S N
/-- `r = J₄-R`. -/
def r (N : NF29 x) : ℝ := J4 N - R N
/-- `B* = aD₂+(Q-a)P₀`. -/
def Bst (N : NF29 x) : ℝ := -N.a0 * D2 N + (Q N + N.a0) * P0 N

/-- The linCH view `V = r U + R B₄`, `U = x3-x6`, `B₄ = x4-x6` (A163 (4)). -/
noncomputable def V (N : NF29 x) : ℝ³ := r N • (x 3 - x 6) + R N • (x 4 - x 6)

end StageG

open StageG

/-- **Cell I** (A163 sec. 1a, plus `D₂ < P₀`, which A163 derives from the residual list). -/
def CellI (N : NF29 x) : Prop :=
  -N.a0 < d N ∧ 0 < g4 N ∧ 1 < N.t ∧ R N < J4 N ∧ 0 < Bst N ∧ D2 N < P0 N

/-- **Cell II** (A163 sec. 1a with the corrected guard (17)). -/
def CellII (N : NF29 x) : Prop :=
  -N.a0 < d N ∧ 0 < g4 N ∧ N.t < 1 ∧ R N < J4 N ∧ 0 < Bst N ∧ D2 N < P0 N ∧
    (N.s < 1 ∨ (-N.a2 ≤ N.h2 ∧ ¬ (N.s = 1 ∧ -N.a2 = N.h2)))

/-- seg14 pattern of Cell I: `------++-` (rim 2364). -/
def patI14 : Fin 9 → Bool := ![false, false, false, false, false, false, true, true, false]

/-! ### Decidable parts -/

theorem goodI14 : (h29g_seg 1 4 patI14).Good s0x_S29 := by decide
theorem goodII14 : (h29g_seg 1 4 capSegment1235Pattern).Good s0x_S29 := by decide
theorem good27 : (h29g_lin 2 7 facet023Rim0143Pattern).Good s0x_S29 := by decide
theorem good72 : (h29g_lin 7 2 facet023Rim0143Pattern).Good s0x_S29 := by decide

/-! ### Facet values -/

theorem ofPoly_f_x {S' : Finset (Fin 7)} (N : NF29 x) (P' Q' R' : Fin 7) (σ : ℝ) (p : Fin 7 → ℝ)
    (hp : ∀ i, det3 (x Q' - x P') (x R' - x P') (x i - x P') = p i * N.D)
    (h0 : ∀ i ∈ S', p i = 0) (h1 : ∀ i ∉ S', 0 < σ * p i) (i : Fin 7) :
    (Face16.ofPoly N P' Q' R' σ p hp h0 h1).f (x i) = -(N.D ^ 2) * (σ * p i) := by
  show (-σ * N.D) * det3 (x Q' - x P') (x R' - x P') (x i - x P') = _
  rw [hp]; ring

/-- The facet value `f_t(x_i) = -D² · slk t i` with the polynomial slack `slk` (`σ p` of
`Type29Faces`). -/
noncomputable def slk (N : NF29 x) (t : Fin 9) (i : Fin 7) : ℝ :=
  -(s0x_fac29 N.facets).f t (x i) / N.D ^ 2

theorem stageG_fval (N : NF29 x) (t : Fin 9) (i : Fin 7) :
    (s0x_fac29 N.facets).f t (x i) = -(N.D ^ 2) * slk N t i := by
  have hD : N.D ≠ 0 := N.hD
  unfold slk; field_simp

/-- `D² > 0`. -/
theorem stageG_D2pos (N : NF29 x) : 0 < N.D ^ 2 :=
  lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 N.hD))

/-! ### Slack evaluations (sorry'd helpers SLK-*) -/

theorem slk_012 (N : NF29 x) (i : Fin 7) :
    slk N 0 i = 1 * (![0, 0, 0, N.a0 * N.b2 + -(N.a2 * N.b0), N.b0 * N.h2 + -(N.b2 * N.h0), -(N.a0 * N.h2) + N.a2 * N.h0, -(N.a0 * N.h2 * N.t) + N.a2 * N.h0 * N.t + N.b0 * N.h2 * N.s + -(N.b2 * N.h0 * N.s)] : Fin 7 → ℝ) i := by
  unfold slk
  have h : (s0x_fac29 N.facets).f 0 (x i) = (NF29.f012 N).f (x i) := rfl
  rw [h]
  unfold NF29.f012
  rw [ofPoly_f_x]
  have hD : N.D ≠ 0 := N.hD
  field_simp

theorem slk_015 (N : NF29 x) (i : Fin 7) :
    slk N 1 i = (-1) * (![0, 0, N.a0 * N.h2 + -(N.a2 * N.h0), N.a0, -(N.h0), 0, -(N.h0 * N.s)] : Fin 7 → ℝ) i := by
  unfold slk
  have h : (s0x_fac29 N.facets).f 1 (x i) = (NF29.f015 N).f (x i) := rfl
  rw [h]
  unfold NF29.f015
  rw [ofPoly_f_x]
  have hD : N.D ≠ 0 := N.hD
  field_simp

theorem slk_023 (N : NF29 x) (i : Fin 7) :
    slk N 2 i = 1 * (![0, N.a0 * N.b2 + -(N.a2 * N.b0), 0, 0, N.a0 * N.b2 + -(N.a2 * N.b0) + N.b0 + -(N.b0 * N.h2) + -(N.b2) + N.b2 * N.h0, -(N.a0) + N.a0 * N.b2 + N.a0 * N.h2 + N.a2 + -(N.a2 * N.b0) + -(N.a2 * N.h0), N.a0 * N.b2 + N.a0 * N.h2 * N.t + -(N.a0 * N.t) + -(N.a2 * N.b0) + -(N.a2 * N.h0 * N.t) + N.a2 * N.t + -(N.b0 * N.h2 * N.s) + N.b0 * N.s + N.b2 * N.h0 * N.s + -(N.b2 * N.s)] : Fin 7 → ℝ) i := by
  unfold slk
  have h : (s0x_fac29 N.facets).f 2 (x i) = (NF29.f023 N).f (x i) := rfl
  rw [h]
  unfold NF29.f023
  rw [ofPoly_f_x]
  have hD : N.D ≠ 0 := N.hD
  field_simp

theorem slk_035 (N : NF29 x) (i : Fin 7) :
    slk N 3 i = 1 * (![0, -(N.a0), -(N.a0) + N.a0 * N.b2 + N.a0 * N.h2 + N.a2 + -(N.a2 * N.b0) + -(N.a2 * N.h0), 0, (1) + -(N.a0) + -(N.b0) + -(N.h0), 0, -(N.a0) + N.a0 * N.t + -(N.b0 * N.s) + -(N.h0 * N.s) + N.s] : Fin 7 → ℝ) i := by
  unfold slk
  have h : (s0x_fac29 N.facets).f 3 (x i) = (NF29.f035 N).f (x i) := rfl
  rw [h]
  unfold NF29.f035
  rw [ofPoly_f_x]
  have hD : N.D ≠ 0 := N.hD
  field_simp

theorem slk_124 (N : NF29 x) (i : Fin 7) :
    slk N 4 i = (-1) * (![-(N.b0 * N.h2) + N.b2 * N.h0, 0, 0, N.b2, 0, -(N.h2), -(N.h2 * N.t)] : Fin 7 → ℝ) i := by
  unfold slk
  have h : (s0x_fac29 N.facets).f 4 (x i) = (NF29.f124 N).f (x i) := rfl
  rw [h]
  unfold NF29.f124
  rw [ofPoly_f_x]
  have hD : N.D ≠ 0 := N.hD
  field_simp

theorem slk_1456 (N : NF29 x) (i : Fin 7) :
    slk N 5 i = (-1) * (![-(N.h0), 0, -(N.h2), (-1), 0, 0, 0] : Fin 7 → ℝ) i := by
  unfold slk
  have h : (s0x_fac29 N.facets).f 5 (x i) = (NF29.f1456 N).f (x i) := rfl
  rw [h]
  unfold NF29.f1456
  rw [ofPoly_f_x]
  have hD : N.D ≠ 0 := N.hD
  field_simp

theorem slk_234 (N : NF29 x) (i : Fin 7) :
    slk N 6 i = (-1) * (![-(N.a0 * N.b2) + N.a2 * N.b0 + -(N.b0) + N.b0 * N.h2 + N.b2 + -(N.b2 * N.h0), N.b2, 0, 0, 0, (-1) + N.a2 + N.b2 + N.h2, N.a2 * N.t + N.b2 + -(N.b2 * N.s) + N.h2 * N.t + -(N.t)] : Fin 7 → ℝ) i := by
  unfold slk
  have h : (s0x_fac29 N.facets).f 6 (x i) = (NF29.f234 N).f (x i) := rfl
  rw [h]
  unfold NF29.f234
  rw [ofPoly_f_x]
  have hD : N.D ≠ 0 := N.hD
  field_simp

theorem slk_346 (N : NF29 x) (i : Fin 7) :
    slk N 7 i = 1 * (![-(N.a0 * N.t) + -(N.b0) + N.b0 * N.s + -(N.h0 * N.t) + N.t, N.t, -(N.a2 * N.t) + -(N.b2) + N.b2 * N.s + -(N.h2 * N.t) + N.t, 0, 0, (-1) + N.s + N.t, 0] : Fin 7 → ℝ) i := by
  unfold slk
  have h : (s0x_fac29 N.facets).f 7 (x i) = (NF29.f346 N).f (x i) := rfl
  rw [h]
  unfold NF29.f346
  rw [ofPoly_f_x]
  have hD : N.D ≠ 0 := N.hD
  field_simp

theorem slk_356 (N : NF29 x) (i : Fin 7) :
    slk N 8 i = (-1) * (![N.a0 + -(N.a0 * N.t) + N.b0 * N.s + N.h0 * N.s + -(N.s), -(N.s), N.a2 + -(N.a2 * N.t) + N.b2 * N.s + N.h2 * N.s + -(N.s), 0, (1) + -(N.s) + -(N.t), 0, 0] : Fin 7 → ℝ) i := by
  unfold slk
  have h : (s0x_fac29 N.facets).f 8 (x i) = (NF29.f356 N).f (x i) := rfl
  rw [h]
  unfold NF29.f356
  rw [ofPoly_f_x]
  have hD : N.D ≠ 0 := N.hD
  field_simp


-- The needed slack differences, as computed from `Type29Faces` (checked numerically, factor 1).
theorem slk_C_41 (N : NF29 x) : slk N 2 4 - slk N 2 1 = g4 N := by
  rw [slk_023, slk_023]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
  ring

theorem slk_D_41 (N : NF29 x) : slk N 3 4 - slk N 3 1 = d N - (-N.a0) := by
  rw [slk_035, slk_035]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
  ring

theorem slk_I_41 (N : NF29 x) : slk N 8 4 - slk N 8 1 = N.t - 1 := by
  rw [slk_356, slk_356]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
  ring

/-- `-(r (slk3 - slk6) + R (slk4 - slk6))`, the linCH facing up to `D²`. -/
noncomputable def linFace (N : NF29 x) (t : Fin 9) : ℝ :=
  -(r N * (slk N t 3 - slk N t 6) + R N * (slk N t 4 - slk N t 6))

theorem linFace_A (N : NF29 x) : linFace N 0 = M N * (P0 N - D2 N) := by
  unfold linFace
  rw [slk_012, slk_012, slk_012]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
  ring

theorem linFace_B (N : NF29 x) : linFace N 1 = -Bst N := by
  unfold linFace
  rw [slk_015, slk_015, slk_015]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
  ring

theorem linFace_C (N : NF29 x) : linFace N 2 = 0 := by
  unfold linFace
  rw [slk_023, slk_023, slk_023]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
  ring

theorem linFace_D (N : NF29 x) : linFace N 3 = -(P0 N * J5 N) := by
  unfold linFace
  rw [slk_035, slk_035, slk_035]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
  ring

theorem linFace_E (N : NF29 x) : linFace N 4 = -N.b2 * P0 N + (P N + N.b2) * D2 N := by
  unfold linFace
  rw [slk_124, slk_124, slk_124]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
  ring

theorem linFace_F (N : NF29 x) : linFace N 5 = -r N := by
  unfold linFace
  rw [slk_1456, slk_1456, slk_1456]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
  ring

theorem linFace_G (N : NF29 x) : linFace N 6 = D2 N * J4 N := by
  unfold linFace
  rw [slk_234, slk_234, slk_234]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
  ring

theorem linFace_H (N : NF29 x) : linFace N 7 = 0 := by
  unfold linFace
  rw [slk_346, slk_346, slk_346]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
  ring

theorem linFace_I (N : NF29 x) : linFace N 8 = -(S N * R N) := by
  unfold linFace
  rw [slk_356, slk_356, slk_356]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
  ring

theorem inner_V (N : NF29 x) (t : Fin 9) :
    ⟪(s0x_fac29 N.facets).N t, V N⟫ = N.D ^ 2 * linFace N t := by
  have h1 := (s0x_fac29 N.facets).inner_sub t 3 6
  have h2 := (s0x_fac29 N.facets).inner_sub t 4 6
  simp only [V, inner_add_right, real_inner_smul_right, h1, h2, stageG_fval, linFace]
  ring

/-! ### NF29 positivity facts -/

theorem stageG_pos (N : NF29 x) (hb0 : 0 < N.b0) :
    0 < S N ∧ 0 < d N ∧ 0 < f N ∧ 0 < M N ∧ 0 < P N ∧ 0 < Q N ∧ 0 < J4 N ∧ 0 < J5 N ∧
      0 < R N ∧ 0 < D2 N ∧ 0 < P0 N := by
  have hS : 0 < S N := by unfold S; linarith [N.hst]
  have hd : 0 < d N := by unfold d; linarith [N.t345_0]
  refine ⟨hS, hd, by unfold f; linarith [N.t345_2], N.hDD, N.hF4, N.hF5,
    by unfold J4 M g4; linarith [N.hDG4], by unfold J5 M g5; linarith [N.hDG5],
    by unfold R M g4 g5; linarith [N.d023], by unfold D2 f S; linarith [N.d234], ?_⟩
  unfold P0
  have := N.ht
  positivity

/-! ### The vector identities -/

/-- `S X = (t-1) B₄ - t B₅` (A163 (1)). -/
theorem stageG_S_smul_X (N : NF29 x) :
    S N • (x 4 - x 1) = (N.t - 1) • (x 4 - x 6) - N.t • (x 5 - x 6) := by
  unfold S; nf29_vec N

theorem stageG_X_eq (N : NF29 x) :
    x 4 - x 1 = (1 / S N) • ((N.t - 1) • (x 4 - x 6) - N.t • (x 5 - x 6)) := by
  have hS : S N ≠ 0 := by unfold S; linarith [N.hst]
  rw [← stageG_S_smul_X, smul_smul, one_div, inv_mul_cancel₀ hS, one_smul]

/-- A163 (8), corrected: `-b V = M P₀ X + t J₄ O - (b r + t h J₄) L`. -/
theorem stageG_hrel (N : NF29 x) :
    -N.b0 • V N = (M N * P0 N) • (x 4 - x 1) + (N.t * J4 N) • (x 0 - x 1) -
      (N.b0 * r N + N.t * N.h0 * J4 N) • (x 3 - x 1) := by
  unfold V r J4 R M g4 g5 P0 d S
  nf29_vec N

/-- A163 (10), corrected: `A₀ + A₁ - A₂ = J₄ P₀`. -/
theorem stageG_id10 (N : NF29 x) :
    M N * P0 N + N.t * J4 N - (N.b0 * r N + N.t * N.h0 * J4 N) = J4 N * P0 N := by
  unfold r J4 R M g4 g5 P0 d S; ring

/-! ### RobUni bookkeeping -/

theorem robUni_smul29 {k : ℕ} {z : ZMod k → ℝ} (hz : RobUni z) {κ : ℝ} (hκ : 0 < κ) :
    RobUni (fun i => κ * z i) := by
  intro B b c d h1 h2 h3 h4 ⟨e1, e2, e3, e4⟩
  exact hz B b c d h1 h2 h3 h4 ⟨le_of_mul_le_mul_left e1 hκ, le_of_mul_le_mul_left e2 hκ,
    le_of_mul_le_mul_left e3 hκ, le_of_mul_le_mul_left e4 hκ⟩

theorem tmZ4_eq (z : Fin 7 → ℝ) (c0 c1 c2 c3 : Fin 7) :
    tmZ4 (z c0) (z c1) (z c2) (z c3) = fun i : ZMod 4 => z ((![c0, c1, c2, c3] : ZMod 4 → Fin 7) i) := by
  funext i; fin_cases i <;> rfl

/-! ### The linCH leaf -/

theorem cross_zero_left29 (n : ℝ³) : cross 0 n = 0 := by
  ext i
  fin_cases i <;> simp [cross]

theorem cross_swap29 (a b : ℝ³) : cross a b = -cross b a := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- `cross N_C N_H` is a nonzero multiple of `V`. -/
theorem cross27_eq (N : NF29 x) (hb0 : 0 < N.b0) (hr : 0 < r N) :
    ∃ κ : ℝ, κ ≠ 0 ∧ cross ((s0x_fac29 N.facets).N 2) ((s0x_fac29 N.facets).N 7) = κ • V N := by
  set F := s0x_fac29 N.facets with hF
  obtain ⟨hS, hd, hf, hM, hP, hQ, hJ4, hJ5, hR, hD2, hP0⟩ := stageG_pos N hb0
  have hD := stageG_D2pos N
  have hV0 : V N ≠ 0 := by
    intro h0
    have := inner_V N 5
    rw [h0, inner_zero_right, linFace_F] at this
    nlinarith
  have h2 : ⟪V N, F.N 2⟫ = 0 := by rw [real_inner_comm, hF, inner_V, linFace_C, mul_zero]
  have h7 : ⟪V N, F.N 7⟫ = 0 := by rw [real_inner_comm, hF, inner_V, linFace_H, mul_zero]
  have hU7 : ⟪F.N 7, x 3 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 6 (by decide), sub_self]
  have hC6 : slk N 2 6 = R N := by
    rw [slk_023]
    try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
    ring
  have hU2 : ⟪F.N 2, x 3 - x 6⟫ = N.D ^ 2 * R N := by
    rw [F.inner_sub, F.zero 2 3 (by decide), hF, stageG_fval, hC6]; ring
  have hc : cross (F.N 2) (F.N 7) ≠ 0 := by
    intro h0
    have e := cross_cross_eq (F.N 2) (F.N 7) (x 3 - x 6)
    rw [h0, cross_zero_left29, hU7, zero_smul, sub_zero, hU2] at e
    have hN7 : F.N 7 = 0 := by
      rcases smul_eq_zero.1 e.symm with h | h
      · exact absurd h (mul_pos hD hR).ne'
      · exact h
    have hneg := F.neg 7 0 (by decide)
    have := F.inner_sub 7 0 3
    rw [hN7, inner_zero_left, F.zero 7 3 (by decide)] at this
    linarith
  obtain ⟨σ, hσ⟩ := eq_smul_cross_of_perp hc h2 h7
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hσ
    exact hV0 hσ
  refine ⟨σ⁻¹, inv_ne_zero hσ0, ?_⟩
  rw [hσ, smul_smul, inv_mul_cancel₀ hσ0, one_smul]

/-- The fixed facings of `V` match `+-+-+-+--` off `C`, `H`. -/
theorem linCH_facings (N : NF29 x) (hb0 : 0 < N.b0) (hr : 0 < r N) (hB : 0 < Bst N)
    (hPD : D2 N < P0 N) : ∀ t : Fin 9, t ≠ 2 → t ≠ 7 →
      (facet023Rim0143Pattern t = true → 0 < ⟪(s0x_fac29 N.facets).N t, V N⟫) ∧
      (facet023Rim0143Pattern t = false → ⟪(s0x_fac29 N.facets).N t, V N⟫ < 0) := by
  obtain ⟨hS, hd, hf, hM, hP, hQ, hJ4, hJ5, hR, hD2, hP0⟩ := stageG_pos N hb0
  have hD := stageG_D2pos N
  have he : 0 < -N.b2 := by linarith [N.hb2]
  intro t
  fin_cases t <;> intro h2 h7 <;> try simp only [Fin.isValue] at h2 h7 ⊢
  · rw [inner_V, show linFace N ⟨0, by decide⟩ = _ from linFace_A N]
    exact ⟨fun _ => mul_pos hD (mul_pos hM (by linarith)), fun h => absurd h (by decide)⟩
  · rw [inner_V, show linFace N ⟨1, by decide⟩ = _ from linFace_B N]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith⟩
  · exact absurd rfl h2
  · rw [inner_V, show linFace N ⟨3, by decide⟩ = _ from linFace_D N]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hP0 hJ5]⟩
  · rw [inner_V, show linFace N ⟨4, by decide⟩ = _ from linFace_E N]
    refine ⟨fun _ => mul_pos hD ?_, fun h => absurd h (by decide)⟩
    nlinarith [mul_pos he (sub_pos.2 hPD), mul_pos hP hD2]
  · rw [inner_V, show linFace N ⟨5, by decide⟩ = _ from linFace_F N]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith⟩
  · rw [inner_V, show linFace N ⟨6, by decide⟩ = _ from linFace_G N]
    exact ⟨fun _ => mul_pos hD (mul_pos hD2 hJ4), fun h => absurd h (by decide)⟩
  · exact absurd rfl h7
  · rw [inner_V, show linFace N ⟨8, by decide⟩ = _ from linFace_I N]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hS hR]⟩

/-- A line leaf at a facet pair whose cross product is a positive multiple of `V`. -/
theorem linCH_view_leaf (N : NF29 x) (X Y : Fin 9) (hXY : (X = 2 ∧ Y = 7) ∨ (X = 7 ∧ Y = 2))
    (κ : ℝ) (hκ : 0 < κ) (hW : cross ((s0x_fac29 N.facets).N X) ((s0x_fac29 N.facets).N Y) = κ • V N)
    (hgood : (h29g_lin X Y facet023Rim0143Pattern).Good s0x_S29)
    (hfac : ∀ t : Fin 9, t ≠ 2 → t ≠ 7 →
      (facet023Rim0143Pattern t = true → 0 < ⟪(s0x_fac29 N.facets).N t, V N⟫) ∧
      (facet023Rim0143Pattern t = false → ⟪(s0x_fac29 N.facets).N t, V N⟫ < 0))
    (hRob : RobUni (fun i : ZMod 4 => ⟪x ((![0, 1, 4, 3] : ZMod 4 → Fin 7) i), V N⟫)) :
    H29GLinLeaf N.facets X Y facet023Rim0143Pattern := by
  refine ⟨hgood, fun t htX htY => ?_, ?_⟩
  · have ht : t ≠ 2 ∧ t ≠ 7 := by
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨htX, htY⟩
      · exact ⟨htY, htX⟩
    obtain ⟨h1, h2⟩ := hfac t ht.1 ht.2
    change (facet023Rim0143Pattern t = true → 0 < ⟪(s0x_fac29 N.facets).N t,
        cross ((s0x_fac29 N.facets).N X) ((s0x_fac29 N.facets).N Y)⟫) ∧
      (facet023Rim0143Pattern t = false → ⟪(s0x_fac29 N.facets).N t,
        cross ((s0x_fac29 N.facets).N X) ((s0x_fac29 N.facets).N Y)⟫ < 0)
    rw [hW, real_inner_smul_right]
    exact ⟨fun h => mul_pos hκ (h1 h), fun h => mul_neg_of_pos_of_neg hκ (h2 h)⟩
  · change RobUni (fun a => ⟪x (h29g_c facet023Rim0143Pattern a),
      cross ((s0x_fac29 N.facets).N X) ((s0x_fac29 N.facets).N Y)⟫)
    rw [hW]
    refine h29g_robUni_tr facet023Rim0143Pattern (k := 4) (by decide) ![0, 1, 4, 3]
      (by intro i; fin_cases i <;> decide) (κ • V N) ?_
    simp only [real_inner_smul_right]
    exact robUni_smul29 hRob hκ

/-- **linCH leaf from RobUni at `V`** (either orientation of the facet pair). -/
theorem linCH_leaf (N : NF29 x) (hb0 : 0 < N.b0) (hr : 0 < r N) (hB : 0 < Bst N)
    (hPD : D2 N < P0 N)
    (hU : RobUni (tmZ4 ⟪x 0 - x 1, V N⟫ 0 ⟪x 4 - x 1, V N⟫ ⟪x 3 - x 1, V N⟫)) :
    H29GLinLeaf N.facets 2 7 facet023Rim0143Pattern ∨
      H29GLinLeaf N.facets 7 2 facet023Rim0143Pattern := by
  have e : tmZ4 ⟪x 0 - x 1, V N⟫ 0 ⟪x 4 - x 1, V N⟫ ⟪x 3 - x 1, V N⟫ =
      fun i : ZMod 4 => ⟪x ((![0, 1, 4, 3] : ZMod 4 → Fin 7) i) - x 1, V N⟫ := by
    funext i; fin_cases i <;> first | rfl | (show (0:ℝ) = _; simp)
  rw [e] at hU
  have hRob : RobUni (fun i : ZMod 4 => ⟪x ((![0, 1, 4, 3] : ZMod 4 → Fin 7) i), V N⟫) :=
    CornerSnap.robUni_of_sub_eq (fun i j => by simp only [inner_sub_left]; ring) hU
  have hfac := linCH_facings N hb0 hr hB hPD
  obtain ⟨κ, hκ0, hκ⟩ := cross27_eq N hb0 hr
  rcases lt_or_gt_of_ne hκ0 with hneg | hpos
  · right
    refine linCH_view_leaf N 7 2 (Or.inr ⟨rfl, rfl⟩) (-κ) (by linarith) ?_ good72 hfac hRob
    rw [cross_swap29, hκ, neg_smul]
  · left
    exact linCH_view_leaf N 2 7 (Or.inl ⟨rfl, rfl⟩) κ hpos hκ good27 hfac hRob

/-! ### Cell I -/

theorem seg14_cellI_facings (N : NF29 x) (hC : CellI N) :
    ∀ t, (1 : Fin 7) ∉ s0x_S29 t → (4 : Fin 7) ∉ s0x_S29 t →
      (patI14 t = true → 0 < (s0x_fac29 N.facets).f t (x 4) - (s0x_fac29 N.facets).f t (x 1)) ∧
      (patI14 t = false → (s0x_fac29 N.facets).f t (x 4) - (s0x_fac29 N.facets).f t (x 1) < 0) := by
  obtain ⟨hda, hg4, ht1, -, -, -⟩ := hC
  have hD := stageG_D2pos N
  intro t hi hj
  have ht : t = 2 ∨ t = 3 ∨ t = 8 := by
    have H : ∀ t : Fin 9, (1 : Fin 7) ∉ s0x_S29 t → (4 : Fin 7) ∉ s0x_S29 t →
        t = 2 ∨ t = 3 ∨ t = 8 := by decide
    exact H t hi hj
  rcases ht with rfl | rfl | rfl
  · rw [stageG_fval, stageG_fval]
    have := slk_C_41 N
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD hg4]⟩
  · rw [stageG_fval, stageG_fval]
    have := slk_D_41 N
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD (sub_pos.2 hda)]⟩
  · rw [stageG_fval, stageG_fval]
    have := slk_I_41 N
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD (sub_pos.2 ht1)]⟩

/-- **Cell I, geometric**: seg14 `------++-` (rim 2364) or linCH `+-+-+-+--` (rim 0143). -/
theorem cellI_leaf (N : NF29 x) (hb0 : 0 < N.b0) (hOB : OB6 x) (hC : CellI N) :
    H29GSegLeaf N.facets 1 4 patI14 ∨ H29GLinLeaf N.facets 2 7 facet023Rim0143Pattern ∨
      H29GLinLeaf N.facets 7 2 facet023Rim0143Pattern := by
  obtain ⟨hda, hg4, ht1, hRJ, hB, hPD⟩ := hC
  obtain ⟨hS, hd, hf, hM, hP, hQ, hJ4, hJ5, hR, hD2, hP0⟩ := stageG_pos N hb0
  have hr : 0 < r N := by unfold r; linarith
  by_cases hseg : RobUni (fun i : ZMod 4 => ⟪x ((![2, 3, 6, 4] : ZMod 4 → Fin 7) i), x 4 - x 1⟫)
  · left
    exact ⟨goodI14, seg14_cellI_facings N ⟨hda, hg4, ht1, hRJ, hB, hPD⟩,
      h29g_robUni_tr patI14 (k := 4) (by decide) ![2, 3, 6, 4]
        (by intro i; fin_cases i <;> decide) (x 4 - x 1) hseg⟩
  right
  apply linCH_leaf N hb0 hr hB hPD
  have hfail : ¬ RobUni (tmZ4 ⟪x 2, x 4 - x 1⟫ ⟪x 3, x 4 - x 1⟫ ⟪x 6, x 4 - x 1⟫
      ⟪x 4, x 4 - x 1⟫) := by
    rw [tmZ4_eq (fun i => ⟪x i, x 4 - x 1⟫)]; exact hseg
  have hB4X : 0 < ⟪x 4 - x 6, x 4 - x 1⟫ :=
    sign12 (x 4 - x 6) (x 5 - x 6) (x 4 - x 1) N.t (S N) (stageG_X_eq N) ht1 hS hOB.2.2
      (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hV0 : V N ≠ 0 := by
    intro h0
    have := inner_V N 5
    rw [h0, inner_zero_right, linFace_F] at this
    nlinarith [stageG_D2pos N]
  have hU0 := cellI (x 4 - x 1) (x 0 - x 1) (x 3 - x 1) (x 3 - x 6) (x 4 - x 6) (V N)
    (r N) (R N) N.b0 (M N * P0 N) (N.t * J4 N) (N.b0 * r N + N.t * N.h0 * J4 N)
    ⟪x 2, x 4 - x 1⟫ ⟪x 3, x 4 - x 1⟫ ⟪x 6, x 4 - x 1⟫ ⟪x 4, x 4 - x 1⟫
    rfl hr hR hV0 (stageG_hrel N) hb0 (by positivity)
    (by have := N.ht; positivity) (by have := N.ht; have := N.hh0; positivity)
    (by linarith [stageG_id10 N, mul_pos hJ4 hP0]) hB4X
    (by rw [inner_sub_left] at hB4X; linarith)
    (by rintro ⟨-, -, h63, -⟩; rw [inner_sub_left]; linarith) hfail
  -- depths relative to `x 1` at `V`: already the form of `linCH_leaf`
  exact hU0

/-! ### Cell II -/

theorem seg14_cellII_facings (N : NF29 x) (hC : CellII N) :
    ∀ t, (1 : Fin 7) ∉ s0x_S29 t → (4 : Fin 7) ∉ s0x_S29 t →
      (capSegment1235Pattern t = true →
        0 < (s0x_fac29 N.facets).f t (x 4) - (s0x_fac29 N.facets).f t (x 1)) ∧
      (capSegment1235Pattern t = false →
        (s0x_fac29 N.facets).f t (x 4) - (s0x_fac29 N.facets).f t (x 1) < 0) := by
  obtain ⟨hda, hg4, ht1, -, -, -, -⟩ := hC
  have hD := stageG_D2pos N
  intro t hi hj
  have ht : t = 2 ∨ t = 3 ∨ t = 8 := by
    have H : ∀ t : Fin 9, (1 : Fin 7) ∉ s0x_S29 t → (4 : Fin 7) ∉ s0x_S29 t →
        t = 2 ∨ t = 3 ∨ t = 8 := by decide
    exact H t hi hj
  rcases ht with rfl | rfl | rfl
  · rw [stageG_fval, stageG_fval]
    have := slk_C_41 N
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD hg4]⟩
  · rw [stageG_fval, stageG_fval]
    have := slk_D_41 N
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD (sub_pos.2 hda)]⟩
  · rw [stageG_fval, stageG_fval]
    have := slk_I_41 N
    exact ⟨fun _ => by nlinarith [mul_pos hD (sub_pos.2 ht1)], fun h => absurd h (by decide)⟩

/-- `U = L - sX - tY`, `B₄ = (1-s)X - tY`, `Z = -cX - eY + kL` in the frame at `x 1`. -/
theorem stageG_frame_ids (N : NF29 x) :
    x 3 - x 6 = (x 3 - x 1) - N.s • (x 4 - x 1) - N.t • (x 5 - x 1) ∧
    x 4 - x 6 = (1 - N.s) • (x 4 - x 1) - N.t • (x 5 - x 1) ∧
    x 2 - x 1 = -(-N.a2) • (x 4 - x 1) - (-N.b2) • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> nf29_vec N

/-- **Cell II, geometric**: seg14 `----+++++` (rim 1235) or linCH `+-+-+-+--` (rim 0143). -/
theorem cellII_leaf (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (hC : CellII N) :
    H29GSegLeaf N.facets 1 4 capSegment1235Pattern ∨
      H29GLinLeaf N.facets 2 7 facet023Rim0143Pattern ∨
      H29GLinLeaf N.facets 7 2 facet023Rim0143Pattern := by
  obtain ⟨hda, hg4, ht1, hRJ, hB, hPD, hg⟩ := hC
  obtain ⟨hS, hd, hf, hM, hP, hQ, hJ4, hJ5, hR, hD2, hP0⟩ := stageG_pos N hb0
  have hr : 0 < r N := by unfold r; linarith
  by_cases hseg : RobUni (fun i : ZMod 4 => ⟪x ((![1, 2, 3, 5] : ZMod 4 → Fin 7) i), x 4 - x 1⟫)
  · left
    exact ⟨goodII14, seg14_cellII_facings N ⟨hda, hg4, ht1, hRJ, hB, hPD, hg⟩,
      h29g_robUni_tr capSegment1235Pattern (k := 4) (by decide) ![1, 2, 3, 5]
        (by intro i; fin_cases i <;> decide) (x 4 - x 1) hseg⟩
  right
  apply linCH_leaf N hb0 hr hB hPD
  obtain ⟨hU, hB4, hZ⟩ := stageG_frame_ids N
  have hfail : ¬ RobUni (tmZ4 0 ⟪x 2 - x 1, x 4 - x 1⟫ ⟪x 3 - x 1, x 4 - x 1⟫
      ⟪x 5 - x 1, x 4 - x 1⟫) := by
    intro h
    apply hseg
    have e : tmZ4 0 ⟪x 2 - x 1, x 4 - x 1⟫ ⟪x 3 - x 1, x 4 - x 1⟫ ⟪x 5 - x 1, x 4 - x 1⟫ =
        fun i : ZMod 4 => ⟪x ((![1, 2, 3, 5] : ZMod 4 → Fin 7) i) - x 1, x 4 - x 1⟫ := by
      funext i; fin_cases i <;> first | rfl | (show (0:ℝ) = _; simp)
    rw [e] at h
    exact CornerSnap.robUni_of_sub_eq (fun i j => by simp only [inner_sub_left]; ring) h
  have hV0 : V N ≠ 0 := by
    intro h0
    have := inner_V N 5
    rw [h0, inner_zero_right, linFace_F] at this
    nlinarith [stageG_D2pos N]
  have hUX : 0 ≤ ⟪x 3 - x 6, x 4 - x 1⟫ :=
    sign13 (x 3 - x 6) (x 4 - x 6) (x 5 - x 6) (x 4 - x 1) N.t (S N) (stageG_X_eq N) N.ht.le ht1 hS
      hOB.1 hOB.2.1
  exact cellII (x 4 - x 1) (x 5 - x 1) (x 0 - x 1) (x 3 - x 1) (x 2 - x 1) (x 3 - x 6)
    (x 4 - x 6) (V N) (-N.a0) (-N.a2) (-N.b2) N.h2 N.s N.t (d N) (r N) (R N) N.b0
    (M N * P0 N) (N.t * J4 N) (N.b0 * r N + N.t * N.h0 * J4 N)
    rfl hr hR hV0 (stageG_hrel N) hb0 (by positivity)
    (by have := N.ht; positivity) (by have := N.ht; have := N.hh0; positivity)
    (by linarith [stageG_id10 N, mul_pos hJ4 hP0])
    (sub_ne_zero.2 (N.inj.ne (by decide))) hU hB4 hZ
    (by linarith [N.ha0]) (by linarith) (by linarith [N.hb2]) N.hh2 N.hs N.ht hda
    (by
      have e : -N.a0 * (1 + -N.a2 + -N.b2 - N.h2) - -N.a2 * d N = J5 N := by
        unfold J5 M g5 d; ring
      linarith) hUX
    (by rcases hg with h | h <;> first | exact Or.inl h | exact Or.inr ⟨h.1, h.2⟩) hfail

/-! ### The cells are empty in the remaining chamber -/

/-- **Cells I/II are closed by generic leaves.** -/
theorem not_cells_of_genResid (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (hres : H29GenResid N.facets) : ¬ CellI N ∧ ¬ CellII N := by
  obtain ⟨hs, hl⟩ := hres
  refine ⟨fun hC => ?_, fun hC => ?_⟩
  · rcases cellI_leaf N hb0 hOB hC with h | h | h
    · exact hs _ _ _ h
    · exact hl _ _ _ h
    · exact hl _ _ _ h
  · rcases cellII_leaf N ha2 hb0 hOB hC with h | h | h
    · exact hs _ _ _ h
    · exact hl _ _ _ h
    · exact hl _ _ _ h

theorem Chamber29Remaining.ob6 {N : NF29 x} (h : Chamber29Remaining N) : OB6 x := by
  have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
  exact (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.1

theorem not_cells_of_chamber29Remaining {N : NF29 x} (h : Chamber29Remaining N) :
    ¬ CellI N ∧ ¬ CellII N :=
  not_cells_of_genResid N h.1.1 h.1.2.1 h.ob6 h.genResid

theorem not_cells_of_capSandwichHole29 {N : NF29 x} (h : CapSandwichHole29 N) :
    ¬ CellI N ∧ ¬ CellII N :=
  not_cells_of_chamber29Remaining h.1.1

/-! ### Root Prop (proposed) -/

/-- **Stage G open obligation** for the type-29 root: the old open case, with the two A163 cells
removed. -/
def StageGOpen29 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ CellI N → ¬ CellII N → False

/-- The root's `type29_remaining_false` from `StageGOpen29`. -/
theorem type29_remaining_false_of_stageG (hG : StageGOpen29) {N : NF29 x}
    (hN : IsNopert (univ.image x)) (h : CapSandwichHole29 N) (hArc : ForwardArcResidual29 N)
    (hWall : WallAdjacentResidual29 N) : False :=
  hG hN h hArc hWall (not_cells_of_capSandwichHole29 h).1 (not_cells_of_capSandwichHole29 h).2

end Minimality.H29
