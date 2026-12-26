module

public import Minimality.Type29.TwoMask
public import Minimality.Q45J0Tilt
public import Minimality.Type29.ChamberResidual
public import Minimality.Oct9Par
public import Minimality.CornerHomothety

/-!
# Type 29: quantities of the normal form, and the slacks of the facets

In the names of this file `a, b, c, e, h, k` are `-a0, b0, -a2, -b2, h0, h2`. `slk_*` gives the distance of each corner from each facet.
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

/-! ### Shape quantities in `NF29` coordinates -/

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

end StageG

open StageG

/-! ### Facet values -/

private theorem ofPoly_f_x {S' : Finset (Fin 7)} (N : NF29 x) (P' Q' R' : Fin 7) (σ : ℝ) (p : Fin 7 → ℝ)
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

/-! ### Slack evaluations (helpers SLK-*) -/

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

/-- `-(r (slk3 - slk6) + R (slk4 - slk6))`, the linCH facing up to `D²`. -/
noncomputable def linFace (N : NF29 x) (t : Fin 9) : ℝ :=
  -(r N * (slk N t 3 - slk N t 6) + R N * (slk N t 4 - slk N t 6))

theorem linFace_A (N : NF29 x) : linFace N 0 = M N * (P0 N - D2 N) := by
  unfold linFace
  rw [slk_012, slk_012, slk_012]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
  ring

theorem linFace_E (N : NF29 x) : linFace N 4 = -N.b2 * P0 N + (P N + N.b2) * D2 N := by
  unfold linFace
  rw [slk_124, slk_124, slk_124]
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4, StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst]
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

/-! ### RobUni bookkeeping -/

theorem robUni_smul29 {k : ℕ} {z : ZMod k → ℝ} (hz : RobUni z) {κ : ℝ} (hκ : 0 < κ) :
    RobUni (fun i => κ * z i) := by
  intro B b c d h1 h2 h3 h4 ⟨e1, e2, e3, e4⟩
  exact hz B b c d h1 h2 h3 h4 ⟨le_of_mul_le_mul_left e1 hκ, le_of_mul_le_mul_left e2 hκ,
    le_of_mul_le_mul_left e3 hκ, le_of_mul_le_mul_left e4 hκ⟩

/-! ### The linCH leaf -/

theorem cross_zero_left29 (n : ℝ³) : cross 0 n = 0 := by
  ext i
  fin_cases i <;> simp [cross]

theorem cross_swap29 (a b : ℝ³) : cross a b = -cross b a := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

end Minimality.H29
