module

public import Minimality.Type29.Hole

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
open Minimality.H21 Minimality.H29K1

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-! ### Shape quantities in `NF29` coordinates -/

namespace StageG

/-- `g₅ = a(1-k)-c(1-h)`. -/
def g5 (N : NF29 x) : ℝ := N.a2 * (1 - N.h0) - N.a0 * (1 - N.h2)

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

/-! ### Facings of the edge 15 -/

theorem slk15_2 (N : NF29 x) : slk N 2 5 - slk N 2 1 = g5 N := by
  rw [slk_023, slk_023]; simp [g5]; ring
theorem slk15_6 (N : NF29 x) : slk N 6 5 - slk N 6 1 = 1 - N.a2 - N.h2 := by
  rw [slk_234, slk_234]; simp; ring
theorem slk15_7 (N : NF29 x) : slk N 7 5 - slk N 7 1 = N.s - 1 := by
  rw [slk_346, slk_346]; simp; ring

end Minimality.H29
