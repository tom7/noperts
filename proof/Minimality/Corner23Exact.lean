/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Exact Finite-Size `P0` Identities for the `x3 - x2` View (Carbon A183 ADDENDUM) (`Corner23Exact`)

Mathlib-only formalization of Sections 0–1 of Carbon A183 ADDENDUM in `ℝ³` (`Fin 3 → ℝ`):

In Frame `Y` (`x2 = ![0, 1, 0]`, `x6 = ![0, 0, 1]`, and arbitrary `x3, x4, x5 : Fin 3 → ℝ`),
with view `c := x3 - x2` and edges (matching `Corner23.lean`'s `dq` orientation in the `S1` limit):
- `e52 := x2 - x5`
- `e26 := x6 - x2`
- `e64 := x4 - x6`
and normals `n_e := cross3 e c`:

1. **3D Cramer Identity `(3D-CR)` (`cramer_3d`):**
   With `α := n26 1 * n64 2 - n26 2 * n64 1`, `β := n64 1 * n52 2 - n64 2 * n52 1`,
   `γ := n52 1 * n26 2 - n52 2 * n26 1`, under `x3 0 ≠ 0`:
   `α • n52 + β • n26 + γ • n64 = 0` in `Fin 3 → ℝ`.

2. **Exact 3D Farkas Identities `(PHI-EX)` & `(PHA-EX)` (`phi_ex`, `pha_ex`):**
   For `A_{p, e}(σ; G) := -(cross3 σ n_e) ⬝ᵥ (G *ᵥ x_p)`:
   - `Φ_b := α * A_{2, 52} + β * A_{6, 26} + γ * A_{6, 64} = α * (cross3 σ n52 ⬝ᵥ (G *ᵥ (x6 - x2)))`
   - `Φ_a := α * A_{2, 52} + β * A_{2, 26} + γ * A_{6, 64} = γ * (cross3 σ n64 ⬝ᵥ (G *ᵥ (x2 - x6)))`

3. **Exact `P0` Row Formulas `(T0-EX)` (`row_2_52`, `row_6_64`, `row_6_26`, `row_2_26`):**
   With `R_{p, e} := (cross3 σ n_e) ⬝ᵥ (G *ᵥ x_p) + n_e ⬝ᵥ τ_exact` (`τ_exact = ![0, t0 0, t0 1]`):
   - `R_{2, 52} = -(1 / 3) * Φ_b / α`
   - `R_{6, 64} = -(1 / 3) * Φ_b / γ`
   - `R_{6, 26} = -(1 / 3) * Φ_b / β`
   - `R_{2, 26} = ((2 / 3) * Φ_b - Φ_a) / β`

4. **Strict Negativity Corollary (`p0_rows_neg`):**
   `0 < Φ_b → (2 / 3) * Φ_b < Φ_a → 0 < α → 0 < β → 0 < γ →` all four `P0` rows `< 0`.

5. **Satisfiability (`example`):**
   Verified on a rational `thin1`-like shape and non-diagonal `G`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.Corner23Exact

open Matrix

/-- Explicit cross product on `Fin 3 → ℝ`. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

def y2 : Fin 3 → ℝ := ![0, 1, 0]
def y6 : Fin 3 → ℝ := ![0, 0, 1]

/-- Finite-`a` 2D projected edge vector `dq_e := (-n_e 2, n_e 1)`. -/
def dqOfN (n : Fin 3 → ℝ) : Fin 2 → ℝ := ![-n 2, n 1]

def alphaN (n26 n64 : Fin 3 → ℝ) : ℝ := n26 1 * n64 2 - n26 2 * n64 1
def betaN (n64 n52 : Fin 3 → ℝ) : ℝ := n64 1 * n52 2 - n64 2 * n52 1
def gammaN (n52 n26 : Fin 3 → ℝ) : ℝ := n52 1 * n26 2 - n52 2 * n26 1

/-! ### 1. 3D Cramer Identity `(3D-CR)` -/

/-- **3D Cramer identity `(3D-CR)`:**
For `c = x3 - y2` with `x3 0 ≠ 0`, `n52 = cross3 (y2 - x5) c`, `n26 = cross3 (y6 - y2) c`, and
`n64 = cross3 (x4 - y6) c`, we have `α • n52 + β • n26 + γ • n64 = 0` in `Fin 3 → ℝ`. -/
theorem cramer_3d (x3 x4 x5 : Fin 3 → ℝ) (ha3 : x3 0 ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    alphaN n26 n64 • n52 + betaN n64 n52 • n26 + gammaN n52 n26 • n64 = 0 := by
  intro c n52 n26 n64
  have h1 : (alphaN n26 n64 • n52 + betaN n64 n52 • n26 + gammaN n52 n26 • n64) 1 = 0 := by
    simp only [alphaN, betaN, gammaN, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : (alphaN n26 n64 • n52 + betaN n64 n52 • n26 + gammaN n52 n26 • n64) 2 = 0 := by
    simp only [alphaN, betaN, gammaN, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h0_mul : x3 0 * (alphaN n26 n64 • n52 + betaN n64 n52 • n26 + gammaN n52 n26 • n64) 0 = 0 := by
    have hc_orth : ∀ e : Fin 3 → ℝ, c ⬝ᵥ cross3 e c = 0 := by
      intro e
      simp only [cross3, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have h52 := hc_orth (y2 - x5)
    have h26 := hc_orth (y6 - y2)
    have h64 := hc_orth (x4 - y6)
    have hc0 : c 0 = x3 0 := by simp [c, y2]; rfl
    simp only [dotProduct, Fin.sum_univ_three, hc0] at h52 h26 h64
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination alphaN n26 n64 * h52 + betaN n64 n52 * h26 + gammaN n52 n26 * h64 -
      c 1 * h1 - c 2 * h2
  have h0 : (alphaN n26 n64 • n52 + betaN n64 n52 • n26 + gammaN n52 n26 • n64) 0 = 0 :=
    (mul_eq_zero.mp h0_mul).resolve_left ha3
  have z3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i => by fin_cases i <;> simp
  ext i
  rcases z3 i with rfl | rfl | rfl <;> simp [h0, h1, h2]

/-! ### 2. Exact 3D Farkas Identities `(PHI-EX)` and `(PHA-EX)` -/

/-- Exact rotational right-hand side `A_{p, e}(σ; G) := -(cross3 σ n_e) ⬝ᵥ (G *ᵥ x_p)`. -/
def A_ex (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n xp : Fin 3 → ℝ) : ℝ :=
  -(cross3 σ n ⬝ᵥ (G *ᵥ xp))

/-- Exact `Φ_b(σ; G)`. -/
def Phi_b (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 n26 n64 : Fin 3 → ℝ) : ℝ :=
  alphaN n26 n64 * A_ex G σ n52 y2 +
    betaN n64 n52 * A_ex G σ n26 y6 +
    gammaN n52 n26 * A_ex G σ n64 y6

/-- Exact `Φ_a(σ; G)`. -/
def Phi_a (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 n26 n64 : Fin 3 → ℝ) : ℝ :=
  alphaN n26 n64 * A_ex G σ n52 y2 +
    betaN n64 n52 * A_ex G σ n26 y2 +
    gammaN n52 n26 * A_ex G σ n64 y6

/-- **Exact `(PHI-EX)`:**
`Φ_b(σ; G) = α * (cross3 σ n52 ⬝ᵥ (G *ᵥ (y6 - y2)))`. -/
theorem phi_ex (G : Matrix (Fin 3) (Fin 3) ℝ) (σ x3 x4 x5 : Fin 3 → ℝ) (ha3 : x3 0 ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    Phi_b G σ n52 n26 n64 = alphaN n26 n64 * (cross3 σ n52 ⬝ᵥ (G *ᵥ (y6 - y2))) := by
  intro c n52 n26 n64
  have hcr := cramer_3d x3 x4 x5 ha3
  have hc0 : (betaN n64 n52 • n26 + gammaN n52 n26 • n64) 0 = -(alphaN n26 n64 * n52 0) := by
    have := congrFun hcr 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, c, n52, n26, n64] at this ⊢
    linarith
  have hc1 : (betaN n64 n52 • n26 + gammaN n52 n26 • n64) 1 = -(alphaN n26 n64 * n52 1) := by
    have := congrFun hcr 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, c, n52, n26, n64] at this ⊢
    linarith
  have hc2 : (betaN n64 n52 • n26 + gammaN n52 n26 • n64) 2 = -(alphaN n26 n64 * n52 2) := by
    have := congrFun hcr 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, c, n52, n26, n64] at this ⊢
    linarith
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc0 hc1 hc2
  simp only [Phi_b, A_ex, cross3, dotProduct, Matrix.mulVec_sub,
    Pi.sub_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (σ 1 * (G *ᵥ y6) 2 - σ 2 * (G *ᵥ y6) 1) * hc0 +
    (σ 2 * (G *ᵥ y6) 0 - σ 0 * (G *ᵥ y6) 2) * hc1 +
    (σ 0 * (G *ᵥ y6) 1 - σ 1 * (G *ᵥ y6) 0) * hc2

/-- **Exact `(PHA-EX)`:**
`Φ_a(σ; G) = γ * (cross3 σ n64 ⬝ᵥ (G *ᵥ (y2 - y6)))`. -/
theorem pha_ex (G : Matrix (Fin 3) (Fin 3) ℝ) (σ x3 x4 x5 : Fin 3 → ℝ) (ha3 : x3 0 ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    Phi_a G σ n52 n26 n64 = gammaN n52 n26 * (cross3 σ n64 ⬝ᵥ (G *ᵥ (y2 - y6))) := by
  intro c n52 n26 n64
  have hcr := cramer_3d x3 x4 x5 ha3
  have hc0 : (alphaN n26 n64 • n52 + betaN n64 n52 • n26) 0 = -(gammaN n52 n26 * n64 0) := by
    have := congrFun hcr 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, c, n52, n26, n64] at this ⊢
    linarith
  have hc1 : (alphaN n26 n64 • n52 + betaN n64 n52 • n26) 1 = -(gammaN n52 n26 * n64 1) := by
    have := congrFun hcr 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, c, n52, n26, n64] at this ⊢
    linarith
  have hc2 : (alphaN n26 n64 • n52 + betaN n64 n52 • n26) 2 = -(gammaN n52 n26 * n64 2) := by
    have := congrFun hcr 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, c, n52, n26, n64] at this ⊢
    linarith
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc0 hc1 hc2
  simp only [Phi_a, A_ex, cross3, dotProduct, Matrix.mulVec_sub,
    Pi.sub_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (σ 1 * (G *ᵥ y2) 2 - σ 2 * (G *ᵥ y2) 1) * hc0 +
    (σ 2 * (G *ᵥ y2) 0 - σ 0 * (G *ᵥ y2) 2) * hc1 +
    (σ 0 * (G *ᵥ y2) 1 - σ 1 * (G *ᵥ y2) 0) * hc2

/-! ### 3. Exact `P0` Row Formulas `(T0-EX)` -/

/-- Exact 2D `t0` translation `(T0-EX)`. -/
noncomputable def t0_exact (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 n26 n64 : Fin 3 → ℝ) :
    Fin 2 → ℝ :=
  let al := alphaN n26 n64
  let be := betaN n64 n52
  let ga := gammaN n52 n26
  let ph := Phi_b G σ n52 n26 n64
  let r1 := A_ex G σ n52 y2 - ph / (3 * al)
  let r3 := A_ex G σ n64 y6 - ph / (3 * ga)
  be⁻¹ • (r1 • dqOfN n64 - r3 • dqOfN n52)

/-- Exact 3D translation `τ_exact = (0, t0_exact 0, t0_exact 1)`. -/
noncomputable def tau_exact (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 n26 n64 : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  let t0 := t0_exact G σ n52 n26 n64
  ![0, t0 0, t0 1]

/-- Freedom row `R_{p, e}(G) := (cross3 σ n_e) ⬝ᵥ (G *ᵥ x_p) + n_e ⬝ᵥ τ_exact`. -/
noncomputable def row_ex (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 n26 n64 n xp : Fin 3 → ℝ) : ℝ :=
  (cross3 σ n ⬝ᵥ (G *ᵥ xp)) + n ⬝ᵥ tau_exact G σ n52 n26 n64

private theorem n52_dot_tau (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 n26 n64 : Fin 3 → ℝ)
    (hbe : betaN n64 n52 ≠ 0) :
    n52 ⬝ᵥ tau_exact G σ n52 n26 n64 =
      A_ex G σ n52 y2 - Phi_b G σ n52 n26 n64 / (3 * alphaN n26 n64) := by
  have h1 : n52 1 * (-n64 2) + n52 2 * n64 1 = betaN n64 n52 := by simp [betaN]; ring
  have h2 : n52 1 * (-n52 2) + n52 2 * n52 1 = 0 := by ring
  simp only [tau_exact, t0_exact, dqOfN, dotProduct, Fin.sum_univ_three,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, zero_add]
  have hlin :
      n52 1 * ((betaN n64 n52)⁻¹ * ((A_ex G σ n52 y2 - Phi_b G σ n52 n26 n64 / (3 * alphaN n26 n64)) * -n64 2 -
        (A_ex G σ n64 y6 - Phi_b G σ n52 n26 n64 / (3 * gammaN n52 n26)) * -n52 2)) +
      n52 2 * ((betaN n64 n52)⁻¹ * ((A_ex G σ n52 y2 - Phi_b G σ n52 n26 n64 / (3 * alphaN n26 n64)) * n64 1 -
        (A_ex G σ n64 y6 - Phi_b G σ n52 n26 n64 / (3 * gammaN n52 n26)) * n52 1)) =
      (betaN n64 n52)⁻¹ * ((A_ex G σ n52 y2 - Phi_b G σ n52 n26 n64 / (3 * alphaN n26 n64)) *
        (n52 1 * (-n64 2) + n52 2 * n64 1) -
        (A_ex G σ n64 y6 - Phi_b G σ n52 n26 n64 / (3 * gammaN n52 n26)) *
        (n52 1 * (-n52 2) + n52 2 * n52 1)) := by ring
  rw [hlin, h1, h2]
  field_simp [hbe]
  ring

private theorem n64_dot_tau (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 n26 n64 : Fin 3 → ℝ)
    (hbe : betaN n64 n52 ≠ 0) :
    n64 ⬝ᵥ tau_exact G σ n52 n26 n64 =
      A_ex G σ n64 y6 - Phi_b G σ n52 n26 n64 / (3 * gammaN n52 n26) := by
  have h1 : n64 1 * (-n64 2) + n64 2 * n64 1 = 0 := by ring
  have h2 : n64 1 * (-n52 2) + n64 2 * n52 1 = -betaN n64 n52 := by simp [betaN]; ring
  simp only [tau_exact, t0_exact, dqOfN, dotProduct, Fin.sum_univ_three,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, zero_add]
  have hlin :
      n64 1 * ((betaN n64 n52)⁻¹ * ((A_ex G σ n52 y2 - Phi_b G σ n52 n26 n64 / (3 * alphaN n26 n64)) * -n64 2 -
        (A_ex G σ n64 y6 - Phi_b G σ n52 n26 n64 / (3 * gammaN n52 n26)) * -n52 2)) +
      n64 2 * ((betaN n64 n52)⁻¹ * ((A_ex G σ n52 y2 - Phi_b G σ n52 n26 n64 / (3 * alphaN n26 n64)) * n64 1 -
        (A_ex G σ n64 y6 - Phi_b G σ n52 n26 n64 / (3 * gammaN n52 n26)) * n52 1)) =
      (betaN n64 n52)⁻¹ * ((A_ex G σ n52 y2 - Phi_b G σ n52 n26 n64 / (3 * alphaN n26 n64)) *
        (n64 1 * (-n64 2) + n64 2 * n64 1) -
        (A_ex G σ n64 y6 - Phi_b G σ n52 n26 n64 / (3 * gammaN n52 n26)) *
        (n64 1 * (-n52 2) + n64 2 * n52 1)) := by ring
  rw [hlin, h1, h2]
  field_simp [hbe]
  ring

private theorem n26_dot_tau (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 n26 n64 : Fin 3 → ℝ)
    (hbe : betaN n64 n52 ≠ 0) :
    n26 ⬝ᵥ tau_exact G σ n52 n26 n64 =
      (-alphaN n26 n64 * (n52 ⬝ᵥ tau_exact G σ n52 n26 n64) -
        gammaN n52 n26 * (n64 ⬝ᵥ tau_exact G σ n52 n26 n64)) / betaN n64 n52 := by
  have hc1 : alphaN n26 n64 * n52 1 + betaN n64 n52 * n26 1 + gammaN n52 n26 * n64 1 = 0 := by
    simp only [alphaN, betaN, gammaN]; ring
  have hc2 : alphaN n26 n64 * n52 2 + betaN n64 n52 * n26 2 + gammaN n52 n26 * n64 2 = 0 := by
    simp only [alphaN, betaN, gammaN]; ring
  have hsum : betaN n64 n52 * (n26 ⬝ᵥ tau_exact G σ n52 n26 n64) =
      -alphaN n26 n64 * (n52 ⬝ᵥ tau_exact G σ n52 n26 n64) -
        gammaN n52 n26 * (n64 ⬝ᵥ tau_exact G σ n52 n26 n64) := by
    simp only [tau_exact, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add]
    linear_combination (t0_exact G σ n52 n26 n64 0) * hc1 +
      (t0_exact G σ n52 n26 n64 1) * hc2
  exact eq_div_of_mul_eq hbe (by linarith)

theorem row_2_52 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 n26 n64 : Fin 3 → ℝ)
    (hal : alphaN n26 n64 ≠ 0) (hbe : betaN n64 n52 ≠ 0) :
    row_ex G σ n52 n26 n64 n52 y2 = -(1 / 3) * Phi_b G σ n52 n26 n64 / alphaN n26 n64 := by
  rw [row_ex, n52_dot_tau G σ n52 n26 n64 hbe]
  simp only [A_ex]
  field_simp [hal]
  ring

theorem row_6_64 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 n26 n64 : Fin 3 → ℝ)
    (hbe : betaN n64 n52 ≠ 0) (hga : gammaN n52 n26 ≠ 0) :
    row_ex G σ n52 n26 n64 n64 y6 = -(1 / 3) * Phi_b G σ n52 n26 n64 / gammaN n52 n26 := by
  rw [row_ex, n64_dot_tau G σ n52 n26 n64 hbe]
  simp only [A_ex]
  field_simp [hga]
  ring

theorem row_6_26 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 n26 n64 : Fin 3 → ℝ)
    (hal : alphaN n26 n64 ≠ 0) (hbe : betaN n64 n52 ≠ 0) (hga : gammaN n52 n26 ≠ 0) :
    row_ex G σ n52 n26 n64 n26 y6 = -(1 / 3) * Phi_b G σ n52 n26 n64 / betaN n64 n52 := by
  rw [row_ex, n26_dot_tau G σ n52 n26 n64 hbe, n52_dot_tau G σ n52 n26 n64 hbe,
    n64_dot_tau G σ n52 n26 n64 hbe]
  dsimp only [Phi_b, A_ex]
  field_simp [hal, hbe, hga]
  ring

theorem row_2_26 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 n26 n64 : Fin 3 → ℝ)
    (hal : alphaN n26 n64 ≠ 0) (hbe : betaN n64 n52 ≠ 0) (hga : gammaN n52 n26 ≠ 0) :
    row_ex G σ n52 n26 n64 n26 y2 =
      ((2 / 3) * Phi_b G σ n52 n26 n64 - Phi_a G σ n52 n26 n64) / betaN n64 n52 := by
  rw [row_ex, n26_dot_tau G σ n52 n26 n64 hbe, n52_dot_tau G σ n52 n26 n64 hbe,
    n64_dot_tau G σ n52 n26 n64 hbe]
  dsimp only [Phi_b, Phi_a, A_ex]
  field_simp [hal, hbe, hga]
  ring

/-! ### 4. Strict Negativity Corollary -/

/-- Under `0 < Φ_b`, `(2 / 3) * Φ_b < Φ_a`, and `0 < α, β, γ`, all four `P0` rows are `< 0`. -/
theorem p0_rows_neg (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 n26 n64 : Fin 3 → ℝ)
    (hal : 0 < alphaN n26 n64) (hbe : 0 < betaN n64 n52) (hga : 0 < gammaN n52 n26)
    (hphb : 0 < Phi_b G σ n52 n26 n64)
    (hpha : (2 / 3) * Phi_b G σ n52 n26 n64 < Phi_a G σ n52 n26 n64) :
    row_ex G σ n52 n26 n64 n52 y2 < 0 ∧
    row_ex G σ n52 n26 n64 n64 y6 < 0 ∧
    row_ex G σ n52 n26 n64 n26 y6 < 0 ∧
    row_ex G σ n52 n26 n64 n26 y2 < 0 := by
  rw [row_2_52 G σ n52 n26 n64 hal.ne' hbe.ne',
      row_6_64 G σ n52 n26 n64 hbe.ne' hga.ne',
      row_6_26 G σ n52 n26 n64 hal.ne' hbe.ne' hga.ne',
      row_2_26 G σ n52 n26 n64 hal.ne' hbe.ne' hga.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_neg_of_neg_of_pos (by linarith) hal
  · exact div_neg_of_neg_of_pos (by linarith) hga
  · exact div_neg_of_neg_of_pos (by linarith) hbe
  · exact div_neg_of_neg_of_pos (by linarith) hbe

/-! ### 5. Concrete Satisfiability Check (`thin1`-like rationals) -/

/-- Explicit rational `thin1`-like shape and non-diagonal `G` verifying `(1)`–`(4)` jointly. -/
example :
    let x3 : Fin 3 → ℝ := ![1003 / 1000, 16685 / 10000, 23570 / 10000]
    let x4 : Fin 3 → ℝ := ![1000 / 1000, 1154 / 10000, 21546 / 10000]
    let x5 : Fin 3 → ℝ := ![1002 / 1000, 6000 / 10000, 1000 / 10000]
    let G : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, -1/100, -1/100], ![-1/100, 1/20, -1/50], ![-1/100, -1/50, 1/20]]
    let σ : Fin 3 → ℝ := ![1, 0, 0]
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    x3 0 ≠ 0 ∧
    0 < alphaN n26 n64 ∧ 0 < betaN n64 n52 ∧ 0 < gammaN n52 n26 ∧
    0 < Phi_b G σ n52 n26 n64 ∧
    (2 / 3) * Phi_b G σ n52 n26 n64 < Phi_a G σ n52 n26 n64 ∧
    (row_ex G σ n52 n26 n64 n52 y2 < 0 ∧
     row_ex G σ n52 n26 n64 n64 y6 < 0 ∧
     row_ex G σ n52 n26 n64 n26 y6 < 0 ∧
     row_ex G σ n52 n26 n64 n26 y2 < 0) := by
  intro x3 x4 x5 G σ c n52 n26 n64
  have ha3 : x3 0 ≠ 0 := by norm_num [x3]
  have hal : 0 < alphaN n26 n64 := by
    norm_num [alphaN, n26, n64, cross3, c, x3, x4, y2, y6]
  have hbe : 0 < betaN n64 n52 := by
    norm_num [betaN, n64, n52, cross3, c, x3, x4, x5, y2, y6]
  have hga : 0 < gammaN n52 n26 := by
    norm_num [gammaN, n52, n26, cross3, c, x3, x5, y2, y6]
  have hphb : 0 < Phi_b G σ n52 n26 n64 := by
    norm_num [Phi_b, A_ex, alphaN, betaN, gammaN, n52, n26, n64, cross3, c, x3, x4, x5, y2, y6,
      G, σ, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hpha : (2 / 3) * Phi_b G σ n52 n26 n64 < Phi_a G σ n52 n26 n64 := by
    norm_num [Phi_b, Phi_a, A_ex, alphaN, betaN, gammaN, n52, n26, n64, cross3, c, x3, x4, x5,
      y2, y6, G, σ, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  exact ⟨ha3, hal, hbe, hga, hphb, hpha, p0_rows_neg G σ n52 n26 n64 hal hbe hga hphb hpha⟩

end Minimality.Corner23Exact

#print axioms Minimality.Corner23Exact.cramer_3d
#print axioms Minimality.Corner23Exact.phi_ex
#print axioms Minimality.Corner23Exact.pha_ex
#print axioms Minimality.Corner23Exact.row_2_52
#print axioms Minimality.Corner23Exact.row_6_64
#print axioms Minimality.Corner23Exact.row_6_26
#print axioms Minimality.Corner23Exact.row_2_26
#print axioms Minimality.Corner23Exact.p0_rows_neg
