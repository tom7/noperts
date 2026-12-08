/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Exact Algebra of `Lemma S1-CORNER-23` (Carbon A182) (`Corner23`)

Mathlib-only formalization of the 5 exact polynomial/rational identities from Carbon A182
Part A.1–A.3 for 2D vectors `Fin 2 → ℝ`:

1. **Cramer & pairing identities (`cramer_normals`, `n64_dot_dq52`, `n52_dot_dq64`):**
   With `dq26 = ![-1, 1]`, `dq64 = ![1 + b4 - b3, c4 - c3 - 1]`, `dq52 = ![b3 - b5, c3 - c5]`,
   `n_e := ![dq_e 1, -dq_e 0]`, `α = (b3 - b4) + (c3 - c4)`, `γ = (b3 - b5) + (c3 - c5)`, and
   `β = (c3 - c4 + 1) * (b3 - b5) - (b3 - b4 - 1) * (c3 - c5)`:
   `α • n52 + β • n26 + γ • n64 = 0`, `n64 ⬝ᵥ dq52 = -β`, and `n52 ⬝ᵥ dq64 = β`.

2. **Exact `α Φ` factorization (`alpha_phi_factorization`):**
   For `R1 = -(b3 - b5) * h22 - (c3 - c5) * h23`, `R2b = h23 - h33`,
   `R3 = (b3 - b4 - 1) * h23 + (c3 - c4 + 1) * h33`, and
   `Φ = -(b3 - b5) * h22 + ((b3 - b5) - (c3 - c5)) * h23 + (c3 - c5) * h33`:
   `α * R1 + β * R2b + γ * R3 = α * Φ`.

3. **Explicit `t0` solution (`n52_t0_sub_R1`, `n64_t0_sub_R3`, `n26_t0_sub_R2b`):**
   With `β ≠ 0`, `γ ≠ 0`, `r1 = R1 - Φ / 3`, `r3 = R3 - (α / (3 * γ)) * Φ`, and
   `t0 = β⁻¹ • (r1 • dq64 - r3 • dq52)`:
   `n52 ⬝ᵥ t0 - R1 = -Φ / 3`, `n64 ⬝ᵥ t0 - R3 = -(α / (3 * γ)) * Φ`, and
   `n26 ⬝ᵥ t0 - R2b = -(α / (3 * β)) * Φ`.

4. **Strict negativity corollary (`corner23_t0_neg`, `corner23_t0_neg_R2a`):**
   Under `α > 0`, `β > 0`, `γ > 0`, `Φ > 0`, all three residuals are `< 0`, and whenever
   `R2b ≤ R2a` (e.g. `h23 - h33 ≤ h22 - h23`, in particular when `h22 - h23 > 0` and
   `h23 ≤ 0 < h33`), `n26 ⬝ᵥ t0 - (h22 - h23) < 0`.

5. **Canonical `t1can` identity (`n64_t1can`, `n52_t1can`):**
   With `t1can = dq52 - dq64`, `n64 ⬝ᵥ t1can = -β` and `n52 ⬝ᵥ t1can = -β`.

6. **Satisfiability (`example`):**
   Verified at rational values near `thin1` (`b3 - b4 = 15531/10000`, `c3 - c4 = 2024/10000`)
   with `α, β, γ, Φ > 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.Corner23

/-- Edge vector `dq26 = (-1, 1)`. -/
def dq26 : Fin 2 → ℝ := ![-1, 1]

/-- Edge vector `dq64 = (1 + b4 - b3, c4 - c3 - 1)`. -/
def dq64 (b3 b4 c3 c4 : ℝ) : Fin 2 → ℝ := ![1 + b4 - b3, c4 - c3 - 1]

/-- Edge vector `dq52 = (b3 - b5, c3 - c5)`. -/
def dq52 (b3 b5 c3 c5 : ℝ) : Fin 2 → ℝ := ![b3 - b5, c3 - c5]

/-- Rotated outward/screen normal `n_e := (dq_e 1, -dq_e 0)`. -/
def rotNormal (dq : Fin 2 → ℝ) : Fin 2 → ℝ := ![dq 1, -dq 0]

def n26 : Fin 2 → ℝ := rotNormal dq26
def n64 (b3 b4 c3 c4 : ℝ) : Fin 2 → ℝ := rotNormal (dq64 b3 b4 c3 c4)
def n52 (b3 b5 c3 c5 : ℝ) : Fin 2 → ℝ := rotNormal (dq52 b3 b5 c3 c5)

def alpha (b3 b4 c3 c4 : ℝ) : ℝ := (b3 - b4) + (c3 - c4)
def gamma (b3 b5 c3 c5 : ℝ) : ℝ := (b3 - b5) + (c3 - c5)
def beta (b3 b4 b5 c3 c4 c5 : ℝ) : ℝ :=
  (c3 - c4 + 1) * (b3 - b5) - (b3 - b4 - 1) * (c3 - c5)

/-! ### 1. Cramer & Pairing Identities -/

/-- **Cramer identity:** `α • n52 + β • n26 + γ • n64 = 0`. -/
theorem cramer_normals (b3 b4 b5 c3 c4 c5 : ℝ) :
    alpha b3 b4 c3 c4 • n52 b3 b5 c3 c5 +
      beta b3 b4 b5 c3 c4 c5 • n26 +
      gamma b3 b5 c3 c5 • n64 b3 b4 c3 c4 = 0 := by
  have z2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c => by fin_cases c <;> simp
  ext i
  rcases z2 i with rfl | rfl <;>
    simp only [alpha, beta, gamma, n52, n26, n64, rotNormal, dq52, dq26, dq64,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ring

theorem n64_dot_dq52 (b3 b4 b5 c3 c4 c5 : ℝ) :
    n64 b3 b4 c3 c4 ⬝ᵥ dq52 b3 b5 c3 c5 = -beta b3 b4 b5 c3 c4 c5 := by
  simp only [n64, rotNormal, dq64, dq52, beta, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem n52_dot_dq64 (b3 b4 b5 c3 c4 c5 : ℝ) :
    n52 b3 b5 c3 c5 ⬝ᵥ dq64 b3 b4 c3 c4 = beta b3 b4 b5 c3 c4 c5 := by
  simp only [n52, rotNormal, dq52, dq64, beta, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem n64_dot_dq64 (b3 b4 c3 c4 : ℝ) :
    n64 b3 b4 c3 c4 ⬝ᵥ dq64 b3 b4 c3 c4 = 0 := by
  simp only [n64, rotNormal, dq64, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem n52_dot_dq52 (b3 b5 c3 c5 : ℝ) :
    n52 b3 b5 c3 c5 ⬝ᵥ dq52 b3 b5 c3 c5 = 0 := by
  simp only [n52, rotNormal, dq52, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### 2. Exact `α Φ` Factorization -/

def R1 (b3 b5 c3 c5 h22 h23 : ℝ) : ℝ := -(b3 - b5) * h22 - (c3 - c5) * h23
def R2b (h23 h33 : ℝ) : ℝ := h23 - h33
def R2a (h22 h23 : ℝ) : ℝ := h22 - h23
def R3 (b3 b4 c3 c4 h23 h33 : ℝ) : ℝ := (b3 - b4 - 1) * h23 + (c3 - c4 + 1) * h33
def Phi (b3 b5 c3 c5 h22 h23 h33 : ℝ) : ℝ :=
  -(b3 - b5) * h22 + ((b3 - b5) - (c3 - c5)) * h23 + (c3 - c5) * h33

/-- **Exact factorization:** `α * R1 + β * R2b + γ * R3 = α * Φ`. -/
theorem alpha_phi_factorization (b3 b4 b5 c3 c4 c5 h22 h23 h33 : ℝ) :
    alpha b3 b4 c3 c4 * R1 b3 b5 c3 c5 h22 h23 +
      beta b3 b4 b5 c3 c4 c5 * R2b h23 h33 +
      gamma b3 b5 c3 c5 * R3 b3 b4 c3 c4 h23 h33 =
      alpha b3 b4 c3 c4 * Phi b3 b5 c3 c5 h22 h23 h33 := by
  simp only [alpha, beta, gamma, R1, R2b, R3, Phi]
  ring

/-! ### 3. Explicit `t0` Solution -/

noncomputable def t0 (b3 b4 b5 c3 c4 c5 h22 h23 h33 : ℝ) : Fin 2 → ℝ :=
  let al := alpha b3 b4 c3 c4
  let ga := gamma b3 b5 c3 c5
  let be := beta b3 b4 b5 c3 c4 c5
  let ph := Phi b3 b5 c3 c5 h22 h23 h33
  let r1 := R1 b3 b5 c3 c5 h22 h23 - ph / 3
  let r3 := R3 b3 b4 c3 c4 h23 h33 - (al / (3 * ga)) * ph
  be⁻¹ • (r1 • dq64 b3 b4 c3 c4 - r3 • dq52 b3 b5 c3 c5)

theorem n52_t0_sub_R1 {b3 b4 b5 c3 c4 c5 h22 h23 h33 : ℝ}
    (hbe : beta b3 b4 b5 c3 c4 c5 ≠ 0) :
    n52 b3 b5 c3 c5 ⬝ᵥ t0 b3 b4 b5 c3 c4 c5 h22 h23 h33 - R1 b3 b5 c3 c5 h22 h23 =
      -Phi b3 b5 c3 c5 h22 h23 h33 / 3 := by
  dsimp only [t0]
  rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    n52_dot_dq64, n52_dot_dq52]
  simp only [smul_eq_mul, mul_zero, sub_zero]
  rw [mul_comm _ (beta b3 b4 b5 c3 c4 c5), ← mul_assoc, inv_mul_cancel₀ hbe, one_mul]
  ring

theorem n64_t0_sub_R3 {b3 b4 b5 c3 c4 c5 h22 h23 h33 : ℝ}
    (hbe : beta b3 b4 b5 c3 c4 c5 ≠ 0) (hga : gamma b3 b5 c3 c5 ≠ 0) :
    n64 b3 b4 c3 c4 ⬝ᵥ t0 b3 b4 b5 c3 c4 c5 h22 h23 h33 - R3 b3 b4 c3 c4 h23 h33 =
      -(alpha b3 b4 c3 c4 / (3 * gamma b3 b5 c3 c5)) * Phi b3 b5 c3 c5 h22 h23 h33 := by
  simp only [t0, n64, rotNormal, dq52, dq64, dotProduct, Fin.sum_univ_two,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    beta, gamma, alpha] at hbe hga ⊢
  field_simp [hbe, hga]
  ring

theorem n26_t0_sub_R2b {b3 b4 b5 c3 c4 c5 h22 h23 h33 : ℝ}
    (hbe : beta b3 b4 b5 c3 c4 c5 ≠ 0) (hga : gamma b3 b5 c3 c5 ≠ 0) :
    n26 ⬝ᵥ t0 b3 b4 b5 c3 c4 c5 h22 h23 h33 - R2b h23 h33 =
      -(alpha b3 b4 c3 c4 / (3 * beta b3 b4 b5 c3 c4 c5)) * Phi b3 b5 c3 c5 h22 h23 h33 := by
  simp only [t0, n26, rotNormal, dq26, dq52, dq64, dotProduct, Fin.sum_univ_two,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    beta, gamma, alpha, R1, R2b, R3, Phi] at hbe hga ⊢
  field_simp [hbe, hga]
  ring

/-! ### 4. Strict Negativity Corollary -/

/-- Under `α, β, γ, Φ > 0`, all three `t0` residuals (`R1`, `R3`, `R2b`) are strictly negative. -/
theorem corner23_t0_neg {b3 b4 b5 c3 c4 c5 h22 h23 h33 : ℝ}
    (hal : 0 < alpha b3 b4 c3 c4)
    (hbe : 0 < beta b3 b4 b5 c3 c4 c5)
    (hga : 0 < gamma b3 b5 c3 c5)
    (hph : 0 < Phi b3 b5 c3 c5 h22 h23 h33) :
    let v := t0 b3 b4 b5 c3 c4 c5 h22 h23 h33
    n52 b3 b5 c3 c5 ⬝ᵥ v - R1 b3 b5 c3 c5 h22 h23 < 0 ∧
    n64 b3 b4 c3 c4 ⬝ᵥ v - R3 b3 b4 c3 c4 h23 h33 < 0 ∧
    n26 ⬝ᵥ v - R2b h23 h33 < 0 := by
  intro v
  rw [n52_t0_sub_R1 hbe.ne', n64_t0_sub_R3 hbe.ne' hga.ne', n26_t0_sub_R2b hbe.ne' hga.ne']
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hal (by positivity))) hph
  · exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hal (by positivity))) hph

/-- Moreover, whenever `R2b ≤ R2a` (`h23 - h33 ≤ h22 - h23`, e.g. when `h22 - h23 > 0` and
`h23 ≤ 0 < h33`, or whenever `H` is PSD on `(1, -1)`), `n26 ⬝ᵥ t0 - R2a < 0` also holds. -/
theorem corner23_t0_neg_R2a {b3 b4 b5 c3 c4 c5 h22 h23 h33 : ℝ}
    (hal : 0 < alpha b3 b4 c3 c4)
    (hbe : 0 < beta b3 b4 b5 c3 c4 c5)
    (hga : 0 < gamma b3 b5 c3 c5)
    (hph : 0 < Phi b3 b5 c3 c5 h22 h23 h33)
    (hR2 : R2b h23 h33 ≤ R2a h22 h23) :
    n26 ⬝ᵥ t0 b3 b4 b5 c3 c4 c5 h22 h23 h33 - R2a h22 h23 < 0 := by
  have h2b := (corner23_t0_neg hal hbe hga hph).2.2
  linarith

/-! ### 5. Canonical `t1can` Identity -/

def t1can (b3 b4 b5 c3 c4 c5 : ℝ) : Fin 2 → ℝ :=
  dq52 b3 b5 c3 c5 - dq64 b3 b4 c3 c4

theorem n64_t1can (b3 b4 b5 c3 c4 c5 : ℝ) :
    n64 b3 b4 c3 c4 ⬝ᵥ t1can b3 b4 b5 c3 c4 c5 = -beta b3 b4 b5 c3 c4 c5 := by
  simp only [t1can, n64, rotNormal, dq64, dq52, beta, dotProduct, Fin.sum_univ_two,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem n52_t1can (b3 b4 b5 c3 c4 c5 : ℝ) :
    n52 b3 b5 c3 c5 ⬝ᵥ t1can b3 b4 b5 c3 c4 c5 = -beta b3 b4 b5 c3 c4 c5 := by
  simp only [t1can, n52, rotNormal, dq52, dq64, beta, dotProduct, Fin.sum_univ_two,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### 6. Concrete Satisfiability Check (`thin1`-like rationals) -/

/-- Satisfiability at rational values near `thin1` (`b3 - b4 = 15531/10000`,
`c3 - c4 = 2024/10000`, `b5 = 3/5, c5 = 1/10`, `h22 = 1, h23 = -1, h33 = 1`) with
`α, β, γ, Φ > 0` and `R2b ≤ R2a`. -/
example :
    let b3 : ℝ := 16685 / 10000
    let b4 : ℝ := 1154 / 10000
    let c3 : ℝ := 23570 / 10000
    let c4 : ℝ := 21546 / 10000
    let b5 : ℝ := 3 / 5
    let c5 : ℝ := 1 / 10
    let h22 : ℝ := 1
    let h23 : ℝ := -1
    let h33 : ℝ := 1
    (b3 - b4 = 15531 / 10000 ∧ c3 - c4 = 2024 / 10000) ∧
    0 < alpha b3 b4 c3 c4 ∧
    0 < beta b3 b4 b5 c3 c4 c5 ∧
    0 < gamma b3 b5 c3 c5 ∧
    0 < Phi b3 b5 c3 c5 h22 h23 h33 ∧
    R2b h23 h33 ≤ R2a h22 h23 ∧
    (n52 b3 b5 c3 c5 ⬝ᵥ t0 b3 b4 b5 c3 c4 c5 h22 h23 h33 - R1 b3 b5 c3 c5 h22 h23 < 0 ∧
     n64 b3 b4 c3 c4 ⬝ᵥ t0 b3 b4 b5 c3 c4 c5 h22 h23 h33 - R3 b3 b4 c3 c4 h23 h33 < 0 ∧
     n26 ⬝ᵥ t0 b3 b4 b5 c3 c4 c5 h22 h23 h33 - R2b h23 h33 < 0 ∧
     n26 ⬝ᵥ t0 b3 b4 b5 c3 c4 c5 h22 h23 h33 - R2a h22 h23 < 0) := by
  intro b3 b4 c3 c4 b5 c5 h22 h23 h33
  have hal : 0 < alpha b3 b4 c3 c4 := by norm_num [alpha, b3, b4, c3, c4]
  have hbe : 0 < beta b3 b4 b5 c3 c4 c5 := by norm_num [beta, b3, b4, b5, c3, c4, c5]
  have hga : 0 < gamma b3 b5 c3 c5 := by norm_num [gamma, b3, b5, c3, c5]
  have hph : 0 < Phi b3 b5 c3 c5 h22 h23 h33 := by norm_num [Phi, b3, b5, c3, c5, h22, h23, h33]
  have hR2 : R2b h23 h33 ≤ R2a h22 h23 := by norm_num [R2b, R2a, h22, h23, h33]
  have hneg := corner23_t0_neg hal hbe hga hph
  exact ⟨by norm_num [b3, b4, c3, c4], hal, hbe, hga, hph, hR2,
    hneg.1, hneg.2.1, hneg.2.2, corner23_t0_neg_R2a hal hbe hga hph hR2⟩

end Minimality.Corner23

#print axioms Minimality.Corner23.cramer_normals
#print axioms Minimality.Corner23.alpha_phi_factorization
#print axioms Minimality.Corner23.n52_t0_sub_R1
#print axioms Minimality.Corner23.n64_t0_sub_R3
#print axioms Minimality.Corner23.n26_t0_sub_R2b
#print axioms Minimality.Corner23.corner23_t0_neg
#print axioms Minimality.Corner23.corner23_t0_neg_R2a
#print axioms Minimality.Corner23.n64_t1can
#print axioms Minimality.Corner23.n52_t1can
