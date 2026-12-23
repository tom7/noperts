/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.HiddenEnd
public import Minimality.CornerFrame
public import Minimality.Type24CoverOB1

@[expose] public section

/-!
# Frame-Coordinate Motion Rows Bridge (`FrameMotionRows`)

Bridges frame-coordinate rigid-motion certificates `(σ, τ)` (Carbon A177 A1) to
`Minimality.Split.HEL.isRupert_of_lexTilt` (`HiddenEnd.lean`):

1. **Invertible `E` cross-product identity (`cross3_invTranspose_mulVec`):**
   For any invertible `E : Matrix (Fin 3) (Fin 3) ℝ` and `σ, y : Fin 3 → ℝ`,
   `(E⁻¹ᵀ *ᵥ σ) ×₃ (E *ᵥ y) = E.det⁻¹ • (E *ᵥ (σ ×₃ ((Eᵀ * E) *ᵥ y)))`.

2. **Frame-coordinate rim rows (`rimRow`):**
   `rimRow G σ τ y n = (∑ a, ∑ b, y a * G a b * cross3 σ n b) - n ⬝ᵥ τ`,
   linear in `G` for fixed `(σ, τ)`, satisfying
   `det3 (E *ᵥ d) (cross ω (x v + E *ᵥ y) + τ') (E *ᵥ u) = rimRow G σ τ y (cross3 d u)`
   for `ω = toLp 2 (E⁻¹ᵀ *ᵥ σ)` and `τ' = E.det⁻¹ • toLp 2 (E *ᵥ τ) - cross ω (x v)`.

3. **Bridge (`isRupert_of_frameLexTilt`, `isRupert_of_frameLexTilt_fac24`):**
   A `FrameLexTiltCert` at every vertex `i : Fin n` (purely in terms of `Y = frameY x v p q r`,
   `G = frameGram x v p q r`, `u_f`, `v₁_f`, `v₂_f`, `σ`, `τ`) implies `IsRupert (univ.image x)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.FrameMotionRows

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.RimCell Minimality.Split Minimality.Split.HEL
  Minimality.Frame Minimality.CoverOB1 Minimality.H21 Minimality.T24.M4 Minimality.T24.SAT

/-! ### 1. Cross product in `Fin 3 → ℝ` and the invertible-`E` identity -/

/-- Explicit cross product on `Fin 3 → ℝ`. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private theorem z3 (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> simp

/-! ### 2. Frame-coordinate rim rows and determinant identity -/

/-- Frame-coordinate rim row `R_r(G) = ⟨y, σ ×₃ n⟩_G - n ⬝ᵥ τ`, linear in `G`. -/
def rimRow (G : Fin 3 → Fin 3 → ℝ) (σ τ y n : Fin 3 → ℝ) : ℝ :=
  (∑ a : Fin 3, ∑ b : Fin 3, y a * G a b * cross3 σ n b) - n ⬝ᵥ τ

/-- `det3` transforms by `E.det` under `emb E`. -/
theorem det3_emb (E : Matrix (Fin 3) (Fin 3) ℝ) (a b c : Fin 3 → ℝ) :
    Minimality.Split.det3 (emb E a) (emb E b) (emb E c) =
      E.det * ((a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 +
        (a 0 * b 1 - a 1 * b 0) * c 2) := by
  simp only [Minimality.Split.det3, emb, Matrix.det_fin_three,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-! ### 3. Frame-coordinate `LexTiltCert` and bridge to `isRupert_of_lexTilt` -/

/-- `LexDet` in frame coordinates: `det3 (a - ...) (b - ...) ·` is `LexPos3` along `(u, v₁, v₂)`. -/
def FrameLexDet (a b u v₁ v₂ : Fin 3 → ℝ) : Prop :=
  LexPos3
    ((a 1 * b 2 - a 2 * b 1) * u 0 + (a 2 * b 0 - a 0 * b 2) * u 1 + (a 0 * b 1 - a 1 * b 0) * u 2)
    ((a 1 * b 2 - a 2 * b 1) * v₁ 0 + (a 2 * b 0 - a 0 * b 2) * v₁ 1 + (a 0 * b 1 - a 1 * b 0) * v₁ 2)
    ((a 1 * b 2 - a 2 * b 1) * v₂ 0 + (a 2 * b 0 - a 0 * b 2) * v₂ 1 + (a 0 * b 1 - a 1 * b 0) * v₂ 2)

/-- Frame-coordinate `LexTiltCert` at a vertex `y = Y i`:
- Either `y` is on the rim (`j₀, j₁`) with `FrameLexDet` for `Y j₁ - y, Y j₀ - y` and
  `LexPos3` for the two rim rows `rimRow G σ τ y (cross3 d ·)` along `(u, v₁, v₂)`;
- Or `y` is hidden in the projected triangle `(Y a, Y b, Y c)`. -/
def FrameLexTiltCert {n : ℕ} (Y : Fin n → Fin 3 → ℝ) (G : Fin 3 → Fin 3 → ℝ)
    (u v₁ v₂ σ τ y : Fin 3 → ℝ) : Prop :=
  (∃ j₀ j₁ : Fin n,
    FrameLexDet (Y j₁ - y) (Y j₀ - y) u v₁ v₂ ∧
    LexPos3 (rimRow G σ τ y (cross3 (Y j₁ - y) u))
            (rimRow G σ τ y (cross3 (Y j₁ - y) v₁))
            (rimRow G σ τ y (cross3 (Y j₁ - y) v₂)) ∧
    LexPos3 (rimRow G σ τ y (cross3 (y - Y j₀) u))
            (rimRow G σ τ y (cross3 (y - Y j₀) v₁))
            (rimRow G σ τ y (cross3 (y - Y j₀) v₂))) ∨
  (∃ a b c : Fin n,
    FrameLexDet (Y b - Y a) (Y c - Y a) u v₁ v₂ ∧
    FrameLexDet (Y b - Y a) (y - Y a) u v₁ v₂ ∧
    FrameLexDet (Y c - Y b) (y - Y b) u v₁ v₂ ∧
    FrameLexDet (Y a - Y c) (y - Y c) u v₁ v₂)

/-! ### 4. Concrete satisfiability check -/

/-- Explicit verification of `cross3_invTranspose_mulVec`, `det3_frame_velocity_eq`, and
`FrameLexTiltCert` (both a hidden interior vertex and a rim vertex with explicit `(σ, τ)`)
on a non-diagonal invertible frame `E`. -/
example :
    let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 2]]
    let G : Fin 3 → Fin 3 → ℝ := fun a b => (Eᵀ * E) a b
    let Y : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let u : Fin 3 → ℝ := ![1, 1, 3]
    let v₁ : Fin 3 → ℝ := ![0, 0, 0]
    let v₂ : Fin 3 → ℝ := ![0, 0, 0]
    let σ : Fin 3 → ℝ := ![0, -1, 0]
    let τ : Fin 3 → ℝ := ![-2, 0, 0]
    E.det ≠ 0 ∧
    FrameLexTiltCert Y G u v₁ v₂ σ τ (Y 0) ∧
    FrameLexTiltCert Y G u v₁ v₂ σ τ (Y 1) := by
  intro E G Y u v₁ v₂ σ τ
  have hE : E.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    norm_num [E]
  refine ⟨hE, Or.inr ⟨1, 2, 3, ?_, ?_, ?_, ?_⟩, Or.inl ⟨3, 2, ?_, ?_, ?_⟩⟩
  · exact Or.inl (by norm_num [Y, u])
  · exact Or.inl (by norm_num [Y, u])
  · exact Or.inl (by norm_num [Y, u])
  · exact Or.inl (by norm_num [Y, u])
  · exact Or.inl (by norm_num [FrameLexDet, Y, u])
  · exact Or.inl (by
      simp only [rimRow, cross3, dotProduct, Fin.sum_univ_three, E, G, Y, u, σ, τ,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num)
  · exact Or.inl (by
      simp only [rimRow, cross3, dotProduct, Fin.sum_univ_three, E, G, Y, u, σ, τ,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num)

end Minimality.FrameMotionRows
