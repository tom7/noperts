module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Rify

/-!
# Certificates for rigidity to first order at every view

The points have integer coordinates. Views are the points `u = (x, y, z)`, `z > 0`, of a cone over a
triangle with integer corners, and screen directions are `c × u` with `c = (a, b, 0)`. The first-order
motion `p ↦ ω × p + τ` moves the vertex `v` in the direction `c × u` by

  `d a ω₀ + d b ω₁ + a σ₀ + b σ₁ - (a v₀ + b v₁) β`,  `d = ⟨u, v⟩`, `σ = u × τ`, `β = ⟨u, ω⟩`,

a linear form in the five unknowns `ω₀, ω₁, σ₀, σ₁, β`. If six such forms have a linear relation with
positive coefficients and five of them are independent, then they are all `≤ 0` only for
`ω₀ = ω₁ = β = 0`, that is, for `ω = 0`. The coefficients are the `5 × 5` minors. As functions of `u` they are quadratic
forms, so they are positive on the whole triangle as soon as their six polar coefficients at the corners
are. All tests are linear or quadratic in `u`, and no test involves the first-order margin.

This file proves that a certificate is sound. The test for the kernel is in `MinimalityExtra.ViewCover`.
-/

@[expose] public section

namespace MinimalityExtra.ViewCover

/-! ### Six forms with a positive relation -/

def MR {R : Type*} [CommRing R] (a b a' b' : R) : R := a * b' - a' * b
def TR {R : Type*} [CommRing R] (a b w a' b' w' a'' b'' w'' : R) : R :=
  w * MR a' b' a'' b'' - w' * MR a b a'' b'' + w'' * MR a b a' b'
/-- Twice the determinant of the `5 × 5` matrix with rows `(d a, d b, a, b, w)`, polarized in `d`. -/
def FR {R : Type*} [CommRing R] (a0 b0 w0 d0 e0 a1 b1 w1 d1 e1 a2 b2 w2 d2 e2 a3 b3 w3 d3 e3 a4 b4 w4 d4 e4 : R) : R :=
  (d0 * e1 + d1 * e0) * (MR a0 b0 a1 b1 * TR a2 b2 w2 a3 b3 w3 a4 b4 w4)
    - (d0 * e2 + d2 * e0) * (MR a0 b0 a2 b2 * TR a1 b1 w1 a3 b3 w3 a4 b4 w4)
    + (d0 * e3 + d3 * e0) * (MR a0 b0 a3 b3 * TR a1 b1 w1 a2 b2 w2 a4 b4 w4)
    - (d0 * e4 + d4 * e0) * (MR a0 b0 a4 b4 * TR a1 b1 w1 a2 b2 w2 a3 b3 w3)
    + (d1 * e2 + d2 * e1) * (MR a1 b1 a2 b2 * TR a0 b0 w0 a3 b3 w3 a4 b4 w4)
    - (d1 * e3 + d3 * e1) * (MR a1 b1 a3 b3 * TR a0 b0 w0 a2 b2 w2 a4 b4 w4)
    + (d1 * e4 + d4 * e1) * (MR a1 b1 a4 b4 * TR a0 b0 w0 a2 b2 w2 a3 b3 w3)
    + (d2 * e3 + d3 * e2) * (MR a2 b2 a3 b3 * TR a0 b0 w0 a1 b1 w1 a4 b4 w4)
    - (d2 * e4 + d4 * e2) * (MR a2 b2 a4 b4 * TR a0 b0 w0 a1 b1 w1 a3 b3 w3)
    + (d3 * e4 + d4 * e3) * (MR a3 b3 a4 b4 * TR a0 b0 w0 a1 b1 w1 a2 b2 w2)

theorem cast_FR (a0 b0 w0 d0 e0 a1 b1 w1 d1 e1 a2 b2 w2 d2 e2 a3 b3 w3 d3 e3 a4 b4 w4 d4 e4 : ℤ) :
    ((FR a0 b0 w0 d0 e0 a1 b1 w1 d1 e1 a2 b2 w2 d2 e2 a3 b3 w3 d3 e3 a4 b4 w4 d4 e4 : ℤ) : ℝ) = FR (a0 : ℝ) (b0 : ℝ) (w0 : ℝ) (d0 : ℝ) (e0 : ℝ) (a1 : ℝ) (b1 : ℝ) (w1 : ℝ) (d1 : ℝ) (e1 : ℝ) (a2 : ℝ) (b2 : ℝ) (w2 : ℝ) (d2 : ℝ) (e2 : ℝ) (a3 : ℝ) (b3 : ℝ) (w3 : ℝ) (d3 : ℝ) (e3 : ℝ) (a4 : ℝ) (b4 : ℝ) (w4 : ℝ) (d4 : ℝ) (e4 : ℝ) := by
  simp only [FR, MR, TR]
  push_cast
  rfl

/-- The determinant of the `5 × 5` matrix with rows `(d a, d b, a, b, w)`. -/
def FD {R : Type*} [CommRing R] (a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 : R) : R :=
  (d0 * d1) * (MR a0 b0 a1 b1 * TR a2 b2 w2 a3 b3 w3 a4 b4 w4) + -1 * (d0 * d2) * (MR a0 b0 a2 b2 * TR a1 b1 w1 a3 b3 w3 a4 b4 w4) + (d0 * d3) * (MR a0 b0 a3 b3 * TR a1 b1 w1 a2 b2 w2 a4 b4 w4) + -1 * (d0 * d4) * (MR a0 b0 a4 b4 * TR a1 b1 w1 a2 b2 w2 a3 b3 w3) + (d1 * d2) * (MR a1 b1 a2 b2 * TR a0 b0 w0 a3 b3 w3 a4 b4 w4) + -1 * (d1 * d3) * (MR a1 b1 a3 b3 * TR a0 b0 w0 a2 b2 w2 a4 b4 w4) + (d1 * d4) * (MR a1 b1 a4 b4 * TR a0 b0 w0 a2 b2 w2 a3 b3 w3) + (d2 * d3) * (MR a2 b2 a3 b3 * TR a0 b0 w0 a1 b1 w1 a4 b4 w4) + -1 * (d2 * d4) * (MR a2 b2 a4 b4 * TR a0 b0 w0 a1 b1 w1 a3 b3 w3) + (d3 * d4) * (MR a3 b3 a4 b4 * TR a0 b0 w0 a1 b1 w1 a2 b2 w2)

theorem FR_diag {R : Type*} [CommRing R] (a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 : R) :
    FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 = 2 * FD a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 := by
  simp only [FR, FD]
  ring

theorem FR_comb (t0 t1 t2 a0 b0 w0 d0 e0 f0 a1 b1 w1 d1 e1 f1 a2 b2 w2 d2 e2 f2 a3 b3 w3 d3 e3 f3 a4 b4 w4 d4 e4 f4 : ℝ) :
    FR a0 b0 w0 (t0 * d0 + t1 * e0 + t2 * f0) (t0 * d0 + t1 * e0 + t2 * f0) a1 b1 w1 (t0 * d1 + t1 * e1 + t2 * f1) (t0 * d1 + t1 * e1 + t2 * f1) a2 b2 w2 (t0 * d2 + t1 * e2 + t2 * f2) (t0 * d2 + t1 * e2 + t2 * f2) a3 b3 w3 (t0 * d3 + t1 * e3 + t2 * f3) (t0 * d3 + t1 * e3 + t2 * f3) a4 b4 w4 (t0 * d4 + t1 * e4 + t2 * f4) (t0 * d4 + t1 * e4 + t2 * f4) =
      t0 * t0 * FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 + t1 * t1 * FR a0 b0 w0 e0 e0 a1 b1 w1 e1 e1 a2 b2 w2 e2 e2 a3 b3 w3 e3 e3 a4 b4 w4 e4 e4 + t2 * t2 * FR a0 b0 w0 f0 f0 a1 b1 w1 f1 f1 a2 b2 w2 f2 f2 a3 b3 w3 f3 f3 a4 b4 w4 f4 f4 +
      2 * (t0 * t1) * FR a0 b0 w0 d0 e0 a1 b1 w1 d1 e1 a2 b2 w2 d2 e2 a3 b3 w3 d3 e3 a4 b4 w4 d4 e4 + 2 * (t0 * t2) * FR a0 b0 w0 d0 f0 a1 b1 w1 d1 f1 a2 b2 w2 d2 f2 a3 b3 w3 d3 f3 a4 b4 w4 d4 f4 + 2 * (t1 * t2) * FR a0 b0 w0 e0 f0 a1 b1 w1 e1 f1 a2 b2 w2 e2 f2 a3 b3 w3 e3 f3 a4 b4 w4 e4 f4 := by
  simp only [FR]
  ring

theorem comb_pos {t0 t1 t2 A B C D E F : ℝ} (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2)
    (ht : 0 < t0 + t1 + t2) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hE : 0 < E) (hF : 0 < F) :
    0 < t0 * t0 * A + t1 * t1 * B + t2 * t2 * C + 2 * (t0 * t1) * D + 2 * (t0 * t2) * E + 2 * (t1 * t2) * F := by
  have h01 := mul_nonneg (mul_nonneg h0 h1) hD.le
  have h02 := mul_nonneg (mul_nonneg h0 h2) hE.le
  have h12 := mul_nonneg (mul_nonneg h1 h2) hF.le
  have a0 := mul_nonneg (mul_self_nonneg t0) hA.le
  have a1 := mul_nonneg (mul_self_nonneg t1) hB.le
  have a2 := mul_nonneg (mul_self_nonneg t2) hC.le
  rcases h0.lt_or_eq with h | h
  · have := mul_pos (mul_pos h h) hA
    linarith only [h01, h02, h12, a1, a2, this]
  rcases h1.lt_or_eq with h' | h'
  · have := mul_pos (mul_pos h' h') hB
    linarith
  · have h2' : 0 < t2 := by linarith
    have := mul_pos (mul_pos h2' h2') hC
    linarith

theorem rel_a (a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 a5 b5 w5 d5 : ℝ) :
    (FR a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * a0 + (-1) * (FR a0 b0 w0 d0 d0 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * a1 + (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * a2 + (-1) * (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * a3 + (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a5 b5 w5 d5 d5) * a4 + (-1) * (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4) * a5 = 0 := by
  simp only [FR_diag, FD, TR, MR]
  ring

theorem rel_b (a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 a5 b5 w5 d5 : ℝ) :
    (FR a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * b0 + (-1) * (FR a0 b0 w0 d0 d0 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * b1 + (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * b2 + (-1) * (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * b3 + (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a5 b5 w5 d5 d5) * b4 + (-1) * (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4) * b5 = 0 := by
  simp only [FR_diag, FD, TR, MR]
  ring

theorem rel_w (a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 a5 b5 w5 d5 : ℝ) :
    (FR a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * w0 + (-1) * (FR a0 b0 w0 d0 d0 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * w1 + (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * w2 + (-1) * (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * w3 + (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a5 b5 w5 d5 d5) * w4 + (-1) * (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4) * w5 = 0 := by
  simp only [FR_diag, FD, TR, MR]
  ring

theorem rel_da (a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 a5 b5 w5 d5 : ℝ) :
    (FR a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * (d0 * a0) + (-1) * (FR a0 b0 w0 d0 d0 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * (d1 * a1) + (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * (d2 * a2) + (-1) * (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * (d3 * a3) + (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a5 b5 w5 d5 d5) * (d4 * a4) + (-1) * (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4) * (d5 * a5) = 0 := by
  simp only [FR_diag, FD, TR, MR]
  ring

theorem rel_db (a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 a5 b5 w5 d5 : ℝ) :
    (FR a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * (d0 * b0) + (-1) * (FR a0 b0 w0 d0 d0 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * (d1 * b1) + (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * (d2 * b2) + (-1) * (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5) * (d3 * b3) + (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a5 b5 w5 d5 d5) * (d4 * b4) + (-1) * (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4) * (d5 * b5) = 0 := by
  simp only [FR_diag, FD, TR, MR]
  ring

theorem det_eq (a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 : ℝ) :
    2 * Matrix.det !![d0 * a0, d0 * b0, a0, b0, w0; d1 * a1, d1 * b1, a1, b1, w1; d2 * a2, d2 * b2, a2, b2, w2; d3 * a3, d3 * b3, a3, b3, w3; d4 * a4, d4 * b4, a4, b4, w4] =
      FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, FR_diag, FD, TR, MR]
  ring

theorem eq_zero_of_rows {a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 X0 X1 X2 X3 X4 : ℝ}
    (hF : FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 ≠ 0)
    (h0 : d0 * a0 * X0 + d0 * b0 * X1 + a0 * X2 + b0 * X3 + w0 * X4 = 0) (h1 : d1 * a1 * X0 + d1 * b1 * X1 + a1 * X2 + b1 * X3 + w1 * X4 = 0) (h2 : d2 * a2 * X0 + d2 * b2 * X1 + a2 * X2 + b2 * X3 + w2 * X4 = 0) (h3 : d3 * a3 * X0 + d3 * b3 * X1 + a3 * X2 + b3 * X3 + w3 * X4 = 0) (h4 : d4 * a4 * X0 + d4 * b4 * X1 + a4 * X2 + b4 * X3 + w4 * X4 = 0) :
    X0 = 0 ∧ X1 = 0 ∧ X4 = 0 := by
  rw [← det_eq] at hF
  have h := Matrix.eq_zero_of_mulVec_eq_zero (v := ![X0, X1, X2, X3, X4]) (right_ne_zero_of_mul hF) (by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> linarith)
  exact ⟨congrFun h 0, congrFun h 1, congrFun h 4⟩

/-- Six forms with a positive relation. -/
theorem eq_zero_of_six {a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 a5 b5 w5 d5 X0 X1 X2 X3 X4 : ℝ}
    (p0 : 0 < (FR a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5)) (p1 : 0 < -(FR a0 b0 w0 d0 d0 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5)) (p2 : 0 < (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5)) (p3 : 0 < -(FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5)) (p4 : 0 < (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a5 b5 w5 d5 d5)) (p5 : 0 < -(FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4))
    (h0 : d0 * a0 * X0 + d0 * b0 * X1 + a0 * X2 + b0 * X3 + w0 * X4 ≤ 0) (h1 : d1 * a1 * X0 + d1 * b1 * X1 + a1 * X2 + b1 * X3 + w1 * X4 ≤ 0) (h2 : d2 * a2 * X0 + d2 * b2 * X1 + a2 * X2 + b2 * X3 + w2 * X4 ≤ 0) (h3 : d3 * a3 * X0 + d3 * b3 * X1 + a3 * X2 + b3 * X3 + w3 * X4 ≤ 0) (h4 : d4 * a4 * X0 + d4 * b4 * X1 + a4 * X2 + b4 * X3 + w4 * X4 ≤ 0) (h5 : d5 * a5 * X0 + d5 * b5 * X1 + a5 * X2 + b5 * X3 + w5 * X4 ≤ 0) :
    X0 = 0 ∧ X1 = 0 ∧ X4 = 0 := by
  have ra := rel_a a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 a5 b5 w5 d5
  have rb := rel_b a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 a5 b5 w5 d5
  have rw' := rel_w a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 a5 b5 w5 d5
  have rda := rel_da a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 a5 b5 w5 d5
  have rdb := rel_db a0 b0 w0 d0 a1 b1 w1 d1 a2 b2 w2 d2 a3 b3 w3 d3 a4 b4 w4 d4 a5 b5 w5 d5
  generalize hL0 : FR a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5 = L0 at *
  generalize hL1 : FR a0 b0 w0 d0 d0 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5 = L1 at *
  generalize hL2 : FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5 = L2 at *
  generalize hL3 : FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5 = L3 at *
  generalize hL4 : FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a5 b5 w5 d5 d5 = L4 at *
  generalize hL5 : FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 = L5 at *
  have q0 := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr p0.le) h0
  have q1 := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr p1.le) h1
  have q2 := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr p2.le) h2
  have q3 := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr p3.le) h3
  have q4 := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr p4.le) h4
  have q5 := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr p5.le) h5
  have hs : (L0) * (d0 * a0 * X0 + d0 * b0 * X1 + a0 * X2 + b0 * X3 + w0 * X4) + (-L1) * (d1 * a1 * X0 + d1 * b1 * X1 + a1 * X2 + b1 * X3 + w1 * X4) + (L2) * (d2 * a2 * X0 + d2 * b2 * X1 + a2 * X2 + b2 * X3 + w2 * X4) + (-L3) * (d3 * a3 * X0 + d3 * b3 * X1 + a3 * X2 + b3 * X3 + w3 * X4) + (L4) * (d4 * a4 * X0 + d4 * b4 * X1 + a4 * X2 + b4 * X3 + w4 * X4) + (-L5) * (d5 * a5 * X0 + d5 * b5 * X1 + a5 * X2 + b5 * X3 + w5 * X4) = 0 := by
    linear_combination X0 * rda + X1 * rdb + X2 * ra + X3 * rb + X4 * rw'
  have z1 : d1 * a1 * X0 + d1 * b1 * X1 + a1 * X2 + b1 * X3 + w1 * X4 = 0 := by
    refine (mul_eq_zero.mp (?_ : (-L1) * _ = 0)).resolve_left p1.ne'
    linarith only [q0, q1, q2, q3, q4, q5, hs]
  have z2 : d2 * a2 * X0 + d2 * b2 * X1 + a2 * X2 + b2 * X3 + w2 * X4 = 0 := by
    refine (mul_eq_zero.mp (?_ : (L2) * _ = 0)).resolve_left p2.ne'
    linarith only [q0, q1, q2, q3, q4, q5, hs]
  have z3 : d3 * a3 * X0 + d3 * b3 * X1 + a3 * X2 + b3 * X3 + w3 * X4 = 0 := by
    refine (mul_eq_zero.mp (?_ : (-L3) * _ = 0)).resolve_left p3.ne'
    linarith only [q0, q1, q2, q3, q4, q5, hs]
  have z4 : d4 * a4 * X0 + d4 * b4 * X1 + a4 * X2 + b4 * X3 + w4 * X4 = 0 := by
    refine (mul_eq_zero.mp (?_ : (L4) * _ = 0)).resolve_left p4.ne'
    linarith only [q0, q1, q2, q3, q4, q5, hs]
  have z5 : d5 * a5 * X0 + d5 * b5 * X1 + a5 * X2 + b5 * X3 + w5 * X4 = 0 := by
    refine (mul_eq_zero.mp (?_ : (-L5) * _ = 0)).resolve_left p5.ne'
    linarith only [q0, q1, q2, q3, q4, q5, hs]
  exact eq_zero_of_rows (by rw [hL0]; exact p0.ne') z1 z2 z3 z4 z5

/-- The six minors are positive, up to the alternating sign, at all six polar pairs of corners. -/
def six (a0 b0 w0 d0 e0 f0 a1 b1 w1 d1 e1 f1 a2 b2 w2 d2 e2 f2 a3 b3 w3 d3 e3 f3 a4 b4 w4 d4 e4 f4 a5 b5 w5 d5 e5 f5 : ℤ) : Prop :=
  (0 < FR a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5 ∧ 0 < FR a1 b1 w1 e1 e1 a2 b2 w2 e2 e2 a3 b3 w3 e3 e3 a4 b4 w4 e4 e4 a5 b5 w5 e5 e5 ∧ 0 < FR a1 b1 w1 f1 f1 a2 b2 w2 f2 f2 a3 b3 w3 f3 f3 a4 b4 w4 f4 f4 a5 b5 w5 f5 f5 ∧ 0 < FR a1 b1 w1 d1 e1 a2 b2 w2 d2 e2 a3 b3 w3 d3 e3 a4 b4 w4 d4 e4 a5 b5 w5 d5 e5 ∧ 0 < FR a1 b1 w1 d1 f1 a2 b2 w2 d2 f2 a3 b3 w3 d3 f3 a4 b4 w4 d4 f4 a5 b5 w5 d5 f5 ∧ 0 < FR a1 b1 w1 e1 f1 a2 b2 w2 e2 f2 a3 b3 w3 e3 f3 a4 b4 w4 e4 f4 a5 b5 w5 e5 f5) ∧ (FR a0 b0 w0 d0 d0 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5 < 0 ∧ FR a0 b0 w0 e0 e0 a2 b2 w2 e2 e2 a3 b3 w3 e3 e3 a4 b4 w4 e4 e4 a5 b5 w5 e5 e5 < 0 ∧ FR a0 b0 w0 f0 f0 a2 b2 w2 f2 f2 a3 b3 w3 f3 f3 a4 b4 w4 f4 f4 a5 b5 w5 f5 f5 < 0 ∧ FR a0 b0 w0 d0 e0 a2 b2 w2 d2 e2 a3 b3 w3 d3 e3 a4 b4 w4 d4 e4 a5 b5 w5 d5 e5 < 0 ∧ FR a0 b0 w0 d0 f0 a2 b2 w2 d2 f2 a3 b3 w3 d3 f3 a4 b4 w4 d4 f4 a5 b5 w5 d5 f5 < 0 ∧ FR a0 b0 w0 e0 f0 a2 b2 w2 e2 f2 a3 b3 w3 e3 f3 a4 b4 w4 e4 f4 a5 b5 w5 e5 f5 < 0) ∧ (0 < FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5 ∧ 0 < FR a0 b0 w0 e0 e0 a1 b1 w1 e1 e1 a3 b3 w3 e3 e3 a4 b4 w4 e4 e4 a5 b5 w5 e5 e5 ∧ 0 < FR a0 b0 w0 f0 f0 a1 b1 w1 f1 f1 a3 b3 w3 f3 f3 a4 b4 w4 f4 f4 a5 b5 w5 f5 f5 ∧ 0 < FR a0 b0 w0 d0 e0 a1 b1 w1 d1 e1 a3 b3 w3 d3 e3 a4 b4 w4 d4 e4 a5 b5 w5 d5 e5 ∧ 0 < FR a0 b0 w0 d0 f0 a1 b1 w1 d1 f1 a3 b3 w3 d3 f3 a4 b4 w4 d4 f4 a5 b5 w5 d5 f5 ∧ 0 < FR a0 b0 w0 e0 f0 a1 b1 w1 e1 f1 a3 b3 w3 e3 f3 a4 b4 w4 e4 f4 a5 b5 w5 e5 f5) ∧ (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a4 b4 w4 d4 d4 a5 b5 w5 d5 d5 < 0 ∧ FR a0 b0 w0 e0 e0 a1 b1 w1 e1 e1 a2 b2 w2 e2 e2 a4 b4 w4 e4 e4 a5 b5 w5 e5 e5 < 0 ∧ FR a0 b0 w0 f0 f0 a1 b1 w1 f1 f1 a2 b2 w2 f2 f2 a4 b4 w4 f4 f4 a5 b5 w5 f5 f5 < 0 ∧ FR a0 b0 w0 d0 e0 a1 b1 w1 d1 e1 a2 b2 w2 d2 e2 a4 b4 w4 d4 e4 a5 b5 w5 d5 e5 < 0 ∧ FR a0 b0 w0 d0 f0 a1 b1 w1 d1 f1 a2 b2 w2 d2 f2 a4 b4 w4 d4 f4 a5 b5 w5 d5 f5 < 0 ∧ FR a0 b0 w0 e0 f0 a1 b1 w1 e1 f1 a2 b2 w2 e2 f2 a4 b4 w4 e4 f4 a5 b5 w5 e5 f5 < 0) ∧ (0 < FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a5 b5 w5 d5 d5 ∧ 0 < FR a0 b0 w0 e0 e0 a1 b1 w1 e1 e1 a2 b2 w2 e2 e2 a3 b3 w3 e3 e3 a5 b5 w5 e5 e5 ∧ 0 < FR a0 b0 w0 f0 f0 a1 b1 w1 f1 f1 a2 b2 w2 f2 f2 a3 b3 w3 f3 f3 a5 b5 w5 f5 f5 ∧ 0 < FR a0 b0 w0 d0 e0 a1 b1 w1 d1 e1 a2 b2 w2 d2 e2 a3 b3 w3 d3 e3 a5 b5 w5 d5 e5 ∧ 0 < FR a0 b0 w0 d0 f0 a1 b1 w1 d1 f1 a2 b2 w2 d2 f2 a3 b3 w3 d3 f3 a5 b5 w5 d5 f5 ∧ 0 < FR a0 b0 w0 e0 f0 a1 b1 w1 e1 f1 a2 b2 w2 e2 f2 a3 b3 w3 e3 f3 a5 b5 w5 e5 f5) ∧ (FR a0 b0 w0 d0 d0 a1 b1 w1 d1 d1 a2 b2 w2 d2 d2 a3 b3 w3 d3 d3 a4 b4 w4 d4 d4 < 0 ∧ FR a0 b0 w0 e0 e0 a1 b1 w1 e1 e1 a2 b2 w2 e2 e2 a3 b3 w3 e3 e3 a4 b4 w4 e4 e4 < 0 ∧ FR a0 b0 w0 f0 f0 a1 b1 w1 f1 f1 a2 b2 w2 f2 f2 a3 b3 w3 f3 f3 a4 b4 w4 f4 f4 < 0 ∧ FR a0 b0 w0 d0 e0 a1 b1 w1 d1 e1 a2 b2 w2 d2 e2 a3 b3 w3 d3 e3 a4 b4 w4 d4 e4 < 0 ∧ FR a0 b0 w0 d0 f0 a1 b1 w1 d1 f1 a2 b2 w2 d2 f2 a3 b3 w3 d3 f3 a4 b4 w4 d4 f4 < 0 ∧ FR a0 b0 w0 e0 f0 a1 b1 w1 e1 f1 a2 b2 w2 e2 f2 a3 b3 w3 e3 f3 a4 b4 w4 e4 f4 < 0)

theorem six_sound {a0 b0 w0 d0 e0 f0 a1 b1 w1 d1 e1 f1 a2 b2 w2 d2 e2 f2 a3 b3 w3 d3 e3 f3 a4 b4 w4 d4 e4 f4 a5 b5 w5 d5 e5 f5 : ℤ} (h : six a0 b0 w0 d0 e0 f0 a1 b1 w1 d1 e1 f1 a2 b2 w2 d2 e2 f2 a3 b3 w3 d3 e3 f3 a4 b4 w4 d4 e4 f4 a5 b5 w5 d5 e5 f5)
    {t0 t1 t2 : ℝ} (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (ht : 0 < t0 + t1 + t2)
    {X0 X1 X2 X3 X4 : ℝ}
    (k0 : (t0 * (d0:ℝ) + t1 * e0 + t2 * f0) * a0 * X0 + (t0 * (d0:ℝ) + t1 * e0 + t2 * f0) * b0 * X1 + a0 * X2 + b0 * X3 + w0 * X4 ≤ 0)
    (k1 : (t0 * (d1:ℝ) + t1 * e1 + t2 * f1) * a1 * X0 + (t0 * (d1:ℝ) + t1 * e1 + t2 * f1) * b1 * X1 + a1 * X2 + b1 * X3 + w1 * X4 ≤ 0)
    (k2 : (t0 * (d2:ℝ) + t1 * e2 + t2 * f2) * a2 * X0 + (t0 * (d2:ℝ) + t1 * e2 + t2 * f2) * b2 * X1 + a2 * X2 + b2 * X3 + w2 * X4 ≤ 0)
    (k3 : (t0 * (d3:ℝ) + t1 * e3 + t2 * f3) * a3 * X0 + (t0 * (d3:ℝ) + t1 * e3 + t2 * f3) * b3 * X1 + a3 * X2 + b3 * X3 + w3 * X4 ≤ 0)
    (k4 : (t0 * (d4:ℝ) + t1 * e4 + t2 * f4) * a4 * X0 + (t0 * (d4:ℝ) + t1 * e4 + t2 * f4) * b4 * X1 + a4 * X2 + b4 * X3 + w4 * X4 ≤ 0)
    (k5 : (t0 * (d5:ℝ) + t1 * e5 + t2 * f5) * a5 * X0 + (t0 * (d5:ℝ) + t1 * e5 + t2 * f5) * b5 * X1 + a5 * X2 + b5 * X3 + w5 * X4 ≤ 0)
    : X0 = 0 ∧ X1 = 0 ∧ X4 = 0 := by
  unfold six at h
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := h
  have p0 : 0 < (FR (R := ℝ) a1 b1 w1 (t0 * (d1:ℝ) + t1 * e1 + t2 * f1) (t0 * (d1:ℝ) + t1 * e1 + t2 * f1) a2 b2 w2 (t0 * (d2:ℝ) + t1 * e2 + t2 * f2) (t0 * (d2:ℝ) + t1 * e2 + t2 * f2) a3 b3 w3 (t0 * (d3:ℝ) + t1 * e3 + t2 * f3) (t0 * (d3:ℝ) + t1 * e3 + t2 * f3) a4 b4 w4 (t0 * (d4:ℝ) + t1 * e4 + t2 * f4) (t0 * (d4:ℝ) + t1 * e4 + t2 * f4) a5 b5 w5 (t0 * (d5:ℝ) + t1 * e5 + t2 * f5) (t0 * (d5:ℝ) + t1 * e5 + t2 * f5)) := by
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := g0
    rw [FR_comb t0 t1 t2 (a1:ℝ) b1 w1 d1 e1 f1 (a2:ℝ) b2 w2 d2 e2 f2 (a3:ℝ) b3 w3 d3 e3 f3 (a4:ℝ) b4 w4 d4 e4 f4 (a5:ℝ) b5 w5 d5 e5 f5]
    rify [cast_FR] at c1 c2 c3 c4 c5 c6
    exact comb_pos h0 h1 h2 ht c1 c2 c3 c4 c5 c6
  have p1 : 0 < -(FR (R := ℝ) a0 b0 w0 (t0 * (d0:ℝ) + t1 * e0 + t2 * f0) (t0 * (d0:ℝ) + t1 * e0 + t2 * f0) a2 b2 w2 (t0 * (d2:ℝ) + t1 * e2 + t2 * f2) (t0 * (d2:ℝ) + t1 * e2 + t2 * f2) a3 b3 w3 (t0 * (d3:ℝ) + t1 * e3 + t2 * f3) (t0 * (d3:ℝ) + t1 * e3 + t2 * f3) a4 b4 w4 (t0 * (d4:ℝ) + t1 * e4 + t2 * f4) (t0 * (d4:ℝ) + t1 * e4 + t2 * f4) a5 b5 w5 (t0 * (d5:ℝ) + t1 * e5 + t2 * f5) (t0 * (d5:ℝ) + t1 * e5 + t2 * f5)) := by
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := g1
    rw [FR_comb t0 t1 t2 (a0:ℝ) b0 w0 d0 e0 f0 (a2:ℝ) b2 w2 d2 e2 f2 (a3:ℝ) b3 w3 d3 e3 f3 (a4:ℝ) b4 w4 d4 e4 f4 (a5:ℝ) b5 w5 d5 e5 f5]
    rify [cast_FR] at c1 c2 c3 c4 c5 c6
    have := comb_pos h0 h1 h2 ht (neg_pos.mpr c1) (neg_pos.mpr c2) (neg_pos.mpr c3) (neg_pos.mpr c4) (neg_pos.mpr c5) (neg_pos.mpr c6)
    linarith only [this]
  have p2 : 0 < (FR (R := ℝ) a0 b0 w0 (t0 * (d0:ℝ) + t1 * e0 + t2 * f0) (t0 * (d0:ℝ) + t1 * e0 + t2 * f0) a1 b1 w1 (t0 * (d1:ℝ) + t1 * e1 + t2 * f1) (t0 * (d1:ℝ) + t1 * e1 + t2 * f1) a3 b3 w3 (t0 * (d3:ℝ) + t1 * e3 + t2 * f3) (t0 * (d3:ℝ) + t1 * e3 + t2 * f3) a4 b4 w4 (t0 * (d4:ℝ) + t1 * e4 + t2 * f4) (t0 * (d4:ℝ) + t1 * e4 + t2 * f4) a5 b5 w5 (t0 * (d5:ℝ) + t1 * e5 + t2 * f5) (t0 * (d5:ℝ) + t1 * e5 + t2 * f5)) := by
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := g2
    rw [FR_comb t0 t1 t2 (a0:ℝ) b0 w0 d0 e0 f0 (a1:ℝ) b1 w1 d1 e1 f1 (a3:ℝ) b3 w3 d3 e3 f3 (a4:ℝ) b4 w4 d4 e4 f4 (a5:ℝ) b5 w5 d5 e5 f5]
    rify [cast_FR] at c1 c2 c3 c4 c5 c6
    exact comb_pos h0 h1 h2 ht c1 c2 c3 c4 c5 c6
  have p3 : 0 < -(FR (R := ℝ) a0 b0 w0 (t0 * (d0:ℝ) + t1 * e0 + t2 * f0) (t0 * (d0:ℝ) + t1 * e0 + t2 * f0) a1 b1 w1 (t0 * (d1:ℝ) + t1 * e1 + t2 * f1) (t0 * (d1:ℝ) + t1 * e1 + t2 * f1) a2 b2 w2 (t0 * (d2:ℝ) + t1 * e2 + t2 * f2) (t0 * (d2:ℝ) + t1 * e2 + t2 * f2) a4 b4 w4 (t0 * (d4:ℝ) + t1 * e4 + t2 * f4) (t0 * (d4:ℝ) + t1 * e4 + t2 * f4) a5 b5 w5 (t0 * (d5:ℝ) + t1 * e5 + t2 * f5) (t0 * (d5:ℝ) + t1 * e5 + t2 * f5)) := by
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := g3
    rw [FR_comb t0 t1 t2 (a0:ℝ) b0 w0 d0 e0 f0 (a1:ℝ) b1 w1 d1 e1 f1 (a2:ℝ) b2 w2 d2 e2 f2 (a4:ℝ) b4 w4 d4 e4 f4 (a5:ℝ) b5 w5 d5 e5 f5]
    rify [cast_FR] at c1 c2 c3 c4 c5 c6
    have := comb_pos h0 h1 h2 ht (neg_pos.mpr c1) (neg_pos.mpr c2) (neg_pos.mpr c3) (neg_pos.mpr c4) (neg_pos.mpr c5) (neg_pos.mpr c6)
    linarith only [this]
  have p4 : 0 < (FR (R := ℝ) a0 b0 w0 (t0 * (d0:ℝ) + t1 * e0 + t2 * f0) (t0 * (d0:ℝ) + t1 * e0 + t2 * f0) a1 b1 w1 (t0 * (d1:ℝ) + t1 * e1 + t2 * f1) (t0 * (d1:ℝ) + t1 * e1 + t2 * f1) a2 b2 w2 (t0 * (d2:ℝ) + t1 * e2 + t2 * f2) (t0 * (d2:ℝ) + t1 * e2 + t2 * f2) a3 b3 w3 (t0 * (d3:ℝ) + t1 * e3 + t2 * f3) (t0 * (d3:ℝ) + t1 * e3 + t2 * f3) a5 b5 w5 (t0 * (d5:ℝ) + t1 * e5 + t2 * f5) (t0 * (d5:ℝ) + t1 * e5 + t2 * f5)) := by
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := g4
    rw [FR_comb t0 t1 t2 (a0:ℝ) b0 w0 d0 e0 f0 (a1:ℝ) b1 w1 d1 e1 f1 (a2:ℝ) b2 w2 d2 e2 f2 (a3:ℝ) b3 w3 d3 e3 f3 (a5:ℝ) b5 w5 d5 e5 f5]
    rify [cast_FR] at c1 c2 c3 c4 c5 c6
    exact comb_pos h0 h1 h2 ht c1 c2 c3 c4 c5 c6
  have p5 : 0 < -(FR (R := ℝ) a0 b0 w0 (t0 * (d0:ℝ) + t1 * e0 + t2 * f0) (t0 * (d0:ℝ) + t1 * e0 + t2 * f0) a1 b1 w1 (t0 * (d1:ℝ) + t1 * e1 + t2 * f1) (t0 * (d1:ℝ) + t1 * e1 + t2 * f1) a2 b2 w2 (t0 * (d2:ℝ) + t1 * e2 + t2 * f2) (t0 * (d2:ℝ) + t1 * e2 + t2 * f2) a3 b3 w3 (t0 * (d3:ℝ) + t1 * e3 + t2 * f3) (t0 * (d3:ℝ) + t1 * e3 + t2 * f3) a4 b4 w4 (t0 * (d4:ℝ) + t1 * e4 + t2 * f4) (t0 * (d4:ℝ) + t1 * e4 + t2 * f4)) := by
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := g5
    rw [FR_comb t0 t1 t2 (a0:ℝ) b0 w0 d0 e0 f0 (a1:ℝ) b1 w1 d1 e1 f1 (a2:ℝ) b2 w2 d2 e2 f2 (a3:ℝ) b3 w3 d3 e3 f3 (a4:ℝ) b4 w4 d4 e4 f4]
    rify [cast_FR] at c1 c2 c3 c4 c5 c6
    have := comb_pos h0 h1 h2 ht (neg_pos.mpr c1) (neg_pos.mpr c2) (neg_pos.mpr c3) (neg_pos.mpr c4) (neg_pos.mpr c5) (neg_pos.mpr c6)
    linarith only [this]
  exact eq_zero_of_six p0 p1 p2 p3 p4 p5 k0 k1 k2 k3 k4 k5

/-! ### Points, directions, triangles -/

abbrev V3 := ℤ × ℤ × ℤ

/-- `c × u · v = a (u × v)₀ + b (u × v)₁` for `c = (a, b, 0)`. -/
def hgt (a b : ℤ) (u v : V3) : ℤ :=
  a * (u.2.1 * v.2.2 - u.2.2 * v.2.1) + b * (u.2.2 * v.1 - u.1 * v.2.2)

def dt (u v : V3) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def hgtR (a b x y z : ℝ) (v : V3) : ℝ := a * (y * v.2.2 - z * v.2.1) + b * (z * v.1 - x * v.2.2)

/-- `v` is lower than `w` in the direction `(a, b)` at all three corners. -/
def below (a b : ℤ) (p q r v w : V3) : Prop :=
  (hgt a b p v < hgt a b p w ∧ hgt a b q v < hgt a b q w) ∧ hgt a b r v < hgt a b r w

/-- A direction `(a, b)` and a vertex `i`, packed into the number `((a + 1024) 2048 + b + 1024) 8 + i`. -/
def ra (n : ℕ) : ℤ := ((n >>> 14 % 2048 : ℕ) : ℤ) - 1024
def rb (n : ℕ) : ℤ := ((n >>> 3 % 2048 : ℕ) : ℤ) - 1024
def rv (P : List V3) (n : ℕ) : V3 := P.getD (n % 8) (0, 0, 0)

/-- Every vertex other than `i` and `j` is lower than one of these two. -/
def Extr (P : List V3) (p q r : V3) (a b : ℤ) (i j : ℕ) : Prop :=
  (i < P.length ∧ j < P.length) ∧ ∀ k < P.length, ((k = i ∨ k = j) ∨
    below a b p q r (P.getD k (0, 0, 0)) (P.getD i (0, 0, 0))) ∨
    below a b p q r (P.getD k (0, 0, 0)) (P.getD j (0, 0, 0))

def isMid (m p q : V3) : Bool :=
  decide (m.1 + m.1 = p.1 + q.1) && decide (m.2.1 + m.2.1 = p.2.1 + q.2.1) &&
    decide (m.2.2 + m.2.2 = p.2.2 + q.2.2)

/-- The row is known, or its vertex is the only extreme one. -/
def OkRow (P : List V3) (fs : List ℕ) (p q r : V3) (n : ℕ) : Prop :=
  n ∈ fs ∨ Extr P p q r (ra n) (rb n) (n % 8) (n % 8)

def wt (n : ℕ) (v : V3) : ℤ := ra n * v.1 + rb n * v.2.1

def Leaf (P : List V3) (p q r : V3) (r0 r1 r2 r3 r4 r5 : ℕ) : Prop :=
  six (ra r0) (rb r0) (wt r0 (rv P r0)) (dt p (rv P r0)) (dt q (rv P r0)) (dt r (rv P r0))
    (ra r1) (rb r1) (wt r1 (rv P r1)) (dt p (rv P r1)) (dt q (rv P r1)) (dt r (rv P r1))
    (ra r2) (rb r2) (wt r2 (rv P r2)) (dt p (rv P r2)) (dt q (rv P r2)) (dt r (rv P r2))
    (ra r3) (rb r3) (wt r3 (rv P r3)) (dt p (rv P r3)) (dt q (rv P r3)) (dt r (rv P r3))
    (ra r4) (rb r4) (wt r4 (rv P r4)) (dt p (rv P r4)) (dt q (rv P r4)) (dt r (rv P r4))
    (ra r5) (rb r5) (wt r5 (rv P r5)) (dt p (rv P r5)) (dt q (rv P r5)) (dt r (rv P r5))

/-! ### The certificates are sound -/

/-- The speed of `v` in the direction `(m₀, m₁, m₂)` under the motion `(ω, τ)`. -/
def spd (m0 m1 m2 w0 w1 w2 t0 t1 t2 : ℝ) (v : V3) : ℝ :=
  m0 * (w1 * v.2.2 - w2 * v.2.1 + t0) + m1 * (w2 * v.1 - w0 * v.2.2 + t1) + m2 * (w0 * v.2.1 - w1 * v.1 + t2)

/-- In every screen direction some extreme vertex does not move outward. -/
def Bad (P : List V3) (x y z w0 w1 w2 t0 t1 t2 : ℝ) : Prop :=
  ∀ m0 m1 m2 : ℝ, m0 * x + m1 * y + m2 * z = 0 → ∃ i < P.length,
    (∀ j < P.length, m0 * (P.getD j (0, 0, 0)).1 + m1 * (P.getD j (0, 0, 0)).2.1 + m2 * (P.getD j (0, 0, 0)).2.2 ≤
      m0 * (P.getD i (0, 0, 0)).1 + m1 * (P.getD i (0, 0, 0)).2.1 + m2 * (P.getD i (0, 0, 0)).2.2) ∧
    spd m0 m1 m2 w0 w1 w2 t0 t1 t2 (P.getD i (0, 0, 0)) ≤ 0

/-- The row `n` does not move outward. -/
def Row (P : List V3) (x y z w0 w1 w2 t0 t1 t2 : ℝ) (n : ℕ) : Prop :=
  spd (rb n * z) (-(ra n * z)) (ra n * y - rb n * x) w0 w1 w2 t0 t1 t2 (rv P n) ≤ 0

/-- At the views of the cone over the triangle there is no bad motion that satisfies the rows `fs`. -/
def Good (P : List V3) (fs : List ℕ) (p q r : V3) : Prop :=
  ∀ s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 : ℝ, 0 ≤ s0 → 0 ≤ s1 → 0 ≤ s2 → 0 < z →
    x = s0 * p.1 + s1 * q.1 + s2 * r.1 → y = s0 * p.2.1 + s1 * q.2.1 + s2 * r.2.1 →
    z = s0 * p.2.2 + s1 * q.2.2 + s2 * r.2.2 →
    Bad P x y z w0 w1 w2 t0 t1 t2 → (∀ n ∈ fs, Row P x y z w0 w1 w2 t0 t1 t2 n) →
    w0 = 0 ∧ w1 = 0 ∧ w2 = 0

theorem lt_of_below {a b : ℤ} {p q r v w : V3} (h : below a b p q r v w)
    {s0 s1 s2 x y z : ℝ} (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (hz : 0 < z)
    (ex : x = s0 * p.1 + s1 * q.1 + s2 * r.1) (ey : y = s0 * p.2.1 + s1 * q.2.1 + s2 * r.2.1)
    (ez : z = s0 * p.2.2 + s1 * q.2.2 + s2 * r.2.2) : hgtR a b x y z v < hgtR a b x y z w := by
  simp only [below, hgt] at h
  obtain ⟨⟨c0, c1⟩, c2⟩ := h
  rify at c0 c1 c2
  have e : hgtR a b x y z w - hgtR a b x y z v =
      s0 * (hgtR a b p.1 p.2.1 p.2.2 w - hgtR a b p.1 p.2.1 p.2.2 v) +
      s1 * (hgtR a b q.1 q.2.1 q.2.2 w - hgtR a b q.1 q.2.1 q.2.2 v) +
      s2 * (hgtR a b r.1 r.2.1 r.2.2 w - hgtR a b r.1 r.2.1 r.2.2 v) := by
    subst ex ey ez; simp only [hgtR]; ring
  have g0 : 0 < hgtR a b p.1 p.2.1 p.2.2 w - hgtR a b p.1 p.2.1 p.2.2 v := by simp only [hgtR]; linarith only [c0]
  have g1 : 0 < hgtR a b q.1 q.2.1 q.2.2 w - hgtR a b q.1 q.2.1 q.2.2 v := by simp only [hgtR]; linarith only [c1]
  have g2 : 0 < hgtR a b r.1 r.2.1 r.2.2 w - hgtR a b r.1 r.2.1 r.2.2 v := by simp only [hgtR]; linarith only [c2]
  have k0 := mul_nonneg h0 g0.le
  have k1 := mul_nonneg h1 g1.le
  have k2 := mul_nonneg h2 g2.le
  rw [← sub_pos, e]
  rcases h0.lt_or_eq with h | h
  · have := mul_pos h g0
    linarith
  rcases h1.lt_or_eq with h' | h'
  · have := mul_pos h' g1
    linarith only [k0, k2, this]
  rcases h2.lt_or_eq with h'' | h''
  · have := mul_pos h'' g2
    linarith
  · subst h h' h''
    simp at ez
    linarith only [hz, ez]

/-- One of the two possible extreme vertices does not move outward. -/
theorem row_of_extr {P : List V3} {p q r : V3} {a b : ℤ} {i j : ℕ}
    (h : Extr P p q r a b i j) {s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 : ℝ}
    (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (hz : 0 < z)
    (ex : x = s0 * p.1 + s1 * q.1 + s2 * r.1) (ey : y = s0 * p.2.1 + s1 * q.2.1 + s2 * r.2.1)
    (ez : z = s0 * p.2.2 + s1 * q.2.2 + s2 * r.2.2) 
    (hB : Bad P x y z w0 w1 w2 t0 t1 t2) :
    spd (b * z) (-(a * z)) (a * y - b * x) w0 w1 w2 t0 t1 t2 (P.getD i (0, 0, 0)) ≤ 0 ∨
    spd (b * z) (-(a * z)) (a * y - b * x) w0 w1 w2 t0 t1 t2 (P.getD j (0, 0, 0)) ≤ 0 := by
  obtain ⟨k, hk, hmax, hs⟩ := hB (b * z) (-(a * z)) (a * y - b * x) (by ring)
  obtain ⟨⟨hi, hj⟩, h⟩ := h
  have H := h k hk
  rcases H with ((H | H) | H) | H
  · subst H
    exact Or.inl hs
  · subst H
    exact Or.inr hs
  · have := lt_of_below H h0 h1 h2 hz ex ey ez
    have := hmax i hi
    simp only [hgtR] at *
    linarith
  · have := lt_of_below H h0 h1 h2 hz ex ey ez
    have := hmax j hj
    simp only [hgtR] at *
    linarith

theorem good_leaf {P : List V3} {fs : List ℕ} {p q r : V3} {r0 r1 r2 r3 r4 r5 : ℕ}
    (k0 : OkRow P fs p q r r0) (k1 : OkRow P fs p q r r1) (k2 : OkRow P fs p q r r2)
    (k3 : OkRow P fs p q r r3) (k4 : OkRow P fs p q r r4) (k5 : OkRow P fs p q r r5)
    (hl : Leaf P p q r r0 r1 r2 r3 r4 r5) : Good P fs p q r := by
  intro s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 h0 h1 h2 hz ex ey ez hB hf
  have key : ∀ n ∈ [r0, r1, r2, r3, r4, r5], OkRow P fs p q r n →
      (s0 * (dt p (rv P n) : ℝ) + s1 * dt q (rv P n) + s2 * dt r (rv P n)) * ra n * w0 +
      (s0 * (dt p (rv P n) : ℝ) + s1 * dt q (rv P n) + s2 * dt r (rv P n)) * rb n * w1 +
      ra n * (y * t2 - z * t1) + rb n * (z * t0 - x * t2) + wt n (rv P n) * (-(x * w0 + y * w1 + z * w2)) ≤ 0 := by
    intro n hn hk
    have hr : Row P x y z w0 w1 w2 t0 t1 t2 n := by
      rcases hk with h | h
      · exact hf _ h
      · rcases row_of_extr h h0 h1 h2 hz ex ey ez hB with h | h <;> exact h
    refine le_trans (le_of_eq ?_) hr
    subst ex ey ez
    simp only [spd, dt, wt]
    push_cast
    ring
  have ht : 0 < s0 + s1 + s2 := by
    by_contra hc
    have e0 : s0 = 0 := by linarith only [h0, h1, h2, hc]
    have e1 : s1 = 0 := by linarith
    have e2 : s2 = 0 := by linarith
    rw [ez, e0, e1, e2] at hz
    simp at hz
  obtain ⟨a, b, c⟩ := six_sound hl h0 h1 h2 ht (key r0 (by simp) k0) (key r1 (by simp) k1)
    (key r2 (by simp) k2) (key r3 (by simp) k3) (key r4 (by simp) k4) (key r5 (by simp) k5)
  refine ⟨a, b, ?_⟩
  rw [a, b] at c
  have : z * w2 = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hz.ne'

/-- Bisecting a triangle. -/
theorem Good.bisect {P : List V3} {fs : List ℕ} {p q r m : V3} (hm : isMid m q r = true)
    (h1 : Good P fs p q m) (h2 : Good P fs p m r) : Good P fs p q r := by
  simp only [isMid, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨e1, e2⟩, e3⟩ := hm
  rify at e1 e2 e3
  intro s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 g0 g1 g2 hz ex ey ez hB hf
  rcases le_total s2 s1 with h | h
  · refine h1 s0 (s1 - s2) (2 * s2) x y z w0 w1 w2 t0 t1 t2 g0 (by linarith) (by linarith) hz ?_ ?_ ?_ hB hf
    · rw [ex]; linear_combination -s2 * e1
    · rw [ey]; linear_combination -s2 * e2
    · rw [ez]; linear_combination -s2 * e3
  · refine h2 s0 (2 * s1) (s2 - s1) x y z w0 w1 w2 t0 t1 t2 g0 (by linarith) (by linarith) hz ?_ ?_ ?_ hB hf
    · rw [ex]; linear_combination -s1 * e1
    · rw [ey]; linear_combination -s1 * e2
    · rw [ez]; linear_combination -s1 * e3

/-- The corners can be rotated. -/
theorem Good.rot {P : List V3} {fs : List ℕ} {p q r : V3} (h : Good P fs q r p) : Good P fs p q r := by
  intro s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 g0 g1 g2 hz ex ey ez hB hf
  exact h s1 s2 s0 x y z w0 w1 w2 t0 t1 t2 g1 g2 g0 hz (by rw [ex]; ring) (by rw [ey]; ring)
    (by rw [ez]; ring) hB hf

theorem good_split {P : List V3} {fs : List ℕ} {p q r : V3} {m n : ℕ}
    (ea : ra m = ra n) (eb : rb m = rb n)
    (he : Extr P p q r (ra m) (rb m) (m % 8) (n % 8))
    (h1 : Good P (m :: fs) p q r) (h2 : Good P (n :: fs) p q r) : Good P fs p q r := by
  intro s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 g0 g1 g2 hz ex ey ez hB hf
  rcases row_of_extr he g0 g1 g2 hz ex ey ez hB with h | h
  · refine h1 s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 g0 g1 g2 hz ex ey ez hB fun k hk => ?_
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h
    · exact hf k hk
  · refine h2 s0 s1 s2 x y z w0 w1 w2 t0 t1 t2 g0 g1 g2 hz ex ey ez hB fun k hk => ?_
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [ea, eb] at h; exact h
    · exact hf k hk

end MinimalityExtra.ViewCover
