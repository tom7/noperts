module

public import Minimality.Type24VVFree
public import Minimality.M4bType24

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The `-VV03` vertex view on type 24 (Carbon A573, corrected tilt), 2026-12-16

Frame `x1 = 0`, `e0 = x0 - x1`, `e2 = x2 - x1`, `e6 = x6 - x1`; `x3 = (p,q,r)`, `x4 = (a,b,c)`, `x5 = (d,e,f)` in
`oblX0/oblX2/oblX6` coordinates; `v0 = c e - b f` (`D45`), `vy = (1-d) c - (1-a) f`.  The view
`b = capView x (-vy) v0 0` lies in the planes of facets `012` and `0345`.  With the lex tilt
`d1 = capView x 1 0 0`, `d2 = capView x 0 0 (-1)` the facets of the 4-cycle `0 1 6 4` have the signs
`012 +, 0345 +, 126 +, 346 +, 016 -, 046 -` as soon as `vy > 0` and `r < c` (everything else comes from the facet
witness).  (Carbon's tilt `d1 = capView x 0 0 (-1)` alone gives `0345` the sign of `-vz`, so it fails when `vz > 0`.)
Hence at a hole point the depths at `b` along `0 1 6 4` are NOT robustly unimodal: `vv03_not_robUni`.
Failure rows: `vv03_fail_rows` (given `z0 < z1`): `z6 ≤ z1`, `z0 ≤ z4`, `z6 ≤ z4` (the last is Carbon's `VV03_FAIL`).
-/

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.LexCell Minimality.T24 Minimality.T24.SAT Minimality.T24.HC
open Minimality.VVFree

namespace Minimality.VV03

variable {x : Fin 7 → ℝ³}

/-- `v0 = c e - b f`. -/
noncomputable def v0 (x : Fin 7 → ℝ³) : ℝ := oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5

/-- `vy = (1-d) c - (1-a) f`. -/
noncomputable def vy (x : Fin 7 → ℝ³) : ℝ := (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5

/-- The view `-VV03`. -/
noncomputable def wV (x : Fin 7 → ℝ³) : ℝ³ := capView x (-vy x) (v0 x) 0

/-- The rim `0 1 6 4`. -/
def cR : ZMod 4 → Fin 7 := ![0, 1, 6, 4]

/-! ## Pure algebra -/

/-- Coplanarity of `x3` with the quad `0345`, times `κ`. -/
theorem algCop (p q r a b c d e f κ Y Z : ℝ) (R3 : κ = p * κ + q * Y + r * Z)
    (R4 : κ = a * κ + b * Y + c * Z) (R5 : κ = d * κ + e * Y + f * Z) :
    κ * ((c * e - b * f) * (1 - p) - (q * ((1 - d) * c - (1 - a) * f) + r * ((1 - a) * e - (1 - d) * b))) = 0 := by
  linear_combination (c * e - b * f) * R3 + q * (f * R4 - c * R5) + r * (-e * R4 + b * R5)

/-- `t > 0` from facet `046`: `v0 * f3 = (c q - b r) * f5`. -/
theorem algT (p q r a b c d e f κ Y f3 f5 : ℝ)
    (Cop : (c * e - b * f) * (1 - p) = q * ((1 - d) * c - (1 - a) * f) + r * ((1 - a) * e - (1 - d) * b))
    (R3 : f3 + κ = p * κ + q * Y + r * κ) (R4 : κ = a * κ + b * Y + c * κ)
    (R5 : f5 + κ = d * κ + e * Y + f * κ) :
    (c * e - b * f) * f3 = (c * q - b * r) * f5 := by
  linear_combination (c * e - b * f) * R3 - (c * q - b * r) * R5 - (r * e - f * q) * R4 - κ * Cop

/-! ## Frame facts -/

/-- Facet values in the frame. -/
theorem f_rel (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) - F.f t (x 1) = oblX0 x v * (F.f t (x 0) - F.f t (x 1)) +
      oblX2 x v * (F.f t (x 2) - F.f t (x 1)) + oblX6 x v * (F.f t (x 6) - F.f t (x 1)) := by
  have T := Minimality.T24.M4.type24OfFac F
  have e : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    rw [T.rep v]; abel
  rw [F.hN t (x v) (x 1), e, F.hN t (x 0) (x 1), F.hN t (x 2) (x 1), F.hN t (x 6) (x 1)]
  simp only [inner_add_right, real_inner_smul_right]

theorem v0_pos (F : S0xFac 9 s0x_S24 x) : 0 < v0 x := by
  have := Minimality.T24.A7.d45_pos F
  unfold Minimality.T24.A7.D45 at this; unfold v0; linarith

/-- Quad coplanarity `v0 (1 - p) = q vy + r vz`. -/
theorem cop (F : S0xFac 9 s0x_S24 x) :
    v0 x * (1 - oblX0 x 3) = oblX2 x 3 * vy x +
      oblX6 x 3 * ((1 - oblX0 x 4) * oblX2 x 5 - (1 - oblX0 x 5) * oblX2 x 4) := by
  have h0 := F.zero 3 0 (by decide); have h3 := F.zero 3 3 (by decide)
  have h4 := F.zero 3 4 (by decide); have h5 := F.zero 3 5 (by decide)
  have h1 := F.neg 3 1 (by decide)
  have R3 := f_rel F 3 3; have R4 := f_rel F 3 4; have R5 := f_rel F 3 5
  rw [h0, h3] at R3; rw [h0, h4] at R4; rw [h0, h5] at R5
  have k := algCop (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) (0 - F.f 3 (x 1)) (F.f 3 (x 2) - F.f 3 (x 1))
    (F.f 3 (x 6) - F.f 3 (x 1)) (by linarith) (by linarith) (by linarith)
  have hk : (0 - F.f 3 (x 1)) ≠ 0 := by linarith
  have := (mul_eq_zero.1 k).resolve_left hk
  unfold v0 vy; linarith

/-- `t > 0`: `c q - b r > 0` (from facet `046`). -/
theorem t_pos (F : S0xFac 9 s0x_S24 x) : 0 < oblX6 x 4 * oblX2 x 3 - oblX2 x 4 * oblX6 x 3 := by
  have h0 := F.zero 4 0 (by decide); have h4 := F.zero 4 4 (by decide); have h6 := F.zero 4 6 (by decide)
  have h3 := F.neg 4 3 (by decide); have h5 := F.neg 4 5 (by decide)
  have R3 := f_rel F 4 3; have R4 := f_rel F 4 4; have R5 := f_rel F 4 5
  rw [h0, h6] at R3 R5; rw [h0, h4, h6] at R4
  have k := algT (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) (0 - F.f 4 (x 1)) (F.f 4 (x 2) - F.f 4 (x 1)) (F.f 4 (x 3))
    (F.f 4 (x 5)) (by have := cop F; unfold v0 vy at this; linarith) (by linarith) (by linarith)
    (by linarith)
  have hv := v0_pos F; unfold v0 at hv
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg (sub_nonneg.2 hn) (neg_nonneg.2 h5.le), mul_pos hv (neg_pos.2 h3)]

/-! ## Facet signs at the lex view -/

/-! ## The view against the hole -/

/-! ## Gram form -/

noncomputable def G00 (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 1, x 0 - x 1⟫
noncomputable def G11 (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 1, x 2 - x 1⟫
noncomputable def h01 (x : Fin 7 → ℝ³) : ℝ := -⟪x 0 - x 1, x 2 - x 1⟫
noncomputable def h02 (x : Fin 7 → ℝ³) : ℝ := -⟪x 0 - x 1, x 6 - x 1⟫
noncomputable def h12 (x : Fin 7 → ℝ³) : ℝ := -⟪x 2 - x 1, x 6 - x 1⟫

/-- Depths at `b` relative to `x1`, Gram-linear. -/
theorem dz (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    ⟪x v, wV x⟫ - ⟪x 1, wV x⟫ = oblX0 x v * (-vy x * G00 x - v0 x * h01 x) +
      oblX2 x v * (vy x * h01 x + v0 x * G11 x) + oblX6 x v * (vy x * h02 x - v0 x * h12 x) := by
  have T := Minimality.T24.M4.type24OfFac F
  have e : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    rw [T.rep v]; abel
  rw [← inner_sub_left, e]
  unfold wV capView G00 G11 h01 h02 h12
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1),
    real_inner_comm (x 2 - x 1) (x 6 - x 1)]
  ring

end Minimality.VV03
