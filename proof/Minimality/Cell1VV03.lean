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

theorem cR_inj : Function.Injective cR := by decide

theorem cR_cyc : S0xCycUD s0x_S24 cR {0, 3, 5, 8} {1, 4} := by decide +kernel

/-! ## Pure algebra -/

/-- Facet `0345` is edge-on at `b`. -/
theorem alg0345 (a b c d e f κ Y Z : ℝ)
    (R4 : κ = a * κ + b * Y + c * Z) (R5 : κ = d * κ + e * Y + f * Z) :
    -((1 - d) * c - (1 - a) * f) * κ + (c * e - b * f) * Y + 0 * Z = 0 := by
  linear_combination f * R4 - c * R5

/-- Coplanarity of `x3` with the quad `0345`, times `κ`. -/
theorem algCop (p q r a b c d e f κ Y Z : ℝ) (R3 : κ = p * κ + q * Y + r * Z)
    (R4 : κ = a * κ + b * Y + c * Z) (R5 : κ = d * κ + e * Y + f * Z) :
    κ * ((c * e - b * f) * (1 - p) - (q * ((1 - d) * c - (1 - a) * f) + r * ((1 - a) * e - (1 - d) * b))) = 0 := by
  linear_combination (c * e - b * f) * R3 + q * (f * R4 - c * R5) + r * (-e * R4 + b * R5)

/-- Facet `046` at `b`: `b * value = b * c * f5`. -/
theorem alg046 (a b c d e f κ Y f5 : ℝ)
    (R4 : κ = a * κ + b * Y + c * κ) (R5 : f5 + κ = d * κ + e * Y + f * κ) :
    b * (-((1 - d) * c - (1 - a) * f) * κ + (c * e - b * f) * Y + 0 * κ) = b * (c * f5) := by
  linear_combination (b * f) * R4 - (b * c) * R5

/-- `t > 0` from facet `046`: `v0 * f3 = (c q - b r) * f5`. -/
theorem algT (p q r a b c d e f κ Y f3 f5 : ℝ)
    (Cop : (c * e - b * f) * (1 - p) = q * ((1 - d) * c - (1 - a) * f) + r * ((1 - a) * e - (1 - d) * b))
    (R3 : f3 + κ = p * κ + q * Y + r * κ) (R4 : κ = a * κ + b * Y + c * κ)
    (R5 : f5 + κ = d * κ + e * Y + f * κ) :
    (c * e - b * f) * f3 = (c * q - b * r) * f5 := by
  linear_combination (c * e - b * f) * R3 - (c * q - b * r) * R5 - (r * e - f * q) * R4 - κ * Cop

/-- Facet `346` at `b`: `(c q - b r) * value = v0 (c - r) (κ - X)` with `X - κ = f0`. -/
theorem alg346 (p q r a b c d e f κ X Y : ℝ)
    (Cop : (c * e - b * f) * (1 - p) = q * ((1 - d) * c - (1 - a) * f) + r * ((1 - a) * e - (1 - d) * b))
    (R3 : κ = p * X + q * Y + r * κ) (R4 : κ = a * X + b * Y + c * κ) :
    (c * q - b * r) * (-((1 - d) * c - (1 - a) * f) * X + (c * e - b * f) * Y + 0 * κ) =
      (c * e - b * f) * (c - r) * (κ - X) := by
  linear_combination (-((c * e - b * f) * c)) * R3 + ((c * e - b * f) * r) * R4 + (c * X) * Cop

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

theorem sign016 (F : S0xFac 9 s0x_S24 x) : capFac F 1 (-vy x) (v0 x) 0 < 0 := by
  have h0 := F.zero 1 0 (by decide); have h1 := F.zero 1 1 (by decide); have h6 := F.zero 1 6 (by decide)
  have h2 := F.neg 1 2 (by decide)
  have hv := v0_pos F
  unfold capFac; rw [h0, h1, h6]; nlinarith

theorem sign126 (F : S0xFac 9 s0x_S24 x) (hvy : 0 < vy x) : 0 < capFac F 5 (-vy x) (v0 x) 0 := by
  have h1 := F.zero 5 1 (by decide); have h2 := F.zero 5 2 (by decide); have h6 := F.zero 5 6 (by decide)
  have h0 := F.neg 5 0 (by decide)
  unfold capFac; rw [h1, h2, h6]; nlinarith

theorem sign046 (F : S0xFac 9 s0x_S24 x) : capFac F 4 (-vy x) (v0 x) 0 < 0 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have h0 := F.zero 4 0 (by decide); have h4 := F.zero 4 4 (by decide); have h6 := F.zero 4 6 (by decide)
  have h5 := F.neg 4 5 (by decide)
  have R4 := f_rel F 4 4; have R5 := f_rel F 4 5
  rw [h0, h4, h6] at R4; rw [h0, h6] at R5
  have k := alg046 (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) (oblX0 x 5) (oblX2 x 5) (oblX6 x 5)
    (0 - F.f 4 (x 1)) (F.f 4 (x 2) - F.f 4 (x 1)) (F.f 4 (x 5)) (by linarith) (by linarith)
  have e : capFac F 4 (-vy x) (v0 x) 0 = oblX6 x 4 * F.f 4 (x 5) := by
    apply mul_left_cancel₀ hb.ne'
    unfold capFac vy v0; rw [h0, h6]; linarith
  rw [e]; nlinarith

theorem sign346 (F : S0xFac 9 s0x_S24 x) (hrc : oblX6 x 3 < oblX6 x 4) :
    0 < capFac F 8 (-vy x) (v0 x) 0 := by
  have h3 := F.zero 8 3 (by decide); have h4 := F.zero 8 4 (by decide); have h6 := F.zero 8 6 (by decide)
  have h0 := F.neg 8 0 (by decide)
  have R3 := f_rel F 8 3; have R4 := f_rel F 8 4
  rw [h3, h6] at R3; rw [h4, h6] at R4
  have k := alg346 (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) (0 - F.f 8 (x 1)) (F.f 8 (x 0) - F.f 8 (x 1))
    (F.f 8 (x 2) - F.f 8 (x 1)) (by have := cop F; unfold v0 vy at this; linarith) (by linarith) (by linarith)
  have ht := t_pos F
  have hv := v0_pos F
  have e : (oblX6 x 4 * oblX2 x 3 - oblX2 x 4 * oblX6 x 3) * capFac F 8 (-vy x) (v0 x) 0 =
      v0 x * (oblX6 x 4 - oblX6 x 3) * (-F.f 8 (x 0)) := by
    unfold capFac vy v0; rw [h6]; linear_combination k
  have hr : 0 < v0 x * (oblX6 x 4 - oblX6 x 3) * (-F.f 8 (x 0)) :=
    mul_pos (mul_pos hv (by linarith)) (by linarith)
  rw [← e] at hr
  exact pos_of_mul_pos_right hr ht.le

theorem lex012 (F : S0xFac 9 s0x_S24 x) :
    LexPos3 (capFac F 0 (-vy x) (v0 x) 0) (capFac F 0 1 0 0) (capFac F 0 0 0 (-1)) := by
  have h0 := F.zero 0 0 (by decide); have h1 := F.zero 0 1 (by decide); have h2 := F.zero 0 2 (by decide)
  have h6 := F.neg 0 6 (by decide)
  unfold capFac; rw [h0, h1, h2]
  right; refine ⟨by ring, Or.inr ⟨by ring, by linarith⟩⟩

theorem lex0345 (F : S0xFac 9 s0x_S24 x) :
    LexPos3 (capFac F 3 (-vy x) (v0 x) 0) (capFac F 3 1 0 0) (capFac F 3 0 0 (-1)) := by
  have h0 := F.zero 3 0 (by decide); have h4 := F.zero 3 4 (by decide); have h5 := F.zero 3 5 (by decide)
  have h1 := F.neg 3 1 (by decide)
  have R4 := f_rel F 3 4; have R5 := f_rel F 3 5
  rw [h0, h4] at R4; rw [h0, h5] at R5
  have k := alg0345 (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) (oblX0 x 5) (oblX2 x 5) (oblX6 x 5)
    (0 - F.f 3 (x 1)) (F.f 3 (x 2) - F.f 3 (x 1)) (F.f 3 (x 6) - F.f 3 (x 1)) (by linarith) (by linarith)
  right
  refine ⟨?_, Or.inl ?_⟩
  · unfold capFac vy v0; rw [h0]; linear_combination k
  · unfold capFac; rw [h0]; linarith

/-! ## The view against the hole -/

/-- **`-VV03` vertex view.**  At a hole point with `vy > 0` and `r < c`, the depths at `b = -VV03` along the
rim `0 1 6 4` are not robustly unimodal. -/
theorem vv03_not_robUni (F : S0xFac 9 s0x_S24 x) (hH : Hole24 x F) (hvy : 0 < vy x)
    (hrc : oblX6 x 3 < oblX6 x 4) : ¬ RobUni (fun i => ⟪x (cR i), wV x⟫) := by
  intro hrob
  refine hole24_false_of_lexView F hH (by norm_num) cR_inj cR_cyc (wV x) (capView x 1 0 0)
    (capView x 0 0 (-1)) ?_ ?_ hrob
  · intro t ht
    simp only [wV, inner_N_capView]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lex012 F
    · exact lex0345 F
    · exact Or.inl (sign126 F hvy)
    · exact Or.inl (sign346 F hrc)
  · intro t ht
    simp only [wV, inner_N_capView]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl (by linarith [sign016 F])
    · exact Or.inl (by linarith [sign046 F])

/-- **Failure rows.**  If moreover `z0 < z1` at `b` (e.g. `vy g00 + v0 h01 > 0`), then `z6 ≤ z1`
(Carbon's (i): `vy h02 ≤ v0 h12`), `z0 ≤ z4` and `z6 ≤ z4` (Carbon's `VV03_FAIL`). -/
theorem vv03_fail_rows (F : S0xFac 9 s0x_S24 x) (hH : Hole24 x F) (hvy : 0 < vy x)
    (hrc : oblX6 x 3 < oblX6 x 4) (hz01 : ⟪x 0, wV x⟫ < ⟪x 1, wV x⟫) :
    ⟪x 6, wV x⟫ ≤ ⟪x 1, wV x⟫ ∧ ⟪x 0, wV x⟫ ≤ ⟪x 4, wV x⟫ ∧ ⟪x 6, wV x⟫ ≤ ⟪x 4, wV x⟫ := by
  have hn := vv03_not_robUni F hH hvy hrc
  by_contra hc
  apply hn
  intro B b c d hb hbc hcd hd
  obtain ⟨rfl, rfl, rfl⟩ : b = 1 ∧ c = 2 ∧ d = 3 := by omega
  have key : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 := by revert B; decide
  rcases key with rfl | rfl | rfl | rfl <;> intro h <;> simp only [Nat.cast_ofNat, Nat.cast_one] at h <;>
    reduce_mod_char at h <;> simp only [cR] at h <;> simp at h
  · exact absurd h.1 (not_le.2 hz01)
  · exact hc ⟨h.1, h.2.2.2, h.2.1⟩
  · exact absurd h.2.2.2 (not_le.2 hz01)
  · exact hc ⟨h.2.2.2, h.1, h.2.2.1⟩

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

/-- **Failure rows, Gram form** (`a, b, c = oblX0/2/6 x 4`).  At a hole point with `vy > 0`, `r < c` and
`z0 < z1` (`vy g00 + v0 h01 > 0`): (i) `vy h02 ≤ v0 h12`; (ii) Carbon's `VV03_FAIL ≥ 0`; (iii) `z4 ≥ z0`. -/
theorem vv03_fail_gram (F : S0xFac 9 s0x_S24 x) (hH : Hole24 x F) (hvy : 0 < vy x)
    (hrc : oblX6 x 3 < oblX6 x 4) (hz0 : 0 < vy x * G00 x + v0 x * h01 x) :
    vy x * h02 x ≤ v0 x * h12 x ∧
    0 ≤ -oblX0 x 4 * vy x * G00 x + oblX2 x 4 * v0 x * G11 x
      + (oblX2 x 4 * vy x - oblX0 x 4 * v0 x) * h01 x
      - (1 - oblX6 x 4) * vy x * h02 x + (1 - oblX6 x 4) * v0 x * h12 x ∧
    0 ≤ (1 - oblX0 x 4) * vy x * G00 x + oblX2 x 4 * v0 x * G11 x
      + (oblX2 x 4 * vy x + (1 - oblX0 x 4) * v0 x) * h01 x
      + oblX6 x 4 * vy x * h02 x - oblX6 x 4 * v0 x * h12 x := by
  have d0 : ⟪x 0, wV x⟫ - ⟪x 1, wV x⟫ = -vy x * G00 x - v0 x * h01 x := by
    rw [← inner_sub_left]; unfold wV; rw [inner_capView_split]; unfold G00 h01; ring
  have d6 : ⟪x 6, wV x⟫ - ⟪x 1, wV x⟫ = vy x * h02 x - v0 x * h12 x := by
    rw [← inner_sub_left]; unfold wV; rw [inner_capView_split]; unfold h02 h12
    simp only [real_inner_comm (x 0 - x 1) (x 6 - x 1), real_inner_comm (x 2 - x 1) (x 6 - x 1)]; ring
  have d4 := dz F 4
  obtain ⟨r1, r2, r3⟩ := vv03_fail_rows F hH hvy hrc (by linarith)
  refine ⟨by linarith, by linarith, by linarith⟩

end Minimality.VV03
