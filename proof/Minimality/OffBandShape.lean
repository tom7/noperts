module

public import MathlibSubset
public import Minimality.TailClassALits
public import Minimality.TailK2Closed
public import Minimality.OffBandWlog

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandShape

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly Minimality.T24
  Minimality.Frame Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.TailFlipFacet
  Minimality.T24.Corner Minimality.T24.Stmt Minimality.TailWire Minimality.TailSplit
  Minimality.TailK2Wire Minimality.TailK2Close Minimality.T24.Sym Minimality.TailMirror
    Minimality.HeadMirrorMid
  Minimality.T24.ChamberAssembly Minimality.T24.M4 Minimality.OffBandWlog


/-! ### Vector algebra -/

/-! ### Facet values and the barycentric data -/

section vals
variable {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)

include F in

/-- The data: real relations among the facet values. -/
structure Rel (s t a b g : ℝ) : Prop where
  hk : 0 < s + t - 1
  hg : 0 < g
  hb : 0 < b
  e83 : (s + t - 1) * F.f 8 (x 0) = t * F.f 8 (x 5)
  e63 : (s + t - 1) * F.f 6 (x 0) = s * F.f 6 (x 4)
  e82 : F.f 8 (x 2) = (1 - a - b - g) * F.f 8 (x 0) + b * F.f 8 (x 5)
  e62 : 0 = (1 - a - b - g) * F.f 6 (x 0) + a * F.f 6 (x 4) + g * F.f 6 (x 6)
  e22 : 0 = a * F.f 2 (x 4) + g * F.f 2 (x 6)
  e23 : F.f 2 (x 3) = s * F.f 2 (x 4)
  e43 : F.f 4 (x 3) = t * F.f 4 (x 5)
  e42 : F.f 4 (x 2) = b * F.f 4 (x 5)

/-! ### Algebra -/

variable {s t a b g : ℝ}

/-! ### The facet cell `3` when `sigma, tau > 0` -/

theorem exists_eps (p q m n : ℝ) (hp : p < 0) (hq : q < 0) :
    ∃ ε : ℝ, 0 < ε ∧ p + ε * m < 0 ∧ q + ε * n < 0 := by
  set μ := min (-p) (-q) with hμ
  have hμ0 : 0 < μ := lt_min (by linarith) (by linarith)
  have hden : 0 < 1 + |m| + |n| := by positivity
  refine ⟨μ / (1 + |m| + |n|), div_pos hμ0 hden, ?_, ?_⟩
  · have h1 : μ / (1 + |m| + |n|) * |m| < μ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [abs_nonneg m, abs_nonneg n]
    have h2 : μ / (1 + |m| + |n|) * m ≤ μ / (1 + |m| + |n|) * |m| :=
      mul_le_mul_of_nonneg_left (le_abs_self m) (div_pos hμ0 hden).le
    have := min_le_left (-p) (-q)
    linarith
  · have h1 : μ / (1 + |m| + |n|) * |n| < μ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [abs_nonneg m, abs_nonneg n]
    have h2 : μ / (1 + |m| + |n|) * n ≤ μ / (1 + |m| + |n|) * |n| :=
      mul_le_mul_of_nonneg_left (le_abs_self n) (div_pos hμ0 hden).le
    have := min_le_right (-p) (-q)
    linarith

/-- **(1)** `g' = gdet (x ∘ π24) < 0` gives the strict off-band sign `0 < ⟪N2, x 6 - x 3⟫`. -/
theorem n2u_pos (h : gdet (x ∘ pi24) < 0) : 0 < ⟪F.N 2, x 6 - x 3⟫ := by
  have hE := frameE_det_ne_of_fac F
  have h0 := frameY_0 hE
  have h2 := frameY_2 hE
  have h6 := frameY_6 hE
  have h3 := frameY_eq_obl hE 3
  have h5 := frameY_eq_obl hE 5
  have hdet : (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det =
      (oblX0 x 5 + oblX2 x 5 - 1) * (oblX6 x 3 - 1) -
        oblX6 x 5 * (oblX0 x 3 + oblX2 x 3) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h0, h2, h6, h3, h5]
    simp; ring
  have ev3 := fac_eval F 2 3
  have ev5 := fac_eval F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev3 ev5
  rw [F.zero 2 5 (by decide)] at ev5
  have hid : oblX6 x 5 * ⟪F.N 2, x 6 - x 3⟫ = (-F.f 2 (x 1)) *
      (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det := by
    rw [hdet, F.inner_sub]
    linear_combination (oblX6 x 3 - 1) * ev5 - oblX6 x 5 * ev3
  have hc5 : 0 < oblX6 x 5 := (type24OfFac F).X6_pos (v := 5) (by decide)
  have hf1 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have hD : 0 < (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det := by
    have h' := h
    rw [gdet_comp_pi24 hE] at h'
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply] at h' ⊢
    linarith
  by_contra hneg
  push Not at hneg
  have h1 := mul_pos hf1 hD
  have h2' := mul_nonpos_of_nonneg_of_nonpos hc5.le hneg
  linarith

end vals

end Minimality.OffBandShape
