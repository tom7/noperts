module

public import Minimality.Type24CorePieces10

/-!
# Type 24 Core Pieces 11 (Task GU)

Referee formalization of Carbon A94:
- **GU1 (`0164-NoCrown14`):** `no_crown14_0164` and `no_crown14_0164_of_cbarIn` prove that
  `Crown_14^{0164}(w)` (`max z_0 z_6 ≤ min z_1 z_4`) is impossible at every nonzero point `w`
  of `{u_0 ≥ 0, u_2 ≤ 0, u_6 ≥ 0}` under `CbarIn x`. Consequently, `not_wallE_c0164t8_of_not_crown06`,
  `not_wallE_c0164t3_of_not_crown06`, `not_wallE_c0164t8_of_interior_not_crown06`, and
  `not_wallE_c0164t3_of_interior_not_crown06` drop `¬ Crown_14` completely.
- **GU2 (`236-CrownPersistence`):** `w236`, `w236_coords`, `w236_convex`, `t1_lt_t4_lt_one`,
  and `crownPersistence_236` prove the convex-combination identity on `[1 - b_3, 1]`, the
  unconditional cut ordering `t_1 < t_4 < 1` under `CbarIn x ∧ OB1 x`, and persistence of
  `z_3(W(t)) > z_6(W(t))` on `[1 - b_3, 1]` when `b_3 > 1` and `z_3(u) > z_6(u)`.
- **GU3 (`Crown236 -> 346 / 0345` shared ray `E_* = x 4 - x 3`):** `c0164_shared_f2_pos`
  proves `0 < ⟪-F.N 2, x 4 - x 3⟫` automatically from `OB1 x` and `oblX6 x 3 < oblX6 x 4`,
  giving `not_coreWallE4_of_c0164t8_OB1`.
- Joint rational satisfiability examples for GU1, GU2, and GU3.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## Helper: Cramer expansion in `(e0, e2, e6)` -/

private lemma cramer_det3_expand (e0 e2 e6 v : ℝ³) :
    Split.det3 e0 e2 e6 • v =
      Split.det3 v e2 e6 • e0 + Split.det3 e0 v e6 • e2 +
        Split.det3 e0 e2 v • e6 := by
  ext i
  fin_cases i <;>
    simp [Split.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    ring

/-! ## GU1: `Theorem 0164-NoCrown14` and wall consequences -/

/-- **GU1 (`0164-NoCrown14`, coordinate form):** for any nonzero
`w = u0 • (x 0 - x 1) + u2 • (x 2 - x 1) + u6 • (x 6 - x 1)` with `u0 ≥ 0`, `u2 ≤ 0`, `u6 ≥ 0`,
and `oblX0 x 4, oblX2 x 4, oblX6 x 4 > 0`, `1 < oblX0 x 4 + oblX6 x 4`,
`Crown_14^{0164}(w)` (`max z_0 z_6 ≤ min z_1 z_4`) is impossible. -/
theorem no_crown14_0164 (T : Type24 x) (ha4 : 0 < oblX0 x 4) (hb4 : 0 < oblX2 x 4)
    (hc4 : 0 < oblX6 x 4) (hac4 : 1 < oblX0 x 4 + oblX6 x 4)
    {u0 u2 u6 : ℝ} (hu0 : 0 ≤ u0) (hu2 : u2 ≤ 0) (hu6 : 0 ≤ u6)
    {w : ℝ³} (hw_ne : w ≠ 0)
    (hw_eq : w = u0 • (x 0 - x 1) + u2 • (x 2 - x 1) + u6 • (x 6 - x 1)) :
    ¬ (max ⟪x 0, w⟫ ⟪x 6, w⟫ ≤ min ⟪x 1, w⟫ ⟪x 4, w⟫) := by
  intro hcr
  have hM0 : ⟪x 0 - x 1, w⟫ ≤ 0 := by
    rw [inner_sub_left]
    linarith [le_max_left ⟪x 0, w⟫ ⟪x 6, w⟫, min_le_left ⟪x 1, w⟫ ⟪x 4, w⟫]
  have hM6 : ⟪x 6 - x 1, w⟫ ≤ 0 := by
    rw [inner_sub_left]
    linarith [le_max_right ⟪x 0, w⟫ ⟪x 6, w⟫, min_le_left ⟪x 1, w⟫ ⟪x 4, w⟫]
  have hz4_ge : max ⟪x 0 - x 1, w⟫ ⟪x 6 - x 1, w⟫ ≤ ⟪x 4 - x 1, w⟫ := by
    rw [inner_sub_left, inner_sub_left, inner_sub_left]
    have h04 : ⟪x 0, w⟫ ≤ ⟪x 4, w⟫ :=
      le_trans (le_max_left _ _) (le_trans hcr (min_le_right _ _))
    have h64 : ⟪x 6, w⟫ ≤ ⟪x 4, w⟫ :=
      le_trans (le_max_right _ _) (le_trans hcr (min_le_right _ _))
    exact max_le (by linarith) (by linarith)
  set M := max ⟪x 0 - x 1, w⟫ ⟪x 6 - x 1, w⟫
  have hM_le : M ≤ 0 := max_le hM0 hM6
  have h4rep : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) +
      oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; abel
  have hz4_eq : ⟪x 4 - x 1, w⟫ = oblX0 x 4 * ⟪x 0 - x 1, w⟫ +
      oblX2 x 4 * ⟪x 2 - x 1, w⟫ + oblX6 x 4 * ⟪x 6 - x 1, w⟫ := by
    conv_lhs => rw [h4rep]
    simp only [inner_add_left, real_inner_smul_left]
  have hz4_ub : ⟪x 4 - x 1, w⟫ ≤
      (oblX0 x 4 + oblX6 x 4) * M + oblX2 x 4 * ⟪x 2 - x 1, w⟫ := by
    have h0 : oblX0 x 4 * ⟪x 0 - x 1, w⟫ ≤ oblX0 x 4 * M :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ha4.le
    have h6 : oblX6 x 4 * ⟪x 6 - x 1, w⟫ ≤ oblX6 x 4 * M :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hc4.le
    linarith
  have h1_neg : (1 - oblX0 x 4 - oblX6 x 4) * M ≥ 0 :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hM_le
  have hb2_nn : 0 ≤ oblX2 x 4 * ⟪x 2 - x 1, w⟫ := by linarith
  have hz2_nn : 0 ≤ ⟪x 2 - x 1, w⟫ :=
    nonneg_of_mul_nonneg_right hb2_nn hb4
  have hww_pos : 0 < ⟪w, w⟫ := real_inner_self_pos.mpr hw_ne
  have hww_eq : ⟪w, w⟫ = u0 * ⟪x 0 - x 1, w⟫ + u2 * ⟪x 2 - x 1, w⟫ +
      u6 * ⟪x 6 - x 1, w⟫ := by
    conv_lhs => rw [hw_eq]
    simp only [inner_add_left, real_inner_smul_left]
    rw [← hw_eq]
  have ht0 : u0 * ⟪x 0 - x 1, w⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0 hM0
  have ht2 : u2 * ⟪x 2 - x 1, w⟫ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu2 hz2_nn
  have ht6 : u6 * ⟪x 6 - x 1, w⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu6 hM6
  linarith

/-- **GU1 (`0164-NoCrown14`, facet form under `CbarIn`):** at any nonzero `w` in the
closed octant `{0 ≤ ⟪-F.N 5, w⟫, 0 ≤ ⟪F.N 1, w⟫, 0 ≤ ⟪-F.N 0, w⟫}` (satisfied by every
closed-window point of `cell0164.t8_43_63` and `cell0164.t3_03_43`), `Crown_14^{0164}(w)`
is impossible. -/
theorem no_crown14_0164_of_cbarIn (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {w : ℝ³} (hw_ne : w ≠ 0)
    (hf5 : 0 ≤ ⟪-F.N 5, w⟫) (hf1 : 0 ≤ ⟪F.N 1, w⟫) (hf0 : 0 ≤ ⟪-F.N 0, w⟫) :
    ¬ (max ⟪x 0, w⟫ ⟪x 6, w⟫ ≤ min ⟪x 1, w⟫ ⟪x 4, w⟫) := by
  have T := type24OfFac F
  have ha4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have h4eq := eq4 F
  have hac4 : 1 < oblX0 x 4 + oblX6 x 4 := by
    have : 0 < omega4 x * oblX2 x 4 := mul_pos hC.2.1 hb4
    linarith
  have h50 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have h12 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have h06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  let c0 : ℝ := ⟪-F.N 5, w⟫ / (-F.f 5 (x 0))
  let c2 : ℝ := -(⟪F.N 1, w⟫ / (-F.f 1 (x 2)))
  let c6 : ℝ := ⟪-F.N 0, w⟫ / (-F.f 0 (x 6))
  have hc0 : 0 ≤ c0 := div_nonneg hf5 (neg_pos.mpr h50).le
  have hc2 : c2 ≤ 0 := neg_nonpos.mpr (div_nonneg hf1 (neg_pos.mpr h12).le)
  have hc6 : 0 ≤ c6 := div_nonneg hf0 (neg_pos.mpr h06).le
  have h50' : ⟪F.N 5, x 0 - x 1⟫ = F.f 5 (x 0) := by
    rw [← F.hN 5 (x 0) (x 1), F.zero 5 1 (by decide), sub_zero]
  have h52' : ⟪F.N 5, x 2 - x 1⟫ = 0 := by
    rw [← F.hN 5 (x 2) (x 1), F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_zero]
  have h56' : ⟪F.N 5, x 6 - x 1⟫ = 0 := by
    rw [← F.hN 5 (x 6) (x 1), F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_zero]
  have h10' : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
    rw [← F.hN 1 (x 0) (x 1), F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_zero]
  have h12' : ⟪F.N 1, x 2 - x 1⟫ = F.f 1 (x 2) := by
    rw [← F.hN 1 (x 2) (x 1), F.zero 1 1 (by decide), sub_zero]
  have h16' : ⟪F.N 1, x 6 - x 1⟫ = 0 := by
    rw [← F.hN 1 (x 6) (x 1), F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_zero]
  have h00' : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [← F.hN 0 (x 0) (x 1), F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_zero]
  have h02' : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
    rw [← F.hN 0 (x 2) (x 1), F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_zero]
  have h06' : ⟪F.N 0, x 6 - x 1⟫ = F.f 0 (x 6) := by
    rw [← F.hN 0 (x 6) (x 1), F.zero 0 1 (by decide), sub_zero]
  have hw_eq : w = c0 • (x 0 - x 1) + c2 • (x 2 - x 1) + c6 • (x 6 - x 1) := by
    let d : ℝ³ := w - (c0 • (x 0 - x 1) + c2 • (x 2 - x 1) + c6 • (x 6 - x 1))
    have hd5 : ⟪F.N 5, d⟫ = 0 := by
      simp only [d, inner_sub_right, inner_add_right, real_inner_smul_right,
        h50', h52', h56', c0]
      rw [inner_neg_left]
      field_simp [h50.ne]
      ring
    have hd1 : ⟪F.N 1, d⟫ = 0 := by
      simp only [d, inner_sub_right, inner_add_right, real_inner_smul_right,
        h10', h12', h16', c2]
      field_simp [h12.ne]
      ring
    have hd0 : ⟪F.N 0, d⟫ = 0 := by
      simp only [d, inner_sub_right, inner_add_right, real_inner_smul_right,
        h00', h02', h06', c6]
      rw [inner_neg_left]
      field_simp [h06.ne]
      ring
    have hdet_eq : Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
      simp only [det24, vol3, Split.det3, PiLp.sub_apply]
      ring
    have hdet_ne : Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := by
      rw [hdet_eq]; exact T.det_ne
    have hcr := cramer_det3_expand (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) d
    set α := Split.det3 d (x 2 - x 1) (x 6 - x 1) / Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)
    set β := Split.det3 (x 0 - x 1) d (x 6 - x 1) / Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)
    set γ := Split.det3 (x 0 - x 1) (x 2 - x 1) d / Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)
    have hd_exp : d = α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1) := by
      have hsm : Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) • d =
          Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) •
            (α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)) := by
        rw [hcr]
        simp only [smul_add, smul_smul, α, β, γ]
        simp only [mul_div_cancel₀ _ hdet_ne]
      exact smul_right_injective ℝ³ hdet_ne hsm
    have hα : α = 0 := by
      have h5 : ⟪F.N 5, d⟫ = α * F.f 5 (x 0) := by
        conv_lhs => rw [hd_exp]
        simp only [inner_add_right, real_inner_smul_right, h50', h52', h56']
        ring
      rw [hd5] at h5
      exact (mul_eq_zero.mp h5.symm).resolve_right h50.ne
    have hβ : β = 0 := by
      have h1 : ⟪F.N 1, d⟫ = β * F.f 1 (x 2) := by
        conv_lhs => rw [hd_exp]
        simp only [inner_add_right, real_inner_smul_right, h10', h12', h16']
        ring
      rw [hd1] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right h12.ne
    have hγ : γ = 0 := by
      have h0 : ⟪F.N 0, d⟫ = γ * F.f 0 (x 6) := by
        conv_lhs => rw [hd_exp]
        simp only [inner_add_right, real_inner_smul_right, h00', h02', h06']
        ring
      rw [hd0] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_right h06.ne
    have hd0' : d = 0 := by rw [hd_exp, hα, hβ, hγ]; simp
    exact sub_eq_zero.mp hd0'
  exact no_crown14_0164 T ha4 hb4 hc4 hac4 hc0 hc2 hc6 hw_ne hw_eq

/-- **GU1 (`cell0164.t8_43_63` single-crown rule at `E0 = x 4 - x 3`):** under `CbarIn x`,
`Crown_14^{0164}` is impossible automatically, so `¬ Crown_06` alone suffices. -/
theorem not_wallE_c0164t8_of_not_crown06 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫)
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫)) :
    ¬ WallE_cell0164_t8_43_63 x F := by
  have hiff := c0164t8_E0_facet_iff F
  have hne : x 4 - x 3 ≠ 0 := by
    intro h0
    have hlt := hiff.1.mpr hc34
    rw [h0, inner_zero_right] at hlt
    exact lt_irrefl _ hlt
  have hnc14 := no_crown14_0164_of_cbarIn F hC hne
    (hiff.2.2.mpr ha34).le (hiff.2.1.mpr hb43).le (hiff.1.mpr hc34).le
  exact not_wallE_c0164t8_of_non_crown F hc34 hb43 ha34 hf2 h01 h16 h64 h40 hnc06 hnc14

/-- **GU1 (`cell0164.t3_03_43` single-crown rule at `E1 = x 4 - x 3`):** under `CbarIn x`,
`¬ Crown_06` alone suffices. -/
theorem not_wallE_c0164t3_of_not_crown06 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫)
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫)) :
    ¬ WallE_cell0164_t3_03_43 x F := by
  have hiff := c0164t8_E0_facet_iff F
  have hne : x 4 - x 3 ≠ 0 := by
    intro h0
    have hlt := hiff.1.mpr hc34
    rw [h0, inner_zero_right] at hlt
    exact lt_irrefl _ hlt
  have hnc14 := no_crown14_0164_of_cbarIn F hC hne
    (hiff.2.2.mpr ha34).le (hiff.2.1.mpr hb43).le (hiff.1.mpr hc34).le
  exact not_wallE_c0164t3_of_non_crown F hc34 hb43 ha34 hf2 h01 h16 h64 h40 hnc06 hnc14

/-- **GU1 (`cell0164.t8_43_63` interior single-crown rule):** at any `w0 = (1 - l) • (x 4 - x 3) +
l • (x 6 - x 3)` (`0 < l < 1`), `CbarIn x`, all 4 facet forms `> 0`, distinct adjacent depths,
and `¬ Crown_06(w0)` rule out `WallE_cell0164_t8_43_63 x F`. -/
theorem not_wallE_c0164t8_of_interior_not_crown06 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hfac : ∀ i, 0 < ⟪(wall_cell0164_t8_43_63 F).fac i,
      (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫)
    (h01 : ⟪x 0, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≠
           ⟪x 1, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫)
    (h16 : ⟪x 1, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≠
           ⟪x 6, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫)
    (h64 : ⟪x 6, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≠
           ⟪x 4, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫)
    (h40 : ⟪x 4, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≠
           ⟪x 0, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫)
    (hnc06 : ¬ (max ⟪x 1, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫
                    ⟪x 4, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≤
                min ⟪x 0, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫
                    ⟪x 6, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫)) :
    ¬ WallE_cell0164_t8_43_63 x F := by
  set w0 := (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)
  dsimp only [wall_cell0164_t8_43_63, cellWallOf] at hfac
  have hne : w0 ≠ 0 := by
    intro h0
    have hlt := hfac 0
    rw [h0, inner_zero_right] at hlt
    exact lt_irrefl _ hlt
  have hnc14 := no_crown14_0164_of_cbarIn F hC hne
    (hfac 3).le (hfac 1).le (hfac 0).le
  exact not_wallE_c0164t8_of_interior_non_crown F hl0 hl1 hfac h01 h16 h64 h40 hnc06 hnc14

/-- **GU1 (`cell0164.t3_03_43` interior single-crown rule):** at any `w0 = (1 - l) • (x 0 - x 3) +
l • (x 4 - x 3)` (`0 < l < 1`), `CbarIn x`, all 4 facet forms `> 0`, distinct adjacent depths,
and `¬ Crown_06(w0)` rule out `WallE_cell0164_t3_03_43 x F`. -/
theorem not_wallE_c0164t3_of_interior_not_crown06 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hfac : ∀ i, 0 < ⟪(wall_cell0164_t3_03_43 F).fac i,
      (1 - l) • (x 0 - x 3) + l • (x 4 - x 3)⟫)
    (h01 : ⟪x 0, (1 - l) • (x 0 - x 3) + l • (x 4 - x 3)⟫ ≠
           ⟪x 1, (1 - l) • (x 0 - x 3) + l • (x 4 - x 3)⟫)
    (h16 : ⟪x 1, (1 - l) • (x 0 - x 3) + l • (x 4 - x 3)⟫ ≠
           ⟪x 6, (1 - l) • (x 0 - x 3) + l • (x 4 - x 3)⟫)
    (h64 : ⟪x 6, (1 - l) • (x 0 - x 3) + l • (x 4 - x 3)⟫ ≠
           ⟪x 4, (1 - l) • (x 0 - x 3) + l • (x 4 - x 3)⟫)
    (h40 : ⟪x 4, (1 - l) • (x 0 - x 3) + l • (x 4 - x 3)⟫ ≠
           ⟪x 0, (1 - l) • (x 0 - x 3) + l • (x 4 - x 3)⟫)
    (hnc06 : ¬ (max ⟪x 1, (1 - l) • (x 0 - x 3) + l • (x 4 - x 3)⟫
                    ⟪x 4, (1 - l) • (x 0 - x 3) + l • (x 4 - x 3)⟫ ≤
                min ⟪x 0, (1 - l) • (x 0 - x 3) + l • (x 4 - x 3)⟫
                    ⟪x 6, (1 - l) • (x 0 - x 3) + l • (x 4 - x 3)⟫)) :
    ¬ WallE_cell0164_t3_03_43 x F := by
  dsimp only [wall_cell0164_t3_03_43, cellWallOf] at hfac
  set W := wall_cell0164_t3_03_43 F
  set w0 := (1 - l) • (x 0 - x 3) + l • (x 4 - x 3)
  have hne : w0 ≠ 0 := by
    intro h0
    have hlt := hfac 0
    rw [h0, inner_zero_right] at hlt
    exact lt_irrefl _ hlt
  have hnc14 := no_crown14_0164_of_cbarIn F hC hne
    (hfac 3).le (hfac 1).le (hfac 0).le
  obtain ⟨i0, L, hr⟩ := rForm4_of_non_crown (fun i => x (cell0164.r i)) w0
    h01 h16 h64 h40 hnc06 hnc14
  have hgerm : GermAtE0 (Sum.elim W.fac (rForm (fun i => x (cell0164.r i)) i0 L)) w0 W.E1 := by
    rw [germAtE0_elim_iff]
    exact ⟨fun i => Or.inl (hfac i), fun j => Or.inl (hr j)⟩
  exact fun hW => hW.1 i0 L (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)

/-! ## GU2: `Theorem 236-CrownPersistence` -/

/-- `236`-circle parametrization `W(t) := (x 3 - x 2) - t • (x 6 - x 2)`. -/
noncomputable def w236 (x : Fin 7 → ℝ³) (t : ℝ) : ℝ³ :=
  (x 3 - x 2) - t • (x 6 - x 2)

/-- Coordinate expansion of `w236 x t` in `(x 0 - x 1, x 2 - x 1, x 6 - x 1)`. -/
lemma w236_coords (T : Type24 x) (t : ℝ) :
    w236 x t = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1 + t) • (x 2 - x 1) +
      (oblX6 x 3 - t) • (x 6 - x 1) := by
  have h3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) +
      oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; abel
  have h32 : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
  have h62 : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  rw [w236, h32, h62, h3]
  module

/-- **Identity `236-Convex`:** for every `t : ℝ`,
`oblX2 x 3 • w236 x t = (1 - t) • u_raw + (oblX2 x 3 - 1 + t) • (x 3 - x 6)`
where `u_raw := oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 + oblX6 x 3 - 1) • (x 6 - x 1)`. -/
lemma w236_convex (T : Type24 x) (t : ℝ) :
    oblX2 x 3 • w236 x t =
      (1 - t) • (oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 + oblX6 x 3 - 1) • (x 6 - x 1)) +
        (oblX2 x 3 - 1 + t) • (x 3 - x 6) := by
  have h3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) +
      oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; abel
  have hu : oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 + oblX6 x 3 - 1) • (x 6 - x 1) =
      (x 3 - x 2) + (oblX2 x 3 - 1) • (x 6 - x 2) := by
    have h32 : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    have h62 : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
    rw [h32, h62, h3]
    module
  have h36 : x 3 - x 6 = (x 3 - x 2) - (x 6 - x 2) := by abel
  rw [hu, h36, w236]
  module

/-- **Cut ordering `t_1 < t_4 < 1`:** under `CbarIn x` and positive Lemma-M cone
`x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)` (`σ, τ > 0`),
`1 - oblX2 x 3 < ⟪F.N 4, x 3 - x 2⟫ / ((omega4 x + 1) * (-F.f 4 (x 1))) < 1`. -/
theorem t1_lt_t4_lt_one (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hrep : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)) :
    1 - oblX2 x 3 < ⟪F.N 4, x 3 - x 2⟫ / ((omega4 x + 1) * (-F.f 4 (x 1))) ∧
      ⟪F.N 4, x 3 - x 2⟫ / ((omega4 x + 1) * (-F.f 4 (x 1))) < 1 := by
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e4 := fac_eval F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
  have h4eq := eq4 F
  have hf21 : F.f 4 (x 2) - F.f 4 (x 1) = omega4 x * F.f 4 (x 1) := by
    have hmul : oblX2 x 4 * (F.f 4 (x 2) - F.f 4 (x 1)) =
        oblX2 x 4 * (omega4 x * F.f 4 (x 1)) := by
      linear_combination -e4 + F.f 4 (x 1) * h4eq
    exact mul_left_cancel₀ hb4.ne' hmul
  have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have hden_pos : 0 < (omega4 x + 1) * (-F.f 4 (x 1)) :=
    mul_pos (by linarith [hC.2.1]) (neg_pos.mpr hf1)
  have hE1_4 : ⟪F.N 4, x 6 - x 2⟫ = (omega4 x + 1) * (-F.f 4 (x 1)) := by
    rw [← F.hN 4 (x 6) (x 2), F.zero 4 6 (by decide)]
    linear_combination -hf21
  have h43 : ⟪F.N 4, x 3 - x 6⟫ = F.f 4 (x 3) := by
    rw [← F.hN 4 (x 3) (x 6), F.zero 4 6 (by decide), sub_zero]
  have hf43 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  have hlt1 : ⟪F.N 4, x 3 - x 2⟫ / ((omega4 x + 1) * (-F.f 4 (x 1))) < 1 := by
    rw [div_lt_one hden_pos, ← hE1_4]
    have hdiff : ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 6 - x 2⟫ = ⟪F.N 4, x 3 - x 6⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    linarith [h43, hf43]
  have ht1_pos : 0 < ⟪F.N 4, w236 x (1 - oblX2 x 3)⟫ := by
    rw [w236_coords T (1 - oblX2 x 3)]
    have h40 : ⟪F.N 4, x 0 - x 1⟫ = -F.f 4 (x 1) := by
      rw [← F.hN 4 (x 0) (x 1), F.zero 4 0 (by decide), zero_sub]
    have h42 : ⟪F.N 4, x 2 - x 1⟫ = omega4 x * F.f 4 (x 1) := by
      rw [← F.hN 4 (x 2) (x 1)]; exact hf21
    have h46 : ⟪F.N 4, x 6 - x 1⟫ = -F.f 4 (x 1) := by
      rw [← F.hN 4 (x 6) (x 1), F.zero 4 6 (by decide), zero_sub]
    have hsum_pos : 0 < oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1 := by
      have hsum4 : 0 < oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by
        have : 0 < (1 + omega4 x) * oblX2 x 4 := mul_pos (by linarith [hC.2.1]) hb4
        linarith
      have hsum5 : 0 < oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1 := by
        have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
        have e5 := fac_eval F 2 5
        rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e5
        have h2eq : oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 := by
          have hf61 : F.f 2 (x 6) - F.f 2 (x 1) = omega5 x * F.f 2 (x 1) := by
            have e2' := fac_eval F 2 2
            rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2'
            have : F.f 2 (x 1) ≠ 0 := (F.neg 2 1 (by decide)).ne
            have hb5 := T.X2_pos (v := 5) (by decide)
            have h2 := eq5 F
            have e5' := fac_eval F 2 5
            rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e5'
            have hmul : oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) =
                oblX6 x 5 * (omega5 x * F.f 2 (x 1)) := by
              linear_combination -e5' + F.f 2 (x 1) * h2
            exact mul_left_cancel₀ hc5.ne' hmul
          have h21 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
          have hmul : (oblX0 x 5 + oblX2 x 5 - 1) * F.f 2 (x 1) =
              (omega5 x * oblX6 x 5) * F.f 2 (x 1) := by
            linear_combination e5 + oblX6 x 5 * hf61
          exact mul_right_cancel₀ h21.ne hmul
        have : 0 < (1 + omega5 x) * oblX6 x 5 := mul_pos (by linarith [hC.2.2.1]) hc5
        linarith
      -- Relate `(a3, b3, c3)` to `(a4, b4, c4)` and `(a5, b5, c5)` via `hrep`
      have h3_1 : x 3 - x 1 = (1 - σ - τ) • (x 0 - x 1) + σ • (x 4 - x 1) + τ • (x 5 - x 1) := by
        have : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0) := hrep
        calc x 3 - x 1 = (x 3 - x 0) + (x 0 - x 1) := by abel
          _ = σ • (x 4 - x 0) + τ • (x 5 - x 0) + (x 0 - x 1) := by rw [this]
          _ = (1 - σ - τ) • (x 0 - x 1) + σ • (x 4 - x 1) + τ • (x 5 - x 1) := by module
      have ha_lin : oblX0 x 3 = (1 - σ - τ) + σ * oblX0 x 4 + τ * oblX0 x 5 := by
        have hev := fac_eval F 5 3
        rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at hev
        have h50 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
        have h54 := fac_eval F 5 4
        rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h54
        have h55 := fac_eval F 5 5
        rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h55
        have h5_rep : F.f 5 (x 3) = (1 - σ - τ) * F.f 5 (x 0) + σ * F.f 5 (x 4) + τ * F.f 5 (x 5) := by
          have := congrArg (fun v => ⟪F.N 5, v⟫) h3_1
          simp only [inner_add_right, real_inner_smul_right] at this
          rw [← F.hN 5 (x 3) (x 1), ← F.hN 5 (x 0) (x 1), ← F.hN 5 (x 4) (x 1),
            ← F.hN 5 (x 5) (x 1), F.zero 5 1 (by decide), sub_zero] at this
          linarith
        have hmul : oblX0 x 3 * F.f 5 (x 0) =
            ((1 - σ - τ) + σ * oblX0 x 4 + τ * oblX0 x 5) * F.f 5 (x 0) := by
          linear_combination -hev + h5_rep + σ * h54 + τ * h55
        exact mul_right_cancel₀ h50.ne hmul
      have hb_lin : oblX2 x 3 = σ * oblX2 x 4 + τ * oblX2 x 5 := by
        have hev := fac_eval F 1 3
        rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at hev
        have h12 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
        have h14 := fac_eval F 1 4
        rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at h14
        have h15 := fac_eval F 1 5
        rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at h15
        have h1_rep : F.f 1 (x 3) = σ * F.f 1 (x 4) + τ * F.f 1 (x 5) := by
          have := congrArg (fun v => ⟪F.N 1, v⟫) h3_1
          simp only [inner_add_right, real_inner_smul_right] at this
          rw [← F.hN 1 (x 3) (x 1), ← F.hN 1 (x 0) (x 1), ← F.hN 1 (x 4) (x 1),
            ← F.hN 1 (x 5) (x 1), F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_zero] at this
          linarith
        have hmul : oblX2 x 3 * F.f 1 (x 2) =
            (σ * oblX2 x 4 + τ * oblX2 x 5) * F.f 1 (x 2) := by
          linear_combination -hev + h1_rep + σ * h14 + τ * h15
        exact mul_right_cancel₀ h12.ne hmul
      have hc_lin : oblX6 x 3 = σ * oblX6 x 4 + τ * oblX6 x 5 := by
        have hev := fac_eval F 0 3
        rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at hev
        have h06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
        have h04 := fac_eval F 0 4
        rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at h04
        have h05 := fac_eval F 0 5
        rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at h05
        have h0_rep : F.f 0 (x 3) = σ * F.f 0 (x 4) + τ * F.f 0 (x 5) := by
          have := congrArg (fun v => ⟪F.N 0, v⟫) h3_1
          simp only [inner_add_right, real_inner_smul_right] at this
          rw [← F.hN 0 (x 3) (x 1), ← F.hN 0 (x 0) (x 1), ← F.hN 0 (x 4) (x 1),
            ← F.hN 0 (x 5) (x 1), F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_zero] at this
          linarith
        have hmul : oblX6 x 3 * F.f 0 (x 6) =
            (σ * oblX6 x 4 + τ * oblX6 x 5) * F.f 0 (x 6) := by
          linear_combination -hev + h0_rep + σ * h04 + τ * h05
        exact mul_right_cancel₀ h06.ne hmul
      have : oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1 =
          σ * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) +
            τ * (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) := by
        rw [ha_lin, hb_lin, hc_lin]; ring
      rw [this]
      exact add_pos (mul_pos hσ hsum4) (mul_pos hτ hsum5)
    simp only [inner_add_right, real_inner_smul_right, h40, h42, h46]
    have hcoeff : oblX0 x 3 * -F.f 4 (x 1) +
        (oblX2 x 3 - 1 + (1 - oblX2 x 3)) * (omega4 x * F.f 4 (x 1)) +
        (oblX6 x 3 - (1 - oblX2 x 3)) * -F.f 4 (x 1) =
        (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) * (-F.f 4 (x 1)) := by ring
    rw [hcoeff]
    exact mul_pos hsum_pos (neg_pos.mpr hf1)
  have ht1_lt : 1 - oblX2 x 3 < ⟪F.N 4, x 3 - x 2⟫ / ((omega4 x + 1) * (-F.f 4 (x 1))) := by
    rw [lt_div_iff₀ hden_pos, ← hE1_4]
    have hw_eval : ⟪F.N 4, w236 x (1 - oblX2 x 3)⟫ =
        ⟪F.N 4, x 3 - x 2⟫ - (1 - oblX2 x 3) * ⟪F.N 4, x 6 - x 2⟫ := by
      rw [w236, inner_sub_right, real_inner_smul_right]
    linarith
  exact ⟨ht1_lt, hlt1⟩

/-- **GU2 (`236-CrownPersistence`):** when `1 < oblX2 x 3` (`t_1 < 0`),
`z_3(u_raw) > z_6(u_raw)` (e.g. from `Crown_03(u)`), and `1 - oblX2 x 3 ≤ t ≤ 1`,
we have `z_3(W(t)) > z_6(W(t))` unconditionally. -/
theorem crownPersistence_236 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hzu : ⟪x 6 - x 1, oblX0 x 3 • (x 0 - x 1) +
        (oblX2 x 3 + oblX6 x 3 - 1) • (x 6 - x 1)⟫ <
      ⟪x 3 - x 1, oblX0 x 3 • (x 0 - x 1) +
        (oblX2 x 3 + oblX6 x 3 - 1) • (x 6 - x 1)⟫)
    {t : ℝ} (ht_lo : 1 - oblX2 x 3 ≤ t) (ht_hi : t ≤ 1) :
    ⟪x 6 - x 1, w236 x t⟫ < ⟪x 3 - x 1, w236 x t⟫ := by
  have T := type24OfFac F
  have hb3_pos : 0 < oblX2 x 3 := by linarith
  have hne36 : x 3 - x 6 ≠ 0 := by
    intro h0
    have h1 : ⟪F.N 1, x 3 - x 6⟫ = 0 := by rw [h0, inner_zero_right]
    rw [← F.hN 1 (x 3) (x 6), F.zero 1 6 (by decide), sub_zero] at h1
    exact (F.neg 1 3 (by decide)).ne h1
  have hnorm_pos : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.mpr hne36
  have hconv := w236_convex T t
  have hdiff_u : 0 < ⟪x 3 - x 6, oblX0 x 3 • (x 0 - x 1) +
      (oblX2 x 3 + oblX6 x 3 - 1) • (x 6 - x 1)⟫ := by
    rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
  have hmul : 0 < oblX2 x 3 * ⟪x 3 - x 6, w236 x t⟫ := by
    rw [← real_inner_smul_right, hconv, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    have h1 : 0 ≤ (1 - t) * ⟪x 3 - x 6, oblX0 x 3 • (x 0 - x 1) +
        (oblX2 x 3 + oblX6 x 3 - 1) • (x 6 - x 1)⟫ :=
      mul_nonneg (sub_nonneg.mpr ht_hi) hdiff_u.le
    have h2 : 0 ≤ (oblX2 x 3 - 1 + t) * ⟪x 3 - x 6, x 3 - x 6⟫ :=
      mul_nonneg (by linarith) hnorm_pos.le
    rcases lt_or_eq_of_le ht_hi with ht1 | rfl
    · have : 0 < (1 - t) * ⟪x 3 - x 6, oblX0 x 3 • (x 0 - x 1) +
          (oblX2 x 3 + oblX6 x 3 - 1) • (x 6 - x 1)⟫ :=
        mul_pos (sub_pos.mpr ht1) hdiff_u
      linarith
    · have : 0 < (oblX2 x 3 - 1 + 1) * ⟪x 3 - x 6, x 3 - x 6⟫ :=
        mul_pos (by linarith) hnorm_pos
      linarith
  have hpos : 0 < ⟪x 3 - x 6, w236 x t⟫ := pos_of_mul_pos_right hmul hb3_pos.le
  rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left] at hpos
  linarith

/-! ## GU3: Shared ray `E_* = x 4 - x 3` automatic `(2, false)` and `CoreWallE4` closure -/

/-- **GU3 (`c0164` shared ray `E_* = x 4 - x 3`):** under the positive Lemma-M cone
`x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)` (`τ > 0`) and `oblX6 x 3 < oblX6 x 4`,
`0 < ⟪-F.N 2, x 4 - x 3⟫` holds automatically. -/
theorem c0164_shared_f2_pos (F : S0xFac 9 s0x_S24 x)
    {σ τ : ℝ} (hτ : 0 < τ)
    (hrep : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0))
    (hc34 : oblX6 x 3 < oblX6 x 4) : 0 < ⟪-F.N 2, x 4 - x 3⟫ := by
  have T := type24OfFac F
  have h3_1 : x 3 - x 1 = (1 - σ - τ) • (x 0 - x 1) + σ • (x 4 - x 1) + τ • (x 5 - x 1) := by
    calc x 3 - x 1 = (x 3 - x 0) + (x 0 - x 1) := by abel
      _ = σ • (x 4 - x 0) + τ • (x 5 - x 0) + (x 0 - x 1) := by rw [hrep]
      _ = (1 - σ - τ) • (x 0 - x 1) + σ • (x 4 - x 1) + τ • (x 5 - x 1) := by module
  have hc_lin : oblX6 x 3 = σ * oblX6 x 4 + τ * oblX6 x 5 := by
    have hev := fac_eval F 0 3
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at hev
    have h06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    have h04 := fac_eval F 0 4
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at h04
    have h05 := fac_eval F 0 5
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at h05
    have h0_rep : F.f 0 (x 3) = σ * F.f 0 (x 4) + τ * F.f 0 (x 5) := by
      have := congrArg (fun v => ⟪F.N 0, v⟫) h3_1
      simp only [inner_add_right, real_inner_smul_right] at this
      rw [← F.hN 0 (x 3) (x 1), ← F.hN 0 (x 0) (x 1), ← F.hN 0 (x 4) (x 1),
        ← F.hN 0 (x 5) (x 1), F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_zero] at this
      linarith
    have hmul : oblX6 x 3 * F.f 0 (x 6) =
        (σ * oblX6 x 4 + τ * oblX6 x 5) * F.f 0 (x 6) := by
      linear_combination -hev + h0_rep + σ * h04 + τ * h05
    exact mul_right_cancel₀ h06.ne hmul
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hσ_lt : σ < 1 := by
    have : σ * oblX6 x 4 < oblX6 x 4 := by nlinarith
    exact (mul_lt_iff_lt_one_left hc4).mp this
  have h2_rep : F.f 2 (x 3) = σ * F.f 2 (x 4) := by
    have := congrArg (fun v => ⟪F.N 2, v⟫) h3_1
    simp only [inner_add_right, real_inner_smul_right] at this
    rw [← F.hN 2 (x 3) (x 1), ← F.hN 2 (x 0) (x 1), ← F.hN 2 (x 4) (x 1),
      ← F.hN 2 (x 5) (x 1), F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at this
    linarith
  have h24 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  rw [inner_neg_left, ← F.hN 2 (x 4) (x 3), h2_rep]
  have : -(F.f 2 (x 4) - σ * F.f 2 (x 4)) = (1 - σ) * (-F.f 2 (x 4)) := by ring
  rw [this]
  exact mul_pos (sub_pos.mpr hσ_lt) (neg_pos.mpr h24)

/-- **GU3 (`CoreWallE4` closure on `c0164.t8_43_63` under `CbarIn` and Lemma-M):**
combines `0164-NoCrown14` (`not_wallE_c0164t8_of_not_crown06`) and `c0164_shared_f2_pos`,
requiring only `c3 < c4`, `b4 < b3`, `a3 < a4`, distinct adjacent depths on `![0, 1, 6, 4]`,
and `¬ Crown_06` at `E0 = x 4 - x 3`. -/
theorem not_coreWallE4_of_c0164t8_OB1 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {σ τ : ℝ} (hτ : 0 < τ)
    (hrep : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0))
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫)
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫)) :
    ¬ CoreWallE4 x F := by
  have hf2 := c0164_shared_f2_pos F hτ hrep hc34
  have hw := not_wallE_c0164t8_of_not_crown06 F hC hc34 hb43 ha34 hf2 h01 h16 h64 h40 hnc06
  exact fun hCW => hw hCW.1.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-! ## Joint rational satisfiability examples -/

/-- **GU1 satisfiability:** all hypotheses of `not_wallE_c0164t8_of_not_crown06` (and
`no_crown14_0164`) hold jointly on `x 3 = (1/2, 2, 1/2)`, `x 4 = (2, 1/2, 1)`, `x 5 = (1, 1, 1/2)`. -/
example :
    ∃ x : Fin 7 → ℝ³,
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 ∧
      CbarIn x ∧
      oblX6 x 3 < oblX6 x 4 ∧ oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 3 < oblX0 x 4 ∧
      ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫ ∧
      ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫ ∧
      ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫ ∧
      ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫ ∧
      ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
         min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫) := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1, 0]
  let e6 : ℝ³ := !₂[0, 0, 1]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/2 : ℝ) • e0 + (2 : ℝ) • e2 + (1/2 : ℝ) • e6,
    (2 : ℝ) • e0 + (1/2 : ℝ) • e2 + e6,
    e0 + e2 + (1/2 : ℝ) • e6,
    e6]
  refine ⟨x, ?_⟩
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hdet : det3 e0 e2 e6 = 1 := by
    simp [det3, cross, e0, e2, e6]
    left
    simp [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  have hdet3_s : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 1 := by
    rw [hx0, hx2, hx6, hdet]
  have hsub3 : x 3 - x 1 = (1/2 : ℝ) • e0 + (2 : ℝ) • e2 + (1/2 : ℝ) • e6 := by simp [x]
  have hsub4 : x 4 - x 1 = (2 : ℝ) • e0 + (1/2 : ℝ) • e2 + e6 := by simp [x]
  have hsub5 : x 5 - x 1 = e0 + e2 + (1/2 : ℝ) • e6 := by simp [x]
  have h3a : oblX0 x 3 = 1/2 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]
  have h3b : oblX2 x 3 = 2 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]
  have h3c : oblX6 x 3 = 1/2 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]
  have h4a : oblX0 x 4 = 2 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]
  have h4b : oblX2 x 4 = 1/2 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]
  have h4c : oblX6 x 4 = 1 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have h5a : oblX0 x 5 = 1 := by simp [oblX0, det24, vol3, hsub5, hx0, hx2, hx6, e0, e2, e6]
  have h5b : oblX2 x 5 = 1 := by simp [oblX2, det24, vol3, hx0, hsub5, hx2, hx6, e0, e2, e6]
  have h5c : oblX6 x 5 = 1/2 := by simp [oblX6, det24, vol3, hx0, hx2, hsub5, hx6, e0, e2, e6]
  have hE0 : x 4 - x 3 = !₂[3/2, -3/2, 1/2] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  rw [hE0]
  refine ⟨by rw [hdet3_s]; norm_num, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [omega3, h3a, h3b, h3c]; norm_num
  · simp [omega4, h4a, h4b, h4c]
  · simp [omega5, h5a, h5b, h5c]
  · simp [Delta24, omega3, omega4, omega5, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c]; norm_num
  · rw [h3c, h4c]; norm_num
  · rw [h4b, h3b]; norm_num
  · rw [h3a, h4a]; norm_num
  · simp [x, e0, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [x, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- **GU2 & GU3 satisfiability:** `CbarIn x`, `H24K.SAT.OB1 x`, positive Lemma-M
(`σ = 1/2, τ = 3/4`), `1 < oblX2 x 3` (`b3 = 7/4`), `oblX6 x 3 < oblX6 x 4` (`c3 = 11/8 < 2 = c4`),
and `z_3(u_raw) > z_6(u_raw)` hold jointly on `x 3 = (3/2, 7/4, 11/8)`, `x 4 = (2, 1/2, 2)`,
`x 5 = (1, 2, 1/2)`. -/
example :
    ∃ x : Fin 7 → ℝ³,
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 ∧
      CbarIn x ∧ H24K.SAT.OB1 x ∧
      (∃ σ τ : ℝ, 0 < σ ∧ 0 < τ ∧ 1 < σ + τ ∧
        x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)) ∧
      1 < oblX2 x 3 ∧ oblX6 x 3 < oblX6 x 4 ∧
      ⟪x 6 - x 1, oblX0 x 3 • (x 0 - x 1) +
          (oblX2 x 3 + oblX6 x 3 - 1) • (x 6 - x 1)⟫ <
        ⟪x 3 - x 1, oblX0 x 3 • (x 0 - x 1) +
          (oblX2 x 3 + oblX6 x 3 - 1) • (x 6 - x 1)⟫ := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1, 0]
  let e6 : ℝ³ := !₂[0, 0, 1]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (3/2 : ℝ) • e0 + (7/4 : ℝ) • e2 + (11/8 : ℝ) • e6,
    (2 : ℝ) • e0 + (1/2 : ℝ) • e2 + (2 : ℝ) • e6,
    e0 + (2 : ℝ) • e2 + (1/2 : ℝ) • e6,
    e6]
  refine ⟨x, ?_⟩
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hdet : det3 e0 e2 e6 = 1 := by
    simp [det3, cross, e0, e2, e6]
    left
    simp [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  have hdet3_s : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 1 := by
    rw [hx0, hx2, hx6, hdet]
  have hsub3 : x 3 - x 1 = (3/2 : ℝ) • e0 + (7/4 : ℝ) • e2 + (11/8 : ℝ) • e6 := by simp [x]
  have hsub4 : x 4 - x 1 = (2 : ℝ) • e0 + (1/2 : ℝ) • e2 + (2 : ℝ) • e6 := by simp [x]
  have hsub5 : x 5 - x 1 = e0 + (2 : ℝ) • e2 + (1/2 : ℝ) • e6 := by simp [x]
  have h3a : oblX0 x 3 = 3/2 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]
  have h3b : oblX2 x 3 = 7/4 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]
  have h3c : oblX6 x 3 = 11/8 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]
  have h4a : oblX0 x 4 = 2 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]
  have h4b : oblX2 x 4 = 1/2 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]
  have h4c : oblX6 x 4 = 2 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have h5a : oblX0 x 5 = 1 := by simp [oblX0, det24, vol3, hsub5, hx0, hx2, hx6, e0, e2, e6]
  have h5b : oblX2 x 5 = 2 := by simp [oblX2, det24, vol3, hx0, hsub5, hx2, hx6, e0, e2, e6]
  have h5c : oblX6 x 5 = 1/2 := by simp [oblX6, det24, vol3, hx0, hx2, hsub5, hx6, e0, e2, e6]
  refine ⟨by rw [hdet3_s]; norm_num, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨1/2, 3/4, by norm_num, by norm_num, by norm_num, ?_⟩, ?_, ?_, ?_⟩
  · simp [omega3, h3a, h3b, h3c]; norm_num
  · simp [omega4, h4a, h4b, h4c]; norm_num
  · simp [omega5, h5a, h5b, h5c]
  · simp [Delta24, omega3, omega4, omega5, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c]; norm_num
  · simp [x, e0, e2, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [x, e0, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [x, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  · rw [h3b]; norm_num
  · rw [h3c, h4c]; norm_num
  · rw [h3a, h3b, h3c, hsub3, hx0, hx6]
    simp [e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

end Minimality.T24.Cell
