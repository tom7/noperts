module

public import Minimality.CircleViews2
public import Minimality.ChainTails13

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# ChainTails14 — G10DU (`c236:flip_f8+e-` and `c012:tie_02-e-`) exact alignments, facings, and depth identities (`HT266`)

1. **View `V1 = c236:flip_f8+e-`** (`u₁ := orientSign x • cross (F.N 7) (F.N 8)`):
   - Alignment `u₁ = c • (x 3 - x 6)` (`c ≠ 0`; `0 < c` when `0 < ⟪u₁, x 3 - x 6⟫`).
   - Exact facings forced by `S0xFac 9 s0x_S24 x`: `N₇.u₁ = 0`, `N₈.u₁ = 0`, `N₁.u₁ < 0`,
     `N₃.u₁ > 0`, `N₄.u₁ < 0`, `N₅.u₁ < 0`, `N₆.u₁ > 0`, and depth `z₃ > z₆`.
2. **View `V2 = c012:tie_02-e-`** (`u₂ := orientSign x • cross (F.N 0) (x 2 - x 0)`):
   - Exact alignment `u₂ = c • V012 x` with `0 < c` under `OB1 x`.
   - Exact facings at `V012 x` under `OB1 x` and `BoxL1a x F`:
     `N₀.V012 = 0`, `N₁.V012 < 0`, `N₅.V012 < 0`, `N₂.V012 > 0`, `N₄.V012 ≤ 0`, `N₇.V012 ≤ 0`.
   - Exact depth-order identities at `V012 x` under `OB1 x` (positive-term `A342` style):
     `z₀ = z₂`, `z₀ > z₁`, `z₂ > z₁`, `z₀ > z₆`, `z₂ > z₆`, and level-1 tie-break `⟪x 2 - x 0, v₁⟫ > 0`.
-/

namespace Minimality.ChainTails14

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.CircleViews2

/-! ### 1. View `V1 = c236:flip_f8+e-`: alignment `u₁ ∝ x 3 - x 6` and exact facings -/

/-- `u₁ := orientSign x • cross (F.N 7) (F.N 8)` is parallel to `x 3 - x 6` (`3, 6 ∈ S 7 ∩ S 8`). -/
public theorem v1_u0_smul_x36 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ∃ c : ℝ, c ≠ 0 ∧ orientSign x • Minimality.cross (F.N 7) (F.N 8) = c • (x 3 - x 6) := by
  have hcr : Minimality.cross (F.N 7) (F.N 8) ≠ 0 := cross_n7_n8_ne_zero F
  obtain ⟨l, hl⟩ := edge_smul_cross F (i := 6) (j := 3) (a := 7) (b := 8)
    (by decide) (by decide) (by decide) (by decide) hcr
  have hl_ne : l ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hl
    have h73 : F.f 7 (x 3) = 0 := F.zero 7 3 (by decide)
    have h76 : F.f 7 (x 6) = 0 := F.zero 7 6 (by decide)
    have h03 : F.f 0 (x 3) < 0 := F.neg 0 3 (by decide)
    have h06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    have h13 : F.f 1 (x 3) < 0 := F.neg 1 3 (by decide)
    have h16 : F.f 1 (x 6) = 0 := F.zero 1 6 (by decide)
    have h1_36 : ⟪F.N 1, x 3 - x 6⟫ = F.f 1 (x 3) := by rw [F.inner_sub, h16, sub_zero]
    rw [hl, inner_zero_right] at h1_36
    linarith
  refine ⟨orientSign x / l, div_ne_zero (orientSign_ne_zero x) hl_ne, ?_⟩
  rw [hl, smul_smul, div_mul_cancel₀ _ hl_ne]

public theorem v1_u0_pos_smul_x36 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hpos : 0 < ⟪x 3 - x 6, orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫) :
    ∃ c : ℝ, 0 < c ∧ orientSign x • Minimality.cross (F.N 7) (F.N 8) = c • (x 3 - x 6) := by
  obtain ⟨c, _, hc⟩ := v1_u0_smul_x36 F
  rw [hc, real_inner_smul_right] at hpos
  have hnn : 0 ≤ ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_nonneg
  have hc_pos : 0 < c := by nlinarith
  exact ⟨c, hc_pos, hc⟩

public theorem v1_f7_eq_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫ = 0 := by
  obtain ⟨c, _, hc⟩ := v1_u0_smul_x36 F
  rw [hc, real_inner_smul_right, F.inner_sub, F.zero 7 3 (by decide), F.zero 7 6 (by decide),
    sub_self, mul_zero]

public theorem v1_f8_eq_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 8, orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫ = 0 := by
  obtain ⟨c, _, hc⟩ := v1_u0_smul_x36 F
  rw [hc, real_inner_smul_right, F.inner_sub, F.zero 8 3 (by decide), F.zero 8 6 (by decide),
    sub_self, mul_zero]

public theorem v1_f1_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hpos : 0 < ⟪x 3 - x 6, orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫) :
    ⟪F.N 1, orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫ < 0 := by
  obtain ⟨c, hc0, hc⟩ := v1_u0_pos_smul_x36 F hpos
  rw [hc, real_inner_smul_right, F.inner_sub, F.zero 1 6 (by decide), sub_zero]
  exact mul_neg_of_pos_of_neg hc0 (F.neg 1 3 (by decide))

public theorem v1_f3_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hpos : 0 < ⟪x 3 - x 6, orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫) :
    0 < ⟪F.N 3, orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫ := by
  obtain ⟨c, hc0, hc⟩ := v1_u0_pos_smul_x36 F hpos
  rw [hc, real_inner_smul_right, F.inner_sub, F.zero 3 3 (by decide), zero_sub]
  exact mul_pos hc0 (neg_pos.mpr (F.neg 3 6 (by decide)))

public theorem v1_f4_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hpos : 0 < ⟪x 3 - x 6, orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫) :
    ⟪F.N 4, orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫ < 0 := by
  obtain ⟨c, hc0, hc⟩ := v1_u0_pos_smul_x36 F hpos
  rw [hc, real_inner_smul_right, F.inner_sub, F.zero 4 6 (by decide), sub_zero]
  exact mul_neg_of_pos_of_neg hc0 (F.neg 4 3 (by decide))

public theorem v1_f5_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hpos : 0 < ⟪x 3 - x 6, orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫) :
    ⟪F.N 5, orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫ < 0 := by
  obtain ⟨c, hc0, hc⟩ := v1_u0_pos_smul_x36 F hpos
  rw [hc, real_inner_smul_right, F.inner_sub, F.zero 5 6 (by decide), sub_zero]
  exact mul_neg_of_pos_of_neg hc0 (F.neg 5 3 (by decide))

public theorem v1_f6_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hpos : 0 < ⟪x 3 - x 6, orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫) :
    0 < ⟪F.N 6, orientSign x • Minimality.cross (F.N 7) (F.N 8)⟫ := by
  obtain ⟨c, hc0, hc⟩ := v1_u0_pos_smul_x36 F hpos
  rw [hc, real_inner_smul_right, F.inner_sub, F.zero 6 3 (by decide), zero_sub]
  exact mul_pos hc0 (neg_pos.mpr (F.neg 6 6 (by decide)))

/-! ### 2. View `V2 = c012:tie_02-e-`: alignment `u₂ ∝ V012 x`, facings, and depth identities -/

private theorem gm_00_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Gm x 0 0 := by
  have heq : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]
  have hne : x 0 - x 1 ≠ 0 := by
    intro h0
    have h1 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by rw [h0, inner_zero_right]
    have h2 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
      rw [F.inner_sub, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self]
    have h3 : ⟪F.N 5, x 0 - x 1⟫ = F.f 5 (x 0) := by
      rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]
    rw [h0, inner_zero_right] at h3
    linarith [F.neg 5 0 (by decide)]
  rw [heq]; exact real_inner_self_pos.mpr hne

private theorem gm_11_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Gm x 1 1 := by
  have heq : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]
  have hne : x 2 - x 1 ≠ 0 := by
    intro h0
    have h3 : ⟪F.N 1, x 2 - x 1⟫ = F.f 1 (x 2) := by
      rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero]
    rw [h0, inner_zero_right] at h3
    linarith [F.neg 1 2 (by decide)]
  rw [heq]; exact real_inner_self_pos.mpr hne

private theorem gm_01_le {x : Fin 7 → ℝ³} (hOB : OB1 x) : Gm x 0 1 ≤ 0 := by
  have heq : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]
  rw [heq]; exact hOB.1

private theorem gm_02_le {x : Fin 7 → ℝ³} (hOB : OB1 x) : Gm x 0 2 ≤ 0 := by
  have heq : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]
  rw [heq]; exact hOB.2.1

private theorem gm_12_le {x : Fin 7 → ℝ³} (hOB : OB1 x) : Gm x 1 2 ≤ 0 := by
  have heq : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]
  rw [heq]; exact hOB.2.2

private theorem gm_00_sub_01_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hOB : OB1 x) :
    0 < Gm x 0 0 - Gm x 0 1 := by
  linarith [gm_00_pos F, gm_01_le hOB]

private theorem gm_11_sub_01_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hOB : OB1 x) :
    0 < Gm x 1 1 - Gm x 0 1 := by
  linarith [gm_11_pos F, gm_01_le hOB]

private theorem gm_m22_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < M22_012 x := by
  rw [M22_012_eq]
  have hE_ne : (frameE x 1 0 2 6).det ≠ 0 := frameE_det_ne_of_fac F
  have hcr01 : Minimality.cross (x 0 - x 1) (x 2 - x 1) ≠ 0 := by
    intro h0
    have hd : (frameE x 1 0 2 6).det = 0 := by
      have h1 : (frameE x 1 0 2 6).det = Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
        simp only [frameE, Matrix.det_fin_three, Minimality.det3_expand]
        dsimp [Matrix.of_apply]; ring
      rw [h1, Minimality.det3, h0, inner_zero_left]
    exact hE_ne hd
  have hcr_pos : 0 < ⟪Minimality.cross (x 0 - x 1) (x 2 - x 1),
      Minimality.cross (x 0 - x 1) (x 2 - x 1)⟫ := real_inner_self_pos.mpr hcr01
  have hg00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]
  have hg11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]
  have hg01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]
  have hid : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 =
      ⟪Minimality.cross (x 0 - x 1) (x 2 - x 1),
       Minimality.cross (x 0 - x 1) (x 2 - x 1)⟫ := by
    rw [hg00, hg11, hg01]
    simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    ring
  rw [hid]; exact hcr_pos

/-- `⟪F.N 0, V012 x⟫ = 0`. -/
public theorem v012_f0_eq_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 0, V012 x⟫ = 0 := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub, F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide),
    F.zero 0 2 (by decide)]
  ring

/-- `⟪x 2 - x 0, V012 x⟫ = 0` (`z₂ = z₀` tie at level 0). -/
public theorem v012_x20_eq_zero (x : Fin 7 → ℝ³) :
    ⟪x 2 - x 0, V012 x⟫ = 0 := by
  have hx20 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have hg00 : ⟪x 0 - x 1, x 0 - x 1⟫ = Gm x 0 0 := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]
  have hg11 : ⟪x 2 - x 1, x 2 - x 1⟫ = Gm x 1 1 := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]
  have hg01 : ⟪x 0 - x 1, x 2 - x 1⟫ = Gm x 0 1 := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]
  have hg10 : ⟪x 2 - x 1, x 0 - x 1⟫ = Gm x 0 1 := by rw [real_inner_comm, hg01]
  rw [hx20, V012_eq, inner_sub_left, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    hg00, hg11, hg01, hg10]
  ring

/-- `V012 x` is a positive multiple of `orientSign x • cross (F.N 0) (x 2 - x 0)` under `OB1 x`. -/
public theorem v2_u0_pos_smul_V012 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hOB : OB1 x) :
    ∃ c : ℝ, 0 < c ∧ orientSign x • Minimality.cross (F.N 0) (x 2 - x 0) = c • V012 x := by
  have hcr : Minimality.cross (F.N 0) (x 2 - x 0) ≠ 0 := cross_n0_x20_ne_zero F
  obtain ⟨l, hl⟩ := exists_smul_cross (d := V012 x) hcr
    ((real_inner_comm _ _).trans (v012_f0_eq_zero F))
    ((real_inner_comm _ _).trans (v012_x20_eq_zero x))
  have hAB : 0 < (Gm x 1 1 - Gm x 0 1) + (Gm x 0 0 - Gm x 0 1) :=
    add_pos (gm_11_sub_01_pos F hOB) (gm_00_sub_01_pos F hOB)
  -- Compute `det3 (F.N 0) (x 2 - x 0) (V012 x) = l * |cross (F.N 0) (x 2 - x 0)|^2`
  have hdet_lhs : Minimality.det3 (F.N 0) (x 2 - x 0) (V012 x) =
      l * ⟪Minimality.cross (F.N 0) (x 2 - x 0), Minimality.cross (F.N 0) (x 2 - x 0)⟫ := by
    rw [hl, Minimality.det3, real_inner_smul_right]
  -- Also `F.N 0` is orthogonal to `x 0 - x 1` and `x 2 - x 1`, so `F.N 0 = α • cross (x 0 - x 1) (x 2 - x 1)`
  have hE_ne : (frameE x 1 0 2 6).det ≠ 0 := frameE_det_ne_of_fac F
  have hcr01 : Minimality.cross (x 0 - x 1) (x 2 - x 1) ≠ 0 := by
    intro h0
    have hd : (frameE x 1 0 2 6).det = 0 := by
      have h1 : (frameE x 1 0 2 6).det = Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
        simp only [frameE, Matrix.det_fin_three, Minimality.det3_expand]
        dsimp [Matrix.of_apply]; ring
      rw [h1, Minimality.det3, h0, inner_zero_left]
    exact hE_ne hd
  have hn0_0 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_self]
  have hn0_1 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self]
  obtain ⟨α, hα⟩ := exists_smul_cross hcr01 hn0_0 hn0_1
  have hf06 : ⟪F.N 0, x 6 - x 1⟫ = F.f 0 (x 6) := by
    rw [F.inner_sub, F.zero 0 1 (by decide), sub_zero]
  have hα_det : α * (frameE x 1 0 2 6).det = F.f 0 (x 6) := by
    have h1 : (frameE x 1 0 2 6).det = ⟪Minimality.cross (x 0 - x 1) (x 2 - x 1), x 6 - x 1⟫ := by
      simp only [frameE, Matrix.det_fin_three, Minimality.det3, Minimality.det3_expand,
        Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      dsimp [Matrix.of_apply]; ring
    rw [h1, ← real_inner_smul_left, ← hα, hf06]
  have hdet_rhs : Minimality.det3 (F.N 0) (x 2 - x 0) (V012 x) =
      (-α) * ((Gm x 1 1 - Gm x 0 1) + (Gm x 0 0 - Gm x 0 1)) *
        ⟪Minimality.cross (x 0 - x 1) (x 2 - x 1),
          Minimality.cross (x 0 - x 1) (x 2 - x 1)⟫ := by
    rw [hα, V012_eq]
    simp only [Minimality.det3_expand, Minimality.cross, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
      PiLp.sub_apply, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    ring
  have hcr01_pos : 0 < ⟪Minimality.cross (x 0 - x 1) (x 2 - x 1),
      Minimality.cross (x 0 - x 1) (x 2 - x 1)⟫ := real_inner_self_pos.mpr hcr01
  have hcr_pos : 0 < ⟪Minimality.cross (F.N 0) (x 2 - x 0),
      Minimality.cross (F.N 0) (x 2 - x 0)⟫ := real_inner_self_pos.mpr hcr
  have hf06_neg : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have hsign : 0 < orientSign x * l := by
    have h1 : orientSign x * l * ⟪Minimality.cross (F.N 0) (x 2 - x 0),
        Minimality.cross (F.N 0) (x 2 - x 0)⟫ =
      (-(orientSign x * α)) * ((Gm x 1 1 - Gm x 0 1) + (Gm x 0 0 - Gm x 0 1)) *
        ⟪Minimality.cross (x 0 - x 1) (x 2 - x 1),
          Minimality.cross (x 0 - x 1) (x 2 - x 1)⟫ := by
      have hdet_eq := hdet_lhs.symm.trans hdet_rhs
      rw [mul_assoc, hdet_eq]; ring
    have ho_α : 0 < -(orientSign x * α) := by
      unfold orientSign
      rcases lt_or_gt_of_ne hE_ne with hlt | hgt
      · simp only [not_lt.mpr hlt.le, ↓reduceIte]
        nlinarith [hα_det, hf06_neg]
      · simp only [hgt, ↓reduceIte]
        nlinarith [hα_det, hf06_neg]
    have hprod : 0 < (-(orientSign x * α)) * ((Gm x 1 1 - Gm x 0 1) + (Gm x 0 0 - Gm x 0 1)) *
        ⟪Minimality.cross (x 0 - x 1) (x 2 - x 1),
         Minimality.cross (x 0 - x 1) (x 2 - x 1)⟫ :=
      mul_pos (mul_pos ho_α hAB) hcr01_pos
    nlinarith
  have hl_ne : l ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsign; linarith
  refine ⟨orientSign x / l, ?_, ?_⟩
  · have hsq : 0 < l * l := mul_self_pos.mpr hl_ne
    have : orientSign x / l = (orientSign x * l) / (l * l) := by field_simp
    rw [this]
    exact div_pos hsign hsq
  · rw [hl, smul_smul, div_mul_cancel₀ _ hl_ne]

/-- `⟪F.N 1, V012 x⟫ = (Gm x 0 0 - Gm x 0 1) * F.f 1 (x 2) < 0` under `OB1 x`. -/
public theorem v012_f1_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hOB : OB1 x) :
    ⟪F.N 1, V012 x⟫ < 0 := by
  have heq : ⟪F.N 1, V012 x⟫ = (Gm x 0 0 - Gm x 0 1) * F.f 1 (x 2) := by
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.inner_sub, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self, sub_zero]
    ring
  rw [heq]
  exact mul_neg_of_pos_of_neg (gm_00_sub_01_pos F hOB) (F.neg 1 2 (by decide))

/-- `⟪F.N 5, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * F.f 5 (x 0) < 0` under `OB1 x`. -/
public theorem v012_f5_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hOB : OB1 x) :
    ⟪F.N 5, V012 x⟫ < 0 := by
  have heq : ⟪F.N 5, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * F.f 5 (x 0) := by
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self, sub_zero]
    ring
  rw [heq]
  exact mul_neg_of_pos_of_neg (gm_11_sub_01_pos F hOB) (F.neg 5 0 (by decide))

/-- `⟪F.N 2, V012 x⟫ = (-F.f 2 (x 1)) * ((Gm x 1 1 - Gm x 0 1) + (Gm x 0 0 - Gm x 0 1)) > 0`
under `OB1 x`. -/
public theorem v012_f2_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hOB : OB1 x) :
    0 < ⟪F.N 2, V012 x⟫ := by
  have heq : ⟪F.N 2, V012 x⟫ = (-F.f 2 (x 1)) * ((Gm x 1 1 - Gm x 0 1) + (Gm x 0 0 - Gm x 0 1)) := by
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.inner_sub, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
    ring
  rw [heq]
  exact mul_pos (neg_pos.mpr (F.neg 2 1 (by decide)))
    (add_pos (gm_11_sub_01_pos F hOB) (gm_00_sub_01_pos F hOB))

/-- `⟪F.N 4, V012 x⟫ ≤ 0` and `⟪F.N 7, V012 x⟫ ≤ 0` directly from `BoxL1a x F`. -/
public theorem v012_f4_f7_le_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hL1a : BoxL1a x F) :
    ⟪F.N 4, V012 x⟫ ≤ 0 ∧ ⟪F.N 7, V012 x⟫ ≤ 0 := by
  exact ⟨hL1a.1.1, hL1a.1.2⟩

/-- `z₀ - z₁ = ⟪x 0 - x 1, V012 x⟫ = M22_012 x > 0`. -/
public theorem v012_z0_gt_z1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪x 0 - x 1, V012 x⟫ := by
  have heq : ⟪x 0 - x 1, V012 x⟫ = M22_012 x := by
    have hg00 : ⟪x 0 - x 1, x 0 - x 1⟫ = Gm x 0 0 := by
      simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
        PiLp.inner_apply]
    have hg01 : ⟪x 0 - x 1, x 2 - x 1⟫ = Gm x 0 1 := by
      simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
        PiLp.inner_apply]
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hg00, hg01, M22_012_eq]
    ring
  rw [heq]; exact gm_m22_pos F

/-- `z₂ - z₁ = ⟪x 2 - x 1, V012 x⟫ = M22_012 x > 0`. -/
public theorem v012_z2_gt_z1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪x 2 - x 1, V012 x⟫ := by
  rw [show x 2 - x 1 = (x 2 - x 0) + (x 0 - x 1) by abel, inner_add_left,
    v012_x20_eq_zero, zero_add]
  exact v012_z0_gt_z1 F

/-- `z₀ - z₆ = M22_012 x + (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) > 0`
under `OB1 x`. -/
public theorem v012_z0_gt_z6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hOB : OB1 x) :
    0 < ⟪x 0 - x 6, V012 x⟫ := by
  have hx06 : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
  have hg00 : ⟪x 0 - x 1, x 0 - x 1⟫ = Gm x 0 0 := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]
  have hg01 : ⟪x 0 - x 1, x 2 - x 1⟫ = Gm x 0 1 := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]
  have hg20 : ⟪x 6 - x 1, x 0 - x 1⟫ = Gm x 0 2 := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]; ring
  have hg21 : ⟪x 6 - x 1, x 2 - x 1⟫ = Gm x 1 2 := by
    simp [Gm, Minimality.CoverOB1.frameGram, frameE, Matrix.mul_apply, Fin.sum_univ_three,
      PiLp.inner_apply]; ring
  have heq : ⟪x 0 - x 6, V012 x⟫ =
      M22_012 x + ((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2)) := by
    rw [hx06, inner_sub_left, V012_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hg00, hg01, hg20, hg21, M22_012_eq]
    ring
  rw [heq]
  have hm := gm_m22_pos F
  have h1 := mul_nonneg (gm_11_sub_01_pos F hOB).le (neg_nonneg.mpr (gm_02_le hOB))
  have h2 := mul_nonneg (gm_00_sub_01_pos F hOB).le (neg_nonneg.mpr (gm_12_le hOB))
  linarith

/-- `z₂ - z₆ = ⟪x 2 - x 6, V012 x⟫ > 0` under `OB1 x`. -/
public theorem v012_z2_gt_z6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hOB : OB1 x) :
    0 < ⟪x 2 - x 6, V012 x⟫ := by
  rw [show x 2 - x 6 = (x 2 - x 0) + (x 0 - x 6) by abel, inner_add_left,
    v012_x20_eq_zero, zero_add]
  exact v012_z0_gt_z6 F hOB

/-- Level-1 tie-break at `V2 = c012:tie_02-e-`: `⟪x 2 - x 0, (N 0 × (x 2 - x 0)) × N 0⟫ > 0`. -/
public theorem v2_v1_x20_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪x 2 - x 0, Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)⟫ := by
  have hcr : Minimality.cross (F.N 0) (x 2 - x 0) ≠ 0 := cross_n0_x20_ne_zero F
  have heq : ⟪x 2 - x 0, Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)⟫ =
      ⟪Minimality.cross (F.N 0) (x 2 - x 0), Minimality.cross (F.N 0) (x 2 - x 0)⟫ := by
    simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    ring
  rw [heq]
  exact real_inner_self_pos.mpr hcr

end Minimality.ChainTails14
