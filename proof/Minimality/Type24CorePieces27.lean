module

public import Minimality.Type24CorePieces17
public import Minimality.Type24CorePieces26

/-!
# Type 24 Core Pieces 27 (Task HM)

Formalization of Carbon A101 (Section 2) and A102 (Sections 1-2) identities for `P.t5_21_61`
and the shared ray `025 ∩ 126` (`B0.t2(1/a₅)` vs twin `P.t5`):

- **A101 Thm 2.1 (`P.t5_21_61` endpoint identities):**
  With `hm_wP5L x := omega5 x • (x 2 - x 1) + (x 6 - x 1)` and
  `hm_wP5R x := (x 2 - x 1) + omega4 x • (x 6 - x 1)`:
  - `hm_wP5L_decomp`, `hm_wP5R_decomp`: exact vector decompositions.
  - `hm_N3_wP5L`, `hm_N3_wP5R`: `c₅ ⟪F.N 3, wP5L⟫ = (1 - a₅)(-F.f 3 (x 2))` and
    `b₄ ⟪F.N 3, wP5R⟫ = (1 - a₄)(-F.f 3 (x 6))`.
  - `hm_N8_wP5R_eq`, `hm_N8_wP5R_pos`: `b₄ ⟪F.N 8, wP5R⟫ = a₄(-F.f 8 (x 0)) > 0` unconditionally.
  - `hm_pt5W_N3_nonpos_of_ge`, `hm_pt5W_N3_neg_of_gt`: facet-window emptiness on `[l_L, l_R]`
    when `a₄ ≥ 1 ∧ a₅ ≥ 1` (and strict `< 0` when additionally `a₄ > 1 ∨ a₅ > 1`).
- **A102 Thm 1.2 (Rim reduction at `wP5R`):**
  With `Z v := ⟪x v - x 1, hm_wP5R x⟫`:
  - `hm_wP5R_Z4_identities`: `a₄(Z 4 - Z 0) + (1 - a₄)(Z 4 - Z 6) = b₄ ⟪wP5R, wP5R⟫`.
  - `hm_wP5R_Z4_gt_min`: for `a₄ ≤ 1`, `min (Z 0) (Z 6) < Z 4` unconditionally (killing `{4, 2}` and `{4, 5}`).
  - `hm_wP5R_Z5_gt_Z0_of_Z6_lt_Z2`: under `OB1 x`, `0 < omega4 x`, `1 < omega4 x * omega5 x`,
    `a₅ ≤ 1`, and `Z 6 < Z 2`, we have `Z 0 < Z 5` (killing `{6, 5}`).
  - `hm_wP5R_rim5OK_of_remaining`: under `a₄ ≤ 1`, `a₅ ≤ 1`, `OB1 x`, `0 < omega4 x`,
    `1 < omega4 x * omega5 x`, `Rim5OK` reduces to the 5 adjacent `≠` guards and
    `¬ (Z 6 < Z 4 ∧ Z 6 < Z 2)` (`{0, 6}`) and `¬ (Z 2 < Z 6 ∧ Z 2 < Z 5)` (`{0, 2}`).
- **A102 Thm 2.1 (Shared ray `025 ∩ 126`):**
  - `hm_shared_ray`: `a₅ • t2W x (1 / a₅) = c₅ • hm_wP5L x` and `hm_wP5L x = hm_wP5R (x ∘ Sym.pi24)`.
  - `hm_N7_w25_pos`: `0 < ⟪F.N 7, hm_wP5L x⟫` unconditionally (`⟪F.N 7, w₂₅⟫ = (1 + omega5 x)(-F.f 7 (x 1))`).
  - `hm_N8_w25_formula`: `c₅ Δ_ab ⟪F.N 8, w₂₅⟫ = (c₅ Δ_ab + (a₅ + b₅ - 1)(a₄(1 - c₃) - a₃(1 - c₄)))(-F.f 8 (x 1))`.
- **Joint rational witness:** `hm_witness`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## Definitions (`hm_`-prefixed) -/

/-- `w_{P5,L} := ω₅ (x 2 - x 1) + (x 6 - x 1)` (the `025` cut on `P.t5_21_61`). -/
noncomputable def hm_wP5L (x : Fin 7 → ℝ³) : ℝ³ :=
  omega5 x • (x 2 - x 1) + (x 6 - x 1)

/-- `w_{P5,R} := (x 2 - x 1) + ω₄ (x 6 - x 1)` (the `046` cut on `P.t5_21_61`). -/
noncomputable def hm_wP5R (x : Fin 7 → ℝ³) : ℝ³ :=
  (x 2 - x 1) + omega4 x • (x 6 - x 1)

/-- Parametrization `(1 - l) • (x 2 - x 1) + l • (x 6 - x 1)` on `P.t5_21_61`. -/
noncomputable def hm_pt5W (x : Fin 7 → ℝ³) (l : ℝ) : ℝ³ :=
  (1 - l) • (x 2 - x 1) + l • (x 6 - x 1)

/-- `Δ_ab := a₄ b₃ - a₃ b₄`. -/
noncomputable def hm_deltaAB (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 4 * oblX2 x 3 - oblX0 x 3 * oblX2 x 4

/-! ## A101 Thm 2.1: `P.t5_21_61` endpoint identities -/

theorem hm_wP5L_decomp (F : S0xFac 9 s0x_S24 x) :
    oblX6 x 5 • hm_wP5L x = (x 5 - x 0) + (1 - oblX0 x 5) • (x 0 - x 2) := by
  let T := type24OfFac F
  have hc5 : oblX6 x 5 ≠ 0 := (T.X6_pos (v := 5) (by decide)).ne'
  have h5 : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
    linarith [T.eq5]
  have hrep : x 5 - x 1 =
      oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; abel
  calc
    oblX6 x 5 • hm_wP5L x
        = (oblX6 x 5 * omega5 x) • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
          rw [hm_wP5L, smul_add, smul_smul]
    _ = (oblX0 x 5 + oblX2 x 5 - 1) • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
          rw [mul_comm, h5]
    _ = (oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1)) -
          (x 0 - x 1) + (1 - oblX0 x 5) • ((x 0 - x 1) - (x 2 - x 1)) := by
          module
    _ = (x 5 - x 0) + (1 - oblX0 x 5) • (x 0 - x 2) := by
          rw [← hrep]; module

theorem hm_wP5R_decomp (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 4 • hm_wP5R x = (x 4 - x 6) - oblX0 x 4 • (x 0 - x 6) := by
  let T := type24OfFac F
  have h4 : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    linarith [T.eq4]
  have hrep : x 4 - x 1 =
      oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; abel
  calc
    oblX2 x 4 • hm_wP5R x
        = oblX2 x 4 • (x 2 - x 1) + (oblX2 x 4 * omega4 x) • (x 6 - x 1) := by
          rw [hm_wP5R, smul_add, smul_smul]
    _ = oblX2 x 4 • (x 2 - x 1) + (oblX0 x 4 + oblX6 x 4 - 1) • (x 6 - x 1) := by
          rw [mul_comm, h4]
    _ = (oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1)) -
          (x 6 - x 1) - oblX0 x 4 • ((x 0 - x 1) - (x 6 - x 1)) := by
          module
    _ = (x 4 - x 6) - oblX0 x 4 • (x 0 - x 6) := by
          rw [← hrep]; module

theorem hm_N3_wP5L (F : S0xFac 9 s0x_S24 x) :
    oblX6 x 5 * ⟪F.N 3, hm_wP5L x⟫ = (1 - oblX0 x 5) * (-F.f 3 (x 2)) := by
  have h := congrArg (fun v => ⟪F.N 3, v⟫) (hm_wP5L_decomp F)
  rw [real_inner_smul_right, inner_add_right, real_inner_smul_right,
    ← F.hN 3 (x 5) (x 0), ← F.hN 3 (x 0) (x 2),
    F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at h
  linarith

theorem hm_N3_wP5R (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 4 * ⟪F.N 3, hm_wP5R x⟫ = (1 - oblX0 x 4) * (-F.f 3 (x 6)) := by
  have h := congrArg (fun v => ⟪F.N 3, v⟫) (hm_wP5R_decomp F)
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    ← F.hN 3 (x 4) (x 6), ← F.hN 3 (x 0) (x 6),
    F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at h
  linarith

theorem hm_N8_wP5R_eq (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 4 * ⟪F.N 8, hm_wP5R x⟫ = oblX0 x 4 * (-F.f 8 (x 0)) := by
  have h := congrArg (fun v => ⟪F.N 8, v⟫) (hm_wP5R_decomp F)
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    ← F.hN 8 (x 4) (x 6), ← F.hN 8 (x 0) (x 6),
    F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at h
  linarith

theorem hm_N8_wP5R_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, hm_wP5R x⟫ := by
  let T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have ha4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hf0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have h := hm_N8_wP5R_eq F
  nlinarith

private lemma hm_neg_N2_pt5W_nonneg_iff (F : S0xFac 9 s0x_S24 x) (h5 : 0 < omega5 x) {l : ℝ}
    (hl : 0 ≤ ⟪-F.N 2, hm_pt5W x l⟫) : 1 / (1 + omega5 x) ≤ l := by
  have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have hf6 : F.f 2 (x 6) = (1 + omega5 x) * F.f 2 (x 1) := by
    let T := type24OfFac F
    have e5 := T.eval T.t025 5
    rw [T.t025.zero 5 (by decide), T.t025.zero 0 (by decide), T.t025.zero 2 (by decide)] at e5
    have h5_zero : T.t025.f (x 1) * (1 - oblX0 x 5 - oblX2 x 5 - oblX6 x 5) +
        oblX6 x 5 * T.t025.f (x 6) = 0 := by linarith [e5]
    have : oblX6 x 5 * (T.t025.f (x 6) - (1 + omega5 x) * T.t025.f (x 1)) = 0 := by
      linear_combination h5_zero + T.t025.f (x 1) * T.eq5
    rcases mul_eq_zero.1 this with h6 | h6
    · exfalso; linarith [T.X6_pos (v := 5) (by decide)]
    · exact sub_eq_zero.1 h6
  have hn2_21 : ⟪F.N 2, x 2 - x 1⟫ = -F.f 2 (x 1) := by
    rw [← F.hN 2 (x 2) (x 1), F.zero 2 2 (by decide)]; ring
  have hn2_61 : ⟪F.N 2, x 6 - x 1⟫ = omega5 x * F.f 2 (x 1) := by
    rw [← F.hN 2 (x 6) (x 1), hf6]; ring
  rw [inner_neg_left, hm_pt5W, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hn2_21, hn2_61] at hl
  have h15 : 0 < 1 + omega5 x := by linarith
  have h_id : -((1 - l) * (-F.f 2 (x 1)) + l * (omega5 x * F.f 2 (x 1))) =
      ((1 + omega5 x) * l - 1) * (-F.f 2 (x 1)) := by ring
  rw [h_id] at hl
  have hnum : 0 ≤ (1 + omega5 x) * l - 1 := by nlinarith
  rw [div_le_iff₀ h15]; linarith

private lemma hm_neg_N4_pt5W_nonneg_iff (F : S0xFac 9 s0x_S24 x) (h4 : 0 < omega4 x) {l : ℝ}
    (hl : 0 ≤ ⟪-F.N 4, hm_pt5W x l⟫) : l ≤ omega4 x / (1 + omega4 x) := by
  let T := type24OfFac F
  have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have hf2 : F.f 4 (x 2) = (1 + omega4 x) * F.f 4 (x 1) := by
    have e4 := T.eval T.t046 4
    rw [T.t046.zero 4 (by decide), T.t046.zero 0 (by decide), T.t046.zero 6 (by decide)] at e4
    have h4_zero : T.t046.f (x 1) * (1 - oblX0 x 4 - oblX2 x 4 - oblX6 x 4) +
        oblX2 x 4 * T.t046.f (x 2) = 0 := by linarith [e4]
    have : oblX2 x 4 * (T.t046.f (x 2) - (1 + omega4 x) * T.t046.f (x 1)) = 0 := by
      linear_combination h4_zero + T.t046.f (x 1) * T.eq4
    rcases mul_eq_zero.1 this with h2 | h2
    · exfalso; linarith [T.X2_pos (v := 4) (by decide)]
    · exact sub_eq_zero.1 h2
  have hn4_21 : ⟪F.N 4, x 2 - x 1⟫ = omega4 x * F.f 4 (x 1) := by
    rw [← F.hN 4 (x 2) (x 1), hf2]; ring
  have hn4_61 : ⟪F.N 4, x 6 - x 1⟫ = -F.f 4 (x 1) := by
    rw [← F.hN 4 (x 6) (x 1), F.zero 4 6 (by decide)]; ring
  rw [inner_neg_left, hm_pt5W, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hn4_21, hn4_61] at hl
  have h14 : 0 < 1 + omega4 x := by linarith
  have h_id : -((1 - l) * (omega4 x * F.f 4 (x 1)) + l * (-F.f 4 (x 1))) =
      (omega4 x - (1 + omega4 x) * l) * (-F.f 4 (x 1)) := by ring
  rw [h_id] at hl
  have hnum : 0 ≤ omega4 x - (1 + omega4 x) * l := by nlinarith
  rw [le_div_iff₀ h14]; linarith

private lemma hm_seg_nonpos_of_ends {a b l0 l1 l : ℝ} (h0 : l0 ≤ l) (h1 : l ≤ l1)
    (ha : (1 - l0) * a + l0 * b ≤ 0) (hb : (1 - l1) * a + l1 * b ≤ 0) :
    (1 - l) * a + l * b ≤ 0 := by
  rcases eq_or_lt_of_le (le_trans h0 h1) with heq | hlt
  · have : l = l0 := by linarith
    subst this; exact ha
  · have hne : l1 - l0 ≠ 0 := by linarith
    let t := (l - l0) / (l1 - l0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hid : (1 - l) * a + l * b = (1 - t) * ((1 - l0) * a + l0 * b) + t * ((1 - l1) * a + l1 * b) := by
      dsimp only [t]; field_simp; ring
    have hA := mul_nonpos_of_nonneg_of_nonpos ht1 ha
    have hB := mul_nonpos_of_nonneg_of_nonpos ht0 hb
    linarith

private lemma hm_seg_neg_of_ends {a b l0 l1 l : ℝ} (h0 : l0 ≤ l) (h1 : l ≤ l1)
    (ha : (1 - l0) * a + l0 * b < 0) (hb : (1 - l1) * a + l1 * b < 0) :
    (1 - l) * a + l * b < 0 := by
  rcases eq_or_lt_of_le (le_trans h0 h1) with heq | hlt
  · have : l = l0 := by linarith
    subst this; exact ha
  · have hne : l1 - l0 ≠ 0 := by linarith
    let t := (l - l0) / (l1 - l0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hid : (1 - l) * a + l * b = (1 - t) * ((1 - l0) * a + l0 * b) + t * ((1 - l1) * a + l1 * b) := by
      dsimp only [t]; field_simp; ring
    rcases eq_or_lt_of_le ht0 with ht0' | ht0'
    · rw [hid, ← ht0']; linarith
    · have hA := mul_nonpos_of_nonneg_of_nonpos ht1 ha.le
      have hB := mul_neg_of_pos_of_neg ht0' hb
      linarith

theorem hm_pt5W_N3_nonpos_of_ge (F : S0xFac 9 s0x_S24 x) (h4 : 0 < omega4 x) (h5 : 0 < omega5 x)
    (ha4 : 1 ≤ oblX0 x 4) (ha5 : 1 ≤ oblX0 x 5) {l : ℝ}
    (h2 : 0 ≤ ⟪-F.N 2, hm_pt5W x l⟫) (h4' : 0 ≤ ⟪-F.N 4, hm_pt5W x l⟫) :
    ⟪F.N 3, hm_pt5W x l⟫ ≤ 0 := by
  let T := type24OfFac F
  have hlL : 1 / (1 + omega5 x) ≤ l := hm_neg_N2_pt5W_nonneg_iff F h5 h2
  have hlR : l ≤ omega4 x / (1 + omega4 x) := hm_neg_N4_pt5W_nonneg_iff F h4 h4'
  have h14 : 0 < 1 + omega4 x := by linarith
  have h15 : 0 < 1 + omega5 x := by linarith
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hf32 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have hf36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have hL : ⟪F.N 3, hm_wP5L x⟫ ≤ 0 := by have := hm_N3_wP5L F; nlinarith
  have hR : ⟪F.N 3, hm_wP5R x⟫ ≤ 0 := by have := hm_N3_wP5R F; nlinarith
  have hL_pt : (1 - 1 / (1 + omega5 x)) * ⟪F.N 3, x 2 - x 1⟫ +
      (1 / (1 + omega5 x)) * ⟪F.N 3, x 6 - x 1⟫ ≤ 0 := by
    have heq : hm_pt5W x (1 / (1 + omega5 x)) = (1 / (1 + omega5 x)) • hm_wP5L x := by
      rw [hm_pt5W, hm_wP5L, smul_add, smul_smul]; congr 1; congr 1; field_simp; ring
    have := congrArg (fun v => ⟪F.N 3, v⟫) heq
    rw [hm_pt5W, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right] at this
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one h15.le) hL
  have hR_pt : (1 - omega4 x / (1 + omega4 x)) * ⟪F.N 3, x 2 - x 1⟫ +
      (omega4 x / (1 + omega4 x)) * ⟪F.N 3, x 6 - x 1⟫ ≤ 0 := by
    have heq : hm_pt5W x (omega4 x / (1 + omega4 x)) = (1 / (1 + omega4 x)) • hm_wP5R x := by
      rw [hm_pt5W, hm_wP5R, smul_add, smul_smul]; congr 1
      · congr 1; field_simp; ring
      · congr 1; field_simp
    have := congrArg (fun v => ⟪F.N 3, v⟫) heq
    rw [hm_pt5W, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right] at this
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one h14.le) hR
  rw [hm_pt5W, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact hm_seg_nonpos_of_ends hlL hlR hL_pt hR_pt

theorem hm_pt5W_N3_neg_of_gt (F : S0xFac 9 s0x_S24 x) (h4 : 0 < omega4 x) (h5 : 0 < omega5 x)
    (ha4 : 1 < oblX0 x 4) (ha5 : 1 < oblX0 x 5) {l : ℝ}
    (h2 : 0 ≤ ⟪-F.N 2, hm_pt5W x l⟫) (h4' : 0 ≤ ⟪-F.N 4, hm_pt5W x l⟫) :
    ⟪F.N 3, hm_pt5W x l⟫ < 0 := by
  let T := type24OfFac F
  have hlL : 1 / (1 + omega5 x) ≤ l := hm_neg_N2_pt5W_nonneg_iff F h5 h2
  have hlR : l ≤ omega4 x / (1 + omega4 x) := hm_neg_N4_pt5W_nonneg_iff F h4 h4'
  have h14 : 0 < 1 + omega4 x := by linarith
  have h15 : 0 < 1 + omega5 x := by linarith
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hf32 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have hf36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have hL : ⟪F.N 3, hm_wP5L x⟫ < 0 := by have := hm_N3_wP5L F; nlinarith
  have hR : ⟪F.N 3, hm_wP5R x⟫ < 0 := by have := hm_N3_wP5R F; nlinarith
  have hL_pt : (1 - 1 / (1 + omega5 x)) * ⟪F.N 3, x 2 - x 1⟫ +
      (1 / (1 + omega5 x)) * ⟪F.N 3, x 6 - x 1⟫ < 0 := by
    have heq : hm_pt5W x (1 / (1 + omega5 x)) = (1 / (1 + omega5 x)) • hm_wP5L x := by
      rw [hm_pt5W, hm_wP5L, smul_add, smul_smul]; congr 1; congr 1; field_simp; ring
    have := congrArg (fun v => ⟪F.N 3, v⟫) heq
    rw [hm_pt5W, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right] at this
    rw [this]
    exact mul_neg_of_pos_of_neg (div_pos zero_lt_one h15) hL
  have hR_pt : (1 - omega4 x / (1 + omega4 x)) * ⟪F.N 3, x 2 - x 1⟫ +
      (omega4 x / (1 + omega4 x)) * ⟪F.N 3, x 6 - x 1⟫ < 0 := by
    have heq : hm_pt5W x (omega4 x / (1 + omega4 x)) = (1 / (1 + omega4 x)) • hm_wP5R x := by
      rw [hm_pt5W, hm_wP5R, smul_add, smul_smul]; congr 1
      · congr 1; field_simp; ring
      · congr 1; field_simp
    have := congrArg (fun v => ⟪F.N 3, v⟫) heq
    rw [hm_pt5W, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right] at this
    rw [this]
    exact mul_neg_of_pos_of_neg (div_pos zero_lt_one h14) hR
  rw [hm_pt5W, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact hm_seg_neg_of_ends hlL hlR hL_pt hR_pt

/-! ## A102 Thm 1.2: Rim reduction at `hm_wP5R` -/

/-- `Z_v := ⟪x v - x 1, hm_wP5R x⟫`. -/
noncomputable def hm_Z (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ :=
  ⟪x v - x 1, hm_wP5R x⟫

theorem hm_wP5R_Z4_identities (F : S0xFac 9 s0x_S24 x) :
    (hm_Z x 4 - hm_Z x 0 =
        oblX2 x 4 * ⟪hm_wP5R x, hm_wP5R x⟫ + (1 - oblX0 x 4) * (hm_Z x 6 - hm_Z x 0)) ∧
    (hm_Z x 4 - hm_Z x 6 =
        oblX2 x 4 * ⟪hm_wP5R x, hm_wP5R x⟫ - oblX0 x 4 * (hm_Z x 6 - hm_Z x 0)) ∧
    (oblX0 x 4 * (hm_Z x 4 - hm_Z x 0) + (1 - oblX0 x 4) * (hm_Z x 4 - hm_Z x 6) =
        oblX2 x 4 * ⟪hm_wP5R x, hm_wP5R x⟫) := by
  have hZ26 : hm_Z x 2 + omega4 x * hm_Z x 6 = ⟪hm_wP5R x, hm_wP5R x⟫ := by
    simp only [hm_Z, hm_wP5R, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (x 6 - x 1) (x 2 - x 1)]
    ring
  have hrep : x 4 - x 1 =
      oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [(type24OfFac F).rep 4]; abel
  have hZ4 : hm_Z x 4 =
      oblX0 x 4 * hm_Z x 0 + oblX2 x 4 * hm_Z x 2 + oblX6 x 4 * hm_Z x 6 := by
    simp only [hm_Z]
    rw [hrep, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
  have hc4 : oblX6 x 4 = omega4 x * oblX2 x 4 + 1 - oblX0 x 4 := by
    linarith [(type24OfFac F).eq4]
  have h1 : hm_Z x 4 - hm_Z x 0 =
      oblX2 x 4 * ⟪hm_wP5R x, hm_wP5R x⟫ + (1 - oblX0 x 4) * (hm_Z x 6 - hm_Z x 0) := by
    linear_combination hZ4 + oblX2 x 4 * hZ26 + hm_Z x 6 * hc4
  have h2 : hm_Z x 4 - hm_Z x 6 =
      oblX2 x 4 * ⟪hm_wP5R x, hm_wP5R x⟫ - oblX0 x 4 * (hm_Z x 6 - hm_Z x 0) := by
    linarith [h1]
  have h3 : oblX0 x 4 * (hm_Z x 4 - hm_Z x 0) + (1 - oblX0 x 4) * (hm_Z x 4 - hm_Z x 6) =
      oblX2 x 4 * ⟪hm_wP5R x, hm_wP5R x⟫ := by
    linear_combination oblX0 x 4 * h1 + (1 - oblX0 x 4) * h2
  exact ⟨h1, h2, h3⟩

theorem hm_wP5R_norm_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪hm_wP5R x, hm_wP5R x⟫ := by
  have hne : hm_wP5R x ≠ 0 := by
    intro h0
    have := hm_N8_wP5R_pos F
    rw [h0, inner_zero_right] at this
    linarith
  have hge : 0 ≤ ⟪hm_wP5R x, hm_wP5R x⟫ := real_inner_self_nonneg
  have hne0 : ⟪hm_wP5R x, hm_wP5R x⟫ ≠ 0 := fun h => hne (inner_self_eq_zero.1 h)
  exact lt_of_le_of_ne hge (Ne.symm hne0)

theorem hm_wP5R_Z4_gt_min (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 ≤ 1) :
    min (hm_Z x 0) (hm_Z x 6) < hm_Z x 4 := by
  have ha4_pos : 0 < oblX0 x 4 := (type24OfFac F).X0_pos (v := 4) (by decide)
  have hb4_pos : 0 < oblX2 x 4 := (type24OfFac F).X2_pos (v := 4) (by decide)
  have hnorm : 0 < ⟪hm_wP5R x, hm_wP5R x⟫ := hm_wP5R_norm_pos F
  have hid := (hm_wP5R_Z4_identities F).2.2
  by_contra hle
  rw [not_lt, le_min_iff] at hle
  nlinarith

theorem hm_wP5R_Z5_gt_Z0_of_Z6_lt_Z2 (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x)
    (h4 : 0 < omega4 x) (h45 : 1 < omega4 x * omega5 x) (ha5 : oblX0 x 5 ≤ 1)
    (h62 : hm_Z x 6 < hm_Z x 2) :
    hm_Z x 0 < hm_Z x 5 := by
  let T := type24OfFac F
  have hZ0 : hm_Z x 0 ≤ 0 := by
    simp only [hm_Z, hm_wP5R, inner_add_right, real_inner_smul_right]
    have h1 := hO.1
    have h2 := hO.2.1
    nlinarith
  have hZ26 : hm_Z x 2 + omega4 x * hm_Z x 6 = ⟪hm_wP5R x, hm_wP5R x⟫ := by
    simp only [hm_Z, hm_wP5R, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (x 6 - x 1) (x 2 - x 1)]
    ring
  have hnorm : 0 < ⟪hm_wP5R x, hm_wP5R x⟫ := hm_wP5R_norm_pos F
  have hZ2_pos : 0 < hm_Z x 2 := by nlinarith
  have hc5_pos : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hb5_ge : omega5 x * oblX6 x 5 ≤ oblX2 x 5 := by
    have := T.eq5
    linarith
  have hcoef : 0 < omega4 x * oblX2 x 5 - oblX6 x 5 := by nlinarith
  have h_id : omega4 x * (oblX2 x 5 * hm_Z x 2 + oblX6 x 5 * hm_Z x 6) =
      oblX6 x 5 * ⟪hm_wP5R x, hm_wP5R x⟫ + (omega4 x * oblX2 x 5 - oblX6 x 5) * hm_Z x 2 := by
    linear_combination oblX6 x 5 * hZ26
  have hbc : 0 < oblX2 x 5 * hm_Z x 2 + oblX6 x 5 * hm_Z x 6 := by nlinarith
  have hrep : x 5 - x 1 =
      oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; abel
  have hZ5 : hm_Z x 5 =
      oblX0 x 5 * hm_Z x 0 + oblX2 x 5 * hm_Z x 2 + oblX6 x 5 * hm_Z x 6 := by
    simp only [hm_Z]
    rw [hrep, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
  nlinarith

theorem hm_wP5R_rim5OK_of_remaining (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x)
    (h4 : 0 < omega4 x) (h45 : 1 < omega4 x * omega5 x)
    (ha4 : oblX0 x 4 ≤ 1) (ha5 : oblX0 x 5 ≤ 1)
    (hne04 : hm_Z x 4 ≠ hm_Z x 0) (hne46 : hm_Z x 6 ≠ hm_Z x 4) (hne62 : hm_Z x 2 ≠ hm_Z x 6)
    (hne25 : hm_Z x 5 ≠ hm_Z x 2) (hne50 : hm_Z x 0 ≠ hm_Z x 5)
    (h06 : ¬ (hm_Z x 6 < hm_Z x 4 ∧ hm_Z x 6 < hm_Z x 2))
    (h02 : ¬ (hm_Z x 2 < hm_Z x 6 ∧ hm_Z x 2 < hm_Z x 5)) :
    Rim5OK (hm_Z x 0) (hm_Z x 4) (hm_Z x 6) (hm_Z x 2) (hm_Z x 5) := by
  have hZ4 := hm_wP5R_Z4_gt_min F ha4
  refine ⟨hne04, hne46, hne62, hne25, hne50, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨_, h64, h62, _⟩; exact h06 ⟨h64, h62⟩
  · intro ⟨h46, _, _, h40⟩; rcases min_lt_iff.1 hZ4 with h | h <;> linarith
  · intro ⟨h62, _, h50, _⟩
    have := hm_wP5R_Z5_gt_Z0_of_Z6_lt_Z2 F hO h4 h45 ha5 h62
    linarith
  · intro ⟨h25, _, _, h26⟩; exact h02 ⟨h26, h25⟩
  · intro ⟨_, h40, h46, _⟩; rcases min_lt_iff.1 hZ4 with h | h <;> linarith

/-! ## A102 Thm 2.1: Shared ray `025 ∩ 126` (`B0.t2(1/a₅)` = twin `P.t5`) -/

theorem hm_shared_ray (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 5 • t2W x (1 / oblX0 x 5) = oblX6 x 5 • hm_wP5L x ∧
    hm_wP5L x = hm_wP5R (x ∘ Sym.pi24) := by
  let T := type24OfFac F
  have ha5 : oblX0 x 5 ≠ 0 := (T.X0_pos (v := 5) (by decide)).ne'
  have h5 : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by linarith [T.eq5]
  have hrep : x 5 - x 1 =
      oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; abel
  have h1 : oblX0 x 5 • t2W x (1 / oblX0 x 5) = oblX6 x 5 • hm_wP5L x := by
    rw [t2W, hm_wP5L, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have hmul1 : oblX0 x 5 * (1 - 1 / oblX0 x 5) = oblX0 x 5 - 1 := by field_simp
    have hmul2 : oblX0 x 5 * (1 / oblX0 x 5) = 1 := by field_simp
    rw [hmul1, hmul2, one_smul]
    calc
      (oblX0 x 5 - 1) • (x 2 - x 0) + (x 5 - x 0)
          = (oblX0 x 5 - 1) • ((x 2 - x 1) - (x 0 - x 1)) + ((x 5 - x 1) - (x 0 - x 1)) := by
            module
      _ = (oblX0 x 5 + oblX2 x 5 - 1) • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
            rw [hrep]; module
      _ = (oblX6 x 5 * omega5 x) • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
            rw [mul_comm, h5]
  have hw5_sym : omega4 (x ∘ Sym.pi24) = omega5 x := by
    have hdet : det24 (x ∘ Sym.pi24) = -det24 x := by
      simp [det24, vol3, Sym.pi24]; ring
    have ha5_eq : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by
      rw [oblX0, oblX0, hdet, vol3, vol3]
      simp [Sym.pi24]; ring
    have hc5_eq : oblX6 (x ∘ Sym.pi24) 4 = oblX2 x 5 := by
      rw [oblX6, oblX2, hdet, vol3, vol3]
      simp [Sym.pi24]; ring
    have hb5_eq : oblX2 (x ∘ Sym.pi24) 4 = oblX6 x 5 := by
      rw [oblX2, oblX6, hdet, vol3, vol3]
      simp [Sym.pi24]; ring
    rw [omega4, omega5, ha5_eq, hb5_eq, hc5_eq]
  have h2 : hm_wP5L x = hm_wP5R (x ∘ Sym.pi24) := by
    rw [hm_wP5L, hm_wP5R, hw5_sym]
    simp [Sym.pi24, add_comm]
  exact ⟨h1, h2⟩

theorem hm_N7_w25_pos (F : S0xFac 9 s0x_S24 x) (h5 : 0 < omega5 x) :
    0 < ⟪F.N 7, hm_wP5L x⟫ := by
  have hf1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have h_id : ⟪F.N 7, hm_wP5L x⟫ = (1 + omega5 x) * (-F.f 7 (x 1)) := by
    rw [hm_wP5L, inner_add_right, real_inner_smul_right,
      ← F.hN 7 (x 2) (x 1), ← F.hN 7 (x 6) (x 1),
      F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    ring
  rw [h_id]
  exact mul_pos (by linarith) (by linarith)

theorem hm_N8_w25_formula (F : S0xFac 9 s0x_S24 x) :
    oblX6 x 5 * hm_deltaAB x * ⟪F.N 8, hm_wP5L x⟫ =
      (oblX6 x 5 * hm_deltaAB x +
        (oblX0 x 5 + oblX2 x 5 - 1) *
          (oblX0 x 4 * (1 - oblX6 x 3) - oblX0 x 3 * (1 - oblX6 x 4))) * (-F.f 8 (x 1)) := by
  let T := type24OfFac F
  have h5 : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by linarith [T.eq5]
  have hrep3 : x 3 - x 1 =
      oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; abel
  have hrep4 : x 4 - x 1 =
      oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; abel
  have e3 := congrArg (fun v => ⟪F.N 8, v⟫) hrep3
  have e4 := congrArg (fun v => ⟪F.N 8, v⟫) hrep4
  simp only [inner_add_right, real_inner_smul_right, ← F.hN 8] at e3 e4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  have h_rel : hm_deltaAB x * ⟪F.N 8, x 2 - x 1⟫ =
      (oblX0 x 4 * (1 - oblX6 x 3) - oblX0 x 3 * (1 - oblX6 x 4)) * (-F.f 8 (x 1)) := by
    have he3' : oblX0 x 3 * (F.f 8 (x 0) - F.f 8 (x 1)) +
        oblX2 x 3 * (F.f 8 (x 2) - F.f 8 (x 1)) = (oblX6 x 3 - 1) * F.f 8 (x 1) := by
      linarith [e3]
    have he4' : oblX0 x 4 * (F.f 8 (x 0) - F.f 8 (x 1)) +
        oblX2 x 4 * (F.f 8 (x 2) - F.f 8 (x 1)) = (oblX6 x 4 - 1) * F.f 8 (x 1) := by
      linarith [e4]
    rw [← F.hN 8 (x 2) (x 1), hm_deltaAB]
    linear_combination oblX0 x 4 * he3' - oblX0 x 3 * he4'
  have hn8_61 : ⟪F.N 8, x 6 - x 1⟫ = -F.f 8 (x 1) := by
    rw [← F.hN 8 (x 6) (x 1), F.zero 8 6 (by decide)]; ring
  rw [hm_wP5L, inner_add_right, real_inner_smul_right, hn8_61]
  linear_combination (oblX0 x 5 + oblX2 x 5 - 1) * h_rel + (hm_deltaAB x * ⟪F.N 8, x 2 - x 1⟫) * h5

/-! ## Joint rational witness -/

noncomputable def hm_x : Fin 7 → ℝ³ := ![
  !₂[64, 0, 0],
  !₂[0, 0, 0],
  !₂[-16, 64, 0],
  !₂[-4, 57, 22],
  !₂[12, 0, 32],
  !₂[8, 76, 8],
  !₂[-16, -16, 32]
]

noncomputable def hm_N : Fin 9 → ℝ³ := ![
  !₂[0, 0, -1],
  !₂[0, -2, -1],
  !₂[8, 10, -39],
  !₂[152, 86, 247],
  !₂[8, -14, 13],
  !₂[-8, -2, -5],
  !₂[-40, 54, 39],
  !₂[-8, 2, 5],
  !₂[-40, 70, 463]
]

noncomputable def hm_F : S0xFac 9 s0x_S24 hm_x where
  f t p := ⟪hm_N t, p⟫ + (![0, 0, -512, -9728, -512, 0, -4096, -256, -14336] : Fin 9 → ℝ) t
  N := hm_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [hm_N, hm_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [hm_N, hm_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

private lemma hm_det24 : det24 hm_x = 131072 := by
  simp [det24, vol3, hm_x]; norm_num

private lemma hm_obl3 :
    oblX0 hm_x 3 = 3/8 ∧ oblX2 hm_x 3 = 17/16 ∧ oblX6 hm_x 3 = 11/16 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hm_det24]; simp [vol3, hm_x]; norm_num)

private lemma hm_obl4 :
    oblX0 hm_x 4 = 1/2 ∧ oblX2 hm_x 4 = 1/4 ∧ oblX6 hm_x 4 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hm_det24]; simp [vol3, hm_x]; norm_num)

private lemma hm_obl5 :
    oblX0 hm_x 5 = 1/2 ∧ oblX2 hm_x 5 = 5/4 ∧ oblX6 hm_x 5 = 1/4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hm_det24]; simp [vol3, hm_x]; norm_num)

/-- Joint rational witness where `S0xFac`, `CbarIn`, `H24K.SAT.OB1`, `oblX0 x 4 ≤ 1`,
`oblX0 x 5 ≤ 1`, `1 < omega4 x * omega5 x`, and `Rim5OK` at `hm_wP5R` all hold. -/
theorem hm_witness :
    CbarIn hm_x ∧ H24K.SAT.OB1 hm_x ∧ oblX0 hm_x 4 ≤ 1 ∧ oblX0 hm_x 5 ≤ 1 ∧
    1 < omega4 hm_x * omega5 hm_x ∧
    Rim5OK (hm_Z hm_x 0) (hm_Z hm_x 4) (hm_Z hm_x 6) (hm_Z hm_x 2) (hm_Z hm_x 5) := by
  have hw3 : omega3 hm_x = 2 := by
    rw [omega3, hm_obl3.1, hm_obl3.2.1, hm_obl3.2.2]; norm_num
  have hw4 : omega4 hm_x = 2 := by
    rw [omega4, hm_obl4.1, hm_obl4.2.1, hm_obl4.2.2]; norm_num
  have hw5 : omega5 hm_x = 3 := by
    rw [omega5, hm_obl5.1, hm_obl5.2.1, hm_obl5.2.2]; norm_num
  have hCb : CbarIn hm_x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hw3]; norm_num
    · rw [hw4]; norm_num
    · rw [hw5]; norm_num
    · rw [Delta24, hw3, hw4, hw5]; norm_num
  have hOB1 : H24K.SAT.OB1 hm_x := by
    refine ⟨?_, ?_, ?_⟩ <;> (simp [hm_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  have h45 : 1 < omega4 hm_x * omega5 hm_x := by rw [hw4, hw5]; norm_num
  have ha4 : oblX0 hm_x 4 ≤ 1 := by rw [hm_obl4.1]; norm_num
  have ha5 : oblX0 hm_x 5 ≤ 1 := by rw [hm_obl5.1]; norm_num
  have hz0 : hm_Z hm_x 0 = -3072 := by
    rw [hm_Z, hm_wP5R, hw4]; simp [hm_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hz4 : hm_Z hm_x 4 = 1472 := by
    rw [hm_Z, hm_wP5R, hw4]; simp [hm_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hz6 : hm_Z hm_x 6 = 2304 := by
    rw [hm_Z, hm_wP5R, hw4]; simp [hm_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hz2 : hm_Z hm_x 2 = 2816 := by
    rw [hm_Z, hm_wP5R, hw4]; simp [hm_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hz5 : hm_Z hm_x 5 = 2560 := by
    rw [hm_Z, hm_wP5R, hw4]; simp [hm_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hrim : Rim5OK (hm_Z hm_x 0) (hm_Z hm_x 4) (hm_Z hm_x 6) (hm_Z hm_x 2) (hm_Z hm_x 5) := by
    apply hm_wP5R_rim5OK_of_remaining hm_F hOB1 (by rw [hw4]; norm_num) h45 ha4 ha5
    all_goals (simp only [hz0, hz4, hz6, hz2, hz5]; norm_num)
  exact ⟨hCb, hOB1, ha4, ha5, h45, hrim⟩

end Minimality.T24.Cell
