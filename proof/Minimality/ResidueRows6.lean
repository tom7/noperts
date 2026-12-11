module

public import Minimality.ResidueRows5

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# HT136 Part 2: Weak (`g ≤ 0`) Depth Theorems & Exact `g = 0` Strictness Diagnosis

1. **`depthM40_weak`** (`g ≤ 0`): holds directly at `g = 0` with no extra hypotheses
   (keeping `hc2 < 0`, `1 < t`, `h235`). In `StrictCM_extra`, `idx 23` still satisfies
   `0 < p30 * (-g) + (p30 + p32) * (-hc2)` because `0 < (p30 + p32) * (-hc2)`, and
   `(i = 3, w = 1)` remains strictly positive at `g = 0`.
2. **Chamber inequalities at `g ≤ 0`**: `rho_0_4_1_lt_of_le`, `rho_4_6_1_lt_of_le`, and
   `rho_4_6_5_lt_of_le` all remain strictly `< 0` for `g ≤ 0` (via
   `b4 * rho_0_4_2 = -(c4 * g) + (-b2) * rho_0_4_1` for `rho_0_4_1`).
3. **Exact `g = 0` failure in `depthZ40''` (`StrictQ`) and `depthZ46B` (`pivValid_cB`)**:
   At `g = 0`, the only two entries of `A1` that vanish due to `g = 0` are
   `(i = 0, w = 6)` (`det[Y4 - Y0, Y6 - Y0, -(Y3 - Y2)] = -g = 0`) and
   `(i = 1, w = 0)` (`det[Y6 - Y4, Y0 - Y4, -(Y3 - Y2)] = -g = 0`), and at both entries
   the first-step perturbation `q1 = -(Y 6 - Y 2)` evaluates to `H.b2 < 0` (`q1_at_g0_neg`).
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.T24 Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarWire
  Minimality.T24.CollarI1T Minimality.T24.CollarI1 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.Split Minimality.H21 Minimality.CoverOB1.K836Cell

namespace Minimality.T24.ResidueRows

private lemma zmod5_cases' (i : ZMod 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> tauto

/-! ### 1. Strict Chamber Inequalities for `g ≤ 0` -/

theorem rho_0_4_1_lt_of_le {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≤ 0) :
    (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, Y 3 - Y 2]).det < 0 := by
  have hrel : Y 4 1 * (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, Y 3 - Y 2]).det =
      -(Y 4 2 * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) +
      (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
        (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, Y 3 - Y 2]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
    simp; ring
  have h1 : Y 4 1 * (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, Y 3 - Y 2]).det < 0 :=
    mul_neg_of_pos_of_neg H.p41 (rho_0_4_2_lt H)
  have h2 : 0 ≤ -(Y 4 2 * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos H.p42.le hg)
  have h3 : (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
      (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, Y 3 - Y 2]).det < 0 := by
    linarith
  have hb2 : 0 < -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := neg_pos.mpr H.b2
  exact (mul_neg_iff.mp h3).elim (fun ⟨_, h⟩ => h) (fun ⟨h, _⟩ => absurd h hb2.not_gt)

theorem rho_4_6_1_lt_of_le {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≤ 0) :
    (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 3 - Y 2]).det < 0 := by
  have hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := neg_nonneg.mpr hg
  have h345 := H.h345
  have e3 := H.hx3
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  rw [e30, e31, e32] at *
  by_contra hT
  push Not at hT
  linarith [mul_nonneg (neg_pos.mpr b2).le hT, mul_nonneg p40.le hg1, mul_pos (neg_pos.mpr b1) d4]

theorem rho_4_6_5_lt_of_le {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≤ 0) :
    (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 3 - Y 2]).det < 0 := by
  have hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := neg_nonneg.mpr hg
  have h345 := H.h345
  have e3 := H.hx3
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  rw [e30, e31, e32] at *
  by_contra hT
  push Not at hT
  linarith [mul_nonneg ht.le hT, e2, mul_nonneg hst.le hg1]

/-! ### 2. `depthM40_weak` (`g ≤ 0`) -/

theorem strictCM_extra_of_literals_weak {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≤ 0)
    (hc2 : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det < 0)
    (ht1 : 1 < t)
    (hh235 : (Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, Y 4 - Y 6]).det < 0) :
    StrictCM_extra Y := by
  have hx := H.hx3
  have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
    have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
    have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
    have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i w h1 h2 h046
    have hw : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by
      fin_cases w <;> simp
    rcases zmod5_cases' i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [z5a1, cM_eval] at h1 h2 h046 ⊢
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6]
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY6]; exact H.p31
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY6]; exact H.p41
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY6]; exact H.p51
      · exact absurd ⟨Or.inl trivial, rfl⟩ h046
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6]
      · exact absurd rfl h1
      · exact absurd rfl h2
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6]; exact add_pos H.p30 H.p32
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6]; exact add_pos H.p40 H.p42
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6]; exact add_pos H.p50 H.p52
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6]
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hdet : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, Y 0 - Y 6]).det =
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
          simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.d0
      · have hdet : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, Y 0 - Y 6]).det = Y 3 0 + Y 3 2 := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
          simp
        rw [hdet]; exact add_pos H.p30 H.p32
      · exact absurd rfl h1
      · exact absurd rfl h2
      · have hdet : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 0 - Y 6]).det =
            t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
          simp [Matrix.det_fin_three, h30, h31, h32]; ring
        rw [hdet]; exact add_pos (mul_pos H.ht H.a2) H.d4
      · have hdet : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 6]).det =
            -(Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, Y 4 - Y 6]).det +
            (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det * (t - 1) := by
          simp [Matrix.det_fin_three, h30, h31, h32]; ring
        rw [hdet]; exact add_pos (neg_pos.mpr hh235) (mul_pos H.a2 (sub_pos.mpr ht1))
      · have hdet : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 6]).det =
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
          simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.d0
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hdet : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 0 - Y 6]).det =
            t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
          simp [Matrix.det_fin_three, h30, h31, h32]; ring
        rw [hdet]; exact mul_pos H.ht H.a6
      · have h345 := H.h345
        obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 hg hc2 ⊢
        nlinarith [mul_nonneg p30.le (neg_nonneg.mpr hg), mul_nonneg p40.le (neg_nonneg.mpr hg),
          mul_pos p30 (neg_pos.mpr hc2), mul_pos p41 d1, mul_pos p42 d1, mul_pos e1 p31, mul_pos f1 p41]
      · have hdet : (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, Y 0 - Y 6]).det =
            t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
          simp [Matrix.det_fin_three, h30, h31, h32]; ring
        rw [hdet]; exact add_pos (mul_pos H.ht H.a2) H.d4
      · exact absurd rfl h1
      · exact absurd rfl h2
      · have hdet : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, Y 0 - Y 6]).det =
            (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
          simp [Matrix.det_fin_three, h30, h31, h32]; ring
        rw [hdet]; exact mul_pos H.hst H.a6
      · have hdet : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 0 - Y 6]).det =
            (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det := by
          simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.e0
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h2
      · have hdet : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 0 - Y 6]).det =
            -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det := by
          simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact neg_pos.mpr H.b1
      · have hdet : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 0 - Y 6]).det =
            -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
          simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact neg_pos.mpr H.b2
      · have hdet : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, Y 0 - Y 6]).det =
            -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det := by
          simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact neg_pos.mpr H.b3
      · exact absurd rfl h1
      · have hdet : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, Y 0 - Y 6]).det =
            -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by
          simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact neg_pos.mpr H.b5
      · exact absurd ⟨Or.inr trivial, rfl⟩ h046
  · have hcert : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
        (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 0 - Y 4]).det =
        Y 3 0 * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) +
        (Y 3 0 + Y 3 2) * (-(Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
      simp; ring
    have hpos : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
        (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 0 - Y 4]).det := by
      rw [hcert]
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg H.p30.le (neg_nonneg.mpr hg))
        (mul_pos (add_pos H.p30 H.p32) (neg_pos.mpr hc2))
    exact pos_of_mul_pos_right hpos H.d0.le
  · have hdet : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 0 - Y 4]).det =
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp [Matrix.det_fin_three, h30, h31, h32]; ring
    rw [hdet]; exact mul_pos H.ht H.a2

/-- **`depthM40_weak`**: `depthM40'` with `g ≤ 0` instead of `g < 0`. -/
theorem depthM40_weak {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det ≤ 0)
    (hc2 : (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det < 0)
    (ht1 : 1 < t)
    (hh235 : h235 (frameY x 1 0 2 6)) :
    IsRupert (univ.image x) ∨ 0 ≤ ⟪x 0 - x 6, x 0 - x 4⟫ :=
  depthM40 F hs ht hx3 (strictCM_extra_of_literals_weak (facts_of_fac F hs ht hx3) hg hc2 ht1 hh235)

/-! ### 3. Exact `g = 0` Failure Diagnosis for `depthZ40''` / `depthZ46B` -/

/-- At `g = 0`, `(i = 0, w = 6)` and `(i = 1, w = 0)` have `A1 = -g = 0`, and the
first-step perturbation `q1 = -(Y 6 - Y 2)` evaluates to `H.b2 < 0` at both entries. -/
theorem q1_at_g0_neg {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, -(Y 6 - Y 2)]).det < 0 ∧
    (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, -(Y 6 - Y 2)]).det < 0 := by
  have h1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, -(Y 6 - Y 2)]).det =
      (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
    simp [Matrix.det_fin_three]; ring
  have h2 : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, -(Y 6 - Y 2)]).det =
      (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
    simp [Matrix.det_fin_three]; ring
  exact ⟨h1 ▸ H.b2, h2 ▸ H.b2⟩

end Minimality.T24.ResidueRows

#print axioms Minimality.T24.ResidueRows.rho_0_4_1_lt_of_le
#print axioms Minimality.T24.ResidueRows.rho_4_6_1_lt_of_le
#print axioms Minimality.T24.ResidueRows.rho_4_6_5_lt_of_le
#print axioms Minimality.T24.ResidueRows.strictCM_extra_of_literals_weak
#print axioms Minimality.T24.ResidueRows.depthM40_weak
#print axioms Minimality.T24.ResidueRows.q1_at_g0_neg
