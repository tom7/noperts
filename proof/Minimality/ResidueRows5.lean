module

public import Minimality.ResidueRows4
public import Minimality.ResidueLiterals

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# HT134: Reducing `depthZ46A` / `depthM40` Row Bundles to `h235` + `tail_b3`

1. `strictCA_extra_of_two` & `depthZ46A'`: reduces `StrictCA_extra Y` (13 rows) to `Facts Y s t`,
   `hD : det[Y0-Y5, Y2-Y5, Y4-Y6] < 0`, and `h235 : det[Y2-Y3, Y5-Y3, Y4-Y6] < 0`.
2. `strictCM_extra_of_literals` & `depthM40'`: reduces `StrictCM_extra Y` (25 rows) to
   `Facts Y s t`, `hg < 0`, `hc2 < 0`, `ht1 : 1 < t`, and `h235`.
3. `tail_b3` & `tail_b3_iff`: from `HG1-EXACT`, `Facts` gives `0 < Y 4 1` (`p41`) and
   `0 < Y 3 0 + Y 3 2` (`p30 + p32`), so `g ≤ 0 → (1 < Y 3 1 ↔ 1 < Y 4 0 + Y 4 2)`, and
   `1 < Y 4 0 + Y 4 2 → g ≤ 0 → 1 < Y 3 1`.
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.T24 Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarWire
  Minimality.T24.CollarI1T Minimality.T24.CollarI1 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.Split Minimality.H21 Minimality.CoverOB1.K836Cell

namespace Minimality.T24.ResidueRows

/-- Shape literal `h235`: `det[Y2 - Y3, Y5 - Y3, Y4 - Y6] < 0`
("`Y4` is closer than `Y6` to plane `(Y2, Y3, Y5)`"). -/
def h235 (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  (Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, Y 4 - Y 6]).det < 0

/-! ### 1. `strictCA_extra_of_two` and `depthZ46A'` -/

theorem strictCA_extra_of_two {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hD : (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 4 - Y 6]).det < 0)
    (h235 : (Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, Y 4 - Y 6]).det < 0) :
    StrictCA_extra Y := by
  have hx := H.hx3
  have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
    have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
    have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
    have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- idx 0: -e1
    have hdet : (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, Y 4 - Y 6]).det =
        -(Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det := by
      simp [Matrix.det_fin_three]; ring
    rw [hdet]; exact neg_lt_zero.mpr H.e1
  · -- idx 1: -e2
    have hdet : (Matrix.of ![Y 3 - Y 4, Y 2 - Y 4, Y 4 - Y 6]).det =
        -(Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det := by
      simp [Matrix.det_fin_three]; ring
    rw [hdet]; exact neg_lt_zero.mpr H.e2
  · -- idx 2: hst * (-det) = hs * d4 + ht * (-h235)
    have hcert : (s + t - 1) * (-(Matrix.of ![Y 2 - Y 3, Y 0 - Y 3, Y 4 - Y 6]).det) =
        s * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det +
        t * (-(Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, Y 4 - Y 6]).det) := by
      simp [Matrix.det_fin_three, h30, h31, h32]; ring
    have hpos : 0 < (s + t - 1) * (-(Matrix.of ![Y 2 - Y 3, Y 0 - Y 3, Y 4 - Y 6]).det) := by
      rw [hcert]; exact add_pos (mul_pos H.hs H.d4) (mul_pos H.ht (neg_pos.mpr h235))
    exact neg_pos.mp (pos_of_mul_pos_right hpos H.hst.le)
  · -- idx 3: d5 * (-det) = p30 * (-h235) + e2 * f1
    have hcert : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det *
        (-(Matrix.of ![Y 2 - Y 3, Y 1 - Y 3, Y 4 - Y 6]).det) =
        Y 3 0 * (-(Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, Y 4 - Y 6]).det) +
        (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det *
          ((Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * (-1)) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
      simp; ring
    have hpos : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det *
        (-(Matrix.of ![Y 2 - Y 3, Y 1 - Y 3, Y 4 - Y 6]).det) := by
      rw [hcert]; exact add_pos (mul_pos H.p30 (neg_pos.mpr h235)) (mul_pos H.e2 H.f1)
    exact neg_pos.mp (pos_of_mul_pos_right hpos H.d5.le)
  · -- idx 4: -e2
    have hdet : (Matrix.of ![Y 2 - Y 3, Y 4 - Y 3, Y 4 - Y 6]).det =
        -(Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det := by
      simp [Matrix.det_fin_three]; ring
    rw [hdet]; exact neg_lt_zero.mpr H.e2
  · -- idx 5: h235
    exact h235
  · -- idx 6: -e2
    have hdet : (Matrix.of ![Y 2 - Y 3, Y 6 - Y 3, Y 4 - Y 6]).det =
        -(Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det := by
      simp [Matrix.det_fin_three]; ring
    rw [hdet]; exact neg_lt_zero.mpr H.e2
  · -- idx 7: hD
    have hdet : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 6]).det =
        (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 4 - Y 6]).det := by
      simp [Matrix.det_fin_three]; ring
    rw [hdet]; exact hD
  · -- idx 8: (-c3) * (-det) = p52 * (-h235) + f1 * (-hD)
    have hcert : (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 0]).det) *
        (-(Matrix.of ![Y 5 - Y 2, Y 1 - Y 2, Y 4 - Y 6]).det) =
        Y 5 2 * (-(Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, Y 4 - Y 6]).det) +
        ((Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * (-1)) *
          (-(Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 4 - Y 6]).det) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
      simp; ring
    have hpos : 0 < (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 0]).det) *
        (-(Matrix.of ![Y 5 - Y 2, Y 1 - Y 2, Y 4 - Y 6]).det) := by
      rw [hcert]; exact add_pos (mul_pos H.p52 (neg_pos.mpr h235)) (mul_pos H.f1 (neg_pos.mpr hD))
    exact neg_pos.mp (pos_of_mul_pos_right hpos (neg_pos.mpr H.c3).le)
  · -- idx 9: h235
    have hdet : (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 4 - Y 6]).det =
        (Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, Y 4 - Y 6]).det := by
      simp [Matrix.det_fin_three]; ring
    rw [hdet]; exact h235
  · -- idx 10: hs * (-det) = (-h235) + hst * (-hD)
    have hcert : s * (-(Matrix.of ![Y 5 - Y 2, Y 4 - Y 2, Y 4 - Y 6]).det) =
        (-(Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, Y 4 - Y 6]).det) +
        (s + t - 1) * (-(Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 4 - Y 6]).det) := by
      simp [Matrix.det_fin_three, h30, h31, h32]; ring
    have hpos : 0 < s * (-(Matrix.of ![Y 5 - Y 2, Y 4 - Y 2, Y 4 - Y 6]).det) := by
      rw [hcert]; exact add_pos (neg_pos.mpr h235) (mul_pos H.hst (neg_pos.mpr hD))
    exact neg_pos.mp (pos_of_mul_pos_right hpos H.hs.le)
  · -- idx 11: hs * (-det) = (-h235) + hst * (-hD)
    have hcert : s * (-(Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 6]).det) =
        (-(Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, Y 4 - Y 6]).det) +
        (s + t - 1) * (-(Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 4 - Y 6]).det) := by
      simp [Matrix.det_fin_three, h30, h31, h32]; ring
    have hpos : 0 < s * (-(Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 6]).det) := by
      rw [hcert]; exact add_pos (neg_pos.mpr h235) (mul_pos H.hst (neg_pos.mpr hD))
    exact neg_pos.mp (pos_of_mul_pos_right hpos H.hs.le)
  · -- idx 12: a2 * (-det) = a1 * (-hD) + (-b5) * (-c1)
    have hcert : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det *
        (-(Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, Y 4 - Y 6]).det) =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det *
          (-(Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 4 - Y 6]).det) +
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) *
          (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
      simp; ring
    have hpos : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det *
        (-(Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, Y 4 - Y 6]).det) := by
      rw [hcert]
      exact add_pos (mul_pos H.a1 (neg_pos.mpr hD))
        (mul_pos (neg_pos.mpr H.b5) (neg_pos.mpr H.c1))
    exact neg_pos.mp (pos_of_mul_pos_right hpos H.a2.le)

/-- **`depthZ46A'`**: `depthZ46A` with `StrictCA_extra` replaced by `h235`. -/
theorem depthZ46A' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hD : (Matrix.of ![frameY x 1 0 2 6 0 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6]).det < 0)
    (hh235 : h235 (frameY x 1 0 2 6)) :
    IsRupert (univ.image x) ∨ 0 ≤ ⟪x 4 - x 6, x 3 - x 2⟫ :=
  depthZ46A F hs ht hx3 hD (strictCA_extra_of_two (facts_of_fac F hs ht hx3) hD hh235)

/-! ### 2. `strictCM_extra_of_literals` and `depthM40'` -/

theorem strictCM_extra_of_literals {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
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
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [z5a1, cM_eval] at h1 h2 h046 ⊢
    · -- i = 0 (0 -> 1)
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6]
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY6]; exact H.p31
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY6]; exact H.p41
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY6]; exact H.p51
      · exact absurd ⟨Or.inl trivial, rfl⟩ h046
    · -- i = 1 (1 -> 2)
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6]
      · exact absurd rfl h1
      · exact absurd rfl h2
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6]; exact add_pos H.p30 H.p32
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6]; exact add_pos H.p40 H.p42
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6]; exact add_pos H.p50 H.p52
      · simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6]
    · -- i = 2 (2 -> 3)
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · -- i = 3 (3 -> 4)
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hdet : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 0 - Y 6]).det =
            t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
          simp [Matrix.det_fin_three, h30, h31, h32]; ring
        rw [hdet]; exact mul_pos H.ht H.a6
      · -- (3 -> 4, w = 1): test with g, hc2, e1, d1, f1
        have h345 := H.h345
        obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 hg hc2 ⊢
        nlinarith [mul_pos p30 (neg_pos.mpr hg), mul_pos p40 (neg_pos.mpr hg), mul_pos p30 (neg_pos.mpr hc2), mul_pos p41 d1, mul_pos p42 d1, mul_pos e1 p31, mul_pos f1 p41]
      · -- (3 -> 4, w = 2): same as (2 -> 3, w = 4) = t * a2 + d4
        have hdet : (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, Y 0 - Y 6]).det =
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
    · -- i = 4 (4 -> 0)
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · -- idx 23: d0 * det = p30 * (-g) + p30 * (-hc2) + p32 * (-hc2)
    have hcert : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
        (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 0 - Y 4]).det =
        Y 3 0 * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) +
        (Y 3 0 + Y 3 2) * (-(Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
      simp; ring
    have hpos : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
        (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 0 - Y 4]).det := by
      rw [hcert]
      exact add_pos (mul_pos H.p30 (neg_pos.mpr hg))
        (mul_pos (add_pos H.p30 H.p32) (neg_pos.mpr hc2))
    exact pos_of_mul_pos_right hpos H.d0.le
  · -- idx 24: ht * a2
    have hdet : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 0 - Y 4]).det =
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp [Matrix.det_fin_three, h30, h31, h32]; ring
    rw [hdet]; exact mul_pos H.ht H.a2

/-- **`depthM40'`**: `depthM40` with `StrictCM_extra` reduced to `hg < 0`, `hc2 < 0`, `1 < t`, `h235`. -/
theorem depthM40' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det < 0)
    (hc2 : (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det < 0)
    (ht1 : 1 < t)
    (hh235 : h235 (frameY x 1 0 2 6)) :
    IsRupert (univ.image x) ∨ 0 ≤ ⟪x 0 - x 6, x 0 - x 4⟫ :=
  depthM40 F hs ht hx3 (strictCM_extra_of_literals (facts_of_fac F hs ht hx3) hg hc2 ht1 hh235)

/-! ### 3. `tail_b3` Lemma (`HG1-EXACT` + `Facts`) -/

/-- Weakest `Facts`-only form of `tail_b3`:
from `Facts`, `0 < Y 4 1` (`H.p41`) and `0 < Y 3 0 + Y 3 2` (`H.p30 + H.p32`), so whenever
`g ≤ 0`, `0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1)` and hence `1 < Y 3 1 ↔ 1 < Y 4 0 + Y 4 2`.
(Note: `1 < Y 4 0 + Y 4 2` is not derivable from `Facts` alone; e.g. `b2 < 0` gives `1 < a4 + b4 + c4`.) -/
theorem tail_b3_iff {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≤ 0) :
    0 < Y 4 1 ∧ 0 < Y 3 0 + Y 3 2 ∧
    0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) ∧
    (1 < Y 3 1 ↔ 1 < Y 4 0 + Y 4 2) := by
  have hg_eq : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
      Y 4 1 * (Y 3 0 + Y 3 2) - (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
    simp; ring
  have hprod : 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) := by
    have h1 : 0 < Y 4 1 * (Y 3 0 + Y 3 2) := mul_pos H.p41 (add_pos H.p30 H.p32)
    linarith
  refine ⟨H.p41, add_pos H.p30 H.p32, hprod, ?_⟩
  constructor
  · intro hb3
    have h1 : 0 < Y 4 0 + Y 4 2 - 1 := pos_of_mul_pos_left hprod (sub_pos.mpr hb3).le
    linarith
  · intro ha4c4
    have h1 : 0 < Y 3 1 - 1 := pos_of_mul_pos_right hprod (sub_pos.mpr ha4c4).le
    linarith

/-- `tail_b3`: under `1 < a4 + c4` and `g ≤ 0`, `1 < b3`. -/
theorem tail_b3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ha4c4 : 1 < Y 4 0 + Y 4 2)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≤ 0) :
    1 < Y 3 1 :=
  (tail_b3_iff H hg).2.2.2.mpr ha4c4

end Minimality.T24.ResidueRows

#print axioms Minimality.T24.ResidueRows.strictCA_extra_of_two
#print axioms Minimality.T24.ResidueRows.depthZ46A'
#print axioms Minimality.T24.ResidueRows.strictCM_extra_of_literals
#print axioms Minimality.T24.ResidueRows.depthM40'
#print axioms Minimality.T24.ResidueRows.tail_b3_iff
#print axioms Minimality.T24.ResidueRows.tail_b3
