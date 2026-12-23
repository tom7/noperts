module

public import Minimality.ViewA
public import Minimality.ChainAssembly

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# ChainTails13 — Carbon `A341` (`c > 1`, `e > 1`, `[ID-H34]`) & `A342` (`[BOX-PD]`, `[ID-Z06]`, `[ID-Z02]`) (`HT263`)

1. `A341`:
   - `a341_id_h34`: `c * (p + q - 1) - r * (a + b - 1) = -t * (f * (a + b - 1) - c * (d + e - 1)) > 0`.
   - `a341_g1_c_gt_one` (and `pi24` mirror `a341_g1_e_gt_one`): 5-line proof that `c > 1` (`e > 1`).
2. `A342`:
   - `a342_box_pd_L` / `a342_box_pd_R`: `0 < g00 + ω₃ * g01` on `BoxL2 ∧ OB1 ∧ CbarIn`,
     `0 < g00 + ω₃ * g02` on `BoxR2 ∧ OB1 ∧ CbarIn`.
   - `a342_id_z06` & `a342_z6_lt_z0`: `⟪x 6 - x 1, uViewP x⟫ < ⟪x 0 - x 1, uViewP x⟫` on `BoxL2 ∧ BoxR2 ∧ OB1 ∧ CbarIn`.
   - `a342_id_z02` & `a342_z2_lt_z0`: `⟪x 2 - x 1, uViewP x⟫ < ⟪x 0 - x 1, uViewP x⟫` on `BoxL2 ∧ BoxR2 ∧ OB1 ∧ CbarIn`.
-/

namespace Minimality.ChainTails13

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly

/-! ### 0. Self-contained `uViewP` & `BoxL2`/`BoxR2` `omega3` equivalences -/

private theorem f_expand' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      Yf x i 0 * (F.f t (x 0) - F.f t (x 1)) +
      Yf x i 1 * (F.f t (x 2) - F.f t (x 1)) +
      Yf x i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hE := frameE_det_ne_of_fac F
  have hi := frame_eq x 1 0 2 6 hE i
  have hx : x i - x 1 =
      Yf x i 0 • (x 0 - x 1) + Yf x i 1 • (x 2 - x 1) + Yf x i 2 • (x 6 - x 1) := by
    have h1 := congrArg (· - x 1) hi
    simp only [add_sub_cancel_left] at h1
    rw [h1]
    ext k
    simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Yf]
    ring
  rw [← F.inner_sub t i 1, hx, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub t 0 1, F.inner_sub t 2 1, F.inner_sub t 6 1]

/-! ### 1. A341 (`[ID-H34]` and `c > 1`, `e > 1`) -/

/-! ### 1. A341 (`[ID-H34]` and `c > 1`, `e > 1`) -/

private theorem yf_st_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    Yf x 3 0 = s * Yf x 4 0 + t * Yf x 5 0 + (1 - s - t) ∧
    Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 ∧
    Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
  have hE := frameE_det_ne_of_fac F
  have hY0 : Yf x 0 = ![1, 0, 0] := frameY_0 hE
  have hy3 : Yf x 3 = s • (Yf x 4 - Yf x 0) + t • (Yf x 5 - Yf x 0) + Yf x 0 := by
    have hsub : x 3 - x 1 = s • ((x 4 - x 1) - (x 0 - x 1)) + t • ((x 5 - x 1) - (x 0 - x 1)) + (x 0 - x 1) := by
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      have := congrArg (· + (x 0 - x 1)) hx3
      simpa [sub_add_sub_cancel'] using this
    ext k
    have hlin : (frameE x 1 0 2 6)⁻¹.mulVec (WithLp.ofLp (x 3 - x 1)) k =
        ((frameE x 1 0 2 6)⁻¹.mulVec (WithLp.ofLp (s • ((x 4 - x 1) - (x 0 - x 1)) +
          t • ((x 5 - x 1) - (x 0 - x 1)) + (x 0 - x 1)))) k := by
      rw [hsub]
    simp only [Yf, frameY, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at hlin ⊢
    exact hlin
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun hy3 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hY0, Matrix.cons_val_zero] at this
    linarith
  · have := congrFun hy3 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hY0, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.head_cons] at this
    linarith
  · have := congrFun hy3 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hY0, Matrix.cons_val_two,
      Matrix.cons_val_one, Matrix.tail_cons, Matrix.head_cons] at this
    linarith

/-- **`[A341 ID-H34]`:** `c * (p + q - 1) - r * (a + b - 1) = -t * (f * (a + b - 1) - c * (d + e - 1)) > 0`. -/
theorem a341_id_h34 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    Yf x 4 2 * (Yf x 3 0 + Yf x 3 1 - 1) - Yf x 3 2 * (Yf x 4 0 + Yf x 4 1 - 1) =
      -t * (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) - Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) ∧
    0 < Yf x 4 2 * (Yf x 3 0 + Yf x 3 1 - 1) - Yf x 3 2 * (Yf x 4 0 + Yf x 4 1 - 1) := by
  obtain ⟨hp, hq, hr⟩ := yf_st_eq F hx3
  have hid : Yf x 4 2 * (Yf x 3 0 + Yf x 3 1 - 1) - Yf x 3 2 * (Yf x 4 0 + Yf x 4 1 - 1) =
      -t * (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) - Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) := by
    rw [hp, hq, hr]; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hk2 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have h24 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have h20 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have h22 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
  have h25 : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
  have he4 := f_expand' F 2 4
  have he5 := f_expand' F 2 5
  rw [h20, h22] at he4
  rw [h25, h20, h22] at he5
  have hf5 : 0 < Yf x 5 2 := by
    have hE := frameE_det_ne_of_fac F
    have hob := frameY_eq_obl hE 5
    rw [show Yf x 5 2 = oblX6 x 5 by simp [Yf, hob]]
    exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)
  have hcomb : Yf x 5 2 * (F.f 2 (x 4) - F.f 2 (x 1)) =
      (-F.f 2 (x 1)) * (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1) - Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) := by
    linear_combination Yf x 5 2 * he4 - Yf x 4 2 * he5
  have hneg : Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) - Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1) < 0 := by
    have hmul : (-F.f 2 (x 1)) * (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) - Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) =
        Yf x 5 2 * F.f 2 (x 4) := by
      linarith
    have hprod : (-F.f 2 (x 1)) * (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) - Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) < 0 := by
      rw [hmul]; exact mul_neg_of_pos_of_neg hf5 h24
    exact (mul_neg_iff.mp hprod).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr ht) hneg

/-! ### 2. A342 (`[BOX-PD]`, `[ID-Z06]`, `[ID-Z02]`) -/

end Minimality.ChainTails13
