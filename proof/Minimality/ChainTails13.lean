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

noncomputable def uViewP (x : Fin 7 → ℝ³) : ℝ³ :=
  (1 + omega4 x) • (x 0 - x 1) + (1 + omega3 x) • (x 2 - x 1) +
    (omega3 x * omega4 x - 1) • (x 6 - x 1)

private theorem p3_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

private theorem omega3_mul_p {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    omega3 x * Yf x 3 0 = Yf x 3 1 + Yf x 3 2 - 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  have hp := (p3_pos F).ne'
  have ho3 : omega3 x = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by simp [omega3, Yf, hob]
  rw [ho3]; field_simp

private theorem f7_01 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) - F.f 7 (x 1) = -omega3 x * (-F.f 7 (x 1)) := by
  have h3 := f_expand' F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h3
  apply mul_left_cancel₀ (p3_pos F).ne'
  linear_combination -h3 + (-F.f 7 (x 1)) * omega3_mul_p F

private theorem f4_21 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 4 (x 2) - F.f 4 (x 1) = -omega4 x * (-F.f 4 (x 1)) := by
  have h4 := f_expand' F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h4
  have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
  apply mul_left_cancel₀ (ViewA.b4_pos F).ne'
  linear_combination -h4 + (-F.f 4 (x 1)) * ho4

private theorem n7_v012_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, V012 x⟫ =
      (-F.f 7 (x 1)) * ((Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1)) := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub 7 0 1, F.inner_sub 7 2 1, f7_01 F, F.zero 7 2 (by decide)]
  ring

private theorem n4_v012_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 4, V012 x⟫ =
      (-F.f 4 (x 1)) * ((Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1)) := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub 4 0 1, F.inner_sub 4 2 1, f4_21 F, F.zero 4 0 (by decide)]
  ring

private theorem yf_pi24_swap {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (u v : Fin 7) (huv : (x ∘ pi24) u = x v) :
    Yf (x ∘ pi24) u 0 = Yf x v 0 ∧ Yf (x ∘ pi24) u 1 = Yf x v 2 ∧
      Yf (x ∘ pi24) u 2 = Yf x v 1 := by
  have hE := frameE_det_ne_of_fac F
  have hE' := frameE_det_ne_of_fac (sym24 F)
  have hu' := frame_eq (x ∘ pi24) 1 0 2 6 hE' u
  have hv := frame_eq x 1 0 2 6 hE v
  have hemb : emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) = emb (frameE x 1 0 2 6) (Yf x v) := by
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    rw [huv, h1x] at hu'
    exact add_left_cancel (hu'.symm.trans hv)
  have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) =
      Matrix.mulVec (frameE x 1 0 2 6) (Yf x v) := congrArg WithLp.ofLp hemb
  let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) u 0, Yf (x ∘ pi24) u 2, Yf (x ∘ pi24) u 1]
  have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
      Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have hzu : z = Yf x v := by
    have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
    have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩

private theorem boxL2_lt_omega3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hL2 : BoxL2 x F) :
    omega3 x * (Gm x 1 1 - Gm x 0 1) < Gm x 0 0 - Gm x 0 1 := by
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have hpos : 0 < ⟪F.N 7, V012 x⟫ := hL2.2
  rw [n7_v012_eq F] at hpos
  linarith [pos_of_mul_pos_right hpos hk7.le]

private theorem boxR2_lt_omega3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hR2 : BoxR2 x F) :
    omega3 x * (Gm x 2 2 - Gm x 0 2) < Gm x 0 0 - Gm x 0 2 := by
  have hE := frameE_det_ne_of_fac F
  have hE' := frameE_det_ne_of_fac (sym24 F)
  have h3 := yf_pi24_swap F 3 3 rfl
  have ho3 : omega3 (x ∘ pi24) = omega3 x := by
    have hp := frameY_eq_obl hE 3
    have hp' := frameY_eq_obl hE' 3
    have e0 : oblX0 (x ∘ pi24) 3 = oblX0 x 3 := by have := h3.1; simp only [Yf, hp, hp'] at this; exact this
    have e1 : oblX2 (x ∘ pi24) 3 = oblX6 x 3 := by have := h3.2.1; simp only [Yf, hp, hp'] at this; exact this
    have e2 : oblX6 (x ∘ pi24) 3 = oblX2 x 3 := by have := h3.2.2; simp only [Yf, hp, hp'] at this; exact this
    simp only [omega3, e0, e1, e2]; ring
  have hk7 : 0 < -(sym24 F).f 7 ((x ∘ pi24) 1) := neg_pos.mpr ((sym24 F).neg 7 1 (by decide))
  have hpos : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ := hR2.2
  rw [n7_v012_eq (sym24 F), ho3,
    show Gm (x ∘ pi24) 0 0 = Gm x 0 0 from rfl,
    show Gm (x ∘ pi24) 1 1 = Gm x 2 2 from rfl,
    show Gm (x ∘ pi24) 0 1 = Gm x 0 2 from rfl] at hpos
  linarith [pos_of_mul_pos_right hpos hk7.le]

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

/-- **`[A341 G1]`:** `c > 1` (`1 < Yf x 4 2`) strictly in the `m7`/`m3` class! -/
theorem a341_g1_c_gt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbq : Yf x 4 1 ≤ Yf x 3 1) (hO : OB1 x)
    (hf4 : 0 < ⟪F.N 4, V012 x⟫) (hf8 : ⟪F.N 8, V012 x⟫ < 0)
    (hh32 : h012 x 3 < 1) (hh34 : h012 x 3 < h012 x 4) :
    1 < Yf x 4 2 := by
  by_contra hc_le
  push Not at hc_le
  obtain ⟨_hA, hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  have hMne : M22_012 x ≠ 0 := hMpos.ne'
  have hmu_nn : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu
  have hb_pos : 0 < Yf x 4 1 := ViewA.b4_pos F
  have hr_pos : 0 < Yf x 3 2 := by
    have hE := frameE_det_ne_of_fac F
    have hob := frameY_eq_obl hE 3
    rw [show Yf x 3 2 = oblX6 x 3 by simp [Yf, hob]]
    exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 3) (by decide)
  -- Step 1: `b * (1 - r) > q * (1 - c)` from `hf4`, `hf8`, `c <= 1`, and `F.f 4 (x 3) < 0`
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hAB_pos : 0 < (Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1) := by
    rw [n4_v012_eq F] at hf4
    exact pos_of_mul_pos_right hf4 hk4.le
  have hV_decomp : V012 x = (Gm x 0 0 - Gm x 0 1) • ViewA.uViewA x +
      ((Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1)) • (x 0 - x 1) := by
    rw [V012_eq, ViewA.uViewA]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h80 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have h83 : F.f 8 (x 3) = 0 := F.zero 8 3 (by decide)
  have h84 : F.f 8 (x 4) = 0 := F.zero 8 4 (by decide)
  have h86 : F.f 8 (x 6) = 0 := F.zero 8 6 (by decide)
  have he83 := f_expand' F 8 3
  have he84 := f_expand' F 8 4
  rw [h83, h86] at he83
  rw [h84, h86] at he84
  have hN8_uA : Yf x 4 1 * ⟪F.N 8, ViewA.uViewA x⟫ = (Yf x 4 2 - 1) * F.f 8 (x 0) := by
    rw [ViewA.uA_inner F 8]
    have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
    linear_combination (F.f 8 (x 0) - F.f 8 (x 1)) * ho4 - he84
  have hu0_neg : F.f 8 (x 0) - F.f 8 (x 1) < 0 := by
    have hmul : Yf x 4 1 * ⟪F.N 8, V012 x⟫ =
        (Gm x 0 0 - Gm x 0 1) * ((Yf x 4 2 - 1) * F.f 8 (x 0)) +
        ((Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1)) *
          (Yf x 4 1 * (F.f 8 (x 0) - F.f 8 (x 1))) := by
      rw [hV_decomp, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 8 0 1]
      linear_combination (Gm x 0 0 - Gm x 0 1) * hN8_uA
    have hneg : Yf x 4 1 * ⟪F.N 8, V012 x⟫ < 0 := mul_neg_of_pos_of_neg hb_pos hf8
    have hnn : 0 ≤ (Gm x 0 0 - Gm x 0 1) * ((Yf x 4 2 - 1) * F.f 8 (x 0)) :=
      mul_nonneg hB.le (mul_nonneg_of_nonpos_of_nonpos (by linarith) h80.le)
    have hterm : ((Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1)) *
        (Yf x 4 1 * (F.f 8 (x 0) - F.f 8 (x 1))) < 0 := by linarith
    have hprod : Yf x 4 1 * (F.f 8 (x 0) - F.f 8 (x 1)) < 0 :=
      (mul_neg_iff.mp hterm).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
    exact (mul_neg_iff.mp hprod).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
  have h43_neg : Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1 <
      Yf x 3 1 * (Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 2 - 1) := by
    have h43 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    have he43 := f_expand' F 4 3
    have h40 : F.f 4 (x 0) = 0 := F.zero 4 0 (by decide)
    have h46 : F.f 4 (x 6) = 0 := F.zero 4 6 (by decide)
    rw [h40, h46] at he43
    have h42 : F.f 4 (x 2) - F.f 4 (x 1) = -omega4 x * (-F.f 4 (x 1)) := by
      have he44 := f_expand' F 4 4
      rw [F.zero 4 4 (by decide), h40, h46] at he44
      have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
      apply mul_left_cancel₀ hb_pos.ne'
      linear_combination -he44 + (-F.f 4 (x 1)) * ho4
    rw [h42] at he43
    have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
    have hmul : Yf x 4 1 * F.f 4 (x 3) =
        (-F.f 4 (x 1)) * (Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) -
          Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1)) := by
      linear_combination Yf x 4 1 * he43 - Yf x 3 1 * (-F.f 4 (x 1)) * ho4
    have hneg : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) - Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) < 0 := by
      have hprod : (-F.f 4 (x 1)) * (Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) -
          Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1)) < 0 := by
        rw [← hmul]; exact mul_neg_of_pos_of_neg hb_pos h43
      exact (mul_neg_iff.mp hprod).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
    linarith
  have hrel : (Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1) * (F.f 8 (x 0) - F.f 8 (x 1)) =
      (Yf x 3 1 * (Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 2 - 1)) * (-F.f 8 (x 1)) := by
    linear_combination -Yf x 4 1 * he83 + Yf x 3 1 * he84
  have hk8 : 0 < -F.f 8 (x 1) := neg_pos.mpr (F.neg 8 1 (by decide))
  have hstep1 : 0 < Yf x 3 1 * (Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 2 - 1) := by
    by_contra hle
    push Not at hle
    have h1 : (Yf x 3 1 * (Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 2 - 1)) * (-F.f 8 (x 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hk8.le
    rw [← hrel] at h1
    have h2 : 0 ≤ Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1 :=
      nonneg_of_mul_nonpos_left h1 hu0_neg
    linarith
  -- Step 2: `c - r > 0`
  have hcr : 0 < Yf x 4 2 - Yf x 3 2 := by
    have : Yf x 4 1 * (1 - Yf x 3 2) > Yf x 3 1 * (1 - Yf x 4 2) := by linarith
    have : Yf x 3 1 * (1 - Yf x 4 2) ≥ Yf x 4 1 * (1 - Yf x 4 2) :=
      mul_le_mul_of_nonneg_right hbq (by linarith)
    nlinarith
  -- Step 3: eliminate `mu012 x >= 0` between `h3 < 1` and `h3 < h4`
  have hh3 := h012_eq F hMne 3
  have hh4 := h012_eq F hMne 4
  have hp1 : Yf x 3 0 + Yf x 3 1 - 1 < mu012 x * Yf x 3 2 := by rw [hh3] at hh32; linarith
  have hp2 : mu012 x * (Yf x 4 2 - Yf x 3 2) < (Yf x 4 0 + Yf x 4 1) - (Yf x 3 0 + Yf x 3 1) := by
    rw [hh3, hh4] at hh34; linarith
  have hstep3 : Yf x 4 2 * (Yf x 3 0 + Yf x 3 1 - 1) < Yf x 3 2 * (Yf x 4 0 + Yf x 4 1 - 1) := by
    have m1 : (Yf x 4 2 - Yf x 3 2) * (Yf x 3 0 + Yf x 3 1 - 1) <
        (Yf x 4 2 - Yf x 3 2) * (mu012 x * Yf x 3 2) :=
      mul_lt_mul_of_pos_left hp1 hcr
    have m2 : Yf x 3 2 * (mu012 x * (Yf x 4 2 - Yf x 3 2)) <
        Yf x 3 2 * ((Yf x 4 0 + Yf x 4 1) - (Yf x 3 0 + Yf x 3 1)) :=
      mul_lt_mul_of_pos_left hp2 hr_pos
    linarith
  -- Step 4 & 5: contradict `a341_id_h34`
  have h34_pos := (a341_id_h34 F ht hx3).2
  linarith

/-- **`[A341 G1]` (`pi24` mirror):** `e > 1` (`1 < Yf x 5 1`) strictly! -/
theorem a341_g1_e_gt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hfr : Yf x 5 2 ≤ Yf x 3 2) (hO : OB1 x)
    (hf2 : 0 < ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫) (hf6 : ⟪(sym24 F).N 8, V012 (x ∘ pi24)⟫ < 0)
    (hh32 : h012 (x ∘ pi24) 3 < 1) (hh35 : h012 (x ∘ pi24) 3 < h012 (x ∘ pi24) 4) :
    1 < Yf x 5 1 := by
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 = t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) +
      s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    change x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [hx3]; abel
  have h3 := yf_pi24_swap F 3 3 rfl
  have h4 := yf_pi24_swap F 4 5 rfl
  have hbq' : Yf (x ∘ pi24) 4 1 ≤ Yf (x ∘ pi24) 3 1 := by
    rw [h4.2.1, h3.2.1]; exact hfr
  have hgt := a341_g1_c_gt_one (sym24 F) hs hx3' hbq' hO' hf2 hf6 hh32 hh35
  rw [h4.2.2] at hgt
  exact hgt

/-! ### 2. A342 (`[BOX-PD]`, `[ID-Z06]`, `[ID-Z02]`) -/

/-- **`[A342 BOX-PD]` (left):** on `BoxL2 ∧ OB1 ∧ CbarIn`, `0 < Gm x 0 0 + omega3 x * Gm x 0 1`. -/
theorem a342_box_pd_L {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hL2 : BoxL2 x F) (hO : OB1 x) (hC : CbarIn x) :
    0 < Gm x 0 0 + omega3 x * Gm x 0 1 := by
  obtain ⟨_hA, hB, hM22, _hmu⟩ := v012_pos_of_ob1 F hO
  have hx01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide))
  have hg01_le : Gm x 0 1 ≤ 0 := hO.1
  have hg00 : 0 < Gm x 0 0 := by
    simpa [Gm, frameGram] using
      lt_of_le_of_ne (real_inner_self_nonneg (x := x 0 - x 1)) (inner_self_ne_zero.mpr hx01).symm
  have hlt := boxL2_lt_omega3 F hL2
  have ho3 : 0 < omega3 x := hC.1
  -- `g00 * (g00 - g01) > o3 * (g00 * g11 - g00 * g01) > o3 * (-g01) * (g00 - g01)`
  have h1 : omega3 x * (Gm x 0 0 * (Gm x 1 1 - Gm x 0 1)) < Gm x 0 0 * (Gm x 0 0 - Gm x 0 1) := by
    nlinarith
  have h2 : (-Gm x 0 1) * (Gm x 0 0 - Gm x 0 1) < Gm x 0 0 * (Gm x 1 1 - Gm x 0 1) := by
    nlinarith [hM22]
  have h3 : omega3 x * ((-Gm x 0 1) * (Gm x 0 0 - Gm x 0 1)) < Gm x 0 0 * (Gm x 0 0 - Gm x 0 1) :=
    lt_trans (mul_lt_mul_of_pos_left h2 ho3) h1
  have hpos : 0 < Gm x 0 0 - Gm x 0 1 := by linarith
  nlinarith

/-- **`[A342 BOX-PD]` (right):** on `BoxR2 ∧ OB1 ∧ CbarIn`, `0 < Gm x 0 0 + omega3 x * Gm x 0 2`. -/
theorem a342_box_pd_R {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hR2 : BoxR2 x F) (hO : OB1 x) (hC : CbarIn x) :
    0 < Gm x 0 0 + omega3 x * Gm x 0 2 := by
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  obtain ⟨_hA', hB', hM22', _hmu'⟩ := v012_pos_of_ob1 (sym24 F) hO'
  have hx01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide))
  have hg02_le : Gm x 0 2 ≤ 0 := hO.2.1
  have hg00 : 0 < Gm x 0 0 := by
    simpa [Gm, frameGram] using
      lt_of_le_of_ne (real_inner_self_nonneg (x := x 0 - x 1)) (inner_self_ne_zero.mpr hx01).symm
  have hlt := boxR2_lt_omega3 F hR2
  have ho3 : 0 < omega3 x := hC.1
  have hM22'' : 0 < Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2 := by
    simpa [show Gm (x ∘ pi24) 0 0 = Gm x 0 0 from rfl,
      show Gm (x ∘ pi24) 1 1 = Gm x 2 2 from rfl,
      show Gm (x ∘ pi24) 0 1 = Gm x 0 2 from rfl] using hM22'
  have h1 : omega3 x * (Gm x 0 0 * (Gm x 2 2 - Gm x 0 2)) < Gm x 0 0 * (Gm x 0 0 - Gm x 0 2) := by
    nlinarith
  have h2 : (-Gm x 0 2) * (Gm x 0 0 - Gm x 0 2) < Gm x 0 0 * (Gm x 2 2 - Gm x 0 2) := by
    nlinarith [hM22'']
  have h3 : omega3 x * ((-Gm x 0 2) * (Gm x 0 0 - Gm x 0 2)) < Gm x 0 0 * (Gm x 0 0 - Gm x 0 2) :=
    lt_trans (mul_lt_mul_of_pos_left h2 ho3) h1
  have hpos : 0 < Gm x 0 0 - Gm x 0 2 := by linarith
  nlinarith

private theorem z0_eq {x : Fin 7 → ℝ³} :
    ⟪x 0 - x 1, uViewP x⟫ =
      (1 + omega4 x) * Gm x 0 0 + (1 + omega3 x) * Gm x 0 1 +
        (omega3 x * omega4 x - 1) * Gm x 0 2 := by
  simp only [uViewP, inner_add_right, real_inner_smul_right, Gm, frameGram, Matrix.of_apply,
    Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]

private theorem z2_eq {x : Fin 7 → ℝ³} :
    ⟪x 2 - x 1, uViewP x⟫ =
      (1 + omega4 x) * Gm x 0 1 + (1 + omega3 x) * Gm x 1 1 +
        (omega3 x * omega4 x - 1) * Gm x 1 2 := by
  have hs01 : Gm x 1 0 = Gm x 0 1 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 1) 0).symm
  simp only [uViewP, inner_add_right, real_inner_smul_right]
  change (1 + omega4 x) * Gm x 1 0 + (1 + omega3 x) * Gm x 1 1 +
    (omega3 x * omega4 x - 1) * Gm x 1 2 = _
  rw [hs01]

private theorem z6_eq {x : Fin 7 → ℝ³} :
    ⟪x 6 - x 1, uViewP x⟫ =
      (1 + omega4 x) * Gm x 0 2 + (1 + omega3 x) * Gm x 1 2 +
        (omega3 x * omega4 x - 1) * Gm x 2 2 := by
  have hs02 : Gm x 2 0 = Gm x 0 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 2) 0).symm
  have hs12 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 2) 1).symm
  simp only [uViewP, inner_add_right, real_inner_smul_right]
  change (1 + omega4 x) * Gm x 2 0 + (1 + omega3 x) * Gm x 2 1 +
    (omega3 x * omega4 x - 1) * Gm x 2 2 = _
  rw [hs02, hs12]

/-- **`[A342 ID-Z06]`:** exact 1-line ring identity for `ω₃ * (z₀ - z₆)`. -/
theorem a342_id_z06 (x : Fin 7 → ℝ³) :
    omega3 x * (⟪x 0 - x 1, uViewP x⟫ - ⟪x 6 - x 1, uViewP x⟫) =
      (omega3 x * omega4 x - 1) * ((Gm x 0 0 - Gm x 0 2) - omega3 x * (Gm x 2 2 - Gm x 0 2)) +
      (1 + omega3 x) * (Gm x 0 0 + omega3 x * Gm x 0 1) +
      (1 + omega3 x) * (-Gm x 0 2 - omega3 x * Gm x 1 2) := by
  rw [z0_eq, z6_eq]; ring

/-- **`[A342 ID-Z02]`:** exact 1-line ring identity for `ω₃ * (z₀ - z₂)`. -/
theorem a342_id_z02 (x : Fin 7 → ℝ³) :
    omega3 x * (⟪x 0 - x 1, uViewP x⟫ - ⟪x 2 - x 1, uViewP x⟫) =
      (1 + omega3 x) * ((Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1)) +
      (omega3 x * omega4 x - 1) * (Gm x 0 0 + omega3 x * Gm x 0 2) +
      (omega3 x * omega4 x - 1) * (-Gm x 0 1 - omega3 x * Gm x 1 2) := by
  rw [z0_eq, z2_eq]; ring

private theorem omega34_gt_one {x : Fin 7 → ℝ³} (hC : CbarIn x) : 1 < omega3 x * omega4 x := by
  have ho3 := hC.1; have ho4 := hC.2.1; have ho5 := hC.2.2.1; have hD := hC.2.2.2
  dsimp only [Delta24] at hD
  nlinarith [mul_pos ho3 ho4]

/-- **`[A342]`:** `z₆ < z₀` unconditionally on `BoxL2 ∧ BoxR2 ∧ OB1 ∧ CbarIn`. -/
theorem a342_z6_lt_z0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hL2 : BoxL2 x F) (hR2 : BoxR2 x F) (hO : OB1 x) (hC : CbarIn x) :
    ⟪x 6 - x 1, uViewP x⟫ < ⟪x 0 - x 1, uViewP x⟫ := by
  have h1 : 0 < omega3 x * omega4 x - 1 := sub_pos.mpr (omega34_gt_one hC)
  have h2 : 0 < (Gm x 0 0 - Gm x 0 2) - omega3 x * (Gm x 2 2 - Gm x 0 2) :=
    sub_pos.mpr (boxR2_lt_omega3 F hR2)
  have h3 : 0 < Gm x 0 0 + omega3 x * Gm x 0 1 := a342_box_pd_L F hL2 hO hC
  have hg02 : Gm x 0 2 ≤ 0 := hO.2.1
  have hg12 : Gm x 1 2 ≤ 0 := hO.2.2
  have h4 : 0 ≤ -Gm x 0 2 - omega3 x * Gm x 1 2 := by nlinarith [hC.1]
  have hmul : 0 < omega3 x * (⟪x 0 - x 1, uViewP x⟫ - ⟪x 6 - x 1, uViewP x⟫) := by
    rw [a342_id_z06 x]
    nlinarith [mul_pos h1 h2, mul_pos (by linarith [hC.1] : 0 < 1 + omega3 x) h3]
  have hdiff : 0 < ⟪x 0 - x 1, uViewP x⟫ - ⟪x 6 - x 1, uViewP x⟫ :=
    pos_of_mul_pos_right hmul hC.1.le
  linarith

/-- **`[A342]`:** `z₂ < z₀` unconditionally on `BoxL2 ∧ BoxR2 ∧ OB1 ∧ CbarIn`. -/
theorem a342_z2_lt_z0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hL2 : BoxL2 x F) (hR2 : BoxR2 x F) (hO : OB1 x) (hC : CbarIn x) :
    ⟪x 2 - x 1, uViewP x⟫ < ⟪x 0 - x 1, uViewP x⟫ := by
  have h1 : 0 < omega3 x * omega4 x - 1 := sub_pos.mpr (omega34_gt_one hC)
  have h2 : 0 < (Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1) :=
    sub_pos.mpr (boxL2_lt_omega3 F hL2)
  have h3 : 0 < Gm x 0 0 + omega3 x * Gm x 0 2 := a342_box_pd_R F hR2 hO hC
  have hg01 : Gm x 0 1 ≤ 0 := hO.1
  have hg12 : Gm x 1 2 ≤ 0 := hO.2.2
  have h4 : 0 ≤ -Gm x 0 1 - omega3 x * Gm x 1 2 := by nlinarith [hC.1]
  have hmul : 0 < omega3 x * (⟪x 0 - x 1, uViewP x⟫ - ⟪x 2 - x 1, uViewP x⟫) := by
    rw [a342_id_z02 x]
    nlinarith [mul_pos (by linarith [hC.1] : 0 < 1 + omega3 x) h2, mul_pos h1 h3]
  have hdiff : 0 < ⟪x 0 - x 1, uViewP x⟫ - ⟪x 2 - x 1, uViewP x⟫ :=
    pos_of_mul_pos_right hmul hC.1.le
  linarith

end Minimality.ChainTails13
