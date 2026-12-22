module

public import Minimality.Type24W63Radon
public import Minimality.M4Sym24
public import Minimality.Type24Z0
public import Minimality.Type24SAT.K24.Par2546

@[expose] public section

/-!
# Type 24: `E23` mirror, `mustar`/`mu23` coupling, and the `0345` facet cell (`A36`)

Formalizes the A36 referee specs in `Minimality.T24.A20`:
1. `mu23`, `mustar_comp_pi24`, `e23_closes_mu23_pos`: `pi24` transport of `w63_closes_mustar_pos`
   to `E23 = x 3 - x 2` on `{1 < oblX2 x 3, 0 < mu23 x}` with non-tie genericity on `{0,2,3,5,6}`.
2. `mustar_mu23_coupling`, `mustar_eq`, `mu23_eq`, `delta_pos_of_mustar_nonpos`.
3. `facetCell_0345`, `mustar_or_mu23_nonneg`, `mustar_or_mu23_pos`: on `¬ FacetCell24 fs` with
   `be ≤ 1` and `al ≤ 1` (from `par2546_quad`), either `0 ≤ mustar x` or `0 ≤ mu23 x` (strict for
   `be < 1` and `al < 1` under `CbarIn x`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.A20

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.T24.Sym Minimality.T24.M4 Minimality.T24.A15 Minimality.T24.Z0
  Minimality.T24.Par Minimality.T24 Minimality.LexCell

/-! ### 1. `E23` mirror (`mustar_comp_pi24`) -/

/-! ### 2. Coupling & algebraic identities -/

private theorem oblX_of_affine {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {al be : ℝ}
    (hq : x 3 - x 0 = al • (x 5 - x 0) + be • (x 4 - x 0)) :
    oblX0 x 3 = (1 - al - be) + al * oblX0 x 5 + be * oblX0 x 4 ∧
    oblX2 x 3 = al * oblX2 x 5 + be * oblX2 x 4 ∧
    oblX6 x 3 = al * oblX6 x 5 + be * oblX6 x 4 := by
  have hrep3 : x 3 - x 1 = (1 - al - be) • (x 0 - x 1) + al • (x 5 - x 1) + be • (x 4 - x 1) := by
    have e3 : x 3 - x 1 = (x 3 - x 0) + (x 0 - x 1) := by abel
    have e5 : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
    have e4 : x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
    rw [e3, hq, e5, e4]; module
  have eval_fac : ∀ t : Fin 9, F.f t (x 3) =
      (1 - al - be) * F.f t (x 0) + al * F.f t (x 5) + be * F.f t (x 4) := by
    intro t
    have h1 := congrArg (fun w => ⟪F.N t, w⟫) hrep3
    simp only [inner_add_right, real_inner_smul_right, ← F.hN] at h1
    linarith
  have h0 : oblX0 x 3 = (1 - al - be) + al * oblX0 x 5 + be * oblX0 x 4 := by
    have e5_3 := fac_eval F 5 3
    have e5_4 := fac_eval F 5 4
    have e5_5 := fac_eval F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5_3 e5_4 e5_5
    have h5 := eval_fac 5
    have h51 : F.f 5 (x 1) = 0 := F.zero 5 1 (by decide)
    have h50 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    have hid : F.f 5 (x 0) * (oblX0 x 3 - ((1 - al - be) + al * oblX0 x 5 + be * oblX0 x 4)) = 0 := by
      linear_combination -e5_3 + al * e5_5 + be * e5_4 + h5 - h51 * 0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left h50.ne)
  have h2 : oblX2 x 3 = al * oblX2 x 5 + be * oblX2 x 4 := by
    have e1_3 := fac_eval F 1 3
    have e1_4 := fac_eval F 1 4
    have e1_5 := fac_eval F 1 5
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e1_3 e1_4 e1_5
    have h1 := eval_fac 1
    rw [F.zero 1 0 (by decide), mul_zero, zero_add] at h1
    have h12 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    have hid : F.f 1 (x 2) * (oblX2 x 3 - (al * oblX2 x 5 + be * oblX2 x 4)) = 0 := by
      linear_combination -e1_3 + al * e1_5 + be * e1_4 + h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left h12.ne)
  have h6 : oblX6 x 3 = al * oblX6 x 5 + be * oblX6 x 4 := by
    have e0_3 := fac_eval F 0 3
    have e0_4 := fac_eval F 0 4
    have e0_5 := fac_eval F 0 5
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e0_3 e0_4 e0_5
    have h0' := eval_fac 0
    rw [F.zero 0 0 (by decide), mul_zero, zero_add] at h0'
    have h06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    have hid : F.f 0 (x 6) * (oblX6 x 3 - (al * oblX6 x 5 + be * oblX6 x 4)) = 0 := by
      linear_combination -e0_3 + al * e0_5 + be * e0_4 + h0'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left h06.ne)
  exact ⟨h0, h2, h6⟩

/-! ### 3. `0345` facet cell and `mustar_or_mu23_nonneg` -/

private noncomputable def u0546 (x : Fin 7 → ℝ³) : ℝ³ :=
  (omega4 x * omega5 x - 1) • (x 0 - x 1) +
    (omega5 x + 1) • (x 2 - x 1) + (omega4 x + 1) • (x 6 - x 1)

private theorem u0546_fac3_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 3, u0546 x⟫ := by
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hom4_eq : oblX2 x 4 * omega4 x = oblX0 x 4 + oblX6 x 4 - 1 := by
    simp only [omega4]; field_simp [hb4.ne']
  have hom5_eq : oblX6 x 5 * omega5 x = oblX0 x 5 + oblX2 x 5 - 1 := by
    simp only [omega5]; field_simp [hc5.ne']
  have hlin3 : ⟪F.N 3, u0546 x⟫ =
      (omega4 x * omega5 x - 1) * (F.f 3 (x 0) - F.f 3 (x 1)) +
      (omega5 x + 1) * (F.f 3 (x 2) - F.f 3 (x 1)) +
      (omega4 x + 1) * (F.f 3 (x 6) - F.f 3 (x 1)) := by
    dsimp only [u0546]
    simp only [inner_add_right, real_inner_smul_right, ← F.hN]
  have hf2_6 : F.f 2 (x 6) = (1 + omega5 x) * F.f 2 (x 1) := by
    have ev2_5 := fac_eval F 2 5
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), F.zero 2 5 (by decide)] at ev2_5
    have h2_id : oblX6 x 5 * (F.f 2 (x 6) - (1 + omega5 x) * F.f 2 (x 1)) = 0 := by
      linear_combination -ev2_5 - F.f 2 (x 1) * hom5_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2_id).resolve_left hc5.ne')
  have hf4_2 : F.f 4 (x 2) = (1 + omega4 x) * F.f 4 (x 1) := by
    have ev4_4 := fac_eval F 4 4
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at ev4_4
    have h4_id : oblX2 x 4 * (F.f 4 (x 2) - (1 + omega4 x) * F.f 4 (x 1)) = 0 := by
      linear_combination -ev4_4 - F.f 4 (x 1) * hom4_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4_id).resolve_left hb4.ne')
  have h31 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have h32 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have h36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have ev3_4 := fac_eval F 3 4
  have ev3_5 := fac_eval F 3 5
  rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide)] at ev3_4
  rw [F.zero 3 0 (by decide), F.zero 3 5 (by decide)] at ev3_5
  have e3_4 : oblX2 x 4 * (F.f 3 (x 2) - F.f 3 (x 1)) +
      oblX6 x 4 * (F.f 3 (x 6) - F.f 3 (x 1)) =
      (oblX0 x 4 - 1) * F.f 3 (x 1) := by linarith
  have e3_5 : oblX2 x 5 * (F.f 3 (x 2) - F.f 3 (x 1)) +
      oblX6 x 5 * (F.f 3 (x 6) - F.f 3 (x 1)) =
      (oblX0 x 5 - 1) * F.f 3 (x 1) := by linarith
  have hb4om : 0 < oblX2 x 4 * (omega4 x + 1) := by
    have hid : oblX2 x 4 * (omega4 x + 1) * F.f 3 (x 1) =
        oblX2 x 4 * F.f 3 (x 2) + oblX6 x 4 * F.f 3 (x 6) := by
      linear_combination -e3_4 + F.f 3 (x 1) * hom4_eq
    have hneg : oblX2 x 4 * (omega4 x + 1) * F.f 3 (x 1) < 0 := by
      rw [hid]; nlinarith
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hn h31.le]
  have hc5om : 0 < oblX6 x 5 * (omega5 x + 1) := by
    have hid : oblX6 x 5 * (omega5 x + 1) * F.f 3 (x 1) =
        oblX2 x 5 * F.f 3 (x 2) + oblX6 x 5 * F.f 3 (x 6) := by
      linear_combination -e3_5 + F.f 3 (x 1) * hom5_eq
    have hneg : oblX6 x 5 * (omega5 x + 1) * F.f 3 (x 1) < 0 := by
      rw [hid]; nlinarith
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hn h31.le]
  have h4_025 : 0 < oblX6 x 4 * (omega5 x + 1) - oblX2 x 4 * (omega4 x + 1) := by
    have ev2_4 := fac_eval F 2 4
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), hf2_6] at ev2_4
    have h21 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have h24 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    have hid : F.f 2 (x 4) =
        F.f 2 (x 1) * (oblX6 x 4 * (omega5 x + 1) - oblX2 x 4 * (omega4 x + 1)) := by
      linear_combination ev2_4 + F.f 2 (x 1) * hom4_eq
    rw [hid] at h24
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h21.le hn]
  have h5_046 : 0 < oblX2 x 5 * (omega4 x + 1) - oblX6 x 5 * (omega5 x + 1) := by
    have ev4_5 := fac_eval F 4 5
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide), hf4_2] at ev4_5
    have h41 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
    have h45 : F.f 4 (x 5) < 0 := F.neg 4 5 (by decide)
    have hid : F.f 4 (x 5) =
        F.f 4 (x 1) * (oblX2 x 5 * (omega4 x + 1) - oblX6 x 5 * (omega5 x + 1)) := by
      linear_combination ev4_5 + F.f 4 (x 1) * hom5_eq
    rw [hid] at h45
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h41.le hn]
  have hdet : oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4 < 0 := by
    have hlt1 : oblX2 x 4 * (omega4 x + 1) < oblX6 x 4 * (omega5 x + 1) := sub_pos.mp h4_025
    have hlt2 : oblX6 x 5 * (omega5 x + 1) < oblX2 x 5 * (omega4 x + 1) := sub_pos.mp h5_046
    have hmul : (oblX2 x 4 * (omega4 x + 1)) * (oblX6 x 5 * (omega5 x + 1)) <
        (oblX6 x 4 * (omega5 x + 1)) * (oblX2 x 5 * (omega4 x + 1)) :=
      mul_lt_mul'' hlt1 hlt2 hb4om.le hc5om.le
    have hom_pos : 0 < (omega4 x + 1) * (omega5 x + 1) := by
      have hc4om : 0 < oblX6 x 4 * (omega5 x + 1) := lt_trans hb4om hlt1
      have hp1 : 0 < omega4 x + 1 := (mul_pos_iff_of_pos_left hb4).mp hb4om
      have hp2 : 0 < omega5 x + 1 := (mul_pos_iff_of_pos_left hc4).mp hc4om
      exact mul_pos hp1 hp2
    have hmul' : (oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4) *
        ((omega4 x + 1) * (omega5 x + 1)) < 0 := by
      have heq : (oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4) *
          ((omega4 x + 1) * (omega5 x + 1)) =
          (oblX2 x 4 * (omega4 x + 1)) * (oblX6 x 5 * (omega5 x + 1)) -
          (oblX6 x 4 * (omega5 x + 1)) * (oblX2 x 5 * (omega4 x + 1)) := by ring
      rw [heq]; exact sub_neg.mpr hmul
    by_contra hn; push Not at hn
    exact absurd hmul' (not_lt.mpr (mul_nonneg hn hom_pos.le))
  have hid3 : (oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4) * ⟪F.N 3, u0546 x⟫ =
      F.f 3 (x 1) *
        (oblX6 x 4 * (omega5 x + 1) - oblX2 x 4 * (omega4 x + 1)) *
        (oblX2 x 5 * (omega4 x + 1) - oblX6 x 5 * (omega5 x + 1)) := by
    rw [hlin3, F.zero 3 0 (by decide)]
    clear h32 h36 hb4om hc5om h4_025 h5_046 hdet
    linear_combination (oblX6 x 5 * (omega5 x + 1) - oblX2 x 5 * (omega4 x + 1)) * e3_4 +
      (oblX2 x 4 * (omega4 x + 1) - oblX6 x 4 * (omega5 x + 1)) * e3_5 +
      (-(oblX6 x 5 * (omega5 x + 1) - oblX2 x 5 * (omega4 x + 1)) * F.f 3 (x 1)) * hom4_eq +
      (-(oblX2 x 4 * (omega4 x + 1) - oblX6 x 4 * (omega5 x + 1)) * F.f 3 (x 1)) * hom5_eq
  have hprod_neg : (oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4) * ⟪F.N 3, u0546 x⟫ < 0 := by
    rw [hid3]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h31 h4_025) h5_046
  by_contra hn; push Not at hn
  exact absurd hprod_neg (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hdet.le hn))

private theorem facetCell_0345_fac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (k4 : oblX0 x 4 + oblX2 x 4 + omega5 x * (1 - oblX6 x 4) < 0)
    (k5 : oblX0 x 5 + oblX6 x 5 + omega4 x * (1 - oblX2 x 5) < 0) :
    ∃ u : ℝ³, 0 < ⟪F.N 3, u⟫ ∧ ∀ s ∈ nb (3 : Fin 9), ⟪F.N s, u⟫ < 0 := by
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hom4_eq : oblX2 x 4 * omega4 x = oblX0 x 4 + oblX6 x 4 - 1 := by
    simp only [omega4]; field_simp [hb4.ne']
  have hom5_eq : oblX6 x 5 * omega5 x = oblX0 x 5 + oblX2 x 5 - 1 := by
    simp only [omega5]; field_simp [hc5.ne']
  let u0 : ℝ³ := u0546 x
  have hlin_u0 : ∀ s : Fin 9, ⟪F.N s, u0⟫ =
      (omega4 x * omega5 x - 1) * (F.f s (x 0) - F.f s (x 1)) +
      (omega5 x + 1) * (F.f s (x 2) - F.f s (x 1)) +
      (omega4 x + 1) * (F.f s (x 6) - F.f s (x 1)) := by
    intro s
    dsimp only [u0, u0546]
    simp only [inner_add_right, real_inner_smul_right, ← F.hN]
  have hf2_6 : F.f 2 (x 6) = (1 + omega5 x) * F.f 2 (x 1) := by
    have ev2_5 := fac_eval F 2 5
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), F.zero 2 5 (by decide)] at ev2_5
    have h2_id : oblX6 x 5 * (F.f 2 (x 6) - (1 + omega5 x) * F.f 2 (x 1)) = 0 := by
      linear_combination -ev2_5 - F.f 2 (x 1) * hom5_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2_id).resolve_left hc5.ne')
  have hf4_2 : F.f 4 (x 2) = (1 + omega4 x) * F.f 4 (x 1) := by
    have ev4_4 := fac_eval F 4 4
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at ev4_4
    have h4_id : oblX2 x 4 * (F.f 4 (x 2) - (1 + omega4 x) * F.f 4 (x 1)) = 0 := by
      linear_combination -ev4_4 - F.f 4 (x 1) * hom4_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4_id).resolve_left hb4.ne')
  have hu0_2 : ⟪F.N 2, u0⟫ = 0 := by
    rw [hlin_u0 2, F.zero 2 0 (by decide), F.zero 2 2 (by decide), hf2_6]; ring
  have hu0_4 : ⟪F.N 4, u0⟫ = 0 := by
    rw [hlin_u0 4, F.zero 4 0 (by decide), F.zero 4 6 (by decide), hf4_2]; ring
  have hu0_8 : ⟪F.N 8, u0⟫ < 0 := by
    have ev8_4 := fac_eval F 8 4
    rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at ev8_4
    have h80 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
    have hid : oblX2 x 4 * ⟪F.N 8, u0⟫ =
        -(oblX0 x 4 + oblX2 x 4 + omega5 x * (1 - oblX6 x 4)) * F.f 8 (x 0) := by
      rw [hlin_u0 8, F.zero 8 6 (by decide)]
      linear_combination -(omega5 x + 1) * ev8_4 +
        (omega5 x * (F.f 8 (x 0) - F.f 8 (x 1)) - F.f 8 (x 1)) * hom4_eq
    have hprod : oblX2 x 4 * ⟪F.N 8, u0⟫ < 0 := by
      rw [hid]
      exact mul_neg_of_pos_of_neg (neg_pos.mpr k4) h80
    by_contra hn; push Not at hn
    exact absurd hprod (not_lt.mpr (mul_nonneg hb4.le hn))
  have hu0_6 : ⟪F.N 6, u0⟫ < 0 := by
    have ev6_5 := fac_eval F 6 5
    rw [F.zero 6 2 (by decide), F.zero 6 5 (by decide)] at ev6_5
    have h60 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
    have hid : oblX6 x 5 * ⟪F.N 6, u0⟫ =
        -(oblX0 x 5 + oblX6 x 5 + omega4 x * (1 - oblX2 x 5)) * F.f 6 (x 0) := by
      rw [hlin_u0 6, F.zero 6 2 (by decide)]
      linear_combination -(omega4 x + 1) * ev6_5 +
        (omega4 x * (F.f 6 (x 0) - F.f 6 (x 1)) - F.f 6 (x 1)) * hom5_eq
    have hprod : oblX6 x 5 * ⟪F.N 6, u0⟫ < 0 := by
      rw [hid]
      exact mul_neg_of_pos_of_neg (neg_pos.mpr k5) h60
    by_contra hn; push Not at hn
    exact absurd hprod (not_lt.mpr (mul_nonneg hc5.le hn))
  have hu0_3 : 0 < ⟪F.N 3, u0⟫ := u0546_fac3_pos F
  have h21 : ⟪F.N 2, -(x 0 - x 1)⟫ < 0 := by
    rw [inner_neg_right, ← F.hN 2 (x 0) (x 1), F.zero 2 0 (by decide), zero_sub, neg_neg]
    exact F.neg 2 1 (by decide)
  have h41 : ⟪F.N 4, -(x 0 - x 1)⟫ < 0 := by
    rw [inner_neg_right, ← F.hN 4 (x 0) (x 1), F.zero 4 0 (by decide), zero_sub, neg_neg]
    exact F.neg 4 1 (by decide)
  have hε : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < ⟪F.N 3, u0 + ε • (-(x 0 - x 1))⟫ ∧
      ⟪F.N 2, u0 + ε • (-(x 0 - x 1))⟫ < 0 ∧
      ⟪F.N 4, u0 + ε • (-(x 0 - x 1))⟫ < 0 ∧
      ⟪F.N 6, u0 + ε • (-(x 0 - x 1))⟫ < 0 ∧
      ⟪F.N 8, u0 + ε • (-(x 0 - x 1))⟫ < 0 := by
    filter_upwards [
      eventually_pos_affine (A := ⟪F.N 3, u0⟫) (B := ⟪F.N 3, -(x 0 - x 1)⟫) (Or.inl hu0_3),
      eventually_pos_affine (A := -⟪F.N 2, u0⟫) (B := -⟪F.N 2, -(x 0 - x 1)⟫)
        (Or.inr ⟨neg_eq_zero.mpr hu0_2, neg_pos.mpr h21⟩),
      eventually_pos_affine (A := -⟪F.N 4, u0⟫) (B := -⟪F.N 4, -(x 0 - x 1)⟫)
        (Or.inr ⟨neg_eq_zero.mpr hu0_4, neg_pos.mpr h41⟩),
      eventually_pos_affine (A := -⟪F.N 6, u0⟫) (B := -⟪F.N 6, -(x 0 - x 1)⟫)
        (Or.inl (neg_pos.mpr hu0_6)),
      eventually_pos_affine (A := -⟪F.N 8, u0⟫) (B := -⟪F.N 8, -(x 0 - x 1)⟫)
        (Or.inl (neg_pos.mpr hu0_8))] with ε h3 h2 h4 h6 h8
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [inner_add_right, real_inner_smul_right] using h3
    · have : 0 < -(⟪F.N 2, u0⟫ + ε * ⟪F.N 2, -(x 0 - x 1)⟫) := by linarith
      simpa [inner_add_right, real_inner_smul_right] using neg_pos.mp this
    · have : 0 < -(⟪F.N 4, u0⟫ + ε * ⟪F.N 4, -(x 0 - x 1)⟫) := by linarith
      simpa [inner_add_right, real_inner_smul_right] using neg_pos.mp this
    · have : 0 < -(⟪F.N 6, u0⟫ + ε * ⟪F.N 6, -(x 0 - x 1)⟫) := by linarith
      simpa [inner_add_right, real_inner_smul_right] using neg_pos.mp this
    · have : 0 < -(⟪F.N 8, u0⟫ + ε * ⟪F.N 8, -(x 0 - x 1)⟫) := by linarith
      simpa [inner_add_right, real_inner_smul_right] using neg_pos.mp this
  obtain ⟨ε, h3, h2, h4, h6, h8⟩ := hε.exists
  refine ⟨u0 + ε • (-(x 0 - x 1)), h3, fun s hs => ?_⟩
  fin_cases s <;> simp [nb] at hs
  · exact h2
  · exact h4
  · exact h6
  · exact h8

/-! ### 4. The walls `mustar = 0` and `mu23 = 0` (`Task DI`) -/

noncomputable def d3_24 (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1

noncomputable def d5_24 (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1

noncomputable def nu0 (x : Fin 7 → ℝ³) : ℝ :=
  d3_24 x * oblX0 x 5 - d5_24 x * oblX0 x 3

noncomputable def nu2 (x : Fin 7 → ℝ³) : ℝ :=
  d3_24 x * oblX2 x 5 - d5_24 x * oblX2 x 3

noncomputable def nu3 (x : Fin 7 → ℝ³) : ℝ := d5_24 x

noncomputable def nu5 (x : Fin 7 → ℝ³) : ℝ := -d3_24 x

private theorem close_k4_w {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {c : ZMod 4 → Fin 7} {U Dn : Finset (Fin 9)}
    (hc : Function.Injective c) (hcyc : S0xCycUD s0x_S24 c U Dn)
    (w d1 : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, w⟫ ⟪F.N t, d1⟫ ⟪F.N t, (0 : ℝ³)⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, w⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, (0 : ℝ³)⟫))
    (hA : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 0)) (x (c 2)) w d1 0)
    (hB : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 3)) w d1 0) :
    Minimality.Gen.LexAny F :=
  Minimality.GenQuad.lexAny_of_clauses F (k := 4) (by norm_num) hc hcyc w d1 0
    hU hD (Minimality.GenQuad.clauses_four (p := fun i => x (c i)) hA hB)

private theorem close_k5_w {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {c : ZMod 5 → Fin 7} {U Dn : Finset (Fin 9)}
    (hc : Function.Injective c) (hcyc : S0xCycUD s0x_S24 c U Dn)
    (w d1 : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, w⟫ ⟪F.N t, d1⟫ ⟪F.N t, (0 : ℝ³)⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, w⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, (0 : ℝ³)⟫))
    (hA0123 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 0)) (x (c 2)) w d1 0)
    (hB0123 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 3)) w d1 0)
    (hA0124 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 0)) (x (c 2)) w d1 0)
    (hB0124 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 4)) w d1 0)
    (hA0134 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 0)) (x (c 3)) w d1 0)
    (hB0134 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 1)) (x (c 4)) w d1 0)
    (hA0234 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 0)) (x (c 3)) w d1 0)
    (hB0234 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 2)) (x (c 4)) w d1 0)
    (hA1234 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 1)) (x (c 3)) w d1 0)
    (hB1234 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 2)) (x (c 4)) w d1 0) :
    Minimality.Gen.LexAny F :=
  Minimality.GenQuad.lexAny_of_clauses F (k := 5) (by norm_num) hc hcyc w d1 0
    hU hD (Minimality.GenQuad.clauses_five (p := fun i => x (c i))
      hA0123 hB0123 hA0124 hB0124 hA0134 hB0134 hA0234 hB0234 hA1234 hB1234)

private theorem close_k6_w {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {c : ZMod 6 → Fin 7} {U Dn : Finset (Fin 9)}
    (hc : Function.Injective c) (hcyc : S0xCycUD s0x_S24 c U Dn)
    (w d1 : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, w⟫ ⟪F.N t, d1⟫ ⟪F.N t, (0 : ℝ³)⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, w⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, (0 : ℝ³)⟫))
    (hA0123 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 0)) (x (c 2)) w d1 0)
    (hB0123 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 3)) w d1 0)
    (hA0124 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 0)) (x (c 2)) w d1 0)
    (hB0124 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 4)) w d1 0)
    (hA0125 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 5)) (x (c 0)) (x (c 2)) w d1 0)
    (hB0125 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 5)) w d1 0)
    (hA0134 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 0)) (x (c 3)) w d1 0)
    (hB0134 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 1)) (x (c 4)) w d1 0)
    (hA0135 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 5)) (x (c 0)) (x (c 3)) w d1 0)
    (hB0135 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 1)) (x (c 5)) w d1 0)
    (hA0145 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 5)) (x (c 0)) (x (c 4)) w d1 0)
    (hB0145 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 4)) (x (c 1)) (x (c 5)) w d1 0)
    (hA0234 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 0)) (x (c 3)) w d1 0)
    (hB0234 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 2)) (x (c 4)) w d1 0)
    (hA0235 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 5)) (x (c 0)) (x (c 3)) w d1 0)
    (hB0235 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 2)) (x (c 5)) w d1 0)
    (hA0245 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 5)) (x (c 0)) (x (c 4)) w d1 0)
    (hB0245 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 4)) (x (c 2)) (x (c 5)) w d1 0)
    (hA0345 : Minimality.GenQuad.LexClause (x (c 3)) (x (c 5)) (x (c 0)) (x (c 4)) w d1 0)
    (hB0345 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 4)) (x (c 3)) (x (c 5)) w d1 0)
    (hA1234 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 1)) (x (c 3)) w d1 0)
    (hB1234 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 2)) (x (c 4)) w d1 0)
    (hA1235 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 5)) (x (c 1)) (x (c 3)) w d1 0)
    (hB1235 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 2)) (x (c 5)) w d1 0)
    (hA1245 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 5)) (x (c 1)) (x (c 4)) w d1 0)
    (hB1245 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 2)) (x (c 5)) w d1 0)
    (hA1345 : Minimality.GenQuad.LexClause (x (c 3)) (x (c 5)) (x (c 1)) (x (c 4)) w d1 0)
    (hB1345 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 3)) (x (c 5)) w d1 0)
    (hA2345 : Minimality.GenQuad.LexClause (x (c 3)) (x (c 5)) (x (c 2)) (x (c 4)) w d1 0)
    (hB2345 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 3)) (x (c 5)) w d1 0) :
    Minimality.Gen.LexAny F :=
  Minimality.GenQuad.lexAny_of_clauses F (k := 6) (by norm_num) hc hcyc w d1 0
    hU hD (Minimality.GenQuad.clauses_six (p := fun i => x (c i))
      hA0123 hB0123 hA0124 hB0124 hA0125 hB0125 hA0134 hB0134 hA0135 hB0135
      hA0145 hB0145 hA0234 hB0234 hA0235 hB0235 hA0245 hB0245 hA0345 hB0345
      hA1234 hB1234 hA1235 hB1235 hA1245 hB1245 hA1345 hB1345 hA2345 hB2345)

/-- Universal tilt realizing `(+1, -1, -1)` on `(F.N 2, F.N 7, F.N 8)`. -/
private noncomputable def tilt_pmm {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  (-F.f 2 (x 6)) • (x 4 - x 6) + (|F.f 2 (x 4) - F.f 2 (x 6)| + 1) • (x 2 - x 6)

/-- Universal tilt realizing `(+1, +1, -1)` on `(F.N 2, F.N 7, F.N 8)`. -/
private noncomputable def tilt_ppm {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  (-F.f 2 (x 6)) • (-(x 4 - x 6)) + (|F.f 2 (x 4) - F.f 2 (x 6)| + 1) • (x 2 - x 6)

private theorem tilt_pmm_signs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 2, tilt_pmm F⟫ ∧ ⟪F.N 7, tilt_pmm F⟫ < 0 ∧ ⟪F.N 8, tilt_pmm F⟫ < 0 := by
  dsimp only [tilt_pmm]
  simp only [inner_add_right, real_inner_smul_right]
  rw [← F.hN 2 (x 4) (x 6), ← F.hN 2 (x 2) (x 6),
    ← F.hN 7 (x 4) (x 6), ← F.hN 7 (x 2) (x 6),
    ← F.hN 8 (x 4) (x 6), ← F.hN 8 (x 2) (x 6),
    F.zero 2 2 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide),
    F.zero 8 4 (by decide), F.zero 8 6 (by decide)]
  have hf26 : 0 < -F.f 2 (x 6) := neg_pos.mpr (F.neg 2 6 (by decide))
  have hf74 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have hf82 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  have habs : 0 ≤ F.f 2 (x 4) - F.f 2 (x 6) + |F.f 2 (x 4) - F.f 2 (x 6)| := by
    linarith [neg_abs_le (F.f 2 (x 4) - F.f 2 (x 6))]
  refine ⟨?_, ?_, ?_⟩
  · have hid : (-F.f 2 (x 6)) * (F.f 2 (x 4) - F.f 2 (x 6)) +
        (|F.f 2 (x 4) - F.f 2 (x 6)| + 1) * (0 - F.f 2 (x 6)) =
        (-F.f 2 (x 6)) * (F.f 2 (x 4) - F.f 2 (x 6) + |F.f 2 (x 4) - F.f 2 (x 6)| + 1) := by ring
    rw [hid]
    exact mul_pos hf26 (by linarith)
  · simp only [sub_zero, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg hf26 hf74
  · simp only [sub_self, mul_zero, zero_add, sub_zero]
    exact mul_neg_of_pos_of_neg (by linarith [abs_nonneg (F.f 2 (x 4) - F.f 2 (x 6))]) hf82

private theorem tilt_ppm_signs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 2, tilt_ppm F⟫ ∧ 0 < ⟪F.N 7, tilt_ppm F⟫ ∧ ⟪F.N 8, tilt_ppm F⟫ < 0 := by
  dsimp only [tilt_ppm]
  simp only [inner_add_right, real_inner_smul_right, inner_neg_right]
  rw [← F.hN 2 (x 4) (x 6), ← F.hN 2 (x 2) (x 6),
    ← F.hN 7 (x 4) (x 6), ← F.hN 7 (x 2) (x 6),
    ← F.hN 8 (x 4) (x 6), ← F.hN 8 (x 2) (x 6),
    F.zero 2 2 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide),
    F.zero 8 4 (by decide), F.zero 8 6 (by decide)]
  have hf26 : 0 < -F.f 2 (x 6) := neg_pos.mpr (F.neg 2 6 (by decide))
  have hf74 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have hf82 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  have habs : 0 ≤ -(F.f 2 (x 4) - F.f 2 (x 6)) + |F.f 2 (x 4) - F.f 2 (x 6)| := by
    linarith [le_abs_self (F.f 2 (x 4) - F.f 2 (x 6))]
  refine ⟨?_, ?_, ?_⟩
  · have hid : (-F.f 2 (x 6)) * -(F.f 2 (x 4) - F.f 2 (x 6)) +
        (|F.f 2 (x 4) - F.f 2 (x 6)| + 1) * (0 - F.f 2 (x 6)) =
        (-F.f 2 (x 6)) * (-(F.f 2 (x 4) - F.f 2 (x 6)) + |F.f 2 (x 4) - F.f 2 (x 6)| + 1) := by ring
    rw [hid]
    exact mul_pos hf26 (by linarith)
  · simp only [sub_zero, mul_zero, add_zero]
    exact mul_pos hf26 (neg_pos.mpr hf74)
  · simp only [sub_self, neg_zero, mul_zero, zero_add, sub_zero]
    exact mul_neg_of_pos_of_neg (by linarith [abs_nonneg (F.f 2 (x 4) - F.f 2 (x 6))]) hf82

private def c_w0234 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
private def c_w02634 : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 4]
private def c_w04625 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
private def c_w046325 : ZMod 6 → Fin 7 := ![0, 4, 6, 3, 2, 5]

private theorem c_w0234_inj : Function.Injective c_w0234 := by decide
private theorem c_w02634_inj : Function.Injective c_w02634 := by decide
private theorem c_w04625_inj : Function.Injective c_w04625 := by decide
private theorem c_w046325_inj : Function.Injective c_w046325 := by decide

private theorem cyc_w0234 : S0xCycUD s0x_S24 c_w0234 {2, 3, 6} {0, 1, 4, 5, 7, 8} := by decide
private theorem cyc_w02634 : S0xCycUD s0x_S24 c_w02634 {2, 3, 6, 7} {0, 1, 4, 5, 8} := by decide
private theorem cyc_w04625 : S0xCycUD s0x_S24 c_w04625 {3, 6, 7, 8} {0, 1, 2, 4, 5} := by decide
private theorem cyc_w046325 : S0xCycUD s0x_S24 c_w046325 {3, 6, 8} {0, 1, 2, 4, 5, 7} := by decide

private def all6 (f : Fin 6 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5

private theorem forall_of_all6 {f : Fin 6 → Bool} (h : all6 f = true) (i : Fin 6) :
    f i = true := by
  fin_cases i <;> simp_all [all6]

private def quadOk (a b c d : Fin 6) : Bool :=
  (min a.val c.val < max b.val d.val) && (min b.val d.val < max a.val c.val)

private def cyc4Ok (a b c d : Fin 6) : Bool := quadOk a b c d

private def cyc5Ok (a b c d e : Fin 6) : Bool :=
  quadOk a b c d && quadOk a b c e && quadOk a b d e && quadOk a c d e && quadOk b c d e

private def cyc6Ok (a b c d e f : Fin 6) : Bool :=
  quadOk a b c d && quadOk a b c e && quadOk a b c f &&
  quadOk a b d e && quadOk a b d f && quadOk a b e f &&
  quadOk a c d e && quadOk a c d f && quadOk a c e f &&
  quadOk a d e f &&
  quadOk b c d e && quadOk b c d f && quadOk b c e f &&
  quadOk b d e f &&
  quadOk c d e f

private def sep23 (a1 a2 b1 b2 b3 : Fin 6) : Bool :=
  (a1.val < b1.val && a1.val < b2.val && a1.val < b3.val &&
   a2.val < b1.val && a2.val < b2.val && a2.val < b3.val) ||
  (b1.val < a1.val && b1.val < a2.val &&
   b2.val < a1.val && b2.val < a2.val &&
   b3.val < a1.val && b3.val < a2.val)

private def sep22 (a1 a2 b1 b2 : Fin 6) : Bool :=
  (a1.val < b1.val && a1.val < b2.val && a2.val < b1.val && a2.val < b2.val) ||
  (b1.val < a1.val && b1.val < a2.val && b2.val < a1.val && b2.val < a2.val)

private def wallOrderOk (r0 r1 r2 r3 r4 r5 : Fin 6) : Bool :=
  let inj : Bool :=
    r0 != r1 && r0 != r2 && r0 != r3 && r0 != r4 && r0 != r5 &&
    r1 != r2 && r1 != r3 && r1 != r4 && r1 != r5 &&
    r2 != r3 && r2 != r4 && r2 != r5 &&
    r3 != r4 && r3 != r5 &&
    r4 != r5
  let cond : Bool :=
    inj && (r5.val < r2.val) &&
    !(sep23 r1 r3 r0 r2 r5) &&
    !(sep22 r0 r2 r3 r4) &&
    !(sep23 r4 r5 r0 r1 r2)
  !cond || (cyc4Ok r0 r1 r2 r3 || cyc5Ok r0 r1 r5 r2 r3 ||
    cyc5Ok r0 r3 r5 r1 r4 || cyc6Ok r0 r3 r5 r2 r1 r4)

private def wallCheck1 (r0 r1 r2 r3 r4 : Fin 6) : Bool :=
  all6 fun r5 =>
    if r0 == r5 || r1 == r5 || r2 == r5 || r3 == r5 || r4 == r5 || !(r5.val < r2.val) then true
    else wallOrderOk r0 r1 r2 r3 r4 r5

private def wallCheck2 (r0 r1 r2 r3 : Fin 6) : Bool :=
  all6 fun r4 =>
    if r0 == r4 || r1 == r4 || r2 == r4 || r3 == r4 then true
    else wallCheck1 r0 r1 r2 r3 r4

private def wallCheck3 (r0 r1 r2 : Fin 6) : Bool :=
  all6 fun r3 =>
    if r0 == r3 || r1 == r3 || r2 == r3 then true
    else wallCheck2 r0 r1 r2 r3

private def wallCheck4 (r0 r1 : Fin 6) : Bool :=
  all6 fun r2 =>
    if r0 == r2 || r1 == r2 then true
    else wallCheck3 r0 r1 r2

private def wallCheck5 (r0 : Fin 6) : Bool :=
  all6 fun r1 =>
    if r0 == r1 then true
    else wallCheck4 r0 r1

private def wallCheckAll : Bool := all6 wallCheck5

private theorem wallCheckAll_eq_true : wallCheckAll = true := by decide

private theorem wallOrderOk_of_inj {r : Fin 6 → Fin 6}
    (hinj : ∀ i j : Fin 6, i ≠ j → r i ≠ r j) (h52 : (r 5).val < (r 2).val) :
    wallOrderOk (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) = true := by
  have h5 := forall_of_all6 wallCheckAll_eq_true (r 0)
  have h4 := forall_of_all6 h5 (r 1)
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by simp [beq_iff_eq, hinj 0 1 (by decide)]))] at h4
  have h3 := forall_of_all6 h4 (r 2)
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by simp [beq_iff_eq, hinj 0 2 (by decide), hinj 1 2 (by decide)]))] at h3
  have h2 := forall_of_all6 h3 (r 3)
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by simp [beq_iff_eq, hinj 0 3 (by decide), hinj 1 3 (by decide),
    hinj 2 3 (by decide)]))] at h2
  have h1 := forall_of_all6 h2 (r 4)
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by simp [beq_iff_eq, hinj 0 4 (by decide), hinj 1 4 (by decide),
    hinj 2 4 (by decide), hinj 3 4 (by decide)]))] at h1
  have h0 := forall_of_all6 h1 (r 5)
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by simp [beq_iff_eq, hinj 0 5 (by decide), hinj 1 5 (by decide),
    hinj 2 5 (by decide), hinj 3 5 (by decide), hinj 4 5 (by decide), h52]))] at h0
  exact h0

private def v023456 : Fin 6 → Fin 7 := ![0, 2, 3, 4, 5, 6]

private theorem radon32_no_sep {a0 a1 a2 b0 b1 p0 p1 p2 q0 q1 : ℝ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (hb0 : b0 < 0) (hb1 : b1 < 0)
    (hsum : a0 + a1 + a2 + b0 + b1 = 0)
    (hdot : a0 * p0 + a1 * p1 + a2 * p2 + b0 * q0 + b1 * q1 = 0) :
    ¬ ((q0 < p0 ∧ q0 < p1 ∧ q0 < p2 ∧ q1 < p0 ∧ q1 < p1 ∧ q1 < p2) ∨
       (p0 < q0 ∧ p1 < q0 ∧ p2 < q0 ∧ p0 < q1 ∧ p1 < q1 ∧ p2 < q1)) := by
  rintro (⟨h00, h01, h02, h10, h11, h12⟩ | ⟨h00, h10, h20, h01, h11, h21⟩)
  · let M : ℝ := min p0 (min p1 p2)
    have hM0 : M ≤ p0 := min_le_left _ _
    have hM1 : M ≤ p1 := (min_le_right _ _).trans (min_le_left _ _)
    have hM2 : M ≤ p2 := (min_le_right _ _).trans (min_le_right _ _)
    have hq0 : q0 < M := lt_min h00 (lt_min h01 h02)
    have hq1 : q1 < M := lt_min h10 (lt_min h11 h12)
    have hp0 : a0 * M ≤ a0 * p0 := mul_le_mul_of_nonneg_left hM0 ha0.le
    have hp1 : a1 * M ≤ a1 * p1 := mul_le_mul_of_nonneg_left hM1 ha1.le
    have hp2 : a2 * M ≤ a2 * p2 := mul_le_mul_of_nonneg_left hM2 ha2.le
    have hbq0 : b0 * M < b0 * q0 := mul_lt_mul_of_neg_left hq0 hb0
    have hbq1 : b1 * M < b1 * q1 := mul_lt_mul_of_neg_left hq1 hb1
    have hm0 : a0 * M + a1 * M + a2 * M + b0 * M + b1 * M = 0 := by
      linear_combination M * hsum
    linarith
  · let M : ℝ := max p0 (max p1 p2)
    have hM0 : p0 ≤ M := le_max_left _ _
    have hM1 : p1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM2 : p2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hq0 : M < q0 := max_lt h00 (max_lt h10 h20)
    have hq1 : M < q1 := max_lt h01 (max_lt h11 h21)
    have hp0 : a0 * p0 ≤ a0 * M := mul_le_mul_of_nonneg_left hM0 ha0.le
    have hp1 : a1 * p1 ≤ a1 * M := mul_le_mul_of_nonneg_left hM1 ha1.le
    have hp2 : a2 * p2 ≤ a2 * M := mul_le_mul_of_nonneg_left hM2 ha2.le
    have hbq0 : b0 * q0 < b0 * M := mul_lt_mul_of_neg_left hq0 hb0
    have hbq1 : b1 * q1 < b1 * M := mul_lt_mul_of_neg_left hq1 hb1
    have hm0 : a0 * M + a1 * M + a2 * M + b0 * M + b1 * M = 0 := by
      linear_combination M * hsum
    linarith

end Minimality.T24.A20
