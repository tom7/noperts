module

public import Minimality.B17S5
public import Minimality.B17F5
public import Minimality.B17W
public import Minimality.A11

@[expose] public section

set_option autoImplicit false

/-!
# b17s9: the F5 closers of the BoxL2 cascade (S9)

* `f5_sectorB_lexAny` (tilts `-F4`, `-E`, rim `02634`), `f5_sectorB'_lexAny` (rim `0264`);
* `f5_sectorA'_lexAny` (rim `25346`) and the `n8` lex signs for `s <= 1`, `1 <= s`;
* `n7_F5_pos` (identity (30)): `0 < <N7, x5 - x0>`;
* `survivor_gt_pure`, `survivor_lt_pure`, `f5_survivor_gt`, `f5_survivor_lt`: failure of both sectors gives
  (34) / (37), hence (38) (`Open38`).
-/

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym Minimality.T24.Z0
open Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.Frame Minimality.RimCell
open Minimality.TailK2Close Minimality.TailR0Cells Minimality.FootView012
open Minimality.CoverOB1 Minimality.FootView012b Minimality.FootView012f
open Minimality.LexCell Minimality.T24.ViewGen Minimality.B17 Minimality.B17W Minimality.FootView025
open Minimality.TailK1aClose

namespace Minimality.B17S9

variable {x : Fin 7 → ℝ³}

/-! ## 0. order-reasoning tools -/


/-- RobUni of the rim function relative to `x 0`. -/
theorem robUni_rel {k : ℕ} (c : ZMod k → Fin 7) (w : ℝ³) {v : ZMod k → ℝ}
    (hv : ∀ i, v i = ⟪x (c i), w⟫ - ⟪x 0, w⟫) (h : RobUni v) : RobUni (fun i => ⟪x (c i), w⟫) := by
  intro B b c' d hb h1 h2 h3 ⟨e1, e2, e3, e4⟩
  apply h B b c' d hb h1 h2 h3
  simp only [hv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem cases4 (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
theorem cases5 (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide

theorem key_mmShort (w : ℝ³) (i : ZMod 4) :
    ![⟪x 2 - x 0, w⟫, ⟪x 5 - x 0, w⟫, ⟪x 3 - x 0, w⟫, ⟪x 6 - x 0, w⟫] i = ⟪x (mmShort i), w⟫ - ⟪x 0, w⟫ := by
  rcases cases4 i with rfl | rfl | rfl | rfl <;> simp [mmShort, inner_sub_left]

theorem key_ppShort (w : ℝ³) (i : ZMod 4) :
    ![0, ⟪x 2 - x 0, w⟫, ⟪x 6 - x 0, w⟫, ⟪x 4 - x 0, w⟫] i = ⟪x (ppShort i), w⟫ - ⟪x 0, w⟫ := by
  rcases cases4 i with rfl | rfl | rfl | rfl <;> simp [ppShort, inner_sub_left]

theorem key_mmLong (w : ℝ³) (i : ZMod 5) :
    ![⟪x 2 - x 0, w⟫, ⟪x 5 - x 0, w⟫, ⟪x 3 - x 0, w⟫, ⟪x 4 - x 0, w⟫, ⟪x 6 - x 0, w⟫] i =
      ⟪x (mmLong i), w⟫ - ⟪x 0, w⟫ := by
  rcases cases5 i with rfl | rfl | rfl | rfl | rfl <;> simp [mmLong, inner_sub_left]

theorem key_ppLong (w : ℝ³) (i : ZMod 5) :
    ![0, ⟪x 2 - x 0, w⟫, ⟪x 6 - x 0, w⟫, ⟪x 3 - x 0, w⟫, ⟪x 4 - x 0, w⟫] i =
      ⟪x (ppLong i), w⟫ - ⟪x 0, w⟫ := by
  rcases cases5 i with rfl | rfl | rfl | rfl | rfl <;> simp [ppLong, inner_sub_left]


/-! ## copy of the private `v025_footVec_smul` (FootView025) with the perpendicularity as hypothesis -/

theorem b17_det3_perp (e nU nD v1 v2 : ℝ³)
    (hU : ⟪nU, e⟫ = 0) (hD : ⟪nD, e⟫ = 0) :
    ⟪e, e⟫ * (⟪nU, v1⟫ * ⟪nD, v2⟫ - ⟪nD, v1⟫ * ⟪nU, v2⟫) =
      det3 e nU nD * det3 e v1 v2 := by
  simp only [det3_expand, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three] at hU hD ⊢
  linear_combination
    ((e.ofLp 0 * v2.ofLp 0 + e.ofLp 1 * v2.ofLp 1 + e.ofLp 2 * v2.ofLp 2) *
      (nU.ofLp 0 * v1.ofLp 0 + nU.ofLp 1 * v1.ofLp 1 + nU.ofLp 2 * v1.ofLp 2) -
     (e.ofLp 0 * v1.ofLp 0 + e.ofLp 1 * v1.ofLp 1 + e.ofLp 2 * v1.ofLp 2) *
      (nU.ofLp 0 * v2.ofLp 0 + nU.ofLp 1 * v2.ofLp 1 + nU.ofLp 2 * v2.ofLp 2)) * hD -
    ((e.ofLp 0 * v2.ofLp 0 + e.ofLp 1 * v2.ofLp 1 + e.ofLp 2 * v2.ofLp 2) *
      (nD.ofLp 0 * v1.ofLp 0 + nD.ofLp 1 * v1.ofLp 1 + nD.ofLp 2 * v1.ofLp 2) -
     (e.ofLp 0 * v1.ofLp 0 + e.ofLp 1 * v1.ofLp 1 + e.ofLp 2 * v1.ofLp 2) *
      (nD.ofLp 0 * v2.ofLp 0 + nD.ofLp 1 * v2.ofLp 1 + nD.ofLp 2 * v2.ofLp 2)) * hU

theorem b17_footVec_smul {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h20 : ⟪x 2 - x 0, V025 x⟫ = 0) (hN0 : 0 < ⟪F.N 0, V025 x⟫) (hN2 : ⟪F.N 2, V025 x⟫ = 0) :
    ∃ κ : ℝ, 0 < κ ∧ footVec (x 0) (x 2) (x 5) = κ • V025 x := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h02ne_pt : x 0 ≠ x 2 := fun h => absurd (hx h) (by decide)
  have h20ne : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hli : ¬ ∃ c : ℝ, x 0 - x 5 = c • (x 0 - x 2) := by
    rintro ⟨c, hc⟩
    have h05 : 0 < ⟪F.N 0, x 0 - x 5⟫ := by
      rw [F.inner_sub, F.zero 0 0 (by decide), zero_sub, neg_pos]; exact F.neg 0 5 (by decide)
    have h02 : ⟪F.N 0, x 0 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 2 (by decide), sub_self]
    rw [hc, real_inner_smul_right, h02, mul_zero] at h05
    exact lt_irrefl 0 h05
  let m := footVec (x 0) (x 2) (x 5)
  have hm20 : ⟪x 2 - x 0, m⟫ = 0 := by
    rw [show x 2 - x 0 = -(x 0 - x 2) from by abel, inner_neg_left, neg_eq_zero, inner_sub_left, sub_eq_zero]
    exact footVec_tie h02ne_pt
  have hmN2 : ⟪F.N 2, m⟫ = 0 := by
    have hm_sub : x 0 - x 5 = m + footLam (x 0) (x 2) (x 5) • (x 0 - x 2) := by
      have hfe := footVec_eq (x 0) (x 2) (x 5)
      change m = (x 0 - x 5) - footLam (x 0) (x 2) (x 5) • (x 0 - x 2) at hfe
      rw [hfe]; abel
    have h205 : ⟪F.N 2, x 0 - x 5⟫ = 0 := by
      rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 5 (by decide), sub_self]
    have h202 : ⟪F.N 2, x 0 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 2 (by decide), sub_self]
    have hdot := congrArg (fun v => ⟪F.N 2, v⟫) hm_sub
    rw [inner_add_right, real_inner_smul_right, h205, h202, mul_zero, add_zero] at hdot
    exact hdot.symm
  have hm0 : m ≠ 0 := by
    intro h0; apply hli
    refine ⟨footLam (x 0) (x 2) (x 5), ?_⟩
    have hfe := footVec_eq (x 0) (x 2) (x 5)
    change m = (x 0 - x 5) - footLam (x 0) (x 2) (x 5) • (x 0 - x 2) at hfe
    rw [h0] at hfe; exact sub_eq_zero.mp hfe.symm
  have hmN0 : 0 < ⟪F.N 0, m⟫ := by
    have hm_sub : x 0 - x 5 = m + footLam (x 0) (x 2) (x 5) • (x 0 - x 2) := by
      have hfe := footVec_eq (x 0) (x 2) (x 5)
      change m = (x 0 - x 5) - footLam (x 0) (x 2) (x 5) • (x 0 - x 2) at hfe
      rw [hfe]; abel
    have h05 : 0 < ⟪F.N 0, x 0 - x 5⟫ := by
      rw [F.inner_sub, F.zero 0 0 (by decide), zero_sub, neg_pos]; exact F.neg 0 5 (by decide)
    have h02 : ⟪F.N 0, x 0 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 2 (by decide), sub_self]
    have hdot := congrArg (fun v => ⟪F.N 0, v⟫) hm_sub
    rw [inner_add_right, real_inner_smul_right, h02, mul_zero, add_zero] at hdot
    linarith
  let w := ⟪m, m⟫ • V025 x - ⟪m, V025 x⟫ • m
  have hw_m : ⟪m, w⟫ = 0 := by
    dsimp only [w]; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
  have hw_20 : ⟪x 2 - x 0, w⟫ = 0 := by
    dsimp only [w]; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      h20, hm20]; ring
  have hw_N2 : ⟪F.N 2, w⟫ = 0 := by
    dsimp only [w]; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hN2, hmN2]; ring
  have hdet_ne : det3 (x 2 - x 0) m (F.N 2) ≠ 0 := by
    intro h0
    have hN2_ne : F.N 2 ≠ 0 := by
      intro hz
      have h10 : ⟪F.N 2, x 1 - x 0⟫ < 0 := by
        rw [F.inner_sub, F.zero 2 0 (by decide), sub_zero]; exact F.neg 2 1 (by decide)
      rw [hz, inner_zero_left] at h10; exact lt_irrefl 0 h10
    have hid := b17_det3_perp (x 2 - x 0) m (F.N 2) m (F.N 2)
      (by rw [real_inner_comm]; exact hm20)
      (by rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide), sub_self])
    rw [h0, mul_zero, hmN2, zero_mul, sub_zero] at hid
    have hpos : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ * (⟪m, m⟫ * ⟪F.N 2, F.N 2⟫) :=
      mul_pos (real_inner_self_pos.mpr h20ne) (mul_pos (real_inner_self_pos.mpr hm0) (real_inner_self_pos.mpr hN2_ne))
    linarith
  have hw_zero : w = 0 := by
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![WithLp.ofLp (x 2 - x 0), WithLp.ofLp m, WithLp.ofLp (F.N 2)]
    have hMdet : M.det ≠ 0 := by
      rw [show M.det = det3 (x 2 - x 0) m (F.N 2) from by
        simp [M, det3_expand, Matrix.det_fin_three]; ring]; exact hdet_ne
    have hMW : M *ᵥ (WithLp.ofLp w) = 0 := by
      rw [real_inner_comm] at hw_20 hw_m hw_N2
      ext i; fin_cases i
      · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three] using hw_20
      · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three] using hw_m
      · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three] using hw_N2
    have hu := isUnit_iff_ne_zero.2 hMdet
    have hinv := congrArg (M⁻¹ *ᵥ ·) hMW
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact congrArg (WithLp.toLp 2) hinv
  have hV_eq : ⟪m, m⟫ • V025 x = ⟪m, V025 x⟫ • m := sub_eq_zero.mp hw_zero
  have hmV_pos : 0 < ⟪m, V025 x⟫ := by
    have hdot := congrArg (fun v => ⟪F.N 0, v⟫) hV_eq
    rw [real_inner_smul_right, real_inner_smul_right] at hdot
    have hpos : 0 < ⟪m, m⟫ * ⟪F.N 0, V025 x⟫ := mul_pos (real_inner_self_pos.mpr hm0) hN0
    rw [hdot] at hpos
    exact (mul_pos_iff.mp hpos).resolve_right (fun ⟨h, _⟩ => by linarith) |>.1
  refine ⟨⟪m, m⟫ / ⟪m, V025 x⟫, div_pos (real_inner_self_pos.mpr hm0) hmV_pos, ?_⟩
  have hne : ⟪m, V025 x⟫ ≠ 0 := hmV_pos.ne'
  have h2 := congrArg (fun z : ℝ³ => (⟪m, V025 x⟫⁻¹) • z) hV_eq
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
  rw [div_eq_inv_mul]
  exact h2.symm


theorem ru4_of {v0 v1 v2 v3 : ℝ}
    (H : ¬ (v1 ≤ v0 ∧ v1 ≤ v2 ∧ v3 ≤ v0 ∧ v3 ≤ v2) ∧ ¬ (v2 ≤ v1 ∧ v2 ≤ v3 ∧ v0 ≤ v1 ∧ v0 ≤ v3) ∧ ¬ (v3 ≤ v2 ∧ v3 ≤ v0 ∧ v1 ≤ v2 ∧ v1 ≤ v0) ∧ ¬ (v0 ≤ v3 ∧ v0 ≤ v1 ∧ v2 ≤ v3 ∧ v2 ≤ v1)) :
    RobUni (fun i : ZMod 4 => ![v0,v1,v2,v3] i) := by
  intro B b c d hb hbc hcd hd hh
  have hB := (by decide : ∀ B : ZMod 4, B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3) B
  have hb1 : b < 4 := by omega
  have hc : c < 4 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d
  all_goals (rcases hB with rfl | rfl | rfl | rfl)
  all_goals (simp only [Nat.cast_one, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show (0 : ZMod 4) + (1 : ZMod 4) = 1 from by decide, show (0 : ZMod 4) + (2 : ZMod 4) = 2 from by decide, show (0 : ZMod 4) + (3 : ZMod 4) = 3 from by decide, show (1 : ZMod 4) + (1 : ZMod 4) = 2 from by decide, show (1 : ZMod 4) + (2 : ZMod 4) = 3 from by decide, show (1 : ZMod 4) + (3 : ZMod 4) = 0 from by decide, show (2 : ZMod 4) + (1 : ZMod 4) = 3 from by decide, show (2 : ZMod 4) + (2 : ZMod 4) = 0 from by decide, show (2 : ZMod 4) + (3 : ZMod 4) = 1 from by decide, show (3 : ZMod 4) + (1 : ZMod 4) = 0 from by decide, show (3 : ZMod 4) + (2 : ZMod 4) = 1 from by decide, show (3 : ZMod 4) + (3 : ZMod 4) = 2 from by decide] at hh)
  all_goals (first
    | exact H.1 hh
    | exact H.2.1 hh
    | exact H.2.2.1 hh
    | exact H.2.2.2 hh
    )

theorem ru5_of {v0 v1 v2 v3 v4 : ℝ}
    (H : ¬ (v1 ≤ v0 ∧ v1 ≤ v2 ∧ v3 ≤ v0 ∧ v3 ≤ v2) ∧ ¬ (v1 ≤ v0 ∧ v1 ≤ v2 ∧ v4 ≤ v0 ∧ v4 ≤ v2) ∧ ¬ (v1 ≤ v0 ∧ v1 ≤ v3 ∧ v4 ≤ v0 ∧ v4 ≤ v3) ∧ ¬ (v2 ≤ v0 ∧ v2 ≤ v3 ∧ v4 ≤ v0 ∧ v4 ≤ v3) ∧ ¬ (v2 ≤ v1 ∧ v2 ≤ v3 ∧ v4 ≤ v1 ∧ v4 ≤ v3) ∧ ¬ (v2 ≤ v1 ∧ v2 ≤ v3 ∧ v0 ≤ v1 ∧ v0 ≤ v3) ∧ ¬ (v2 ≤ v1 ∧ v2 ≤ v4 ∧ v0 ≤ v1 ∧ v0 ≤ v4) ∧ ¬ (v3 ≤ v1 ∧ v3 ≤ v4 ∧ v0 ≤ v1 ∧ v0 ≤ v4) ∧ ¬ (v3 ≤ v2 ∧ v3 ≤ v4 ∧ v0 ≤ v2 ∧ v0 ≤ v4) ∧ ¬ (v3 ≤ v2 ∧ v3 ≤ v4 ∧ v1 ≤ v2 ∧ v1 ≤ v4) ∧ ¬ (v3 ≤ v2 ∧ v3 ≤ v0 ∧ v1 ≤ v2 ∧ v1 ≤ v0) ∧ ¬ (v4 ≤ v2 ∧ v4 ≤ v0 ∧ v1 ≤ v2 ∧ v1 ≤ v0) ∧ ¬ (v4 ≤ v3 ∧ v4 ≤ v0 ∧ v1 ≤ v3 ∧ v1 ≤ v0) ∧ ¬ (v4 ≤ v3 ∧ v4 ≤ v0 ∧ v2 ≤ v3 ∧ v2 ≤ v0) ∧ ¬ (v4 ≤ v3 ∧ v4 ≤ v1 ∧ v2 ≤ v3 ∧ v2 ≤ v1) ∧ ¬ (v0 ≤ v3 ∧ v0 ≤ v1 ∧ v2 ≤ v3 ∧ v2 ≤ v1) ∧ ¬ (v0 ≤ v4 ∧ v0 ≤ v1 ∧ v2 ≤ v4 ∧ v2 ≤ v1) ∧ ¬ (v0 ≤ v4 ∧ v0 ≤ v1 ∧ v3 ≤ v4 ∧ v3 ≤ v1) ∧ ¬ (v0 ≤ v4 ∧ v0 ≤ v2 ∧ v3 ≤ v4 ∧ v3 ≤ v2) ∧ ¬ (v1 ≤ v4 ∧ v1 ≤ v2 ∧ v3 ≤ v4 ∧ v3 ≤ v2)) :
    RobUni (fun i : ZMod 5 => ![v0,v1,v2,v3,v4] i) := by
  intro B b c d hb hbc hcd hd hh
  have hB := (by decide : ∀ B : ZMod 5, B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4) B
  have hb1 : b < 5 := by omega
  have hc : c < 5 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d
  all_goals (rcases hB with rfl | rfl | rfl | rfl | rfl)
  all_goals (simp only [Nat.cast_one, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show (0 : ZMod 5) + (1 : ZMod 5) = 1 from by decide, show (0 : ZMod 5) + (2 : ZMod 5) = 2 from by decide, show (0 : ZMod 5) + (3 : ZMod 5) = 3 from by decide, show (0 : ZMod 5) + (4 : ZMod 5) = 4 from by decide, show (1 : ZMod 5) + (1 : ZMod 5) = 2 from by decide, show (1 : ZMod 5) + (2 : ZMod 5) = 3 from by decide, show (1 : ZMod 5) + (3 : ZMod 5) = 4 from by decide, show (1 : ZMod 5) + (4 : ZMod 5) = 0 from by decide, show (2 : ZMod 5) + (1 : ZMod 5) = 3 from by decide, show (2 : ZMod 5) + (2 : ZMod 5) = 4 from by decide, show (2 : ZMod 5) + (3 : ZMod 5) = 0 from by decide, show (2 : ZMod 5) + (4 : ZMod 5) = 1 from by decide, show (3 : ZMod 5) + (1 : ZMod 5) = 4 from by decide, show (3 : ZMod 5) + (2 : ZMod 5) = 0 from by decide, show (3 : ZMod 5) + (3 : ZMod 5) = 1 from by decide, show (3 : ZMod 5) + (4 : ZMod 5) = 2 from by decide, show (4 : ZMod 5) + (1 : ZMod 5) = 0 from by decide, show (4 : ZMod 5) + (2 : ZMod 5) = 1 from by decide, show (4 : ZMod 5) + (3 : ZMod 5) = 2 from by decide, show (4 : ZMod 5) + (4 : ZMod 5) = 3 from by decide] at hh)
  all_goals (first
    | exact H.1 hh
    | exact H.2.1 hh
    | exact H.2.2.1 hh
    | exact H.2.2.2.1 hh
    | exact H.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.2.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.2.2.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.2.2.2.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hh
    | exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hh
    )

/-! ## 1. facet signs at `F5` -/

theorem f5_n0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, x 5 - x 0⟫ < 0 := by
  rw [← F.hN, F.zero 0 0 (by decide)]; linarith [F.neg 0 5 (by decide)]
theorem f5_n1 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, x 5 - x 0⟫ < 0 := by
  rw [← F.hN, F.zero 1 0 (by decide)]; linarith [F.neg 1 5 (by decide)]
theorem f5_n4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, x 5 - x 0⟫ < 0 := by
  rw [← F.hN, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]

theorem n8_F4_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
  rw [← F.hN, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]

/-- sign of `n8.F5` from `s` (`t n8.F5 = (s - 1) f8(x0)`). -/
theorem n8_F5_sign (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht : 0 < t) :
    (1 < s → ⟪F.N 8, x 5 - x 0⟫ < 0) ∧ (s < 1 → 0 < ⟪F.N 8, x 5 - x 0⟫) ∧
      (s = 1 → ⟪F.N 8, x 5 - x 0⟫ = 0) := by
  have e := n8_F5_eq F hx3
  have hf : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_contra hn; push Not at hn
    nlinarith [mul_nonneg ht.le hn, mul_pos (sub_pos.2 h) (neg_pos.2 hf)]
  · by_contra hn; push Not at hn
    nlinarith [mul_nonneg ht.le (neg_nonneg.2 hn), mul_pos (sub_pos.2 h) (neg_pos.2 hf)]
  · subst h
    exact (mul_eq_zero.1 (by rw [e]; ring)).resolve_left ht.ne'

/-- `s <= 1`: `n8` is lex-up at `(F5, F4, E)`. -/
theorem n8_lexUp (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht : 0 < t) (hs : s ≤ 1) :
    LexPos3 ⟪F.N 8, x 5 - x 0⟫ ⟪F.N 8, x 4 - x 0⟫ ⟪F.N 8, x 2 - x 0⟫ := by
  obtain ⟨-, h2, h3⟩ := n8_F5_sign F hx3 ht
  rcases hs.lt_or_eq with h | h
  · exact lp_pos (h2 h)
  · exact lp_tie (h3 h) (n8_F4_pos F)

/-- `1 <= s`: `n8` is lex-down at `(F5, -F4, -E)`. -/
theorem n8_lexDown (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht : 0 < t) (hs : 1 ≤ s) :
    LexPos3 (-⟪F.N 8, x 5 - x 0⟫) ⟪F.N 8, x 4 - x 0⟫ ⟪F.N 8, x 2 - x 0⟫ := by
  obtain ⟨h1, -, h3⟩ := n8_F5_sign F hx3 ht
  rcases hs.lt_or_eq with h | h
  · exact lp_neg (h1 h)
  · exact lp_tie (by rw [h3 h.symm, neg_zero]) (n8_F4_pos F)

/-! ## 2. the sectors -/

/-- facets of the negative-view sector `-F4, -E` (up `2, 3, 6, 7`). -/
theorem f5_up_neg (F : S0xFac 9 s0x_S24 x) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫) (t : Fin 9) (ht : t ∈ ({2, 3, 6, 7} : Finset (Fin 9))) :
    LexPos3 ⟪F.N t, x 5 - x 0⟫ ⟪F.N t, -(x 4 - x 0)⟫ ⟪F.N t, -(x 2 - x 0)⟫ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact lp_tie (f5_n2 F) (by rw [inner_neg_right]; linarith [f4_n2 F])
  · exact lp_tie2 (f5_n3 F) (by rw [inner_neg_right, f4_n3 F, neg_zero])
      (by rw [inner_neg_right]; linarith [C2Up025.e_n3 F])
  · exact lp_pos (f5_n6 F)
  · exact lp_pos h7

/-- **Sector B** (`s >= 1`): tilts `-F4`, `-E`, rim `0-2-6-3-4`, up `2,3,6,7`, down `0,1,4,5,8`. -/
theorem f5_sectorB_lexAny (F : S0xFac 9 s0x_S24 x)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (h8 : LexPos3 (-⟪F.N 8, x 5 - x 0⟫) ⟪F.N 8, x 4 - x 0⟫ ⟪F.N 8, x 2 - x 0⟫)
    (hrob : RobUni (fun i : ZMod 5 => ![0, ⟪x 2 - x 0, x 5 - x 0⟫, ⟪x 6 - x 0, x 5 - x 0⟫,
      ⟪x 3 - x 0, x 5 - x 0⟫, ⟪x 4 - x 0, x 5 - x 0⟫] i)) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num) ppLong_inj ppLong_cyc (x 5 - x 0) (-(x 4 - x 0))
    (-(x 2 - x 0)) (f5_up_neg F h7) ?_ (robUni_rel _ _ (fun i => key_ppLong _ i) hrob)
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact lp_neg (f5_n0 F)
  · exact lp_neg (f5_n1 F)
  · exact lp_neg (f5_n4 F)
  · exact lp_neg h5
  · rw [inner_neg_right, inner_neg_right, neg_neg, neg_neg]; exact h8

/-- **Sector B'** (`s < 1`): tilts `-F4`, `-E`, rim `0-2-6-4`, up `2,3,6,7,8`, down `0,1,4,5`. -/
theorem f5_sectorB'_lexAny (F : S0xFac 9 s0x_S24 x)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (h8 : LexPos3 ⟪F.N 8, x 5 - x 0⟫ (-⟪F.N 8, x 4 - x 0⟫) (-⟪F.N 8, x 2 - x 0⟫))
    (hrob : RobUni (fun i : ZMod 4 => ![0, ⟪x 2 - x 0, x 5 - x 0⟫, ⟪x 6 - x 0, x 5 - x 0⟫,
      ⟪x 4 - x 0, x 5 - x 0⟫] i)) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num) ppShort_inj ppShort_cyc (x 5 - x 0) (-(x 4 - x 0))
    (-(x 2 - x 0)) ?_ ?_ (robUni_rel _ _ (fun i => key_ppShort _ i) hrob)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact f5_up_neg F h7 2 (by decide)
    · exact f5_up_neg F h7 3 (by decide)
    · exact f5_up_neg F h7 6 (by decide)
    · exact f5_up_neg F h7 7 (by decide)
    · rw [inner_neg_right, inner_neg_right]; exact h8
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg (f5_n0 F)
    · exact lp_neg (f5_n1 F)
    · exact lp_neg (f5_n4 F)
    · exact lp_neg h5

/-- **Sector A (relative form)**: rim `2-5-3-6`, `n8` down. -/
theorem f5_sectorA_rel (F : S0xFac 9 s0x_S24 x)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h8 : ⟪F.N 8, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hrob : RobUni (fun i : ZMod 4 => ![⟪x 2 - x 0, x 5 - x 0⟫, ⟪x 5 - x 0, x 5 - x 0⟫,
      ⟪x 3 - x 0, x 5 - x 0⟫, ⟪x 6 - x 0, x 5 - x 0⟫] i)) : Gen.LexAny F :=
  f5_sectorA_lexAny F h5 h8 h7 (robUni_rel _ _ (fun i => key_mmShort _ i) hrob)

/-- **Sector A'** (`s <= 1`): tilts `F4`, `E`, rim `2-5-3-4-6`, up `6,7,8`, down `2,3,4,5`. -/
theorem f5_sectorA'_lexAny (F : S0xFac 9 s0x_S24 x)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (h8 : LexPos3 ⟪F.N 8, x 5 - x 0⟫ ⟪F.N 8, x 4 - x 0⟫ ⟪F.N 8, x 2 - x 0⟫)
    (hrob : RobUni (fun i : ZMod 5 => ![⟪x 2 - x 0, x 5 - x 0⟫, ⟪x 5 - x 0, x 5 - x 0⟫,
      ⟪x 3 - x 0, x 5 - x 0⟫, ⟪x 4 - x 0, x 5 - x 0⟫, ⟪x 6 - x 0, x 5 - x 0⟫] i)) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num) mmLong_inj mmLong_cyc (x 5 - x 0) (x 4 - x 0) (x 2 - x 0)
    ?_ ?_ (robUni_rel _ _ (fun i => key_mmLong _ i) hrob)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lp_pos (f5_n6 F)
    · exact lp_pos h7
    · exact h8
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by rw [f5_n2 F, neg_zero], Or.inl (neg_pos.2 (f4_n2 F))⟩
    · exact Or.inr ⟨by rw [f5_n3 F, neg_zero], Or.inr ⟨by rw [f4_n3 F, neg_zero],
        neg_pos.2 (C2Up025.e_n3 F)⟩⟩
    · exact lp_neg (f5_n4 F)
    · exact lp_neg h5

/-! ## 3. identity (30): `n7.F5 > 0` -/

theorem n7_F5_pos (F : S0xFac 9 s0x_S24 x) (h20 : ⟪x 2 - x 0, V025 x⟫ = 0)
    (hN0 : 0 < ⟪F.N 0, V025 x⟫) (hN2 : ⟪F.N 2, V025 x⟫ = 0)
    (h7W : 0 < ⟪F.N 7, -V025 x⟫) (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫) :
    0 < ⟪F.N 7, x 5 - x 0⟫ := by
  obtain ⟨κ, hκ, hm⟩ := b17_footVec_smul F h20 hN0 hN2
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h20ne : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  set lam := footLam (x 0) (x 2) (x 5) with hlam
  have hF : x 5 - x 0 = -(κ • V025 x) + lam • (x 2 - x 0) := by
    have hfe := footVec_eq (x 0) (x 2) (x 5)
    rw [hm] at hfe
    have : x 5 - x 0 = -(κ • V025 x) + lam • (x 2 - x 0) := by
      have h1 : κ • V025 x = (x 0 - x 5) - lam • (x 0 - x 2) := hfe
      rw [h1]; module
    exact this
  have hlam_pos : 0 < lam := by
    rw [hlam, footLam]
    apply div_pos
    · have : ⟪x 0 - x 5, x 0 - x 2⟫ = ⟪x 5 - x 0, x 2 - x 0⟫ := by
        rw [← neg_sub (x 5) (x 0), ← neg_sub (x 2) (x 0), inner_neg_left, inner_neg_right, neg_neg]
      rw [this]; exact hb2
    · have : ⟪x 0 - x 2, x 0 - x 2⟫ = ⟪x 2 - x 0, x 2 - x 0⟫ := by
        rw [← neg_sub (x 2) (x 0), inner_neg_left, inner_neg_right, neg_neg]
      rw [this]; exact real_inner_self_pos.2 h20ne
  rw [hF, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right]
  have := C2Up025.e_n7 F
  have h2 : 0 < κ * ⟪F.N 7, -V025 x⟫ := mul_pos hκ h7W
  rw [inner_neg_right] at h2
  nlinarith [mul_pos hlam_pos this]

theorem v025_perp_20' (x : Fin 7 → ℝ³) : ⟪x 2 - x 0, V025 x⟫ = 0 := by
  have h : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  rw [h, inner_sub_left, inner_e0_V025, inner_e2_V025]
  obtain ⟨g0, g1, g2⟩ := gm_AB x
  rw [g0, g1, g2]
  unfold A025 B025 delta012
  ring

/-- **(3)** in the BoxL2 context: `CoreRestDomain ∧ BoxL2`, `0 < m + delta` (cleared), `b2 > 0`. -/
theorem n7_F5_pos_ctx {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hCR : CoreRestDomain x F s t)
    (hbox : ChainAssembly.BoxL2 x F) (hm : 0 < o5_of x * A025 x + delta012 x)
    (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫) : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
  obtain ⟨h7, -, -, -, h0, -⟩ := s3_of_ctx F hCR hbox hm
  refine n7_F5_pos F (v025_perp_20' x) ?_ ?_ h7 hb2
  · rw [inner_neg_right] at h0; linarith
  · have := n2_V025_zero F
    rw [inner_neg_right] at this; linarith


/-! ## 4. order reasoning: the survivors -/

theorem survivor_gt_pure {s t b2 b3 b4 b5 b6 : ℝ} (hs : 1 < s) (ht : 0 < t) (hb2 : 0 < b2) (hb5 : 0 < b5)
    (h3 : b3 = s * b4 + t * b5) (hne : b3 ≠ b6)
    (hA : ¬ RobUni (fun i : ZMod 4 => ![b2, b5, b3, b6] i))
    (hB : ¬ RobUni (fun i : ZMod 5 => ![0, b2, b6, b3, b4] i)) :
    b5 ≤ b2 ∧ b5 ≤ b3 ∧ b6 ≤ b2 ∧ b6 < b3 := by
  rcases lt_or_gt_of_ne hne with h36 | h63
  · exfalso; apply hB
    have key : 0 ≤ b4 → b4 < b3 := fun h => by
      nlinarith [mul_nonneg (sub_pos.2 hs).le h, mul_pos ht hb5]
    apply ru5_of
    rcases lt_or_ge b4 0 with h4 | h4
    · repeat' apply And.intro
      all_goals (rintro ⟨e1, e2, e3, e4⟩; linarith)
    · have := key h4
      repeat' apply And.intro
      all_goals (rintro ⟨e1, e2, e3, e4⟩; linarith)
  · have hc : b5 ≤ b2 ∧ b5 ≤ b3 ∧ b6 ≤ b2 ∧ b6 ≤ b3 := by
      by_contra hn
      apply hA
      refine ru4_of ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨e1, e2, e3, e4⟩ <;>
        first | linarith | exact hn ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact ⟨hc.1, hc.2.1, hc.2.2.1, h63⟩

theorem survivor_lt_pure {s t b2 b3 b4 b5 b6 : ℝ} (hs0 : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hb2 : 0 < b2) (hb5 : 0 < b5) (h3 : b3 = s * b4 + t * b5) (hne : b4 ≠ b6)
    (hA : ¬ RobUni (fun i : ZMod 5 => ![b2, b5, b3, b4, b6] i))
    (hB : ¬ RobUni (fun i : ZMod 4 => ![0, b2, b6, b4] i)) :
    0 ≤ b4 ∧ b6 < b4 ∧ b6 ≤ b2 ∧ b5 ≤ b2 ∧ b5 ≤ b3 := by
  have c1 : b6 ≤ b2 ∧ b6 ≤ b4 ∧ 0 ≤ b4 := by
    by_contra hn
    apply hB
    refine ru4_of ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨e1, e2, e3, e4⟩ <;>
      first | linarith | exact hn ⟨by linarith, by linarith, by linarith⟩
  have h64 : b6 < b4 := lt_of_le_of_ne c1.2.1 (Ne.symm hne)
  have c2 : b5 ≤ b2 ∧ b5 ≤ b3 := by
    by_contra hn
    apply hA
    have hd : b2 < b5 ∨ b3 < b5 := by
      by_contra hh; push Not at hh; exact hn ⟨hh.1, hh.2⟩
    have hq : b4 < b3 ∨ b5 < b3 := by
      by_contra hh; push Not at hh
      have h1 : s * (b4 - b3) ≥ 0 := mul_nonneg hs0.le (by linarith [hh.1])
      have h2 : t * (b5 - b3) ≥ 0 := mul_nonneg ht.le (by linarith [hh.2])
      have h4 : 0 < b3 := by nlinarith [mul_nonneg hs0.le c1.2.2, mul_pos ht hb5]
      nlinarith [mul_pos (sub_pos.2 hst) h4]
    apply ru5_of
    rcases hd with hd | hd <;> rcases hq with hq | hq <;>
      (repeat' apply And.intro) <;> (rintro ⟨e1, e2, e3, e4⟩; linarith)
  exact ⟨c1.2.2, h64, c1.1, c2.1, c2.2⟩

/-! ## 5. the survivor statements on vectors -/

/-- (38): `(x5 - x2).F5 <= 0` and `(x3 - x5).F5 >= 0`. -/
def Open38 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 5 - x 2, x 5 - x 0⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 5, x 5 - x 0⟫

/-- equality stratum, `s > 1`: `b3 = b6` (`F4.v = F5.v = 0` with `v = x3 - x6`). -/
def Stratum36 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 3 - x 6, x 4 - x 0⟫ = 0 ∧ ⟪x 3 - x 6, x 5 - x 0⟫ = 0

/-- equality stratum, `s < 1`: `b4 = b6`. -/
def Stratum37 (x : Fin 7 → ℝ³) : Prop := ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 6 - x 0, x 5 - x 0⟫

/-- equality stratum at `P0 = V012`: `n3.P0 = n8.P0 = 0`. -/
def StratumP0 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 3, V012 x⟫ = 0 ∧ ⟪F.N 8, V012 x⟫ = 0

theorem inner_F5_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  exact real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))

theorem b3_eq {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3 - x 0, x 5 - x 0⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
  rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]

theorem open38_of {x : Fin 7 → ℝ³} (h1 : ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫)
    (h2 : ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 3 - x 0, x 5 - x 0⟫) : Open38 x := by
  have e1 : x 5 - x 2 = (x 5 - x 0) - (x 2 - x 0) := by abel
  have e2 : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
  unfold Open38
  rw [e1, e2]
  simp only [inner_sub_left] at h1 h2 ⊢
  constructor <;> linarith

/-- **`f5_survivor`, `s > 1`.**  If `b3 != b6` and both sectors A and B fail, then (34), hence (38). -/
theorem f5_survivor_gt (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hb2 : 0 < ⟪x 2 - x 0, x 5 - x 0⟫)
    (hne : ⟪x 3 - x 0, x 5 - x 0⟫ ≠ ⟪x 6 - x 0, x 5 - x 0⟫) (hnl : ¬ Gen.LexAny F) :
    ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 3 - x 0, x 5 - x 0⟫ ∧
      ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ := by
  obtain ⟨h8, -, -⟩ := n8_F5_sign F hx3 ht
  refine survivor_gt_pure hs ht hb2 (inner_F5_pos F) (b3_eq hx3) hne
    (fun h => hnl (f5_sectorA_rel F h5 (h8 hs) h7 h))
    (fun h => hnl (f5_sectorB_lexAny F h5 h7 (n8_lexDown F hx3 ht hs.le) h))

/-- **`f5_survivor`, `s < 1`** (needs `0 < s`).  If `b4 != b6` and both sectors A', B' fail, then (37), hence (38). -/
theorem f5_survivor_lt (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs0 : 0 < s) (hs : s < 1) (ht : 0 < t)
    (hst : 1 < s + t)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hb2 : 0 < ⟪x 2 - x 0, x 5 - x 0⟫)
    (hne : ⟪x 4 - x 0, x 5 - x 0⟫ ≠ ⟪x 6 - x 0, x 5 - x 0⟫) (hnl : ¬ Gen.LexAny F) :
    0 ≤ ⟪x 4 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 4 - x 0, x 5 - x 0⟫ ∧
      ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧
      ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 3 - x 0, x 5 - x 0⟫ := by
  obtain ⟨-, h8, -⟩ := n8_F5_sign F hx3 ht
  refine survivor_lt_pure hs0 ht hst hb2 (inner_F5_pos F) (b3_eq hx3) hne
    (fun h => hnl (f5_sectorA'_lexAny F h5 h7 (n8_lexUp F hx3 ht hs.le) h))
    (fun h => hnl (f5_sectorB'_lexAny F h5 h7 ?_ h))
  exact lp_pos (h8 hs)

/-- (38) from the `s > 1` survivor. -/
theorem open38_of_gt (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hb2 : 0 < ⟪x 2 - x 0, x 5 - x 0⟫)
    (hne : ⟪x 3 - x 0, x 5 - x 0⟫ ≠ ⟪x 6 - x 0, x 5 - x 0⟫) (hnl : ¬ Gen.LexAny F) : Open38 x := by
  obtain ⟨a, b, -, -⟩ := f5_survivor_gt F hx3 hs ht h5 h7 hb2 hne hnl
  exact open38_of a b

/-- (38) from the `s < 1` survivor. -/
theorem open38_of_lt (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs0 : 0 < s) (hs : s < 1) (ht : 0 < t)
    (hst : 1 < s + t)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hb2 : 0 < ⟪x 2 - x 0, x 5 - x 0⟫)
    (hne : ⟪x 4 - x 0, x 5 - x 0⟫ ≠ ⟪x 6 - x 0, x 5 - x 0⟫) (hnl : ¬ Gen.LexAny F) : Open38 x := by
  obtain ⟨-, -, -, a, b⟩ := f5_survivor_lt F hx3 hs0 hs ht hst h5 h7 hb2 hne hnl
  exact open38_of a b

end Minimality.B17S9
