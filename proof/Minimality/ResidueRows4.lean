module

public import Minimality.ResidueRows3
public import Minimality.ChordVolume

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# HT132: Sibling Depth Facts (`z₄ - z₆` and `m₄₀`)

Proves `depthZ46B`, `depthZ46A`, and `depthM40` via `Type24CollarWire.rowOr` on the
respective 5-cycles, reducing strictness witnesses to `Facts` and explicit strict
shape inequalities.
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.T24 Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarWire
  Minimality.T24.CollarI1T Minimality.T24.CollarI1 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.Split Minimality.H21 Minimality.CoverOB1.K836Cell

namespace Minimality.T24.ResidueRows

/-! ### 0. 5-Cycle Definitions and Volume Signs -/

def cB : ZMod 5 → Fin 7 := ![0, 4, 6, 3, 5]
def cA : ZMod 5 → Fin 7 := ![0, 4, 3, 2, 5]
def cM : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

theorem cB_inj : Function.Injective cB := by
  intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

theorem cA_inj : Function.Injective cA := by
  intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

theorem cM_inj : Function.Injective cM := by
  intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

theorem zmod5_cases : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

theorem z5a1 : ((0 : ZMod 5) + 1 = 1) ∧ ((1 : ZMod 5) + 1 = 2) ∧ ((2 : ZMod 5) + 1 = 3) ∧
    ((3 : ZMod 5) + 1 = 4) ∧ ((4 : ZMod 5) + 1 = 0) := by decide

theorem z5a2 : ((0 : ZMod 5) + 2 = 2) ∧ ((1 : ZMod 5) + 2 = 3) ∧ ((2 : ZMod 5) + 2 = 4) ∧
    ((3 : ZMod 5) + 2 = 0) ∧ ((4 : ZMod 5) + 2 = 1) := by decide

theorem cB_eval : cB 0 = 0 ∧ cB 1 = 4 ∧ cB 2 = 6 ∧ cB 3 = 3 ∧ cB 4 = 5 := by decide
theorem cA_eval : cA 0 = 0 ∧ cA 1 = 4 ∧ cA 2 = 3 ∧ cA 3 = 2 ∧ cA 4 = 5 := by decide
theorem cM_eval : cM 0 = 0 ∧ cM 1 = 1 ∧ cM 2 = 2 ∧ cM 3 = 3 ∧ cM 4 = 4 := by decide

private lemma det_add_right4 (u v a b : Fin 3 → ℝ) :
    (Matrix.of ![u, v, a + b]).det =
      (Matrix.of ![u, v, a]).det + (Matrix.of ![u, v, b]).det := by
  simp [Matrix.det_fin_three]; ring

private lemma det_neg_right4 (u v a : Fin 3 → ℝ) :
    (Matrix.of ![u, v, -a]).det = -(Matrix.of ![u, v, a]).det := by
  simp [Matrix.det_fin_three]; ring

private lemma exists_pos_pert4 {n : ℕ} (A B : Fin n → ℝ)
    (h0 : ∀ k, 0 ≤ A k) (h1 : ∀ k, 0 < A k ∨ 0 < B k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k, 0 < A k + ε * B k := by
  induction n with
  | zero => exact ⟨1, one_pos, fun k => Fin.elim0 k⟩
  | succ m ih =>
    obtain ⟨ε₁, hε₁, htail⟩ := ih (fun k => A k.succ) (fun k => B k.succ)
      (fun k => h0 k.succ) (fun k => h1 k.succ)
    have hε0 : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧ 0 < A 0 + ε₀ * B 0 := by
      rcases h1 0 with hA | hB
      · by_cases hBneg : B 0 < 0
        · refine ⟨min ε₁ (A 0 / (2 * (-B 0))), ?_, min_le_left _ _, ?_⟩
          · exact lt_min hε₁ (div_pos hA (mul_pos two_pos (neg_pos.mpr hBneg)))
          · have hle : min ε₁ (A 0 / (2 * (-B 0))) ≤ A 0 / (2 * (-B 0)) := min_le_right _ _
            have hmul : min ε₁ (A 0 / (2 * (-B 0))) * (-B 0) ≤ A 0 / 2 := by
              calc min ε₁ (A 0 / (2 * (-B 0))) * (-B 0)
                  ≤ (A 0 / (2 * (-B 0))) * (-B 0) :=
                    mul_le_mul_of_nonneg_right hle (neg_pos.mpr hBneg).le
                _ = A 0 / 2 := by field_simp [hBneg.ne]
            linarith
        · push Not at hBneg
          exact ⟨ε₁, hε₁, le_rfl, add_pos_of_pos_of_nonneg hA (mul_nonneg hε₁.le hBneg)⟩
      · exact ⟨ε₁, hε₁, le_rfl, add_pos_of_nonneg_of_pos (h0 0) (mul_pos hε₁ hB)⟩
    obtain ⟨ε, hεpos, hεle, hhead⟩ := hε0
    refine ⟨ε, hεpos, fun k => ?_⟩
    refine Fin.cases hhead (fun j => ?_) k
    have hcomb : A j.succ + ε * B j.succ =
        (1 - ε / ε₁) * A j.succ + (ε / ε₁) * (A j.succ + ε₁ * B j.succ) := by
      field_simp [hε₁.ne']; ring
    rw [hcomb]
    have hqpos : 0 < ε / ε₁ := div_pos hεpos hε₁
    have hqle : ε / ε₁ ≤ 1 := (div_le_one hε₁).mpr hεle
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hqle) (h0 j.succ))
      (mul_pos hqpos (htail j))

theorem vol2356_neg {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Minimality.ChordVolume.vol Y 2 3 5 6 < 0 := by
  have h1 : Minimality.ChordVolume.vol Y 2 3 5 6 =
      (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det := by
    simp [Minimality.ChordVolume.vol, Minimality.Farkas3D.det3_eq, Matrix.det_fin_three]; ring
  rw [h1]
  linarith [H.f6]

theorem vol0234_neg {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Minimality.ChordVolume.vol Y 0 2 3 4 < 0 := by
  have h1 : Minimality.ChordVolume.vol Y 0 2 3 4 =
      -(t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by
    simp only [Minimality.ChordVolume.vol, Minimality.Farkas3D.det3_eq, Matrix.det_fin_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    have hx := H.hx3
    have h30 : Y 3 0 - Y 0 0 = s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
      have := congrFun hx 0; simpa [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    have h31 : Y 3 1 - Y 0 1 = s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
      have := congrFun hx 1; simpa [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    have h32 : Y 3 2 - Y 0 2 = s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
      have := congrFun hx 2; simpa [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [h30, h31, h32]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.ht H.a2)

theorem vol0146_neg {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Minimality.ChordVolume.vol Y 0 1 4 6 < 0 := by
  have h1 : Minimality.ChordVolume.vol Y 0 1 4 6 =
      (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det := by
    simp [Minimality.ChordVolume.vol, Minimality.Farkas3D.det3_eq, Matrix.det_fin_three]; ring
  rw [h1]; exact H.b1

theorem vol0134_neg {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Minimality.ChordVolume.vol Y 0 1 3 4 < 0 := by
  have h1 : Minimality.ChordVolume.vol Y 0 1 3 4 =
      -(t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) := by
    simp only [Minimality.ChordVolume.vol, Minimality.Farkas3D.det3_eq, Matrix.det_fin_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    have hx := H.hx3
    have h30 : Y 3 0 - Y 0 0 = s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
      have := congrFun hx 0; simpa [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    have h31 : Y 3 1 - Y 0 1 = s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
      have := congrFun hx 1; simpa [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    have h32 : Y 3 2 - Y 0 2 = s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
      have := congrFun hx 2; simpa [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [h30, h31, h32]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.ht H.a1)

/-! ### 1. `depthZ46B` (Cycle `0, 4, 6, 3, 5`) -/

private lemma cB_rho_edge_6_3_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (w : Fin 7) (hw1 : w ≠ 6) (hw2 : w ≠ 3) (hw3 : w ≠ 2) :
    (Matrix.of ![Y 3 - Y 6, Y w - Y 6, Y 3 - Y 2]).det < 0 := by
  have hswap (v : Fin 3 → ℝ) :
      (Matrix.of ![Y 3 - Y 6, v - Y 6, Y 3 - Y 2]).det =
        -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, v - Y 2]).det := by
    simp [Matrix.det_fin_three]; ring
  rw [hswap]
  fin_cases w
  · exact neg_lt_zero.mpr H.d0
  · exact neg_lt_zero.mpr H.d1
  · exact absurd rfl hw3
  · exact absurd rfl hw2
  · exact neg_lt_zero.mpr H.d4
  · exact neg_lt_zero.mpr H.d5
  · exact absurd rfl hw1

private lemma cB_sig_2_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, Y 4 - Y 6]).det < 0 := by
  have h1 : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, Y 4 - Y 6]).det =
      -((s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
    have hx := H.hx3
    have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
      have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
      have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
      have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    simp [Matrix.det_fin_three, h30, h31, h32]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.hst H.a6)

private lemma cB_sig_3_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 4 - Y 6]).det < 0 := by
  have h1 : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 4 - Y 6]).det =
      -(s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
    have hx := H.hx3
    have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
      have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
      have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
      have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    simp [Matrix.det_fin_three, h30, h31, h32]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.hs H.a6)

private lemma cB_sig_4_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 4 - Y 6]).det < 0 := by
  have h1 : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 4 - Y 6]).det =
      -(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    simp [Matrix.det_fin_three]; ring
  rw [h1]; exact neg_lt_zero.mpr H.a6

theorem pivValid_cB {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0) :
    ∃ q0 s0, PivValid Y cB (Minimality.ChordVolume.vol Y 2 3 5 6 • (Y 3 - Y 2))
      (vol0346 Y • (Y 4 - Y 6)) q0 s0 := by
  let ρ := Minimality.ChordVolume.vol Y 2 3 5 6 • (Y 3 - Y 2)
  let σ := vol0346 Y • (Y 4 - Y 6)
  have hρ_raw : ∀ i : ZMod 5, ∀ w : Fin 7, w ≠ cB i → w ≠ cB (i + 1) →
      (Matrix.of ![Y (cB (i + 1)) - Y (cB i), Y w - Y (cB i), Y 3 - Y 2]).det ≤ 0 := by
    intro i w h1 h2
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [z5a1, cB_eval] at h1 h2 ⊢
    · fin_cases w
      · exact absurd rfl h1
      · exact (rho_0_4_1_lt H hg).le
      · exact (rho_0_4_2_lt H).le
      · exact (rho_0_4_3_lt H).le
      · exact absurd rfl h2
      · exact (rho_0_4_5_lt H).le
      · exact hg.le
    · fin_cases w
      · exact (rho_4_6_0_lt H hg).le
      · exact (rho_4_6_1_lt H hg).le
      · exact (rho_4_6_2_lt H).le
      · exact (rho_4_6_3_lt H).le
      · exact absurd rfl h1
      · exact (rho_4_6_5_lt H hg).le
      · exact absurd rfl h2
    · by_cases hw2 : w = 2
      · subst hw2; simp [Matrix.det_fin_three]; ring_nf; exact le_rfl
      · exact (cB_rho_edge_6_3_lt H w h1 h2 hw2).le
    · fin_cases w
      · exact (rho_3_5_0_lt H).le
      · exact (rho_3_5_1_lt H).le
      · simp [Matrix.det_fin_three]; ring_nf; exact le_rfl
      · exact absurd rfl h1
      · exact (rho_3_5_4_lt H).le
      · exact absurd rfl h2
      · exact (rho_3_5_6_lt H).le
    · fin_cases w
      · exact absurd rfl h2
      · exact (rho_5_0_1_lt H).le
      · exact (rho_5_0_2_lt H).le
      · exact (rho_5_0_3_lt H).le
      · exact (rho_5_0_4_lt H).le
      · exact absurd rfl h1
      · exact (rho_5_0_6_lt H).le
  have hρ_nonneg : ∀ i : ZMod 5, ∀ w : Fin 7, w ≠ cB i → w ≠ cB (i + 1) →
      0 ≤ (Matrix.of ![Y (cB (i + 1)) - Y (cB i), Y w - Y (cB i), ρ]).det := by
    intro i w h1 h2
    rw [show ρ = Minimality.ChordVolume.vol Y 2 3 5 6 • (Y 3 - Y 2) from rfl, det_smul3]
    exact mul_nonneg_of_nonpos_of_nonpos (vol2356_neg H).le (hρ_raw i w h1 h2)
  have hσ_nonneg : ∀ i : ZMod 5,
      0 ≤ omega σ (Y (cB (i + 1)) - Y (cB i)) (Y (cB (i + 2)) - Y (cB i)) := by
    intro i
    simp only [omega, show σ = vol0346 Y • (Y 4 - Y 6) from rfl, det_smul3]
    apply mul_nonneg_of_nonpos_of_nonpos H.vol0346_neg.le
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [z5a1, z5a2, cB_eval]
    · simp [Matrix.det_fin_three]; ring_nf; exact le_rfl
    · simp [Matrix.det_fin_three]; ring_nf; exact le_rfl
    · exact (cB_sig_2_lt H).le
    · exact (cB_sig_3_lt H).le
    · exact (cB_sig_4_lt H).le
  -- Strict `q0 = -(Y 3 - Y 2) - ε₁ • (Y 6 - Y 2) + ε₂ • (Y 0 - Y 2)`
  let qBase : Fin 3 → ℝ := -(Y 3 - Y 2)
  let q1 : Fin 3 → ℝ := -(Y 6 - Y 2)
  let q2 : Fin 3 → ℝ := -(Y 0 - Y 2)
  let iOf (k : Fin 35) : ZMod 5 := (k.val / 7 : ℕ)
  let wOf (k : Fin 35) : Fin 7 := ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩
  let A1 (k : Fin 35) : ℝ :=
    if wOf k ≠ cB (iOf k) ∧ wOf k ≠ cB (iOf k + 1) then
      (Matrix.of ![Y (cB (iOf k + 1)) - Y (cB (iOf k)), Y (wOf k) - Y (cB (iOf k)), qBase]).det
    else 1
  let B1 (k : Fin 35) : ℝ :=
    if wOf k ≠ cB (iOf k) ∧ wOf k ≠ cB (iOf k + 1) then
      (Matrix.of ![Y (cB (iOf k + 1)) - Y (cB (iOf k)), Y (wOf k) - Y (cB (iOf k)), q1]).det
    else 0
  let B1' (k : Fin 35) : ℝ := if iOf k = 2 ∧ wOf k = 2 then 1 else B1 k
  have hA1_nonneg : ∀ k : Fin 35, 0 ≤ A1 k := by
    intro k; dsimp only [A1]
    by_cases h : wOf k ≠ cB (iOf k) ∧ wOf k ≠ cB (iOf k + 1)
    · rw [ite_eq_left h, show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_nonneg]
      exact hρ_raw (iOf k) (wOf k) h.1 h.2
    · rw [ite_eq_right h]; exact zero_le_one
  have hB1_zero : ∀ k : Fin 35, iOf k = 2 ∧ wOf k = 2 → A1 k = 0 ∧ B1 k = 0 := by
    intro k ⟨hi, hw⟩
    have hne : wOf k ≠ cB (iOf k) ∧ wOf k ≠ cB (iOf k + 1) := by rw [hi, hw]; decide
    dsimp only [A1, B1]; rw [ite_eq_left hne, ite_eq_left hne, hi, hw]
    simp only [z5a1, cB_eval, qBase, q1, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]
    constructor <;> ring
  have h1_or : ∀ k : Fin 35, 0 < A1 k ∨ 0 < B1' k := by
    intro k; dsimp only [A1, B1', B1]
    by_cases hne : wOf k ≠ cB (iOf k) ∧ wOf k ≠ cB (iOf k + 1)
    · rw [ite_eq_left hne, ite_eq_left hne]
      rcases zmod5_cases (iOf k) with hi | hi | hi | hi | hi <;>
        simp only [hi, z5a1, cB_eval] at hne ⊢ <;>
        revert hne <;> generalize wOf k = w <;> intro hne <;> fin_cases w
      · exact absurd rfl hne.1
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_0_4_1_lt H hg
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_0_4_2_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_0_4_3_lt H
      · exact absurd rfl hne.2
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_0_4_5_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact hg
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_4_6_0_lt H hg
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_4_6_1_lt H hg
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_4_6_2_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_4_6_3_lt H
      · exact absurd rfl hne.1
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_4_6_5_lt H hg
      · exact absurd rfl hne.2
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact cB_rho_edge_6_3_lt H 0 hne.1 hne.2 (by decide)
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact cB_rho_edge_6_3_lt H 1 hne.1 hne.2 (by decide)
      · right; simp
      · exact absurd rfl hne.2
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact cB_rho_edge_6_3_lt H 4 hne.1 hne.2 (by decide)
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact cB_rho_edge_6_3_lt H 5 hne.1 hne.2 (by decide)
      · exact absurd rfl hne.1
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_3_5_0_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_3_5_1_lt H
      · right; simp
        have hdet : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, -(Y 6 - Y 2)]).det =
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
          simp [Matrix.det_fin_three]; ring
        rw [show q1 = -(Y 6 - Y 2) from rfl, hdet]; exact H.d5
      · exact absurd rfl hne.1
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_3_5_4_lt H
      · exact absurd rfl hne.2
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_3_5_6_lt H
      · exact absurd rfl hne.2
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_5_0_1_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_5_0_2_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_5_0_3_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_5_0_4_lt H
      · exact absurd rfl hne.1
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_5_0_6_lt H
    · rw [ite_eq_right hne]; left; exact one_pos
  obtain ⟨ε₁, hε₁, hstep1⟩ := exists_pos_pert4 A1 B1' hA1_nonneg h1_or
  let A2 (k : Fin 35) : ℝ := A1 k + ε₁ * B1 k
  let B2 (k : Fin 35) : ℝ :=
    if wOf k ≠ cB (iOf k) ∧ wOf k ≠ cB (iOf k + 1) then
      (Matrix.of ![Y (cB (iOf k + 1)) - Y (cB (iOf k)), Y (wOf k) - Y (cB (iOf k)), q2]).det
    else 0
  have hA2_nonneg : ∀ k : Fin 35, 0 ≤ A2 k := by
    intro k
    by_cases hk : iOf k = 2 ∧ wOf k = 2
    · obtain ⟨ha, hb⟩ := hB1_zero k hk; simp [A2, ha, hb]
    · have hb : B1' k = B1 k := ite_eq_right hk
      have hpos := hstep1 k; rw [hb] at hpos; exact hpos.le
  have h2_or : ∀ k : Fin 35, 0 < A2 k ∨ 0 < B2 k := by
    intro k
    by_cases hk : iOf k = 2 ∧ wOf k = 2
    · right
      have hne : wOf k ≠ cB (iOf k) ∧ wOf k ≠ cB (iOf k + 1) := by rw [hk.1, hk.2]; decide
      dsimp only [B2]; rw [ite_eq_left hne, hk.1, hk.2]; simp only [z5a1, cB_eval]
      have hd0 := H.d0
      have hdet : (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6, -(Y 0 - Y 2)]).det =
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
        simp [Matrix.det_fin_three]; ring
      rw [show q2 = -(Y 0 - Y 2) from rfl, hdet]; exact hd0
    · left
      have hb : B1' k = B1 k := ite_eq_right hk
      have hpos := hstep1 k; rw [hb] at hpos; exact hpos
  obtain ⟨ε₂, hε₂, hstep2⟩ := exists_pos_pert4 A2 B2 hA2_nonneg h2_or
  -- Strict `s0 = -(Y 4 - Y 6) + δ₁ • (Y 0 - Y 4) - δ₂ • (Y 2 - Y 0)`
  let sBase : Fin 3 → ℝ := -(Y 4 - Y 6)
  let s1 : Fin 3 → ℝ := Y 0 - Y 4
  let s2 : Fin 3 → ℝ := -(Y 2 - Y 0)
  let SA1 (i : Fin 5) : ℝ :=
    (Matrix.of ![Y (cB ((i.val : ZMod 5) + 1)) - Y (cB (i.val : ZMod 5)),
      Y (cB ((i.val : ZMod 5) + 2)) - Y (cB (i.val : ZMod 5)), sBase]).det
  let SB1 (i : Fin 5) : ℝ :=
    (Matrix.of ![Y (cB ((i.val : ZMod 5) + 1)) - Y (cB (i.val : ZMod 5)),
      Y (cB ((i.val : ZMod 5) + 2)) - Y (cB (i.val : ZMod 5)), s1]).det
  let SB1' (i : Fin 5) : ℝ := if i = 0 then 1 else SB1 i
  have hSA1_nonneg : ∀ i : Fin 5, 0 ≤ SA1 i := by
    intro i; dsimp only [SA1]
    rw [show sBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_nonneg]
    fin_cases i <;> simp only [Fin.isValue, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, z5a1, z5a2, cB_eval]
    · simp [Matrix.det_fin_three]; ring_nf; exact le_rfl
    · simp [Matrix.det_fin_three]; ring_nf; exact le_rfl
    · exact (cB_sig_2_lt H).le
    · exact (cB_sig_3_lt H).le
    · exact (cB_sig_4_lt H).le
  have hSB1_0 : SA1 0 = 0 ∧ SB1 0 = 0 := by
    dsimp only [SA1, SB1]
    simp only [Fin.val_zero, Nat.cast_zero, z5a1, z5a2, cB_eval, sBase, s1,
      Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]
    constructor <;> ring
  have hS1_or : ∀ i : Fin 5, 0 < SA1 i ∨ 0 < SB1' i := by
    intro i; fin_cases i
    · right; simp [SB1']
    · right; dsimp only [SB1', SB1]; rw [ite_eq_right (by decide)]
      simp only [Fin.isValue, Nat.cast_one, z5a1, z5a2, cB_eval]
      have hdet : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 0 - Y 4]).det =
          (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det := by
        simp [Matrix.det_fin_three]; ring
      rw [show s1 = Y 0 - Y 4 from rfl, hdet]; exact H.e0
    · left; dsimp only [SA1]; simp only [Fin.isValue, Nat.cast_ofNat, z5a1, z5a2, cB_eval]
      rw [show sBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact cB_sig_2_lt H
    · left; dsimp only [SA1]; simp only [Fin.isValue, Nat.cast_ofNat, z5a1, z5a2, cB_eval]
      rw [show sBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact cB_sig_3_lt H
    · left; dsimp only [SA1]; simp only [Fin.isValue, Nat.cast_ofNat, z5a1, z5a2, cB_eval]
      rw [show sBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact cB_sig_4_lt H
  obtain ⟨δ₁, hδ₁, hSstep1⟩ := exists_pos_pert4 SA1 SB1' hSA1_nonneg hS1_or
  let SA2 (i : Fin 5) : ℝ := SA1 i + δ₁ * SB1 i
  let SB2 (i : Fin 5) : ℝ :=
    (Matrix.of ![Y (cB ((i.val : ZMod 5) + 1)) - Y (cB (i.val : ZMod 5)),
      Y (cB ((i.val : ZMod 5) + 2)) - Y (cB (i.val : ZMod 5)), s2]).det
  have hSA2_nonneg : ∀ i : Fin 5, 0 ≤ SA2 i := by
    intro i; by_cases hi : i = 0
    · subst hi; simp [SA2, hSB1_0.1, hSB1_0.2]
    · have hb : SB1' i = SB1 i := ite_eq_right hi
      have hpos := hSstep1 i; rw [hb] at hpos; exact hpos.le
  have hS2_or : ∀ i : Fin 5, 0 < SA2 i ∨ 0 < SB2 i := by
    intro i; by_cases hi : i = 0
    · right; subst hi; dsimp only [SB2]
      simp only [Fin.val_zero, Nat.cast_zero, z5a1, z5a2, cB_eval]
      rw [show s2 = -(Y 2 - Y 0) from rfl, det_neg_right4, neg_pos]; exact H.b2
    · left; have hb : SB1' i = SB1 i := ite_eq_right hi
      have hpos := hSstep1 i; rw [hb] at hpos; exact hpos
  obtain ⟨δ₂, hδ₂, hSstep2⟩ := exists_pos_pert4 SA2 SB2 hSA2_nonneg hS2_or
  refine ⟨qBase + ε₁ • q1 + ε₂ • q2, sBase + δ₁ • s1 + δ₂ • s2, hρ_nonneg, ?_, hσ_nonneg, ?_⟩
  · intro i w h1 h2
    let k : Fin 35 := ⟨i.val * 7 + w.val, by have := i.val_lt; have := w.isLt; omega⟩
    have hik : iOf k = i := by
      dsimp only [iOf, k]; have hw := w.isLt
      have hdiv : (i.val * 7 + w.val) / 7 = i.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]
    have hwk : wOf k = w := by ext; dsimp only [wOf, k]; have := w.isLt; omega
    have hne : wOf k ≠ cB (iOf k) ∧ wOf k ≠ cB (iOf k + 1) := by rw [hik, hwk]; exact ⟨h1, h2⟩
    have hpos := hstep2 k
    dsimp only [A2, A1, B1, B2] at hpos
    rw [ite_eq_left hne, ite_eq_left hne, ite_eq_left hne, hik, hwk] at hpos
    rw [det_add_right4, det_add_right4, det_smul3, det_smul3]
    exact hpos
  · intro i
    let k : Fin 5 := ⟨i.val, i.val_lt⟩
    have hik : (k.val : ZMod 5) = i := ZMod.natCast_zmod_val i
    have hpos := hSstep2 k
    dsimp only [SA2, SA1, SB1, SB2] at hpos
    rw [hik] at hpos
    simp only [omega]
    rw [det_add_right4, det_add_right4, det_smul3, det_smul3]
    exact hpos

/-- **`depthZ46B`**: On the type-24 locus, `IsRupert (univ.image x) ∨ 0 ≤ ⟪x 4 - x 6, x 3 - x 2⟫`
from `F, hs, ht, hx3` and `g < 0` alone (no extra `D` hypothesis needed). -/
theorem depthZ46B {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det < 0) :
    IsRupert (univ.image x) ∨ 0 ≤ ⟪x 4 - x 6, x 3 - x 2⟫ := by
  have hE := frameE_det_ne_of_fac F
  have H := facts_of_fac F hs ht hx3
  have hPV := pivValid_cB H hg
  rcases rowOr F (k := 5) (by norm_num) cB cB_inj hPV with h | h
  swap
  · exact Or.inl h
  right
  have hsy : ∀ a b, frameGram x 1 0 2 6 a b = frameGram x 1 0 2 6 b a :=
    frameGram_symm x 1 0 2 6
  rw [pairG_pivC_eq _ hsy] at h
  have hip : ipG (frameGram x 1 0 2 6)
      (Minimality.ChordVolume.vol (frameY x 1 0 2 6) 2 3 5 6 •
        (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2))
      (vol0346 (frameY x 1 0 2 6) •
        (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6)) =
      (Minimality.ChordVolume.vol (frameY x 1 0 2 6) 2 3 5 6 * vol0346 (frameY x 1 0 2 6)) *
        ipG (frameGram x 1 0 2 6) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2)
          (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6) := by
    simp only [ipG, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
  have hmid : ⟪x 4 - x 6, x 3 - x 2⟫ =
      ipG (frameGram x 1 0 2 6) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2)
        (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6) := by
    rw [inner_frameGram x 1 0 2 6 hE 4 6 3 2]
    simp only [pairG, outerM, ipG, Fin.sum_univ_three]
    rw [hsy 1 0, hsy 2 0, hsy 2 1]; ring
  have hk : 0 < Minimality.ChordVolume.vol (frameY x 1 0 2 6) 2 3 5 6 *
      vol0346 (frameY x 1 0 2 6) :=
    mul_pos_of_neg_of_neg (vol2356_neg H) H.vol0346_neg
  rw [hip] at h
  rw [hmid]
  by_contra hneg
  push Not at hneg
  nlinarith [mul_pos hk (neg_pos.mpr hneg)]

/-! ### 2. `depthZ46A` (Cycle `0, 4, 3, 2, 5`) -/

/-- Remaining non-chamber strict determinant literals on cycle `cA = ![0, 4, 3, 2, 5]`
with generator `Y 4 - Y 6`, beyond `Facts`, `hc2 < 0`, and `D < 0`. -/
def StrictCA_extra (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, Y 4 - Y 6]).det < 0 ∧
  (Matrix.of ![Y 3 - Y 4, Y 2 - Y 4, Y 4 - Y 6]).det < 0 ∧
  (Matrix.of ![Y 2 - Y 3, Y 0 - Y 3, Y 4 - Y 6]).det < 0 ∧
  (Matrix.of ![Y 2 - Y 3, Y 1 - Y 3, Y 4 - Y 6]).det < 0 ∧
  (Matrix.of ![Y 2 - Y 3, Y 4 - Y 3, Y 4 - Y 6]).det < 0 ∧
  (Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, Y 4 - Y 6]).det < 0 ∧
  (Matrix.of ![Y 2 - Y 3, Y 6 - Y 3, Y 4 - Y 6]).det < 0 ∧
  (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 6]).det < 0 ∧
  (Matrix.of ![Y 5 - Y 2, Y 1 - Y 2, Y 4 - Y 6]).det < 0 ∧
  (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 4 - Y 6]).det < 0 ∧
  (Matrix.of ![Y 5 - Y 2, Y 4 - Y 2, Y 4 - Y 6]).det < 0 ∧
  (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 6]).det < 0 ∧
  (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, Y 4 - Y 6]).det < 0

private lemma cA_rho_0_w_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (w : Fin 7) (hw1 : w ≠ 0) (hw2 : w ≠ 4) (hw3 : w ≠ 6) :
    (Matrix.of ![Y 4 - Y 0, Y w - Y 0, Y 4 - Y 6]).det < 0 := by
  have hswap (v : Fin 3 → ℝ) :
      (Matrix.of ![Y 4 - Y 0, v - Y 0, Y 4 - Y 6]).det =
        (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, v - Y 0]).det := by
    simp [Matrix.det_fin_three]; ring
  rw [hswap]
  fin_cases w
  · exact absurd rfl hw1
  · exact H.b1
  · exact H.b2
  · exact H.b3
  · exact absurd rfl hw2
  · exact H.b5
  · exact absurd rfl hw3

private lemma cA_rho_1_0_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, Y 4 - Y 6]).det < 0 := by
  have h1 : (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, Y 4 - Y 6]).det =
      -(t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
    have hx := H.hx3
    have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
      have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
      have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
      have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    simp [Matrix.det_fin_three, h30, h31, h32]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.ht H.a6)

private lemma cA_rho_1_5_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, Y 4 - Y 6]).det < 0 := by
  have h1 : (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, Y 4 - Y 6]).det =
      -((s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
    have hx := H.hx3
    have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
      have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
      have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
      have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    simp [Matrix.det_fin_three, h30, h31, h32]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.hst H.a6)

private lemma cA_rho_4_3_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 4 - Y 6]).det < 0 := by
  have h1 : (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 4 - Y 6]).det =
      -(s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
    have hx := H.hx3
    have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
      have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
      have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
      have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    simp [Matrix.det_fin_three, h30, h31, h32]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.hs H.a6)

private lemma cA_rho_4_6_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 4 - Y 6]).det < 0 := by
  have h1 : (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 4 - Y 6]).det =
      (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by
    simp [Matrix.det_fin_three]; ring
  rw [h1]; exact H.b5

private lemma cA_sig_0_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 3 - Y 2]).det < 0 := rho_0_4_3_lt H

private lemma cA_sig_3_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 3 - Y 2]).det < 0 := by
  have h1 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 3 - Y 2]).det =
      -(s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by
    have hx := H.hx3
    have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
      have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
      have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
      have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    simp [Matrix.det_fin_three, h30, h31, h32]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.hs H.a2)

theorem pivValid_cA {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hD : (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 4 - Y 6]).det < 0)
    (hEx : StrictCA_extra Y) :
    ∃ q0 s0, PivValid Y cA (vol0346 Y • (Y 4 - Y 6))
      ((((s + t - 1) / t) * Minimality.ChordVolume.vol Y 0 2 3 4) • (Y 3 - Y 2)) q0 s0 := by
  obtain ⟨h11, h12, h20, h21, h24, h25, h26, h30, h31, h33, h34, h36, h41⟩ := hEx
  let ρ := vol0346 Y • (Y 4 - Y 6)
  let σ := (((s + t - 1) / t) * Minimality.ChordVolume.vol Y 0 2 3 4) • (Y 3 - Y 2)
  have hσ_fac : ((s + t - 1) / t) * Minimality.ChordVolume.vol Y 0 2 3 4 < 0 :=
    mul_neg_of_pos_of_neg (div_pos H.hst H.ht) (vol0234_neg H)
  have hρ_raw : ∀ i : ZMod 5, ∀ w : Fin 7, w ≠ cA i → w ≠ cA (i + 1) →
      (Matrix.of ![Y (cA (i + 1)) - Y (cA i), Y w - Y (cA i), Y 4 - Y 6]).det ≤ 0 := by
    intro i w h1 h2
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [z5a1, cA_eval] at h1 h2 ⊢
    · by_cases hw6 : w = 6
      · subst hw6; simp [Matrix.det_fin_three]; ring_nf; exact le_rfl
      · exact (cA_rho_0_w_lt H w h1 h2 hw6).le
    · fin_cases w
      · exact (cA_rho_1_0_lt H).le
      · exact h11.le
      · exact h12.le
      · exact absurd rfl h2
      · exact absurd rfl h1
      · exact (cA_rho_1_5_lt H).le
      · simp [Matrix.det_fin_three]; ring_nf; exact le_rfl
    · fin_cases w
      · exact h20.le
      · exact h21.le
      · exact absurd rfl h2
      · exact absurd rfl h1
      · exact h24.le
      · exact h25.le
      · exact h26.le
    · fin_cases w
      · exact h30.le
      · exact h31.le
      · exact absurd rfl h1
      · exact h33.le
      · exact h34.le
      · exact absurd rfl h2
      · exact h36.le
    · fin_cases w
      · exact absurd rfl h2
      · exact h41.le
      · exact hD.le
      · exact (cA_rho_4_3_lt H).le
      · exact (cB_sig_4_lt H).le
      · exact absurd rfl h1
      · exact (cA_rho_4_6_lt H).le
  have hρ_nonneg : ∀ i : ZMod 5, ∀ w : Fin 7, w ≠ cA i → w ≠ cA (i + 1) →
      0 ≤ (Matrix.of ![Y (cA (i + 1)) - Y (cA i), Y w - Y (cA i), ρ]).det := by
    intro i w h1 h2
    rw [show ρ = vol0346 Y • (Y 4 - Y 6) from rfl, det_smul3]
    exact mul_nonneg_of_nonpos_of_nonpos H.vol0346_neg.le (hρ_raw i w h1 h2)
  have hσ_nonneg : ∀ i : ZMod 5,
      0 ≤ omega σ (Y (cA (i + 1)) - Y (cA i)) (Y (cA (i + 2)) - Y (cA i)) := by
    intro i
    simp only [omega, show σ = (((s + t - 1) / t) * Minimality.ChordVolume.vol Y 0 2 3 4) • (Y 3 - Y 2) from rfl, det_smul3]
    apply mul_nonneg_of_nonpos_of_nonpos hσ_fac.le
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [z5a1, z5a2, cA_eval]
    · exact (cA_sig_0_lt H).le
    · simp [Matrix.det_fin_three]; ring_nf; exact le_rfl
    · simp [Matrix.det_fin_three]; ring_nf; exact le_rfl
    · exact (cA_sig_3_lt H).le
    · exact (rho_5_0_4_lt H).le
  -- Strict `q0 = -(Y 4 - Y 6) + ε₁ • (Y 4 - Y 0) - ε₂ • (Y 2 - Y 0)`
  let qBase : Fin 3 → ℝ := -(Y 4 - Y 6)
  let q1 : Fin 3 → ℝ := Y 4 - Y 0
  let q2 : Fin 3 → ℝ := -(Y 2 - Y 0)
  let iOf (k : Fin 35) : ZMod 5 := (k.val / 7 : ℕ)
  let wOf (k : Fin 35) : Fin 7 := ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩
  let A1 (k : Fin 35) : ℝ :=
    if wOf k ≠ cA (iOf k) ∧ wOf k ≠ cA (iOf k + 1) then
      (Matrix.of ![Y (cA (iOf k + 1)) - Y (cA (iOf k)), Y (wOf k) - Y (cA (iOf k)), qBase]).det
    else 1
  let B1 (k : Fin 35) : ℝ :=
    if wOf k ≠ cA (iOf k) ∧ wOf k ≠ cA (iOf k + 1) then
      (Matrix.of ![Y (cA (iOf k + 1)) - Y (cA (iOf k)), Y (wOf k) - Y (cA (iOf k)), q1]).det
    else 0
  let B1' (k : Fin 35) : ℝ := if iOf k = 0 ∧ wOf k = 6 then 1 else B1 k
  have hA1_nonneg : ∀ k : Fin 35, 0 ≤ A1 k := by
    intro k; dsimp only [A1]
    by_cases h : wOf k ≠ cA (iOf k) ∧ wOf k ≠ cA (iOf k + 1)
    · rw [ite_eq_left h, show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_nonneg]
      exact hρ_raw (iOf k) (wOf k) h.1 h.2
    · rw [ite_eq_right h]; exact zero_le_one
  have hB1_zero : ∀ k : Fin 35, iOf k = 0 ∧ wOf k = 6 → A1 k = 0 ∧ B1 k = 0 := by
    intro k ⟨hi, hw⟩
    have hne : wOf k ≠ cA (iOf k) ∧ wOf k ≠ cA (iOf k + 1) := by rw [hi, hw]; decide
    dsimp only [A1, B1]; rw [ite_eq_left hne, ite_eq_left hne, hi, hw]
    simp only [z5a1, cA_eval, qBase, q1, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]
    constructor <;> ring
  have h1_or : ∀ k : Fin 35, 0 < A1 k ∨ 0 < B1' k := by
    intro k; dsimp only [A1, B1', B1]
    by_cases hne : wOf k ≠ cA (iOf k) ∧ wOf k ≠ cA (iOf k + 1)
    · rw [ite_eq_left hne, ite_eq_left hne]
      rcases zmod5_cases (iOf k) with hi | hi | hi | hi | hi <;>
        simp only [hi, z5a1, cA_eval] at hne ⊢ <;>
        revert hne <;> generalize wOf k = w <;> intro hne <;> fin_cases w
      · exact absurd rfl hne.1
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact cA_rho_0_w_lt H 1 hne.1 hne.2 (by decide)
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact cA_rho_0_w_lt H 2 hne.1 hne.2 (by decide)
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact cA_rho_0_w_lt H 3 hne.1 hne.2 (by decide)
      · exact absurd rfl hne.2
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact cA_rho_0_w_lt H 5 hne.1 hne.2 (by decide)
      · right; simp
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact cA_rho_1_0_lt H
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact h11
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact h12
      · exact absurd rfl hne.2
      · exact absurd rfl hne.1
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact cA_rho_1_5_lt H
      · right; rw [ite_eq_right (by decide)]
        have hdet : (Matrix.of ![Y 3 - Y 4, Y (6 : Fin 7) - Y 4, Y 4 - Y 0]).det =
            t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
          have hx := H.hx3
          have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
            have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
          have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
            have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
          have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
            have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
          simp [Matrix.det_fin_three, h30, h31, h32]; ring
        rw [show q1 = Y 4 - Y 0 from rfl]
        change 0 < (Matrix.of ![Y 3 - Y 4, Y 6 - Y 4, Y 4 - Y 0]).det
        rw [hdet]; exact mul_pos H.ht H.a6
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact h20
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact h21
      · exact absurd rfl hne.2
      · exact absurd rfl hne.1
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact h24
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact h25
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact h26
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact h30
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact h31
      · exact absurd rfl hne.1
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact h33
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact h34
      · exact absurd rfl hne.2
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact h36
      · exact absurd rfl hne.2
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact h41
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact hD
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact cA_rho_4_3_lt H
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact cB_sig_4_lt H
      · exact absurd rfl hne.1
      · left; rw [show qBase = -(Y 4 - Y 6) from rfl, det_neg_right4, neg_pos]; exact cA_rho_4_6_lt H
    · rw [ite_eq_right hne]; left; exact one_pos
  obtain ⟨ε₁, hε₁, hstep1⟩ := exists_pos_pert4 A1 B1' hA1_nonneg h1_or
  let A2 (k : Fin 35) : ℝ := A1 k + ε₁ * B1 k
  let B2 (k : Fin 35) : ℝ :=
    if wOf k ≠ cA (iOf k) ∧ wOf k ≠ cA (iOf k + 1) then
      (Matrix.of ![Y (cA (iOf k + 1)) - Y (cA (iOf k)), Y (wOf k) - Y (cA (iOf k)), q2]).det
    else 0
  have hA2_nonneg : ∀ k : Fin 35, 0 ≤ A2 k := by
    intro k; by_cases hk : iOf k = 0 ∧ wOf k = 6
    · obtain ⟨ha, hb⟩ := hB1_zero k hk; simp [A2, ha, hb]
    · have hb : B1' k = B1 k := ite_eq_right hk
      have hpos := hstep1 k; rw [hb] at hpos; exact hpos.le
  have h2_or : ∀ k : Fin 35, 0 < A2 k ∨ 0 < B2 k := by
    intro k; by_cases hk : iOf k = 0 ∧ wOf k = 6
    · right
      have hne : wOf k ≠ cA (iOf k) ∧ wOf k ≠ cA (iOf k + 1) := by rw [hk.1, hk.2]; decide
      dsimp only [B2]; rw [ite_eq_left hne, hk.1, hk.2]; simp only [z5a1, cA_eval]
      rw [show q2 = -(Y 2 - Y 0) from rfl, det_neg_right4, neg_pos]; exact H.b2
    · left; have hb : B1' k = B1 k := ite_eq_right hk
      have hpos := hstep1 k; rw [hb] at hpos; exact hpos
  obtain ⟨ε₂, hε₂, hstep2⟩ := exists_pos_pert4 A2 B2 hA2_nonneg h2_or
  -- Strict `s0 = -(Y 3 - Y 2) + δ₁ • (Y 6 - Y 2)` (1-step perturbation)
  let sBase : Fin 3 → ℝ := -(Y 3 - Y 2)
  let s1 : Fin 3 → ℝ := Y 6 - Y 2
  let SA1 (i : Fin 5) : ℝ :=
    (Matrix.of ![Y (cA ((i.val : ZMod 5) + 1)) - Y (cA (i.val : ZMod 5)),
      Y (cA ((i.val : ZMod 5) + 2)) - Y (cA (i.val : ZMod 5)), sBase]).det
  let SB1 (i : Fin 5) : ℝ :=
    (Matrix.of ![Y (cA ((i.val : ZMod 5) + 1)) - Y (cA (i.val : ZMod 5)),
      Y (cA ((i.val : ZMod 5) + 2)) - Y (cA (i.val : ZMod 5)), s1]).det
  have hSA1_nonneg : ∀ i : Fin 5, 0 ≤ SA1 i := by
    intro i; dsimp only [SA1]
    rw [show sBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_nonneg]
    fin_cases i <;> simp only [Fin.isValue, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, z5a1, z5a2, cA_eval]
    · exact (cA_sig_0_lt H).le
    · simp [Matrix.det_fin_three]; ring_nf; exact le_rfl
    · simp [Matrix.det_fin_three]; ring_nf; exact le_rfl
    · exact (cA_sig_3_lt H).le
    · exact (rho_5_0_4_lt H).le
  have hS1_or : ∀ i : Fin 5, 0 < SA1 i ∨ 0 < SB1 i := by
    intro i; fin_cases i
    · left; dsimp only [SA1]; simp only [Fin.isValue, Nat.cast_zero, z5a1, z5a2, cA_eval]
      rw [show sBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact cA_sig_0_lt H
    · right; dsimp only [SB1]; simp only [Fin.isValue, Nat.cast_one, z5a1, z5a2, cA_eval]
      have hdet : (Matrix.of ![Y 3 - Y 4, Y 2 - Y 4, Y 6 - Y 2]).det =
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
        simp [Matrix.det_fin_three]; ring
      rw [show s1 = Y 6 - Y 2 from rfl, hdet]; exact H.d4
    · right; dsimp only [SB1]; simp only [Fin.isValue, Nat.cast_ofNat, z5a1, z5a2, cA_eval]
      have hdet : (Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, Y 6 - Y 2]).det =
          (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det * (-1) := by
        simp [Matrix.det_fin_three]; ring
      rw [show s1 = Y 6 - Y 2 from rfl, hdet]; exact H.f6
    · left; dsimp only [SA1]; simp only [Fin.isValue, Nat.cast_ofNat, z5a1, z5a2, cA_eval]
      rw [show sBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact cA_sig_3_lt H
    · left; dsimp only [SA1]; simp only [Fin.isValue, Nat.cast_ofNat, z5a1, z5a2, cA_eval]
      rw [show sBase = -(Y 3 - Y 2) from rfl, det_neg_right4, neg_pos]; exact rho_5_0_4_lt H
  obtain ⟨δ₁, hδ₁, hSstep1⟩ := exists_pos_pert4 SA1 SB1 hSA1_nonneg hS1_or
  refine ⟨qBase + ε₁ • q1 + ε₂ • q2, sBase + δ₁ • s1, hρ_nonneg, ?_, hσ_nonneg, ?_⟩
  · intro i w h1 h2
    let k : Fin 35 := ⟨i.val * 7 + w.val, by have := i.val_lt; have := w.isLt; omega⟩
    have hik : iOf k = i := by
      dsimp only [iOf, k]; have hw := w.isLt
      have hdiv : (i.val * 7 + w.val) / 7 = i.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]
    have hwk : wOf k = w := by ext; dsimp only [wOf, k]; have := w.isLt; omega
    have hne : wOf k ≠ cA (iOf k) ∧ wOf k ≠ cA (iOf k + 1) := by rw [hik, hwk]; exact ⟨h1, h2⟩
    have hpos := hstep2 k
    dsimp only [A2, A1, B1, B2] at hpos
    rw [ite_eq_left hne, ite_eq_left hne, ite_eq_left hne, hik, hwk] at hpos
    rw [det_add_right4, det_add_right4, det_smul3, det_smul3]
    exact hpos
  · intro i
    let k : Fin 5 := ⟨i.val, i.val_lt⟩
    have hik : (k.val : ZMod 5) = i := ZMod.natCast_zmod_val i
    have hpos := hSstep1 k
    dsimp only [SA1, SB1] at hpos
    rw [hik] at hpos
    simp only [omega]
    rw [det_add_right4, det_smul3]
    exact hpos

/-- **`depthZ46A`**: On the type-24 locus, `IsRupert (univ.image x) ∨ 0 ≤ ⟪x 4 - x 6, x 3 - x 2⟫`
from `F, hs, ht, hx3`, `hD : det[Y0-Y5, Y2-Y5, Y4-Y6] < 0`, and `StrictCA_extra`. -/
theorem depthZ46A {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hD : (Matrix.of ![frameY x 1 0 2 6 0 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6]).det < 0)
    (hEx : StrictCA_extra (frameY x 1 0 2 6)) :
    IsRupert (univ.image x) ∨ 0 ≤ ⟪x 4 - x 6, x 3 - x 2⟫ := by
  have hE := frameE_det_ne_of_fac F
  have H := facts_of_fac F hs ht hx3
  have hPV := pivValid_cA H hD hEx
  rcases rowOr F (k := 5) (by norm_num) cA cA_inj hPV with h | h
  swap
  · exact Or.inl h
  right
  have hsy : ∀ a b, frameGram x 1 0 2 6 a b = frameGram x 1 0 2 6 b a :=
    frameGram_symm x 1 0 2 6
  rw [pairG_pivC_eq _ hsy] at h
  have hip : ipG (frameGram x 1 0 2 6)
      (vol0346 (frameY x 1 0 2 6) • (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6))
      ((((s + t - 1) / t) * Minimality.ChordVolume.vol (frameY x 1 0 2 6) 0 2 3 4) •
        (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2)) =
      (vol0346 (frameY x 1 0 2 6) * (((s + t - 1) / t) *
        Minimality.ChordVolume.vol (frameY x 1 0 2 6) 0 2 3 4)) *
        ipG (frameGram x 1 0 2 6) (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6)
          (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2) := by
    simp only [ipG, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
  have hmid : ⟪x 4 - x 6, x 3 - x 2⟫ =
      ipG (frameGram x 1 0 2 6) (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6)
        (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2) := by
    rw [inner_frameGram x 1 0 2 6 hE 4 6 3 2]
    simp only [pairG, outerM, ipG, Fin.sum_univ_three]
    rw [hsy 1 0, hsy 2 0, hsy 2 1]; ring
  have hk : 0 < vol0346 (frameY x 1 0 2 6) * (((s + t - 1) / t) *
      Minimality.ChordVolume.vol (frameY x 1 0 2 6) 0 2 3 4) :=
    mul_pos_of_neg_of_neg H.vol0346_neg (mul_neg_of_pos_of_neg (div_pos H.hst H.ht) (vol0234_neg H))
  rw [hip] at h
  rw [hmid]
  by_contra hneg
  push Not at hneg
  nlinarith [mul_pos hk (neg_pos.mpr hneg)]

/-! ### 3. `depthM40` (Cycle `0, 1, 2, 3, 4`) -/

/-- Strict determinant literals on cycle `cM = ![0, 1, 2, 3, 4]` for `ρ = -vol(0,1,4,6) • (Y 0 - Y 6)`
(non-zero entries) and `σ = -vol(0,1,3,4) • (Y 0 - Y 4)` (`i = 1, 2`; `i = 0` follows from `Facts.p42`). -/
def StrictCM_extra (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  (∀ i : ZMod 5, ∀ w : Fin 7, w ≠ cM i → w ≠ cM (i + 1) → ¬((i = 0 ∨ i = 4) ∧ w = 6) →
    0 < (Matrix.of ![Y (cM (i + 1)) - Y (cM i), Y w - Y (cM i), Y 0 - Y 6]).det) ∧
  0 < (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 0 - Y 4]).det ∧
  0 < (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 0 - Y 4]).det

private lemma cM_sig_0_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, Y 0 - Y 4]).det := by
  have h1 : (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, Y 0 - Y 4]).det = Y 4 2 := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2]
    simp
  rw [h1]; exact H.p42

theorem pivValid_cM {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hEx : StrictCM_extra Y) :
    ∃ q0 s0, PivValid Y cM ((-Minimality.ChordVolume.vol Y 0 1 4 6) • (Y 0 - Y 6))
      ((-Minimality.ChordVolume.vol Y 0 1 3 4) • (Y 0 - Y 4)) q0 s0 := by
  obtain ⟨hρ_strict, hsig1, hsig2⟩ := hEx
  let ρ := (-Minimality.ChordVolume.vol Y 0 1 4 6) • (Y 0 - Y 6)
  let σ := (-Minimality.ChordVolume.vol Y 0 1 3 4) • (Y 0 - Y 4)
  have hρ_fac : 0 < -Minimality.ChordVolume.vol Y 0 1 4 6 := neg_pos.mpr (vol0146_neg H)
  have hσ_fac : 0 < -Minimality.ChordVolume.vol Y 0 1 3 4 := neg_pos.mpr (vol0134_neg H)
  have hρ_nonneg : ∀ i : ZMod 5, ∀ w : Fin 7, w ≠ cM i → w ≠ cM (i + 1) →
      0 ≤ (Matrix.of ![Y (cM (i + 1)) - Y (cM i), Y w - Y (cM i), ρ]).det := by
    intro i w h1 h2
    rw [show ρ = (-Minimality.ChordVolume.vol Y 0 1 4 6) • (Y 0 - Y 6) from rfl, det_smul3]
    apply mul_nonneg hρ_fac.le
    by_cases h046 : (i = 0 ∨ i = 4) ∧ w = 6
    · rcases h046 with ⟨rfl | rfl, rfl⟩ <;> simp only [z5a1, cM_eval] <;>
        simp [Matrix.det_fin_three] <;> ring_nf <;> exact le_rfl
    · exact (hρ_strict i w h1 h2 h046).le
  have hσ_nonneg : ∀ i : ZMod 5,
      0 ≤ omega σ (Y (cM (i + 1)) - Y (cM i)) (Y (cM (i + 2)) - Y (cM i)) := by
    intro i
    simp only [omega, show σ = (-Minimality.ChordVolume.vol Y 0 1 3 4) • (Y 0 - Y 4) from rfl, det_smul3]
    apply mul_nonneg hσ_fac.le
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [z5a1, z5a2, cM_eval]
    · exact (cM_sig_0_pos H).le
    · exact hsig1.le
    · exact hsig2.le
    · simp [Matrix.det_fin_three]; ring_nf; exact le_rfl
    · simp [Matrix.det_fin_three]; ring_nf; exact le_rfl
  -- Strict `q0 = (Y 0 - Y 6) + ε₁ • (Y 2 - Y 0)` (1-step perturbation)
  let qBase : Fin 3 → ℝ := Y 0 - Y 6
  let q1 : Fin 3 → ℝ := Y 2 - Y 0
  let iOf (k : Fin 35) : ZMod 5 := (k.val / 7 : ℕ)
  let wOf (k : Fin 35) : Fin 7 := ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩
  let A1 (k : Fin 35) : ℝ :=
    if wOf k ≠ cM (iOf k) ∧ wOf k ≠ cM (iOf k + 1) then
      (Matrix.of ![Y (cM (iOf k + 1)) - Y (cM (iOf k)), Y (wOf k) - Y (cM (iOf k)), qBase]).det
    else 1
  let B1 (k : Fin 35) : ℝ :=
    if wOf k ≠ cM (iOf k) ∧ wOf k ≠ cM (iOf k + 1) then
      (Matrix.of ![Y (cM (iOf k + 1)) - Y (cM (iOf k)), Y (wOf k) - Y (cM (iOf k)), q1]).det
    else 0
  have hA1_nonneg : ∀ k : Fin 35, 0 ≤ A1 k := by
    intro k; dsimp only [A1]
    by_cases h : wOf k ≠ cM (iOf k) ∧ wOf k ≠ cM (iOf k + 1)
    · rw [ite_eq_left h]
      by_cases h046 : (iOf k = 0 ∨ iOf k = 4) ∧ wOf k = 6
      · rcases h046 with ⟨hi | hi, hw⟩ <;> rw [hi, hw] <;> simp only [z5a1, cM_eval] <;>
          simp [qBase, Matrix.det_fin_three] <;> ring_nf <;> exact le_rfl
      · exact (hρ_strict (iOf k) (wOf k) h.1 h.2 h046).le
    · rw [ite_eq_right h]; exact zero_le_one
  have h1_or : ∀ k : Fin 35, 0 < A1 k ∨ 0 < B1 k := by
    intro k; dsimp only [A1, B1]
    by_cases h : wOf k ≠ cM (iOf k) ∧ wOf k ≠ cM (iOf k + 1)
    · rw [ite_eq_left h, ite_eq_left h]
      by_cases h046 : (iOf k = 0 ∨ iOf k = 4) ∧ wOf k = 6
      · right
        rcases h046 with ⟨hi | hi, hw⟩
        · rw [hi, hw]; simp only [z5a1, cM_eval, q1]
          simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6]
        · rw [hi, hw]; simp only [z5a1, cM_eval, q1]
          have hdet : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, Y 2 - Y 0]).det =
              -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
            simp [Matrix.det_fin_three]; ring
          rw [hdet]; exact neg_pos.mpr H.b2
      · left; exact hρ_strict (iOf k) (wOf k) h.1 h.2 h046
    · rw [ite_eq_right h]; left; exact one_pos
  obtain ⟨ε₁, hε₁, hstep1⟩ := exists_pos_pert4 A1 B1 hA1_nonneg h1_or
  -- Strict `s0 = (Y 0 - Y 4) + δ₁ • (Y 5 - Y 0) - δ₂ • (Y 6 - Y 0)` (2-step perturbation)
  let sBase : Fin 3 → ℝ := Y 0 - Y 4
  let s1 : Fin 3 → ℝ := Y 5 - Y 0
  let s2 : Fin 3 → ℝ := -(Y 6 - Y 0)
  let SA1 (i : Fin 5) : ℝ :=
    (Matrix.of ![Y (cM ((i.val : ZMod 5) + 1)) - Y (cM (i.val : ZMod 5)),
      Y (cM ((i.val : ZMod 5) + 2)) - Y (cM (i.val : ZMod 5)), sBase]).det
  let SB1 (i : Fin 5) : ℝ :=
    (Matrix.of ![Y (cM ((i.val : ZMod 5) + 1)) - Y (cM (i.val : ZMod 5)),
      Y (cM ((i.val : ZMod 5) + 2)) - Y (cM (i.val : ZMod 5)), s1]).det
  let SB1' (i : Fin 5) : ℝ := if i = 3 then 1 else SB1 i
  have hSA1_nonneg : ∀ i : Fin 5, 0 ≤ SA1 i := by
    intro i; dsimp only [SA1]
    fin_cases i <;> simp only [Fin.isValue, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, z5a1, z5a2, cM_eval]
    · exact (cM_sig_0_pos H).le
    · exact hsig1.le
    · exact hsig2.le
    · simp [sBase, Matrix.det_fin_three]; ring_nf; exact le_rfl
    · simp [sBase, Matrix.det_fin_three]; ring_nf; exact le_rfl
  have hSB1_3 : SA1 3 = 0 ∧ SB1 3 = 0 := by
    dsimp only [SA1, SB1]
    rw [show ((3 : Fin 5).val : ZMod 5) = 3 from by decide]
    simp only [z5a1, z5a2, cM_eval, sBase, s1]
    constructor
    · simp [Matrix.det_fin_three]; ring
    · have hx := H.hx3
      have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
        have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
      have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
        have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
      have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
        have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
      simp [Matrix.det_fin_three, h30, h31, h32]; ring
  have hS1_or : ∀ i : Fin 5, 0 < SA1 i ∨ 0 < SB1' i := by
    intro i; fin_cases i
    · left; dsimp only [SA1]; simp only [Fin.isValue, Nat.cast_zero, z5a1, z5a2, cM_eval]; exact cM_sig_0_pos H
    · left; dsimp only [SA1]; simp only [Fin.isValue, Nat.cast_one, z5a1, z5a2, cM_eval]; exact hsig1
    · left; dsimp only [SA1]; simp only [Fin.isValue, Nat.cast_ofNat, z5a1, z5a2, cM_eval]; exact hsig2
    · right; simp [SB1']
    · right; dsimp only [SB1', SB1]; rw [ite_eq_right (by decide)]
      simp only [Fin.isValue, Nat.cast_ofNat, z5a1, z5a2, cM_eval]
      have hdet : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 5 - Y 0]).det =
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
        simp [Matrix.det_fin_three]; ring
      rw [show s1 = Y 5 - Y 0 from rfl, hdet]; exact H.a1
  obtain ⟨δ₁, hδ₁, hSstep1⟩ := exists_pos_pert4 SA1 SB1' hSA1_nonneg hS1_or
  let SA2 (i : Fin 5) : ℝ := SA1 i + δ₁ * SB1 i
  let SB2 (i : Fin 5) : ℝ :=
    (Matrix.of ![Y (cM ((i.val : ZMod 5) + 1)) - Y (cM (i.val : ZMod 5)),
      Y (cM ((i.val : ZMod 5) + 2)) - Y (cM (i.val : ZMod 5)), s2]).det
  have hSA2_nonneg : ∀ i : Fin 5, 0 ≤ SA2 i := by
    intro i; by_cases hi : i = 3
    · subst hi; simp [SA2, hSB1_3.1, hSB1_3.2]
    · have hb : SB1' i = SB1 i := ite_eq_right hi
      have hpos := hSstep1 i; rw [hb] at hpos; exact hpos.le
  have hS2_or : ∀ i : Fin 5, 0 < SA2 i ∨ 0 < SB2 i := by
    intro i; by_cases hi : i = 3
    · right; subst hi; dsimp only [SB2]
      rw [show ((3 : Fin 5).val : ZMod 5) = 3 from by decide]
      simp only [z5a1, z5a2, cM_eval]
      have hdet : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, -(Y 6 - Y 0)]).det =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        have hx := H.hx3
        have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
          have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
        have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
          have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
        have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
          have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
        simp [Matrix.det_fin_three, h30, h31, h32]; ring
      rw [show s2 = -(Y 6 - Y 0) from rfl, hdet]; exact mul_pos H.ht H.a6
    · left; have hb : SB1' i = SB1 i := ite_eq_right hi
      have hpos := hSstep1 i; rw [hb] at hpos; exact hpos
  obtain ⟨δ₂, hδ₂, hSstep2⟩ := exists_pos_pert4 SA2 SB2 hSA2_nonneg hS2_or
  refine ⟨qBase + ε₁ • q1, sBase + δ₁ • s1 + δ₂ • s2, hρ_nonneg, ?_, hσ_nonneg, ?_⟩
  · intro i w h1 h2
    let k : Fin 35 := ⟨i.val * 7 + w.val, by have := i.val_lt; have := w.isLt; omega⟩
    have hik : iOf k = i := by
      dsimp only [iOf, k]; have hw := w.isLt
      have hdiv : (i.val * 7 + w.val) / 7 = i.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]
    have hwk : wOf k = w := by ext; dsimp only [wOf, k]; have := w.isLt; omega
    have hne : wOf k ≠ cM (iOf k) ∧ wOf k ≠ cM (iOf k + 1) := by rw [hik, hwk]; exact ⟨h1, h2⟩
    have hpos := hstep1 k
    dsimp only [A1, B1] at hpos
    rw [ite_eq_left hne, ite_eq_left hne, hik, hwk] at hpos
    rw [det_add_right4, det_smul3]
    exact hpos
  · intro i
    let k : Fin 5 := ⟨i.val, i.val_lt⟩
    have hik : (k.val : ZMod 5) = i := ZMod.natCast_zmod_val i
    have hpos := hSstep2 k
    dsimp only [SA2, SA1, SB1, SB2] at hpos
    rw [hik] at hpos
    simp only [omega]
    rw [det_add_right4, det_add_right4, det_smul3, det_smul3]
    exact hpos

/-- **`depthM40`**: On the type-24 locus, `IsRupert (univ.image x) ∨ 0 ≤ ⟪x 0 - x 6, x 0 - x 4⟫`
from `F, hs, ht, hx3` and `StrictCM_extra`. -/
theorem depthM40 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hEx : StrictCM_extra (frameY x 1 0 2 6)) :
    IsRupert (univ.image x) ∨ 0 ≤ ⟪x 0 - x 6, x 0 - x 4⟫ := by
  have hE := frameE_det_ne_of_fac F
  have H := facts_of_fac F hs ht hx3
  have hPV := pivValid_cM H hEx
  rcases rowOr F (k := 5) (by norm_num) cM cM_inj hPV with h | h
  swap
  · exact Or.inl h
  right
  have hsy : ∀ a b, frameGram x 1 0 2 6 a b = frameGram x 1 0 2 6 b a :=
    frameGram_symm x 1 0 2 6
  rw [pairG_pivC_eq _ hsy] at h
  have hip : ipG (frameGram x 1 0 2 6)
      ((-Minimality.ChordVolume.vol (frameY x 1 0 2 6) 0 1 4 6) •
        (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 6))
      ((-Minimality.ChordVolume.vol (frameY x 1 0 2 6) 0 1 3 4) •
        (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 4)) =
      ((-Minimality.ChordVolume.vol (frameY x 1 0 2 6) 0 1 4 6) *
        (-Minimality.ChordVolume.vol (frameY x 1 0 2 6) 0 1 3 4)) *
        ipG (frameGram x 1 0 2 6) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 6)
          (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 4) := by
    simp only [ipG, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
  have hmid : ⟪x 0 - x 6, x 0 - x 4⟫ =
      ipG (frameGram x 1 0 2 6) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 6)
        (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 4) := by
    rw [inner_frameGram x 1 0 2 6 hE 0 6 0 4]
    simp only [pairG, outerM, ipG, Fin.sum_univ_three]
    rw [hsy 1 0, hsy 2 0, hsy 2 1]; ring
  have hk : 0 < (-Minimality.ChordVolume.vol (frameY x 1 0 2 6) 0 1 4 6) *
      (-Minimality.ChordVolume.vol (frameY x 1 0 2 6) 0 1 3 4) :=
    mul_pos (neg_pos.mpr (vol0146_neg H)) (neg_pos.mpr (vol0134_neg H))
  rw [hip] at h
  rw [hmid]
  by_contra hneg
  push Not at hneg
  nlinarith [mul_pos hk (neg_pos.mpr hneg)]

end Minimality.T24.ResidueRows

#print axioms Minimality.T24.ResidueRows.pivValid_cB
#print axioms Minimality.T24.ResidueRows.depthZ46B
#print axioms Minimality.T24.ResidueRows.pivValid_cA
#print axioms Minimality.T24.ResidueRows.depthZ46A
#print axioms Minimality.T24.ResidueRows.pivValid_cM
#print axioms Minimality.T24.ResidueRows.depthM40
