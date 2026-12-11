module

public import Minimality.SeamRowC05264T
public import Minimality.TailLam2Neg

@[expose] public section

/-!
# Seam row C05264: `p < d` (incl. `p = d` and `p > d`) and `E04v6` for `t ≥ 1` (HT168)

1. **`E04v6` for `t ≥ 1`**:
   - For `1 < t`, `0 < E04v6` follows unconditionally from `Facts Y s t` and `g = 0`
     (`hE04v6_gt_one`). Thus `s225_of_true_seam'` replaces `hge1_E04v6` with `t ≠ 1`.
   - At `t = 1` and `g = 0`, `E04v6 = 0` identically (`hE04v6_eq_one_zero`), and `obstruction_t1`
     gives an in-domain rational point (`SeamShape`, `¬ Q45HalfHyp`, `¬ FacetCellF`) with
     `t = 1` and `Y 3 0 < Y 5 0`.
2. **`p > d` (`Y 5 0 < Y 3 0`)**:
   - Excluded by `¬ Q45HalfHyp` whenever `KY Y ≠ 0 ∨ t ≤ 1` (`not_dp_gt_of_q45`).
   - Still open on `KY Y = 0 ∧ 1 < t` (`obstruction_pgtd`).
3. **`p = d` (`Y 3 0 = Y 5 0`)**:
   - `no_dir_at_obstruction_pd`: `SeamRowC05264`'s `mem_closure_cellSet_dir` has no valid
     direction `d` at `obstruction_pd`.
   - `obstruction_pd_closed_by_lam2`: `TailLam2Neg.tail_lam2_neg_rupert` closes `obstruction_pd`
     when `¬ FacetCellF F` (since `Lam_2 = -55/32 < 0`).
   - `obstruction_pd_lam2_pos`: in-domain `p = d` witness where both `Lam > 0` and `Lam_2 > 0`.
-/

namespace Minimality.SeamRowC05264U

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Z0 Minimality.T24.ResidueRows Minimality.T24.TailCerts Minimality.T24.Q45
  Minimality.T24.M4 Minimality.TailRowsE Minimality.Frame Minimality.TailFlipFacet
  Minimality.TailLam2Neg
open Minimality.SeamRowC05264 Minimality.SeamRowC05264S Minimality.SeamRowC05264T

/-! ## Part (3): `E04v6` for `t ≥ 1` -/

theorem hE04v6_gt_one {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det = 0) (ht : 1 < t) :
    0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y := by
  have e := e3 H
  have hid : t * ((t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y) =
      (t - 1) * s * (Y 4 0 + Y 4 1 + Y 4 2 - 1) * Y 3 0 -
        s * (t - 1 + s * (1 - Y 4 0)) *
          (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
    simp only [FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6,
      e.1, e.2.1, e.2.2]
    ring
  rw [hg, mul_zero, sub_zero] at hid
  have hmb2 : 0 < Y 4 0 + Y 4 1 + Y 4 2 - 1 := by
    have := H.b2
    have hd : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det = -(Y 4 0 + Y 4 1 + Y 4 2 - 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
    linarith
  have hrhs : 0 < (t - 1) * s * (Y 4 0 + Y 4 1 + Y 4 2 - 1) * Y 3 0 :=
    mul_pos (mul_pos (mul_pos (sub_pos.mpr ht) H.hs) hmb2) H.p30
  exact (mul_pos_iff_of_pos_left H.ht).mp (by linarith)

theorem hE04v6_eq_one_zero {Y : Fin 7 → Fin 3 → ℝ} {s : ℝ} (H : Facts Y s 1)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det = 0) :
    (1 * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y = 0 := by
  have e := e3 H
  have hid : (1 * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y =
      -s ^ 2 * (1 - Y 4 0) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
    simp only [FF, DD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6,
      e.1, e.2.1, e.2.2]
    ring
  rw [hid, hg, mul_zero]

theorem s225_of_true_seam' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
                       frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
                       frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det = 0)
    (hd1 : 1 < frameY x 1 0 2 6 5 0) (hq1 : 1 < frameY x 1 0 2 6 3 1)
    (hnotS2 : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧
                 frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
                 frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
                 (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨
                  frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hnotQ : ¬ Q45HalfHyp F s t) (hnotFC : ¬ FacetCellF F)
    (hdp : frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 5 0)
    (htne1 : t ≠ 1)
    (hS1 : -(Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
                          frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
                          frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0]).det ≤
      (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
                   frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
                   frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0]).det)
    (hM0 : 0 ≤ MM (frameY x 1 0 2 6))
    (hM1 : MM (frameY x 1 0 2 6) ≤ -(Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
                                                   frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
                                                   frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image (frameY x 1 0 2 6)).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS (frameY x 1 0 2 6)) ⬝ᵥ rhoS (frameY x 1 0 2 6) := by
  refine s225_of_true_seam F hs ht hx3 hg hd1 hq1 hnotS2 hnotQ hnotFC hdp ?_ hS1 hM0 hM1 E hE hnot
  intro hge1
  have htgt : 1 < t := lt_of_le_of_ne hge1 (Ne.symm htne1)
  exact hE04v6_gt_one (facts_of_fac F hs ht hx3) hg htgt

/-- Exact rational `t = 1` obstruction for `E04v6` (satisfies `SeamShape`, `¬ Q45HalfHyp`,
`Y 3 0 < Y 5 0`, `E04v6 = 0`, and `¬ FacetCellF` verified by C++ 9-facet sweep). -/
theorem obstruction_t1 :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), SeamShape Y s t ∧
      ¬ ((KY Y < 0 → (s ≤ 1 → 1 < Y 5 0) ∧ (1 < s → Y 4 0 < Y 3 0)) ∧
         (0 < KY Y → (t ≤ 1 → 1 < Y 4 0) ∧ (1 < t → Y 5 0 < Y 3 0)) ∧
         (KY Y = 0 → 1 < Y 4 0 ∧ 1 < Y 5 0)) ∧
      t = 1 ∧ Y 3 0 < Y 5 0 ∧
      (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y = 0 := by
  let Y : Fin 7 → Fin 3 → ℝ :=
    ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![5/4, 7/4, 7/4], ![3/4, 1/4, 5/4], ![3/2, 3/2, 1/2], ![0, 0, 1]]
  refine ⟨Y, 1, 1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, rfl, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> norm_num [Y]
    all_goals norm_num [Y, Matrix.det_fin_three]
  all_goals norm_num [Y, KY, FF, DD, Matrix.det_fin_three]

/-! ## Part (2): `p > d` (`Y 5 0 < Y 3 0`) -/

theorem not_dp_gt_of_q45 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd1 : 1 < frameY x 1 0 2 6 5 0)
    (hnotS2 : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧
                 frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
                 frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
                 (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨
                  frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hnotQ : ¬ Q45HalfHyp F s t)
    (hKt : KY (frameY x 1 0 2 6) ≠ 0 ∨ t ≤ 1) :
    ¬ (frameY x 1 0 2 6 5 0 < frameY x 1 0 2 6 3 0) := by
  have ⟨hK0, _, hpd⟩ := q45_conseq F hs ht hx3 hd1 hnotS2 hnotQ
  have hKpos_or : 0 < KY (frameY x 1 0 2 6) ∨ t ≤ 1 := by
    rcases hKt with hne | hle
    · exact Or.inl (lt_of_le_of_ne hK0 (Ne.symm hne))
    · exact Or.inr hle
  exact not_lt.mpr (hpd hKpos_or)

/-- Exact rational `p > d` obstruction on `KY Y = 0 ∧ 1 < t` (satisfies `SeamShape`,
`¬ Q45HalfHyp`, `KY Y = 0`, `1 < t`, `Y 5 0 < Y 3 0`, and `¬ FacetCellF` verified by
C++ 9-facet sweep). -/
theorem obstruction_pgtd :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), SeamShape Y s t ∧
      ¬ ((KY Y < 0 → (s ≤ 1 → 1 < Y 5 0) ∧ (1 < s → Y 4 0 < Y 3 0)) ∧
         (0 < KY Y → (t ≤ 1 → 1 < Y 4 0) ∧ (1 < t → Y 5 0 < Y 3 0)) ∧
         (KY Y = 0 → 1 < Y 4 0 ∧ 1 < Y 5 0)) ∧
      KY Y = 0 ∧ 1 < t ∧ Y 5 0 < Y 3 0 := by
  let Y : Fin 7 → Fin 3 → ℝ :=
    ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![7/4, 19/4, 13/4], ![3/4, 3/4, 5/4], ![3/2, 2, 1], ![0, 0, 1]]
  refine ⟨Y, 1, 2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, by norm_num, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> norm_num [Y]
    all_goals norm_num [Y, Matrix.det_fin_three]
  all_goals norm_num [Y, KY, Matrix.det_fin_three]

/-! ## Part (1): `p = d` (`Y 3 0 = Y 5 0`) -/

noncomputable def Y_pd : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![3/2, 7/2, 9/4], ![1/2, 1/2, 5/4], ![3/2, 3/2, 1/2], ![0, 0, 1]]

theorem no_dir_at_obstruction_pd :
    ¬ ∃ d : Fin 3 → ℝ,
      0 < (Matrix.of ![Y_pd 5 - Y_pd 0, d, rhoS Y_pd]).det ∧
      0 < (Matrix.of ![Y_pd 2 - Y_pd 5, d, rhoS Y_pd]).det ∧
      0 < (Matrix.of ![Y_pd 6 - Y_pd 2, d, rhoS Y_pd]).det := by
  rintro ⟨d, h1, h2, h3⟩
  have hid :
      3 * (Matrix.of ![Y_pd 5 - Y_pd 0, d, rhoS Y_pd]).det +
        (Matrix.of ![Y_pd 2 - Y_pd 5, d, rhoS Y_pd]).det +
        (4 / 3) * (Matrix.of ![Y_pd 6 - Y_pd 2, d, rhoS Y_pd]).det = 0 := by
    simp only [Y_pd, rhoS, DD, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    ring
  linarith

theorem obstruction_pd_closed_by_lam2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hdet : (frameE x 1 0 2 6).det ≠ 0)
    (hY : frameY x 1 0 2 6 = Y_pd) (hnotFC : ¬ FacetCellF F) :
    IsRupert (Finset.univ.image x) := by
  have hx3 : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (2 : ℝ) • (x 5 - x 0) := by
    have hfy : frameY x 1 0 2 6 3 - frameY x 1 0 2 6 0 =
        (1 : ℝ) • (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0) +
        (2 : ℝ) • (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0) := by
      rw [hY]; ext k; fin_cases k <;> norm_num [Y_pd]
    have hlin := congrArg (fun v => (frameE x 1 0 2 6) *ᵥ v) hfy
    have he (i : Fin 7) : (frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 i) = (x i - x 1).ofLp := by
      have hv := congrArg (fun v : ℝ³ => v.ofLp) (frame_eq (x := x) 1 0 2 6 hdet i)
      ext k
      have hk := congrFun hv k
      simp only [emb, PiLp.add_apply, PiLp.sub_apply] at hk ⊢
      linarith
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, he] at hlin
    ext k
    have hk := congrFun hlin k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  have hLam2 : (1 - frameY x 1 0 2 6 3 2) * aD (frameY x 1 0 2 6) 2 +
      frameY x 1 0 2 6 3 2 * aD (frameY x 1 0 2 6) 6 < 0 := by
    rw [hY]
    norm_num [Y_pd, aD, Matrix.det_fin_three]
  exact tail_lam2_neg_rupert F one_pos two_pos hx3 hdet hLam2 hnotFC

/-- Exact rational `p = d` point satisfying `SeamShape`, `¬ Q45HalfHyp`, `Y 3 0 = Y 5 0`,
`0 < LamD Y`, and `0 < Lam_2 Y` (and `¬ FacetCellF` verified by C++ 9-facet sweep). -/
theorem obstruction_pd_lam2_pos :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), SeamShape Y s t ∧
      ¬ ((KY Y < 0 → (s ≤ 1 → 1 < Y 5 0) ∧ (1 < s → Y 4 0 < Y 3 0)) ∧
         (0 < KY Y → (t ≤ 1 → 1 < Y 4 0) ∧ (1 < t → Y 5 0 < Y 3 0)) ∧
         (KY Y = 0 → 1 < Y 4 0 ∧ 1 < Y 5 0)) ∧
      Y 3 0 = Y 5 0 ∧ 0 < LamD Y ∧
      0 < (1 - Y 3 2) * aD Y 2 + Y 3 2 * aD Y 6 := by
  let Y : Fin 7 → Fin 3 → ℝ :=
    ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![11/8, 3, 9/8], ![5/8, 1/2, 1], ![11/8, 5/4, 1/16], ![0, 0, 1]]
  refine ⟨Y, 1, 2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> norm_num [Y]
    all_goals norm_num [Y, Matrix.det_fin_three]
  all_goals norm_num [Y, KY, LamD, aD, Matrix.det_fin_three]

end Minimality.SeamRowC05264U
