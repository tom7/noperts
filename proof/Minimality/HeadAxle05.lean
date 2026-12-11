module

public import Minimality.AxleRim
public import Minimality.ResidueRows7

@[expose] public section

set_option autoImplicit false

/-!
# HT140: Head Instance of the Axle-Rim Theorem (Edge 05)

For `x : Fin 7 → ℝ³`, `F : S0xFac 9 T24.SAT.s0x_S24 x`, `hs : 0 < s`, `hs1 : s < 1`, `ht : 0 < t`,
`hst : 1 < s + t`, and `hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)`:
* `isRupert_head_axle05_raw` applies `isRupert_of_edgeView_axleRim` with `u = x 5 - x 0`,
  `p = ![x 5, x 2, x 6, x 4]`, `h = 1` (`w = x 0`), `V = univ.image x`, `M = {x 3}`, taking
  `hcyc`, `hrest1` (for `x 1`), `hpp`, and the three depth gaps `z5 < z2`, `z6 < z5`, `z4 < z5`.
* `isRupert_head_axle05` discharges all of `hcyc`, `hrest1`, and `hpp` from `F`, `Facts`, and the
  four frame literals on `Y = frameY x 1 0 2 6`:
  - `h13 : 0 < (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, Y 5 - Y 0]).det` (gives `hcyc 1 3` and `hcyc 2 1`),
  - `ha5 : 1 < Y 5 0` (gives `hrest` for `x 1` on edge `[x 2, x 6]`),
  - `hx1_2 : 0 < (Matrix.of ![Y 4 - Y 6, Y 1 - Y 6, Y 5 - Y 0]).det` (gives `hrest` for `x 1` on `[x 6, x 4]`),
  - `hpp3 : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 5, Y 5 - Y 0]).det < 0` (gives `ParPairAt` at `j = 3`).
  (Both signs of `(frameE x 1 0 2 6).det` are handled via `Frame.isRupert_neg`.)
-/

namespace Minimality.HeadAxle05

open scoped RealInnerProductSpace
open Finset Minimality Minimality.AxleRim Minimality.H21 Minimality.RimCell Minimality.Frame
  Minimality.CoverOB1 Minimality.CoverOB1.K836Cell Minimality.T24.SAT Minimality.T24.TailCerts
  Minimality.T24.ResidueRows

/-- The head rim `![x 5, x 2, x 6, x 4] : ZMod 4 → ℝ³`. -/
def rim05 (x : Fin 7 → ℝ³) : ZMod 4 → ℝ³ := ![x 5, x 2, x 6, x 4]

private lemma zmod4_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Raw head axle-rim theorem at edge `05`, taking `hcyc`, `hrest1`, `hpp`, and the three depth
gaps directly. -/
theorem isRupert_head_axle05_raw {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (hs1 : s < 1) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 →
      0 < det3 (rim05 x (i + 1) - rim05 x i) (rim05 x j - rim05 x i) (x 5 - x 0))
    (hrest1 : ∀ i : ZMod 4,
      0 < det3 (rim05 x (i + 1) - rim05 x i) (x 1 - rim05 x i) (x 5 - x 0))
    (hpp : ParPairAt (rim05 x) (x 5 - x 0) 1 0)
    (hz2 : ⟪x 5, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫)
    (hz6 : ⟪x 6, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (hz4 : ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) :
    IsRupert (univ.image x) := by
  let p : ZMod 4 → ℝ³ := rim05 x
  let u : ℝ³ := x 5 - x 0
  have hinj := EdgeViewLink.inj_of_fac24 F
  have hu : u ≠ 0 := by
    intro h0
    apply hinj.ne (by decide : (5 : Fin 7) ≠ 0)
    exact sub_eq_zero.mp h0
  have hwV : p 0 - (1 : ℝ) • u ∈ (univ.image x) := by
    have hp0 : p 0 - (1 : ℝ) • u = x 0 := by dsimp [p, u, rim05]; simp
    rw [hp0]
    exact mem_image_of_mem x (mem_univ 0)
  have hpV : ∀ i : ZMod 4, p i ∈ (univ.image x) := by
    intro i; fin_cases i <;> exact mem_image_of_mem x (mem_univ _)
  have hrest : ∀ v ∈ (univ.image x), v ∉ ({x 3} : Finset ℝ³) → v ≠ p 0 - (1 : ℝ) • u →
      (∀ j : ZMod 4, v ≠ p j) → ∀ i : ZMod 4, 0 < det3 (p (i + 1) - p i) (v - p i) u := by
    intro v hv hv3 hvw hvp i
    rcases mem_image.mp hv with ⟨k, -, rfl⟩
    have hp0 : p 0 - (1 : ℝ) • u = x 0 := by dsimp [p, u, rim05]; simp
    rw [hp0] at hvw
    fin_cases k
    · exact absurd rfl hvw
    · exact hrest1 i
    · exact absurd rfl (hvp 1)
    · exact absurd (mem_singleton.mpr rfl) hv3
    · exact absurd rfl (hvp 3)
    · exact absurd rfl (hvp 0)
    · exact absurd rfl (hvp 2)
  have hM : ∀ m ∈ ({x 3} : Finset ℝ³), ∃ s' δ : ℝ,
      0 < s' ∧ s' < 1 ∧ 0 < δ ∧ m = p 3 + s' • (p 0 - p 3) + δ • u := by
    intro m hm
    rw [mem_singleton] at hm
    subst hm
    refine ⟨1 - s, s + t - 1, sub_pos.mpr hs1, sub_lt_self 1 hs, sub_pos.mpr hst, ?_⟩
    dsimp [p, u, rim05]
    have hsub : x 3 - x 0 = (x 4 + (1 - s) • (x 5 - x 4) + (s + t - 1) • (x 5 - x 0)) - x 0 := by
      rw [hx3]; module
    exact sub_left_inj.mp hsub
  exact isRupert_of_edgeView_axleRim (univ.image x) {x 3} u hu p 1 one_pos hwV hpV
    hcyc hrest hM hpp hz2 hz6 hz4

private lemma axle05_of_framePos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hEpos : 0 < (frameE x 1 0 2 6).det)
    {s t : ℝ} (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h13 : 0 < (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det)
    (ha5 : 1 < frameY x 1 0 2 6 5 0)
    (hx1_2 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det)
    (hpp3 : (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det < 0)
    (hz2 : ⟪x 5, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫)
    (hz6 : ⟪x 6, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (hz4 : ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) :
    IsRupert (univ.image x) := by
  have hE := hEpos.ne'
  have H := facts_of_fac F hs ht hx3
  have hdet_eq : ∀ a b c d e f : Fin 7,
      det3 (x a - x b) (x c - x d) (x e - x f) =
        (frameE x 1 0 2 6).det *
          (Matrix.of ![frameY x 1 0 2 6 a - frameY x 1 0 2 6 b,
            frameY x 1 0 2 6 c - frameY x 1 0 2 6 d,
            frameY x 1 0 2 6 e - frameY x 1 0 2 6 f]).det :=
    fun a b c d e f => det3_of hE (frameY x 1 0 2 6) (fun _ => rfl) a b c d e f
  generalize hY : frameY x 1 0 2 6 = Y at H h13 ha5 hx1_2 hpp3 hdet_eq
  have h02 : 0 < (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, Y 5 - Y 0]).det =
        -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]
      ring
    rw [heq]; exact neg_pos.mpr H.c6
  have h03 : 0 < (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, Y 5 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]
      ring
    rw [heq]; exact H.a2
  have h10 : 0 < (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, Y 5 - Y 0]).det =
        -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]
      ring
    rw [heq]; exact neg_pos.mpr H.c6
  have h20 : 0 < (Matrix.of ![Y 4 - Y 6, Y 5 - Y 6, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 4 - Y 6, Y 5 - Y 6, Y 5 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]
      ring
    rw [heq]; exact H.a6
  have h21 : 0 < (Matrix.of ![Y 4 - Y 6, Y 2 - Y 6, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 4 - Y 6, Y 2 - Y 6, Y 5 - Y 0]).det =
        (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, Y 5 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]
      ring
    rw [heq]; exact h13
  have h31 : 0 < (Matrix.of ![Y 5 - Y 4, Y 2 - Y 4, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 5 - Y 4, Y 2 - Y 4, Y 5 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]
      ring
    rw [heq]; exact H.a2
  have h32 : 0 < (Matrix.of ![Y 5 - Y 4, Y 6 - Y 4, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 5 - Y 4, Y 6 - Y 4, Y 5 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]
      ring
    rw [heq]; exact H.a6
  have hcyc : ∀ i j, j ≠ i → j ≠ i + 1 →
      0 < det3 (rim05 x (i + 1) - rim05 x i) (rim05 x j - rim05 x i) (x 5 - x 0) := by
    intro i j hji hji1
    have h401 : (0 + 1 : ZMod 4) = 1 := by decide
    have h411 : (1 + 1 : ZMod 4) = 2 := by decide
    have h421 : (2 + 1 : ZMod 4) = 3 := by decide
    have h431 : (3 + 1 : ZMod 4) = 0 := by decide
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
      rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      (try exact absurd rfl hji) <;> (try exact absurd (by decide) hji1)
    · rw [h401]; dsimp [rim05]; rw [hdet_eq 2 5 6 5 5 0]; exact mul_pos hEpos h02
    · rw [h401]; dsimp [rim05]; rw [hdet_eq 2 5 4 5 5 0]; exact mul_pos hEpos h03
    · rw [h411]; dsimp [rim05]; rw [hdet_eq 6 2 5 2 5 0]; exact mul_pos hEpos h10
    · rw [h411]; dsimp [rim05]; rw [hdet_eq 6 2 4 2 5 0]; exact mul_pos hEpos h13
    · rw [h421]; dsimp [rim05]; rw [hdet_eq 4 6 5 6 5 0]; exact mul_pos hEpos h20
    · rw [h421]; dsimp [rim05]; rw [hdet_eq 4 6 2 6 5 0]; exact mul_pos hEpos h21
    · rw [h431]; dsimp [rim05]; rw [hdet_eq 5 4 2 4 5 0]; exact mul_pos hEpos h31
    · rw [h431]; dsimp [rim05]; rw [hdet_eq 5 4 6 4 5 0]; exact mul_pos hEpos h32
  have hx1_0 : 0 < (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, Y 5 - Y 0]).det =
        -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]
      ring
    rw [heq]; exact neg_pos.mpr H.c1
  have hx1_1 : 0 < (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, Y 5 - Y 0]).det = Y 5 0 - 1 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
      simp
    rw [heq]; exact sub_pos.mpr ha5
  have hx1_3 : 0 < (Matrix.of ![Y 5 - Y 4, Y 1 - Y 4, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 5 - Y 4, Y 1 - Y 4, Y 5 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]
      ring
    rw [heq]; exact H.a1
  have hrest1 : ∀ i : ZMod 4,
      0 < det3 (rim05 x (i + 1) - rim05 x i) (x 1 - rim05 x i) (x 5 - x 0) := by
    intro i
    have h401 : (0 + 1 : ZMod 4) = 1 := by decide
    have h411 : (1 + 1 : ZMod 4) = 2 := by decide
    have h421 : (2 + 1 : ZMod 4) = 3 := by decide
    have h431 : (3 + 1 : ZMod 4) = 0 := by decide
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · rw [h401]; dsimp [rim05]; rw [hdet_eq]; exact mul_pos hEpos hx1_0
    · rw [h411]; dsimp [rim05]; rw [hdet_eq]; exact mul_pos hEpos hx1_1
    · rw [h421]; dsimp [rim05]; rw [hdet_eq]; exact mul_pos hEpos hx1_2
    · rw [h431]; dsimp [rim05]; rw [hdet_eq]; exact mul_pos hEpos hx1_3
  have hpp : ParPairAt (rim05 x) (x 5 - x 0) 1 0 := by
    intro j hj0
    have h411 : (1 + 1 : ZMod 4) = 2 := by decide
    rw [h411]
    dsimp [rim05]
    have hpos : 0 < det3 (x 6 - x 2) (x 5 - x 2) (x 5 - x 0) := by
      rw [hdet_eq]; exact mul_pos hEpos h10
    rcases zmod4_cases j with rfl | rfl | rfl | rfl
    · exact absurd rfl hj0
    · dsimp [rim05]
      have hneg : det3 (x 6 - x 2) (x 2 - x 5) (x 5 - x 0) < 0 := by
        have hYneg : (Matrix.of ![Y 6 - Y 2, Y 2 - Y 5, Y 5 - Y 0]).det < 0 := by
          have heq : (Matrix.of ![Y 6 - Y 2, Y 2 - Y 5, Y 5 - Y 0]).det =
              (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
            ring
          rw [heq]; exact H.c6
        rw [hdet_eq]; exact mul_neg_of_pos_of_neg hEpos hYneg
      exact mul_neg_of_neg_of_pos hneg hpos
    · dsimp [rim05]
      have hneg : det3 (x 6 - x 2) (x 6 - x 5) (x 5 - x 0) < 0 := by
        have hYneg : (Matrix.of ![Y 6 - Y 2, Y 6 - Y 5, Y 5 - Y 0]).det < 0 := by
          have heq : (Matrix.of ![Y 6 - Y 2, Y 6 - Y 5, Y 5 - Y 0]).det =
              (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
            ring
          rw [heq]; exact H.c6
        rw [hdet_eq]; exact mul_neg_of_pos_of_neg hEpos hYneg
      exact mul_neg_of_neg_of_pos hneg hpos
    · dsimp [rim05]
      have hneg : det3 (x 6 - x 2) (x 4 - x 5) (x 5 - x 0) < 0 := by
        rw [hdet_eq]; exact mul_neg_of_pos_of_neg hEpos hpp3
      exact mul_neg_of_neg_of_pos hneg hpos
  exact isRupert_head_axle05_raw F hs hs1 hst hx3 hcyc hrest1 hpp hz2 hz6 hz4

/-- **Head axle-rim theorem at edge `05`**: discharges `hcyc`, `hrest` (for `x 1`), and `hpp`
from `F`, `Facts`, and four frame literals on `Y = frameY x 1 0 2 6` (`h13`, `ha5`, `hx1_2`,
`hpp3`), leaving only `hs`, `hs1`, `ht`, `hst`, `hx3`, and the three depth gaps `hz2`, `hz6`,
`hz4`. -/
theorem isRupert_head_axle05 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h13 : 0 < (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det)
    (ha5 : 1 < frameY x 1 0 2 6 5 0)
    (hx1_2 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det)
    (hpp3 : (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det < 0)
    (hz2 : ⟪x 5, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫)
    (hz6 : ⟪x 6, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (hz4 : ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) :
    IsRupert (univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  rcases lt_or_gt_of_ne hE with hEneg | hEpos
  · refine isRupert_neg _ ?_
    let x' : Fin 7 → ℝ³ := fun i => -x i
    have himg : (univ.image x).image Neg.neg = univ.image x' := by
      ext v; simp [x']
    rw [himg]
    let F' : S0xFac 9 s0x_S24 x' :=
      { f := fun t y => F.f t (-y)
        N := fun t => -F.N t
        hN := fun t y z => by
          rw [F.hN t (-y) (-z)]
          have : -y - -z = -(y - z) := by abel
          rw [this, inner_neg_right, ← inner_neg_left]
        zero := fun t i hi => by dsimp [x']; rw [neg_neg]; exact F.zero t i hi
        neg := fun t i hi => by dsimp [x']; rw [neg_neg]; exact F.neg t i hi }
    have hE' : frameE x' 1 0 2 6 = -frameE x 1 0 2 6 := by
      ext i c; simp [frameE, x']; ring
    have hE'pos : 0 < (frameE x' 1 0 2 6).det := by
      rw [hE', Matrix.det_neg, Fintype.card_fin]
      linarith
    have hY' : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := by
      ext i j
      dsimp [frameY]
      have hinv : (-frameE x 1 0 2 6)⁻¹ = -(frameE x 1 0 2 6)⁻¹ :=
        Matrix.inv_eq_left_inv (by
          rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
          exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE))
      have hx_eq : (x' i).ofLp - (x' 1).ofLp = -((x i).ofLp - (x 1).ofLp) := by
        ext k; simp [x']; ring
      simp only [hE', hinv, WithLp.ofLp_sub, hx_eq, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
    have hx3' : x' 3 - x' 0 = s • (x' 4 - x' 0) + t • (x' 5 - x' 0) := by
      dsimp [x']
      have h3 : -x 3 - -x 0 = -(x 3 - x 0) := by abel
      have h4 : -x 4 - -x 0 = -(x 4 - x 0) := by abel
      have h5 : -x 5 - -x 0 = -(x 5 - x 0) := by abel
      rw [h3, h4, h5, hx3]; module
    have h50 : x' 5 - x' 0 = -(x 5 - x 0) := by dsimp [x']; abel
    refine axle05_of_framePos F' hE'pos hs hs1 ht hst hx3'
      (by simpa [hY'] using h13) (by simpa [hY'] using ha5)
      (by simpa [hY'] using hx1_2) (by simpa [hY'] using hpp3) ?_ ?_ ?_
    · rw [h50]; dsimp [x']; rw [inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, neg_neg]; exact hz2
    · rw [h50]; dsimp [x']; rw [inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, neg_neg]; exact hz6
    · rw [h50]; dsimp [x']; rw [inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, neg_neg]; exact hz4
  · exact axle05_of_framePos F hEpos hs hs1 ht hst hx3 h13 ha5 hx1_2 hpp3 hz2 hz6 hz4

end Minimality.HeadAxle05

#print axioms Minimality.HeadAxle05.isRupert_head_axle05_raw
#print axioms Minimality.HeadAxle05.isRupert_head_axle05
