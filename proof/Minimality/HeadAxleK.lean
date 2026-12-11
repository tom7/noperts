module

public import Minimality.AxleRimK
public import Minimality.ResidueRows7

@[expose] public section

set_option autoImplicit false

/-!
# HT141 Part C: Two Type-24 Head Instances (`HeadAxleK.lean`)

1. **`isRupert_head_axle05_5`** (`(C1)`): `u = x 5 - x 0`, 5-gon rim `![x 5, x 2, x 1, x 6, x 4]`,
   `w = x 0` inserted before `x 5`, `M = {x 3}`, pair `(1, 0)` (edge `[x 2, x 1]`, corner `x 5`).
   `hrest` is vacuous (all 7 vertices lie in `rim ∪ {x 0, x 3}`); `9 / 15` `hcyc` entries and `2 / 4`
   `hpp` entries hold from `Facts` alone; the remaining ones reduce to `Y 5 0 < 1` (`a5 < 1`) plus
   6 `Y`-determinant literals.
2. **`isRupert_head_axle40_after`** (`(C2)`): `u = x 4 - x 0`, 4-gon rim `![x 4, x 5, x 2, x 6]`,
   `w = x 0` inserted **after** `x 4` (`isRupert_of_edgeView_axleRim_k_after`), `M = {x 3}` over
   `[x 4, x 5]` (`x 3 = x 4 + t • (x 5 - x 4) + (s + t - 1) • (x 4 - x 0)`), pair `(2, 0)` (edge
   `[x 2, x 6]`, corner `x 4`). `6 / 8` `hcyc` entries, `2 / 4` `hrest1` entries, and `2 / 3` `hpp`
   entries hold from `Facts` alone; the remaining ones reduce to `1 < Y 4 0` (`a4 > 1`) plus 3
   `Y`-determinant literals.
-/

namespace Minimality.HeadAxleK

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.AxleRimK Minimality.H21 Minimality.RimCell Minimality.Frame
  Minimality.CoverOB1 Minimality.CoverOB1.K836Cell Minimality.T24.SAT Minimality.T24.TailCerts
  Minimality.T24.ResidueRows

/-- The 5-gon head rim `![x 5, x 2, x 1, x 6, x 4] : ZMod 5 → ℝ³`. -/
def rim05_5 (x : Fin 7 → ℝ³) : ZMod 5 → ℝ³ := ![x 5, x 2, x 1, x 6, x 4]

/-- The 4-gon head rim `![x 4, x 5, x 2, x 6] : ZMod 4 → ℝ³`. -/
def rim40 (x : Fin 7 → ℝ³) : ZMod 4 → ℝ³ := ![x 4, x 5, x 2, x 6]

private lemma zmod5_cases (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private lemma zmod4_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private def neg_fac (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) :
    S0xFac 9 s0x_S24 (fun i => -x i) :=
  { f := fun t y => F.f t (-y)
    N := fun t => -F.N t
    hN := fun t y z => by
      rw [F.hN t (-y) (-z)]
      have : -y - -z = -(y - z) := by abel
      rw [this, inner_neg_right, ← inner_neg_left]
    zero := fun t i hi => by rw [neg_neg]; exact F.zero t i hi
    neg := fun t i hi => by rw [neg_neg]; exact F.neg t i hi }

private lemma frameE_neg_det {x : Fin 7 → ℝ³} (hEpos : (frameE x 1 0 2 6).det < 0) :
    0 < (frameE (fun i => -x i) 1 0 2 6).det := by
  have hE' : frameE (fun i => -x i) 1 0 2 6 = -frameE x 1 0 2 6 := by
    ext i c; simp [frameE]; ring
  rw [hE', Matrix.det_neg, Fintype.card_fin]
  linarith

private lemma frameY_neg_eq {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    frameY (fun i => -x i) 1 0 2 6 = frameY x 1 0 2 6 := by
  have hE' : frameE (fun i => -x i) 1 0 2 6 = -frameE x 1 0 2 6 := by
    ext i c; simp [frameE]; ring
  have hinv : (-frameE x 1 0 2 6)⁻¹ = -(frameE x 1 0 2 6)⁻¹ :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE))
  ext i j
  dsimp [frameY]
  have hx_eq : -(x i).ofLp - -(x 1).ofLp = -((x i).ofLp - (x 1).ofLp) := by abel
  rw [hE', hinv, hx_eq, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]

/-! ### Instance (C1): `u = x 5 - x 0`, rim `5 2 1 6 4`, pair `(1, 0)` -/

private lemma c1_of_framePos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hEpos : 0 < (frameE x 1 0 2 6).det)
    {s t : ℝ} (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ha5_lt : frameY x 1 0 2 6 5 0 < 1)
    (h14 : 0 < (Matrix.of ![frameY x 1 0 2 6 1 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det)
    (h24 : 0 < (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 1,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 1,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det)
    (h31 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det)
    (h32 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det)
    (hpp3 : (Matrix.of ![frameY x 1 0 2 6 1 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det < 0)
    (hpp4 : (Matrix.of ![frameY x 1 0 2 6 1 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det < 0)
    (hz2 : ⟪x 5, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫)
    (hz1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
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
  generalize hY : frameY x 1 0 2 6 = Y at H ha5_lt h14 h24 h31 h32 hpp3 hpp4 hdet_eq
  have hinj := EdgeViewLink.inj_of_fac24 F
  let u : ℝ³ := x 5 - x 0
  let p : ZMod 5 → ℝ³ := rim05_5 x
  have hu : u ≠ 0 := fun h0 => hinj.ne (by decide : (5 : Fin 7) ≠ 0) (sub_eq_zero.mp h0)
  have hwV : p 0 - (1 : ℝ) • u ∈ (univ.image x) := by
    have heq : p 0 - (1 : ℝ) • u = x 0 := by dsimp [p, u, rim05_5]; simp
    rw [heq]; exact mem_image_of_mem x (mem_univ 0)
  have hpV : ∀ i : ZMod 5, p i ∈ (univ.image x) := by
    intro i; rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      exact mem_image_of_mem x (mem_univ _)
  have h02 : 0 < (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, Y 5 - Y 0]).det =
        -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact neg_pos.mpr H.c1
  have h03 : 0 < (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, Y 5 - Y 0]).det =
        -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact neg_pos.mpr H.c6
  have h04 : 0 < (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, Y 5 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact H.a2
  have h10 : 0 < (Matrix.of ![Y 1 - Y 2, Y 5 - Y 2, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 1 - Y 2, Y 5 - Y 2, Y 5 - Y 0]).det =
        -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact neg_pos.mpr H.c1
  have h13 : 0 < (Matrix.of ![Y 1 - Y 2, Y 6 - Y 2, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 1 - Y 2, Y 6 - Y 2, Y 5 - Y 0]).det = 1 - Y 5 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
      ring
    rw [heq]; exact sub_pos.mpr ha5_lt
  have h20 : 0 < (Matrix.of ![Y 6 - Y 1, Y 5 - Y 1, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 6 - Y 1, Y 5 - Y 1, Y 5 - Y 0]).det = Y 5 1 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]
      simp; ring
    rw [heq]; exact H.p51
  have h21 : 0 < (Matrix.of ![Y 6 - Y 1, Y 2 - Y 1, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 6 - Y 1, Y 2 - Y 1, Y 5 - Y 0]).det = 1 - Y 5 0 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
      ring
    rw [heq]; exact sub_pos.mpr ha5_lt
  have h30 : 0 < (Matrix.of ![Y 4 - Y 6, Y 5 - Y 6, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 4 - Y 6, Y 5 - Y 6, Y 5 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact H.a6
  have h41 : 0 < (Matrix.of ![Y 5 - Y 4, Y 2 - Y 4, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 5 - Y 4, Y 2 - Y 4, Y 5 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact H.a2
  have h42 : 0 < (Matrix.of ![Y 5 - Y 4, Y 1 - Y 4, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 5 - Y 4, Y 1 - Y 4, Y 5 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact H.a1
  have h43 : 0 < (Matrix.of ![Y 5 - Y 4, Y 6 - Y 4, Y 5 - Y 0]).det := by
    have heq : (Matrix.of ![Y 5 - Y 4, Y 6 - Y 4, Y 5 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact H.a6
  have hcyc : ∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 →
      0 < det3 (p (i + 1) - p i) (p j - p i) u := by
    intro i j hji hji1
    have h501 : (0 + 1 : ZMod 5) = 1 := by decide
    have h511 : (1 + 1 : ZMod 5) = 2 := by decide
    have h521 : (2 + 1 : ZMod 5) = 3 := by decide
    have h531 : (3 + 1 : ZMod 5) = 4 := by decide
    have h541 : (4 + 1 : ZMod 5) = 0 := by decide
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      (try exact absurd rfl hji) <;> (try exact absurd (by decide) hji1)
    · rw [h501]; dsimp [p, u, rim05_5]; rw [hdet_eq 2 5 1 5 5 0]; exact mul_pos hEpos h02
    · rw [h501]; dsimp [p, u, rim05_5]; rw [hdet_eq 2 5 6 5 5 0]; exact mul_pos hEpos h03
    · rw [h501]; dsimp [p, u, rim05_5]; rw [hdet_eq 2 5 4 5 5 0]; exact mul_pos hEpos h04
    · rw [h511]; dsimp [p, u, rim05_5]; rw [hdet_eq 1 2 5 2 5 0]; exact mul_pos hEpos h10
    · rw [h511]; dsimp [p, u, rim05_5]; rw [hdet_eq 1 2 6 2 5 0]; exact mul_pos hEpos h13
    · rw [h511]; dsimp [p, u, rim05_5]; rw [hdet_eq 1 2 4 2 5 0]; exact mul_pos hEpos h14
    · rw [h521]; dsimp [p, u, rim05_5]; rw [hdet_eq 6 1 5 1 5 0]; exact mul_pos hEpos h20
    · rw [h521]; dsimp [p, u, rim05_5]; rw [hdet_eq 6 1 2 1 5 0]; exact mul_pos hEpos h21
    · rw [h521]; dsimp [p, u, rim05_5]; rw [hdet_eq 6 1 4 1 5 0]; exact mul_pos hEpos h24
    · rw [h531]; dsimp [p, u, rim05_5]; rw [hdet_eq 4 6 5 6 5 0]; exact mul_pos hEpos h30
    · rw [h531]; dsimp [p, u, rim05_5]; rw [hdet_eq 4 6 2 6 5 0]; exact mul_pos hEpos h31
    · rw [h531]; dsimp [p, u, rim05_5]; rw [hdet_eq 4 6 1 6 5 0]; exact mul_pos hEpos h32
    · rw [h541]; dsimp [p, u, rim05_5]; rw [hdet_eq 5 4 2 4 5 0]; exact mul_pos hEpos h41
    · rw [h541]; dsimp [p, u, rim05_5]; rw [hdet_eq 5 4 1 4 5 0]; exact mul_pos hEpos h42
    · rw [h541]; dsimp [p, u, rim05_5]; rw [hdet_eq 5 4 6 4 5 0]; exact mul_pos hEpos h43
  have hrest : ∀ v ∈ (univ.image x), v ∉ ({x 3} : Finset ℝ³) → v ≠ p 0 - (1 : ℝ) • u →
      (∀ j : ZMod 5, v ≠ p j) → ∀ i : ZMod 5, 0 < det3 (p (i + 1) - p i) (v - p i) u := by
    intro v hv hv3 hvw hvp i
    rcases mem_image.mp hv with ⟨k, -, rfl⟩
    have hp0 : p 0 - (1 : ℝ) • u = x 0 := by dsimp [p, u, rim05_5]; simp
    rw [hp0] at hvw
    fin_cases k
    · exact absurd rfl hvw
    · exact absurd rfl (hvp 2)
    · exact absurd rfl (hvp 1)
    · exact absurd (mem_singleton.mpr rfl) hv3
    · exact absurd rfl (hvp 4)
    · exact absurd rfl (hvp 0)
    · exact absurd rfl (hvp 3)
  have hM : ∀ m ∈ ({x 3} : Finset ℝ³), ∃ s' δ : ℝ,
      0 < s' ∧ s' < 1 ∧ 0 < δ ∧ m = p (-1) + s' • (p 0 - p (-1)) + δ • u := by
    intro m hm
    rw [mem_singleton] at hm; subst hm
    refine ⟨1 - s, s + t - 1, sub_pos.mpr hs1, sub_lt_self 1 hs, sub_pos.mpr hst, ?_⟩
    have h4 : (-1 : ZMod 5) = 4 := by decide
    rw [h4]; dsimp [p, u, rim05_5]
    have hsub : x 3 - x 0 = (x 4 + (1 - s) • (x 5 - x 4) + (s + t - 1) • (x 5 - x 0)) - x 0 := by
      rw [hx3]; module
    exact sub_left_inj.mp hsub
  have hpp : ParPairAt p u 1 0 := by
    intro j hj0
    have h511 : (1 + 1 : ZMod 5) = 2 := by decide
    rw [h511]; dsimp [p, u, rim05_5]
    have hpos : 0 < det3 (x 1 - x 2) (x 5 - x 2) (x 5 - x 0) := by
      rw [hdet_eq 1 2 5 2 5 0]; exact mul_pos hEpos h10
    rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hj0
    · have hneg : det3 (x 1 - x 2) (x 2 - x 5) (x 5 - x 0) < 0 := by
        have hYneg : (Matrix.of ![Y 1 - Y 2, Y 2 - Y 5, Y 5 - Y 0]).det < 0 := by
          have heq : (Matrix.of ![Y 1 - Y 2, Y 2 - Y 5, Y 5 - Y 0]).det =
              (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [heq]; exact H.c1
        rw [hdet_eq 1 2 2 5 5 0]; exact mul_neg_of_pos_of_neg hEpos hYneg
      exact mul_neg_of_neg_of_pos hneg hpos
    · have hneg : det3 (x 1 - x 2) (x 1 - x 5) (x 5 - x 0) < 0 := by
        have hYneg : (Matrix.of ![Y 1 - Y 2, Y 1 - Y 5, Y 5 - Y 0]).det < 0 := by
          have heq : (Matrix.of ![Y 1 - Y 2, Y 1 - Y 5, Y 5 - Y 0]).det =
              (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [heq]; exact H.c1
        rw [hdet_eq 1 2 1 5 5 0]; exact mul_neg_of_pos_of_neg hEpos hYneg
      exact mul_neg_of_neg_of_pos hneg hpos
    · have hneg : det3 (x 1 - x 2) (x 6 - x 5) (x 5 - x 0) < 0 := by
        rw [hdet_eq 1 2 6 5 5 0]; exact mul_neg_of_pos_of_neg hEpos hpp3
      exact mul_neg_of_neg_of_pos hneg hpos
    · have hneg : det3 (x 1 - x 2) (x 4 - x 5) (x 5 - x 0) < 0 := by
        rw [hdet_eq 1 2 4 5 5 0]; exact mul_neg_of_pos_of_neg hEpos hpp4
      exact mul_neg_of_neg_of_pos hneg hpos
  refine isRupert_of_edgeView_axleRim_k (univ.image x) {x 3} u hu (by omega : 3 ≤ 5)
    p 1 one_pos hwV hpV hcyc hrest hM 1 (by decide) (by decide) hpp ?_ ?_
  · intro s' hs'1 hs'2
    have hval : (1 : ZMod 5).val = 1 := by decide
    rw [hval] at hs'2
    have hs' : s' = 1 := by omega
    subst hs'; simpa [p, u, rim05_5] using hz2
  · intro s' hs'1 hs'2
    have hval : (1 : ZMod 5).val = 1 := by decide
    rw [hval] at hs'1
    interval_cases s'
    · simpa [p, u, rim05_5] using hz1
    · simpa [p, u, rim05_5] using hz6
    · simpa [p, u, rim05_5] using hz4

set_option maxHeartbeats 400000 in
/-- **Instance (C1)**: `u = x 5 - x 0`, 5-gon rim `![x 5, x 2, x 1, x 6, x 4]`, `w = x 0` before
`x 5`, `M = {x 3}`, pair `(1, 0)`. Discharges `hrest` vacuously, `9 / 15` `hcyc` entries and `2 / 4`
`hpp` entries from `Facts`, leaving `ha5_lt` (`Y 5 0 < 1`) and 6 `Y`-determinant literals. -/
theorem isRupert_head_axle05_5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ha5_lt : frameY x 1 0 2 6 5 0 < 1)
    (h14 : 0 < (Matrix.of ![frameY x 1 0 2 6 1 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det)
    (h24 : 0 < (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 1,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 1,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det)
    (h31 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det)
    (h32 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det)
    (hpp3 : (Matrix.of ![frameY x 1 0 2 6 1 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det < 0)
    (hpp4 : (Matrix.of ![frameY x 1 0 2 6 1 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0]).det < 0)
    (hz2 : ⟪x 5, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫)
    (hz1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (hz6 : ⟪x 6, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (hz4 : ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) :
    IsRupert (univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  rcases lt_or_gt_of_ne hE with hEneg | hEpos
  · refine isRupert_neg _ ?_
    let x' : Fin 7 → ℝ³ := fun i => -x i
    have himg : (univ.image x).image Neg.neg = univ.image x' := by ext v; simp [x']
    rw [himg]
    have hY' := frameY_neg_eq hE
    have hx3' : x' 3 - x' 0 = s • (x' 4 - x' 0) + t • (x' 5 - x' 0) := by
      dsimp [x']
      have h3 : -x 3 - -x 0 = -(x 3 - x 0) := by abel
      have h4 : -x 4 - -x 0 = -(x 4 - x 0) := by abel
      have h5 : -x 5 - -x 0 = -(x 5 - x 0) := by abel
      rw [h3, h4, h5, hx3]; module
    have h50 : x' 5 - x' 0 = -(x 5 - x 0) := by dsimp [x']; abel
    refine c1_of_framePos (neg_fac x F) (frameE_neg_det hEneg) hs hs1 ht hst hx3'
      (by dsimp only [x']; rw [hY']; exact ha5_lt)
      (by dsimp only [x']; rw [hY']; exact h14)
      (by dsimp only [x']; rw [hY']; exact h24)
      (by dsimp only [x']; rw [hY']; exact h31)
      (by dsimp only [x']; rw [hY']; exact h32)
      (by dsimp only [x']; rw [hY']; exact hpp3)
      (by dsimp only [x']; rw [hY']; exact hpp4) ?_ ?_ ?_ ?_
    · rw [h50]; dsimp [x']; rw [inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, neg_neg]; exact hz2
    · rw [h50]; dsimp [x']; rw [inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, neg_neg]; exact hz1
    · rw [h50]; dsimp [x']; rw [inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, neg_neg]; exact hz6
    · rw [h50]; dsimp [x']; rw [inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, neg_neg]; exact hz4
  · exact c1_of_framePos F hEpos hs hs1 ht hst hx3 ha5_lt h14 h24 h31 h32 hpp3 hpp4 hz2 hz1 hz6 hz4

/-! ### Instance (C2): `u = x 4 - x 0`, rim `4 5 2 6`, `w = x 0` after `x 4`, pair `(2, 0)` -/

private lemma c2_of_framePos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hEpos : 0 < (frameE x 1 0 2 6).det)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h13 : 0 < (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det)
    (hx1_1 : 0 < (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det)
    (ha4 : 1 < frameY x 1 0 2 6 4 0)
    (hpp1 : (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det < 0)
    (hz5 : ⟪x 5, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫)
    (hz2 : ⟪x 2, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫)
    (hz6 : ⟪x 4, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫) :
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
  generalize hY : frameY x 1 0 2 6 = Y at H h13 hx1_1 ha4 hpp1 hdet_eq
  have hinj := EdgeViewLink.inj_of_fac24 F
  let u : ℝ³ := x 4 - x 0
  let p : ZMod 4 → ℝ³ := rim40 x
  have hu : u ≠ 0 := fun h0 => hinj.ne (by decide : (4 : Fin 7) ≠ 0) (sub_eq_zero.mp h0)
  have hwV : p 0 - (1 : ℝ) • u ∈ (univ.image x) := by
    have heq : p 0 - (1 : ℝ) • u = x 0 := by dsimp [p, u, rim40]; simp
    rw [heq]; exact mem_image_of_mem x (mem_univ 0)
  have hpV : ∀ i : ZMod 4, p i ∈ (univ.image x) := by
    intro i; rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
      exact mem_image_of_mem x (mem_univ _)
  have h02 : 0 < (Matrix.of ![Y 5 - Y 4, Y 2 - Y 4, Y 4 - Y 0]).det := by
    have heq : (Matrix.of ![Y 5 - Y 4, Y 2 - Y 4, Y 4 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact H.a2
  have h03 : 0 < (Matrix.of ![Y 5 - Y 4, Y 6 - Y 4, Y 4 - Y 0]).det := by
    have heq : (Matrix.of ![Y 5 - Y 4, Y 6 - Y 4, Y 4 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact H.a6
  have h10 : 0 < (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, Y 4 - Y 0]).det := by
    have heq : (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, Y 4 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact H.a2
  have h20 : 0 < (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, Y 4 - Y 0]).det := by
    have heq : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, Y 4 - Y 0]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact neg_pos.mpr H.b2
  have h21 : 0 < (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, Y 4 - Y 0]).det := by
    have heq : (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, Y 4 - Y 0]).det =
        (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, Y 4 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact h13
  have h31 : 0 < (Matrix.of ![Y 4 - Y 6, Y 5 - Y 6, Y 4 - Y 0]).det := by
    have heq : (Matrix.of ![Y 4 - Y 6, Y 5 - Y 6, Y 4 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact H.a6
  have h32 : 0 < (Matrix.of ![Y 4 - Y 6, Y 2 - Y 6, Y 4 - Y 0]).det := by
    have heq : (Matrix.of ![Y 4 - Y 6, Y 2 - Y 6, Y 4 - Y 0]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact neg_pos.mpr H.b2
  have hcyc : ∀ i j : ZMod 4, j ≠ i → j ≠ i + 1 →
      0 < det3 (p (i + 1) - p i) (p j - p i) u := by
    intro i j hji hji1
    have h401 : (0 + 1 : ZMod 4) = 1 := by decide
    have h411 : (1 + 1 : ZMod 4) = 2 := by decide
    have h421 : (2 + 1 : ZMod 4) = 3 := by decide
    have h431 : (3 + 1 : ZMod 4) = 0 := by decide
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
      rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      (try exact absurd rfl hji) <;> (try exact absurd (by decide) hji1)
    · rw [h401]; dsimp [p, u, rim40]; rw [hdet_eq 5 4 2 4 4 0]; exact mul_pos hEpos h02
    · rw [h401]; dsimp [p, u, rim40]; rw [hdet_eq 5 4 6 4 4 0]; exact mul_pos hEpos h03
    · rw [h411]; dsimp [p, u, rim40]; rw [hdet_eq 2 5 4 5 4 0]; exact mul_pos hEpos h10
    · rw [h411]; dsimp [p, u, rim40]; rw [hdet_eq 2 5 6 5 4 0]; exact mul_pos hEpos h13
    · rw [h421]; dsimp [p, u, rim40]; rw [hdet_eq 6 2 4 2 4 0]; exact mul_pos hEpos h20
    · rw [h421]; dsimp [p, u, rim40]; rw [hdet_eq 6 2 5 2 4 0]; exact mul_pos hEpos h21
    · rw [h431]; dsimp [p, u, rim40]; rw [hdet_eq 4 6 5 6 4 0]; exact mul_pos hEpos h31
    · rw [h431]; dsimp [p, u, rim40]; rw [hdet_eq 4 6 2 6 4 0]; exact mul_pos hEpos h32
  have hx1_0 : 0 < (Matrix.of ![Y 5 - Y 4, Y 1 - Y 4, Y 4 - Y 0]).det := by
    have heq : (Matrix.of ![Y 5 - Y 4, Y 1 - Y 4, Y 4 - Y 0]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact H.a1
  have hx1_2 : 0 < (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, Y 4 - Y 0]).det := by
    have heq : (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, Y 4 - Y 0]).det = Y 4 0 - 1 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
      simp
    rw [heq]; exact sub_pos.mpr ha4
  have hx1_3 : 0 < (Matrix.of ![Y 4 - Y 6, Y 1 - Y 6, Y 4 - Y 0]).det := by
    have heq : (Matrix.of ![Y 4 - Y 6, Y 1 - Y 6, Y 4 - Y 0]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [heq]; exact neg_pos.mpr H.b1
  have hrest : ∀ v ∈ (univ.image x), v ∉ ({x 3} : Finset ℝ³) → v ≠ p 0 - (1 : ℝ) • u →
      (∀ j : ZMod 4, v ≠ p j) → ∀ i : ZMod 4, 0 < det3 (p (i + 1) - p i) (v - p i) u := by
    intro v hv hv3 hvw hvp i
    rcases mem_image.mp hv with ⟨k, -, rfl⟩
    have hp0 : p 0 - (1 : ℝ) • u = x 0 := by dsimp [p, u, rim40]; simp
    rw [hp0] at hvw
    fin_cases k
    · exact absurd rfl hvw
    · have h401 : (0 + 1 : ZMod 4) = 1 := by decide
      have h411 : (1 + 1 : ZMod 4) = 2 := by decide
      have h421 : (2 + 1 : ZMod 4) = 3 := by decide
      have h431 : (3 + 1 : ZMod 4) = 0 := by decide
      rcases zmod4_cases i with rfl | rfl | rfl | rfl
      · rw [h401]; dsimp [p, u, rim40]; rw [hdet_eq 5 4 1 4 4 0]; exact mul_pos hEpos hx1_0
      · rw [h411]; dsimp [p, u, rim40]; rw [hdet_eq 2 5 1 5 4 0]; exact mul_pos hEpos hx1_1
      · rw [h421]; dsimp [p, u, rim40]; rw [hdet_eq 6 2 1 2 4 0]; exact mul_pos hEpos hx1_2
      · rw [h431]; dsimp [p, u, rim40]; rw [hdet_eq 4 6 1 6 4 0]; exact mul_pos hEpos hx1_3
    · exact absurd rfl (hvp 2)
    · exact absurd (mem_singleton.mpr rfl) hv3
    · exact absurd rfl (hvp 0)
    · exact absurd rfl (hvp 1)
    · exact absurd rfl (hvp 3)
  have hM : ∀ m ∈ ({x 3} : Finset ℝ³), ∃ s' δ : ℝ,
      0 < s' ∧ s' < 1 ∧ 0 < δ ∧ m = p 0 + s' • (p 1 - p 0) + δ • u := by
    intro m hm
    rw [mem_singleton] at hm; subst hm
    refine ⟨t, s + t - 1, ht, ht1, sub_pos.mpr hst, ?_⟩
    dsimp [p, u, rim40]
    have hsub : x 3 - x 0 = (x 4 + t • (x 5 - x 4) + (s + t - 1) • (x 4 - x 0)) - x 0 := by
      rw [hx3]; module
    exact sub_left_inj.mp hsub
  have hpp : ParPairAt p u 2 0 := by
    intro j hj0
    have h421 : (2 + 1 : ZMod 4) = 3 := by decide
    rw [h421]; dsimp [p, u, rim40]
    have hpos : 0 < det3 (x 6 - x 2) (x 4 - x 2) (x 4 - x 0) := by
      rw [hdet_eq 6 2 4 2 4 0]; exact mul_pos hEpos h20
    rcases zmod4_cases j with rfl | rfl | rfl | rfl
    · exact absurd rfl hj0
    · have hneg : det3 (x 6 - x 2) (x 5 - x 4) (x 4 - x 0) < 0 := by
        rw [hdet_eq 6 2 5 4 4 0]; exact mul_neg_of_pos_of_neg hEpos hpp1
      exact mul_neg_of_neg_of_pos hneg hpos
    · have hneg : det3 (x 6 - x 2) (x 2 - x 4) (x 4 - x 0) < 0 := by
        have hYneg : (Matrix.of ![Y 6 - Y 2, Y 2 - Y 4, Y 4 - Y 0]).det < 0 := by
          have heq : (Matrix.of ![Y 6 - Y 2, Y 2 - Y 4, Y 4 - Y 0]).det =
              (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [heq]; exact H.b2
        rw [hdet_eq 6 2 2 4 4 0]; exact mul_neg_of_pos_of_neg hEpos hYneg
      exact mul_neg_of_neg_of_pos hneg hpos
    · have hneg : det3 (x 6 - x 2) (x 6 - x 4) (x 4 - x 0) < 0 := by
        have hYneg : (Matrix.of ![Y 6 - Y 2, Y 6 - Y 4, Y 4 - Y 0]).det < 0 := by
          have heq : (Matrix.of ![Y 6 - Y 2, Y 6 - Y 4, Y 4 - Y 0]).det =
              (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
          rw [heq]; exact H.b2
        rw [hdet_eq 6 2 6 4 4 0]; exact mul_neg_of_pos_of_neg hEpos hYneg
      exact mul_neg_of_neg_of_pos hneg hpos
  refine isRupert_of_edgeView_axleRim_k_after (univ.image x) {x 3} u hu (by omega : 3 ≤ 4)
    p 1 one_pos hwV hpV hcyc hrest hM 2 (by decide) (by decide) hpp ?_ ?_
  · intro s' hs'1 hs'2
    have hval : (2 : ZMod 4).val = 2 := by decide
    rw [hval] at hs'2
    interval_cases s'
    · simpa [p, u, rim40] using hz5
    · simpa [p, u, rim40] using hz2
  · intro s' hs'1 hs'2
    have hval : (2 : ZMod 4).val = 2 := by decide
    rw [hval] at hs'1
    have hs' : s' = 3 := by omega
    subst hs'; simpa [p, u, rim40] using hz6

/-- **Instance (C2)**: `u = x 4 - x 0`, 4-gon rim `![x 4, x 5, x 2, x 6]`, `w = x 0` **after**
`x 4`, `M = {x 3}`, pair `(2, 0)` (edge `[x 2, x 6]`, corner `x 4`). Discharges `6 / 8` `hcyc`
entries, `2 / 4` `hrest1` entries, and `2 / 3` `hpp` entries from `Facts`, leaving `ha4`
(`1 < Y 4 0`) and 3 `Y`-determinant literals. -/
theorem isRupert_head_axle40_after {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h13 : 0 < (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det)
    (hx1_1 : 0 < (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det)
    (ha4 : 1 < frameY x 1 0 2 6 4 0)
    (hpp1 : (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det < 0)
    (hz5 : ⟪x 5, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫)
    (hz2 : ⟪x 2, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫)
    (hz6 : ⟪x 4, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫) :
    IsRupert (univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  rcases lt_or_gt_of_ne hE with hEneg | hEpos
  · refine isRupert_neg _ ?_
    let x' : Fin 7 → ℝ³ := fun i => -x i
    have himg : (univ.image x).image Neg.neg = univ.image x' := by ext v; simp [x']
    rw [himg]
    have hY' := frameY_neg_eq hE
    have hx3' : x' 3 - x' 0 = s • (x' 4 - x' 0) + t • (x' 5 - x' 0) := by
      dsimp [x']
      have h3 : -x 3 - -x 0 = -(x 3 - x 0) := by abel
      have h4 : -x 4 - -x 0 = -(x 4 - x 0) := by abel
      have h5 : -x 5 - -x 0 = -(x 5 - x 0) := by abel
      rw [h3, h4, h5, hx3]; module
    have h40 : x' 4 - x' 0 = -(x 4 - x 0) := by dsimp [x']; abel
    refine c2_of_framePos (neg_fac x F) (frameE_neg_det hEneg) hs ht ht1 hst hx3'
      (by dsimp only [x']; rw [hY']; exact h13)
      (by dsimp only [x']; rw [hY']; exact hx1_1)
      (by dsimp only [x']; rw [hY']; exact ha4)
      (by dsimp only [x']; rw [hY']; exact hpp1) ?_ ?_ ?_
    · rw [h40]; dsimp [x']; rw [inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, neg_neg]; exact hz5
    · rw [h40]; dsimp [x']; rw [inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, neg_neg]; exact hz2
    · rw [h40]; dsimp [x']; rw [inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, neg_neg]; exact hz6
  · exact c2_of_framePos F hEpos hs ht ht1 hst hx3 h13 hx1_1 ha4 hpp1 hz5 hz2 hz6

end Minimality.HeadAxleK

#print axioms Minimality.HeadAxleK.isRupert_head_axle05_5
#print axioms Minimality.HeadAxleK.isRupert_head_axle40_after
