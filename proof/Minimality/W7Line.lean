module

public import Minimality.W7Mid
public import Minimality.RimBridge24

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# W7Line: views on the whole line `w7(t)` of the 236-circle (A357, A359)

Scratch file.  A facing identities for all `t`; B `[ID-W7-2-POS]`, `[ID-W7-6-POS]`; C refinements of the outer
rims (endpoints `t = 0`, `t = o3`, 4-rim `0-4-6-2` with `z4 < z0 < z2`); D `-N7` tilt (level 2 = `-(E1 + E2)`):
rims `R3 = 0-4-3-2`, `R1 = 0-4-3-2-1`, `R2 = 0-4-6-3-2-1` (the reversed cycles of the spec).
-/

namespace Minimality.W7Line

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

private theorem p3_pos2 (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

private theorem b3_pos2 (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 1 = oblX2 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X2_pos (v := 3) (by decide)

private theorem c3_pos2 (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 2 = oblX6 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 3) (by decide)

theorem t6_lt_t8 (F : S0xFac 9 s0x_S24 x) : t6 x < t8 x := by
  have h := t8_sub_t6 F
  have : 0 < 1 / Yf x 3 0 := one_div_pos.mpr (p3_pos2 F)
  linarith

/-! ### A. Facing identities on `w7(t)`, all `t` -/

theorem w7_f6_neg (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : t < t6 x) :
    ⟪F.N 6, w7 x t⟫ < 0 := by
  rw [w7_f6]
  exact mul_neg_of_pos_of_neg (neg_pos.mpr (F.neg 6 6 (by decide))) (by linarith)

/-! ### B. `[ID-W7-2-POS]`, `[ID-W7-6-POS]` -/

private theorem w7_inner_g2 (u : ℝ³) (t : ℝ) :
    ⟪u, w7 x t⟫ = ⟪u, x 0 - x 1⟫ + t * ⟪u, x 2 - x 1⟫ + (omega3 x - t) * ⟪u, x 6 - x 1⟫ := by
  simp [w7, inner_add_right, real_inner_smul_right]

private theorem z0_gm (t : ℝ) :
    ⟪x 0 - x 1, w7 x t⟫ = Gm x 0 0 + t * Gm x 0 1 + (omega3 x - t) * Gm x 0 2 := by
  rw [w7_inner_g2]
  simp only [Gm, frameGram, Matrix.of_apply, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem z2_gm (t : ℝ) :
    ⟪x 2 - x 1, w7 x t⟫ = Gm x 0 1 + t * Gm x 1 1 + (omega3 x - t) * Gm x 1 2 := by
  have hs01 : Gm x 1 0 = Gm x 0 1 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 1) 0).symm
  rw [w7_inner_g2]
  change Gm x 1 0 + t * Gm x 1 1 + (omega3 x - t) * Gm x 1 2 = _
  rw [hs01]

private theorem z6_gm (t : ℝ) :
    ⟪x 6 - x 1, w7 x t⟫ = Gm x 0 2 + t * Gm x 1 2 + (omega3 x - t) * Gm x 2 2 := by
  have hs02 : Gm x 2 0 = Gm x 0 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 2) 0).symm
  have hs12 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 2) 1).symm
  rw [w7_inner_g2]
  change Gm x 2 0 + t * Gm x 2 1 + (omega3 x - t) * Gm x 2 2 = _
  rw [hs02, hs12]

private theorem gm11_pos (F : S0xFac 9 s0x_S24 x) : 0 < Gm x 1 1 := by
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide))
  simpa [Gm, frameGram] using real_inner_self_pos.mpr h21

private theorem gm22_pos (F : S0xFac 9 s0x_S24 x) : 0 < Gm x 2 2 := by
  have h61 : x 6 - x 1 ≠ 0 := sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide))
  simpa [Gm, frameGram] using real_inner_self_pos.mpr h61

/-! ### C. Lex helpers, `-N7` tilt heights, cyclic order lemmas -/

/-- Heights at the lex view `(w7 t, eps (E1 - E2), -(E1 + E2))` (level 2 tilts `236` DOWN). -/
noncomputable def zlw2 (x : Fin 7 → ℝ³) (ε t : ℝ) (i : Fin 7) : Lex (ℝ × Lex (ℝ × ℝ)) :=
  zl (w7 x t) (w7v1 x ε) (-(w7v2 x)) (x i)

theorem zlw2_lt_of_zt_lt (ε t : ℝ) {i j : Fin 7} (h : zt x t i < zt x t j) :
    zlw2 x ε t i < zlw2 x ε t j := by
  apply zl_lt_of_lt0
  unfold zt at h
  rw [inner_sub_left, inner_sub_left] at h
  linarith

theorem zlw2_ne (F : S0xFac 9 s0x_S24 x) {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) {i j : Fin 7}
    (hij : i ≠ j) : zlw2 x ε t i ≠ zlw2 x ε t j := by
  intro h
  apply zlw_ne F hε t hij
  unfold zlw2 zl at h
  have h' := toLex_inj.mp h
  rw [Prod.mk.injEq] at h'
  have h'' := toLex_inj.mp h'.2
  rw [Prod.mk.injEq] at h''
  unfold zlw zl
  rw [h'.1, h''.1]
  have := neg_inj.mp (by simpa [inner_neg_right] using h''.2)
  rw [this]

theorem lexdn_gen (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) {k : Fin 9} (h : ⟪F.N k, u⟫ < 0) :
    LexPos3 (-⟪F.N k, u⟫) (-⟪F.N k, v1⟫) (-⟪F.N k, v2⟫) := Or.inl (neg_pos.mpr h)

theorem lexup_gen (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) {k : Fin 9} (h : 0 < ⟪F.N k, u⟫) :
    LexPos3 ⟪F.N k, u⟫ ⟪F.N k, v1⟫ ⟪F.N k, v2⟫ := Or.inl h

/-- `236` is DOWN at level 2 of the `-N7` view. -/
theorem lexdn_n7n (F : S0xFac 9 s0x_S24 x) (ε t : ℝ) :
    LexPos3 (-⟪F.N 7, w7 x t⟫) (-⟪F.N 7, w7v1 x ε⟫) (-⟪F.N 7, -(w7v2 x)⟫) :=
  Or.inr ⟨by rw [w7_f7 F t]; ring, Or.inr ⟨by rw [w7v1_n7 F ε]; ring,
    by rw [inner_neg_right, neg_neg]; exact w7v2_n7 F⟩⟩

/-! ### D. Rim data and rim bridges -/

private theorem r0625_inj : Function.Injective (![0, 6, 2, 5] : ZMod 4 → Fin 7) := by decide
private theorem r0625_a_mem : ∀ i : ZMod 4,
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![1, 5, 2, 2] : ZMod 4 → Fin 9) i) ∧
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![1, 5, 2, 2] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem r0625_b_mem : ∀ i : ZMod 4,
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![4, 7, 6, 3] : ZMod 4 → Fin 9) i) ∧
    (![0, 6, 2, 5] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![4, 7, 6, 3] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0462_inj : Function.Injective (![0, 4, 6, 2] : ZMod 4 → Fin 7) := by decide
private theorem r0462_a_mem : ∀ i : ZMod 4,
    (![0, 4, 6, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![4, 4, 5, 0] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 6, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![4, 4, 5, 0] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem r0462_b_mem : ∀ i : ZMod 4,
    (![0, 4, 6, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![3, 8, 7, 2] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 6, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![3, 8, 7, 2] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem rR3_inj : Function.Injective (![0, 4, 3, 2] : ZMod 4 → Fin 7) := by decide
private theorem rR3_a_mem : ∀ i : ZMod 4,
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![4, 8, 7, 0] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem rR3_b_mem : ∀ i : ZMod 4,
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i) ∧
    (![0, 4, 3, 2] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈
      s0x_S24 ((![3, 3, 6, 2] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem rR1_inj : Function.Injective (![0, 4, 3, 2, 1] : ZMod 5 → Fin 7) := by decide
private theorem rR1_a_mem : ∀ i : ZMod 5,
    (![0, 4, 3, 2, 1] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![4, 8, 7, 5, 1] : ZMod 5 → Fin 9) i) ∧
    (![0, 4, 3, 2, 1] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈
      s0x_S24 ((![4, 8, 7, 5, 1] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem rR1_b_mem : ∀ i : ZMod 5,
    (![0, 4, 3, 2, 1] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![3, 3, 6, 0, 0] : ZMod 5 → Fin 9) i) ∧
    (![0, 4, 3, 2, 1] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈
      s0x_S24 ((![3, 3, 6, 0, 0] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem rR2_inj : Function.Injective (![0, 4, 6, 3, 2, 1] : ZMod 6 → Fin 7) := by decide
private theorem rR2_a_mem : ∀ i : ZMod 6,
    (![0, 4, 6, 3, 2, 1] : ZMod 6 → Fin 7) i ∈
      s0x_S24 ((![4, 4, 7, 7, 5, 1] : ZMod 6 → Fin 9) i) ∧
    (![0, 4, 6, 3, 2, 1] : ZMod 6 → Fin 7) (i + 1 : ZMod 6) ∈
      s0x_S24 ((![4, 4, 7, 7, 5, 1] : ZMod 6 → Fin 9) i) := by
  intro i; fin_cases i <;> decide
private theorem rR2_b_mem : ∀ i : ZMod 6,
    (![0, 4, 6, 3, 2, 1] : ZMod 6 → Fin 7) i ∈
      s0x_S24 ((![3, 8, 8, 6, 0, 0] : ZMod 6 → Fin 9) i) ∧
    (![0, 4, 6, 3, 2, 1] : ZMod 6 → Fin 7) (i + 1 : ZMod 6) ∈
      s0x_S24 ((![3, 8, 8, 6, 0, 0] : ZMod 6 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

/-! ### E. Outer regimes (A357 1(c)) -/

/-! ### F. The `-N7` tilt: `R3`, `R1`, `R2` (A359 3) -/

end Minimality.W7Line
