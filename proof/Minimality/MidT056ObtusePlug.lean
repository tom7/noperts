module

public import Minimality.T056Obtuse
public import Minimality.MidQuad2

@[expose] public section

/-!
# Plugging `T056Obtuse` into `MidAssembly`

Derives `al2, be2, ga2, P` and all three `RobUniLex` hypotheses of
`T056Obtuse.isLocallyRupert_T056_obtuse` directly from `Facts`, `1 < b3`, `0 < gdet`,
`MidT056` (`⟪x 5 - x 0, x 3 - x 2⟫ = 0`, `⟪x 6 - x 0, x 3 - x 2⟫ = 0`), and
`¬ MidAcute` (`0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫`, `0 ≤ ⟪x 2 - x 6, x 6 - x 0⟫`).
-/

set_option autoImplicit false

namespace Minimality.MidT056ObtusePlug

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.Frame Minimality.MidQuad Minimality.MidQuad2
  Minimality.T24 Minimality.T24.ResidueRows Minimality.T24.SAT Minimality.LexCell
  Minimality.T056Obtuse

private lemma lift_frameY_comb {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {a b c : ℝ} {v : Fin 7}
    (hY : a • (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0) +
          b • (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0) +
          c • (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2) =
          frameY x 1 0 2 6 v - frameY x 1 0 2 6 0) :
    a • (x 5 - x 0) + b • (x 6 - x 0) + c • (x 3 - x 2) = x v - x 0 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hrepr : ∀ w : Fin 7,
      WithLp.ofLp (x w - x 1) = Matrix.mulVec (frameE x 1 0 2 6) (frameY x 1 0 2 6 w) := by
    intro w
    rw [frameY, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE),
      Matrix.one_mulVec]
  apply PiLp.ext
  intro k
  have hmul : Matrix.mulVec (frameE x 1 0 2 6)
      (a • (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0) +
       b • (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0) +
       c • (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2)) =
      Matrix.mulVec (frameE x 1 0 2 6) (frameY x 1 0 2 6 v - frameY x 1 0 2 6 0) := by
    rw [hY]
  have hm := congrFun hmul k
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, ← hrepr,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, smul_eq_mul] at hm
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

private lemma lexLt3_of_fst_lt {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (h : a₁ < a₂) :
    LexLt3 (a₁, b₁, c₁) (a₂, b₂, c₂) :=
  Or.inl (sub_pos.mpr h)

private lemma lexLt3_of_fst_eq_snd_lt {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ < b₂) :
    LexLt3 (a₁, b₁, c₁) (a₂, b₂, c₂) :=
  Or.inr ⟨sub_eq_zero.mpr ha.symm, Or.inl (sub_pos.mpr hb)⟩

private lemma lexLt3_of_fst_le_snd_lt {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ < b₂) :
    LexLt3 (a₁, b₁, c₁) (a₂, b₂, c₂) :=
  ha.lt_or_eq.elim lexLt3_of_fst_lt fun h => lexLt3_of_fst_eq_snd_lt h hb

private lemma lexLt3_of_fst_eq_snd_eq_thd_lt {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ < c₂) :
    LexLt3 (a₁, b₁, c₁) (a₂, b₂, c₂) :=
  Or.inr ⟨sub_eq_zero.mpr ha.symm, Or.inr ⟨sub_eq_zero.mpr hb.symm, sub_pos.mpr hc⟩⟩

private lemma robUniLex_five_of_order {z : ZMod 5 → ℝ × ℝ × ℝ}
    (_h10 : LexLt3 (z 1) (z 0)) (_h20 : LexLt3 (z 2) (z 0))
    (h30 : LexLt3 (z 3) (z 0)) (h40 : LexLt3 (z 4) (z 0))
    (h23 : LexLt3 (z 2) (z 3)) (h24 : LexLt3 (z 2) (z 4)) (h34 : LexLt3 (z 3) (z 4)) :
    RobUniLex z := by
  intro B b c d hb hbc hcd hd
  have hb5 : b < 5 := by omega
  have hc5 : c < 5 := by omega
  fin_cases B <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    simp only [Nat.cast_ofNat] <;> tauto

private lemma plug_p5_sum {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < Y 5 0 + Y 5 1 + Y 5 2 - 1 := by
  have hc6 := neg_pos.mpr H.c6
  have heq : -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det =
      Y 5 0 + Y 5 1 + Y 5 2 - 1 := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
    ring
  linarith

private lemma plug_D_eq {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
      (Y 5 0 + Y 5 1 + Y 5 2 - 1) +
      s * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) := by
  have h32 : Y 3 - Y 2 = (Y 3 - Y 0) - (Y 2 - Y 0) := by abel
  rw [h32, H.hx3]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, H.hY0, H.hY2, H.hY6]
  ring

private lemma plug_cram2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hD : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≠ 0) :
    ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det /
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) • (Y 5 - Y 0) +
      ((Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, Y 3 - Y 2]).det /
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) • (Y 6 - Y 0) +
      (-(Y 5 0 + Y 5 1 + Y 5 2 - 1) /
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) • (Y 3 - Y 2) = Y 2 - Y 0 := by
  ext k
  fin_cases k <;> dsimp <;>
    field_simp [hD] <;>
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6] <;> ring

private lemma plug_cram4 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hD : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≠ 0) :
    ((Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det /
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) • (Y 5 - Y 0) +
      ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det /
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) • (Y 6 - Y 0) +
      ((Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 4 - Y 0]).det /
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) • (Y 3 - Y 2) = Y 4 - Y 0 := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  ext k
  fin_cases k <;> dsimp <;> field_simp [hD] <;> rw [h3] <;>
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY2, H.hY6] <;> ring

private lemma plug_be1_num_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, Y 3 - Y 2]).det := by
  have h32 : Y 3 - Y 2 = (Y 3 - Y 0) - (Y 2 - Y 0) := by abel
  have heq : (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, Y 3 - Y 2]).det =
      s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det +
      (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) := by
    rw [h32, H.hx3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY1, H.hY2]
    ring
  rw [heq]
  exact add_pos (mul_pos H.hs H.a1) (neg_pos.mpr H.c1)

private lemma plug_cram1 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hD : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≠ 0) :
    ((Y 3 1 - 1) / (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) • (Y 5 - Y 0) +
      ((Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, Y 3 - Y 2]).det /
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) • (Y 6 - Y 0) +
      ((Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det /
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) • (Y 3 - Y 2) = Y 1 - Y 0 := by
  ext k
  fin_cases k <;> dsimp <;>
    field_simp [hD] <;>
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6] <;> ring

private lemma plug_al_diff {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hD : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≠ 0) :
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det /
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det -
      (Y 3 1 - 1) / (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
      (Y 3 0 + Y 3 2) / (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
  field_simp [hD]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
  ring

private lemma plug_al_be_mix {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hD : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≠ 0) :
    ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det /
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
        (1 - (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, Y 3 - Y 2]).det /
          (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) -
      ((Y 3 1 - 1) / (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
        (1 - (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, Y 3 - Y 2]).det /
          (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) =
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det /
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
  field_simp [hD]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
  ring

private theorem midT056Obtuse_of_coeffs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (al2 be2 ga2 al4 be4 ga4 al1 be1 ga1 : ℝ) (P : ℝ³)
    (hal2 : 0 < al2) (hga2_neg : ga2 < 0) (hga2_gt : -1 < ga2)
    (hP1 : P = x 0 + al2 • (x 5 - x 0) + be2 • (x 6 - x 0))
    (hP2 : P = x 2 - ga2 • (x 3 - x 2))
    (hal4 : 0 ≤ al4) (hbe4 : 0 < be4) (hga4 : 0 < ga4)
    (hx4_comb : al4 • (x 5 - x 0) + be4 • (x 6 - x 0) + ga4 • (x 3 - x 2) = x 4 - x 0)
    (hal1 : 0 < al1) (hbe1 : 0 < be1)
    (hx1_comb : al1 • (x 5 - x 0) + be1 • (x 6 - x 0) + ga1 • (x 3 - x 2) = x 1 - x 0)
    (hal_diff_pos : 0 < al2 - al1)
    (hdet_mix_pos : 0 < al2 * (1 - be1) - al1 * (1 - be2))
    (hT5 : ⟪x 5 - x 0, x 3 - x 2⟫ = 0)
    (hT6 : ⟪x 6 - x 0, x 3 - x 2⟫ = 0)
    (hL2 : 0 ≤ ⟪x 2 - x 6, x 6 - x 0⟫) :
    IsLocallyRupert (univ.image x) := by
  have huF : ⟪F.N 5, x 3 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), sub_zero]
    exact F.neg 5 3 (by decide)
  have huG : ⟪F.N 6, x 3 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_zero]
  have huH : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_zero]
  have huI : 0 < ⟪F.N 8, x 3 - x 2⟫ := by
    rw [F.inner_sub, F.zero 8 3 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 8 2 (by decide))
  let bStar := x 6 - P
  let u := x 3 - x 2
  have hbStar_eq : bStar = (1 - be2) • (x 6 - x 0) - al2 • (x 5 - x 0) := by
    dsimp [bStar]; rw [hP1, sub_smul, one_smul]; abel
  have hu_bStar : ⟪u, bStar⟫ = 0 := by
    dsimp [u]
    have hT6' : ⟪x 3 - x 2, x 6 - x 0⟫ = 0 := by rw [real_inner_comm]; exact hT6
    have hT5' : ⟪x 3 - x 2, x 5 - x 0⟫ = 0 := by rw [real_inner_comm]; exact hT5
    rw [hbStar_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hT6', hT5', mul_zero, mul_zero, sub_zero]
  have hz23_eq : ⟪x 3, bStar⟫ = ⟪x 2, bStar⟫ := by
    have : ⟪x 3 - x 2, bStar⟫ = 0 := hu_bStar
    rwa [inner_sub_left, sub_eq_zero] at this
  have hu_ne : u ≠ 0 := by
    intro h0
    dsimp [u] at h0
    rw [h0, inner_zero_right] at huF
    exact lt_irrefl 0 huF
  have hu_sq_pos : 0 < ⟪u, u⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hbStar_ne : bStar ≠ 0 := by
    intro h0
    have hN6 : ⟪F.N 6, bStar⟫ = 0 := by rw [h0, inner_zero_right]
    have hP2' : bStar = (x 6 - x 2) + ga2 • u := by dsimp [bStar, u]; rw [hP2]; abel
    rw [hP2', inner_add_right, inner_smul_right, huG, mul_zero, add_zero,
      F.inner_sub, F.zero 6 2 (by decide), sub_zero] at hN6
    exact (F.neg 6 6 (by decide)).ne hN6
  have hbStar_sq_pos : 0 < ⟪bStar, bStar⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hbStar_ne)
  let L2 := ⟪x 2 - x 6, x 6 - x 0⟫
  let L4 := ⟪x 2 - x 6, x 5 - x 0⟫
  have he6_bStar : ⟪x 6 - x 0, bStar⟫ = -L2 := by
    have hP2' : bStar = (x 6 - x 2) + ga2 • u := by dsimp [bStar, u]; rw [hP2]; abel
    dsimp [u] at hP2'
    rw [hP2', inner_add_right, inner_smul_right, hT6,
      mul_zero, add_zero, show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right,
      real_inner_comm]
  have he5_bStar : ⟪x 5 - x 0, bStar⟫ = -L4 := by
    have hP2' : bStar = (x 6 - x 2) + ga2 • u := by dsimp [bStar, u]; rw [hP2]; abel
    dsimp [u] at hP2'
    rw [hP2', inner_add_right, inner_smul_right, hT5,
      mul_zero, add_zero, show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right,
      real_inner_comm]
  have hbStar_sq_id : ⟪bStar, bStar⟫ = al2 * L4 + (be2 - 1) * L2 := by
    conv_lhs => rw [hbStar_eq]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← hbStar_eq,
      he6_bStar, he5_bStar]
    ring
  have hx02_bStar : ⟪x 0 - x 2, bStar⟫ = L2 + ⟪bStar, bStar⟫ := by
    have hP2' : x 0 - x 2 = -(x 6 - x 0) + bStar - ga2 • u := by
      dsimp [bStar, u]; rw [hP2]; abel
    rw [hP2', inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left,
      he6_bStar, hu_bStar, mul_zero, sub_zero]
    ring
  have hz20_lt : ⟪x 2, bStar⟫ < ⟪x 0, bStar⟫ := by
    have h := hx02_bStar
    rw [inner_sub_left] at h
    linarith
  have hL4_pos : be2 ≤ 1 → 0 < L4 := by
    intro hbe
    have h1 : (be2 - 1) * L2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbe) hL2
    have h2 : 0 < al2 * L4 := by linarith
    exact pos_of_mul_pos_right h2 hal2.le
  have hz40_le : be2 ≤ 1 → ⟪x 4, bStar⟫ ≤ ⟪x 0, bStar⟫ := by
    intro hbe
    have hsub : ⟪x 4 - x 0, bStar⟫ = -(al4 * L4 + be4 * L2) := by
      rw [← hx4_comb, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, he5_bStar, he6_bStar, hu_bStar,
        mul_zero, add_zero]
      ring
    have hnonneg : 0 ≤ al4 * L4 + be4 * L2 :=
      add_nonneg (mul_nonneg hal4 (hL4_pos hbe).le) (mul_nonneg hbe4.le hL2)
    rw [inner_sub_left] at hsub
    linarith
  have hu40_neg : ⟪x 4, -u⟫ < ⟪x 0, -u⟫ := by
    have hsub : ⟪x 4 - x 0, -u⟫ = -ga4 * ⟪u, u⟫ := by
      have hT5' : ⟪x 5 - x 0, u⟫ = 0 := hT5
      have hT6' : ⟪x 6 - x 0, u⟫ = 0 := hT6
      rw [← hx4_comb, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, inner_neg_right, inner_neg_right,
        inner_neg_right, hT5', hT6']
      ring
    have hneg : -ga4 * ⟪u, u⟫ < 0 := by nlinarith
    rw [inner_sub_left] at hsub
    linarith
  have hlex40 : be2 ≤ 1 →
      LexLt3 (⟪x 4, bStar⟫, ⟪x 4, -u⟫, ⟪x 4, x 5 - x 0⟫)
             (⟪x 0, bStar⟫, ⟪x 0, -u⟫, ⟪x 0, x 5 - x 0⟫) :=
    fun hbe => lexLt3_of_fst_le_snd_lt (hz40_le hbe) hu40_neg
  have hx01_bStar : ⟪x 0 - x 1, bStar⟫ = al1 * L4 + be1 * L2 := by
    have : x 0 - x 1 = -(x 1 - x 0) := by abel
    rw [this, inner_neg_left, ← hx1_comb, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, he5_bStar, he6_bStar, hu_bStar,
      mul_zero, add_zero]
    ring
  have hz10_lt : be2 ≤ 1 → ⟪x 1, bStar⟫ < ⟪x 0, bStar⟫ := by
    intro hbe
    have hpos : 0 < al1 * L4 + be1 * L2 :=
      add_pos_of_pos_of_nonneg (mul_pos hal1 (hL4_pos hbe)) (mul_nonneg hbe1.le hL2)
    rw [← hx01_bStar, inner_sub_left] at hpos
    linarith
  have hz21_lt : be2 ≤ 1 → ⟪x 2, bStar⟫ < ⟪x 1, bStar⟫ := by
    intro _hbe
    have hkey : al2 * ⟪x 1 - x 2, bStar⟫ =
        (al2 - al1) * ⟪bStar, bStar⟫ + (al2 * (1 - be1) - al1 * (1 - be2)) * L2 := by
      have h12 : ⟪x 1 - x 2, bStar⟫ = (L2 + ⟪bStar, bStar⟫) - (al1 * L4 + be1 * L2) := by
        have heq : x 1 - x 2 = (x 0 - x 2) - (x 0 - x 1) := by abel
        rw [heq, inner_sub_left, hx02_bStar, hx01_bStar]
      rw [h12, hbStar_sq_id]
      ring
    have hpos : 0 < al2 * ⟪x 1 - x 2, bStar⟫ := by
      rw [hkey]
      exact add_pos_of_pos_of_nonneg (mul_pos hal_diff_pos hbStar_sq_pos)
        (mul_nonneg hdet_mix_pos.le hL2)
    have h12_pos : 0 < ⟪x 1 - x 2, bStar⟫ := pos_of_mul_pos_right hpos hal2.le
    rw [inner_sub_left] at h12_pos
    linarith
  have hu32_neg : ⟪x 3, -u⟫ < ⟪x 2, -u⟫ := by
    have : ⟪x 3 - x 2, -u⟫ = -⟪u, u⟫ := by rw [inner_neg_right]
    rw [inner_sub_left] at this
    linarith
  refine isLocallyRupert_T056_obtuse F hal2 hga2_neg hga2_gt hP1 hP2 huF huG huH huI ?_ ?_ ?_
  · intro hlt
    refine robUniLex_four_of_mixed ?_ ?_
    · exact ⟨(2, 3), by decide, lexLt3_of_fst_eq_snd_lt hz23_eq hu32_neg⟩
    · exact ⟨(0, 1), by decide, hlex40 hlt.le⟩
  · intro hlt
    refine robUniLex_five_of_order ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hlex40 hlt.le
    · exact lexLt3_of_fst_lt (hz23_eq ▸ hz20_lt)
    · exact lexLt3_of_fst_lt hz20_lt
    · exact lexLt3_of_fst_lt (hz10_lt hlt.le)
    · exact lexLt3_of_fst_eq_snd_lt hz23_eq hu32_neg
    · exact lexLt3_of_fst_lt (hz23_eq ▸ hz21_lt hlt.le)
    · exact lexLt3_of_fst_lt (hz21_lt hlt.le)
  · intro heq
    refine robUniLex_four_of_mixed ?_ ?_
    · refine ⟨(2, 1), by decide, ?_⟩
      have h2nd : ⟪x 3, x 6 - x 0⟫ = ⟪x 2, x 6 - x 0⟫ := by
        have : ⟪x 3 - x 2, x 6 - x 0⟫ = 0 := by rw [real_inner_comm]; exact hT6
        rwa [inner_sub_left, sub_eq_zero] at this
      exact lexLt3_of_fst_eq_snd_eq_thd_lt hz23_eq h2nd hu32_neg
    · exact ⟨(0, 1), by decide, lexLt3_of_fst_lt hz20_lt⟩

set_option maxHeartbeats 400000 in
private theorem midT056Obtuse_of_Y {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (Y : Fin 7 → Fin 3 → ℝ) (hY_eq : Y = frameY x 1 0 2 6)
    (H : Facts Y s t) (hb3 : 1 < Y 3 1)
    (hg : 0 ≤ (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (hT5 : ⟪x 5 - x 0, x 3 - x 2⟫ = 0)
    (hT6 : ⟪x 6 - x 0, x 3 - x 2⟫ = 0)
    (hL2 : 0 ≤ ⟪x 2 - x 6, x 6 - x 0⟫) :
    IsLocallyRupert (univ.image x) := by
  have hlift : ∀ {a b c : ℝ} {v : Fin 7},
      a • (Y 5 - Y 0) + b • (Y 6 - Y 0) + c • (Y 3 - Y 2) = Y v - Y 0 →
      a • (x 5 - x 0) + b • (x 6 - x 0) + c • (x 3 - x 2) = x v - x 0 := by
    intro a b c v hcomb
    exact lift_frameY_comb F (hY_eq ▸ hcomb)
  let D := (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det
  have hp5_sum : 0 < Y 5 0 + Y 5 1 + Y 5 2 - 1 := plug_p5_sum H
  have hD_gt : Y 5 0 + Y 5 1 + Y 5 2 - 1 < D := by
    dsimp [D]
    rw [plug_D_eq H]
    have hsb5 : 0 < s * (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) :=
      mul_pos H.hs (neg_pos.mpr H.b5)
    linarith
  have hD : 0 < D := lt_trans hp5_sum hD_gt
  let al2 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det / D
  let be2 := (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, Y 3 - Y 2]).det / D
  let ga2 := -(Y 5 0 + Y 5 1 + Y 5 2 - 1) / D
  have hal2 : 0 < al2 := div_pos H.d0 hD
  have hga2_neg : ga2 < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hp5_sum) hD
  have hga2_gt : -1 < ga2 := by
    dsimp [ga2]
    rw [lt_div_iff₀ hD]
    linarith
  have hx2_comb : al2 • (x 5 - x 0) + be2 • (x 6 - x 0) + ga2 • (x 3 - x 2) = x 2 - x 0 :=
    hlift (plug_cram2 H hD.ne')
  let P := x 0 + al2 • (x 5 - x 0) + be2 • (x 6 - x 0)
  have hP1 : P = x 0 + al2 • (x 5 - x 0) + be2 • (x 6 - x 0) := rfl
  have hP2 : P = x 2 - ga2 • (x 3 - x 2) := by
    dsimp [P]
    rw [eq_sub_iff_add_eq]
    have hassoc : x 0 + al2 • (x 5 - x 0) + be2 • (x 6 - x 0) + ga2 • (x 3 - x 2) =
        x 0 + (al2 • (x 5 - x 0) + be2 • (x 6 - x 0) + ga2 • (x 3 - x 2)) := by abel
    rw [hassoc, hx2_comb]
    abel
  let al4 := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det / D
  let be4 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det / D
  let ga4 := (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 4 - Y 0]).det / D
  let al1 := (Y 3 1 - 1) / D
  let be1 := (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, Y 3 - Y 2]).det / D
  let ga1 := (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det / D
  have hal_diff_pos : 0 < al2 - al1 := by
    show 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det /
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det -
      (Y 3 1 - 1) / (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det
    rw [plug_al_diff H hD.ne']
    exact div_pos (add_pos H.p30 H.p32) hD
  have hdet_mix_pos : 0 < al2 * (1 - be1) - al1 * (1 - be2) := by
    show 0 < ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det /
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
        (1 - (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, Y 3 - Y 2]).det /
          (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) -
      ((Y 3 1 - 1) / (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
        (1 - (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, Y 3 - Y 2]).det /
          (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    rw [plug_al_be_mix H hD.ne']
    exact div_pos H.d1 hD
  have hga4_num : 0 < (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 4 - Y 0]).det := by
    have hswap : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, Y 4 - Y 0]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by
      simp [Matrix.det_fin_three]
      ring
    rw [hswap]; exact neg_pos.mpr H.b5
  exact midT056Obtuse_of_coeffs F al2 be2 ga2 al4 be4 ga4 al1 be1 ga1 P
    hal2 hga2_neg hga2_gt hP1 hP2
    (div_nonneg hg hD.le) (div_pos H.a2 hD) (div_pos hga4_num hD) (hlift (plug_cram4 H hD.ne'))
    (div_pos (sub_pos.mpr hb3) hD) (div_pos (plug_be1_num_pos H) hD)
    (hlift (plug_cram1 H hD.ne'))
    hal_diff_pos hdet_mix_pos hT5 hT6 hL2

/-- Main plug-in theorem for `MidAssembly.MidT056ObtuseOpen`. -/
theorem midT056Obtuse_of_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb3 : 1 < frameY x 1 0 2 6 3 1)
    (hg : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det)
    (hT5 : ⟪x 5 - x 0, x 3 - x 2⟫ = 0)
    (hT6 : ⟪x 6 - x 0, x 3 - x 2⟫ = 0)
    (hL2 : 0 ≤ ⟪x 2 - x 6, x 6 - x 0⟫) :
    IsLocallyRupert (univ.image x) :=
  midT056Obtuse_of_Y F (frameY x 1 0 2 6) rfl (facts_of_fac F hs ht hx3) hb3 hg hT5 hT6 hL2

end Minimality.MidT056ObtusePlug

