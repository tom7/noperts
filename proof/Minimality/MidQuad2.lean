module

public import Minimality.MidQuad
public import Minimality.ResidueRows

@[expose] public section

/-!
# Middle piece: the segment `[x 5, x 6]` pierces the triangle `[x 0, x 2, x 3]`

`pierce_of_facts`, `hpierce_of_facts`: the five piercing determinant signs `o(0,2,3,5) > 0`, `o(0,2,3,6) < 0`,
`o(5,6,0,2) < 0`, `o(5,6,2,3) < 0`, `o(5,6,3,0) < 0` from `Facts Y s t`, and the positive affine piercing weights
`(a0, a2, a3, m5, m6)` on `x` by Cramer's rule and `frameY`.
-/

namespace Minimality.MidQuad2

/- `decide` as a term: a nested `by decide` in these large contexts costs
0.1-0.2 s each. -/
local notation "dec_rfl" => of_decide_eq_true rfl

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.Frame Minimality.T24 Minimality.T24.TailCerts
  Minimality.T24.SAT Minimality.T24.ResidueRows

/-! ### Part A: Piercing from `Facts` -/

/-- **HT146 Part A (determinant form)**: the five piercing determinant signs follow from `Facts Y s t`. -/
theorem pierce_of_facts {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 5 - Y 0]).det ∧
    (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 6 - Y 0]).det < 0 ∧
    (Matrix.of ![Y 6 - Y 5, Y 0 - Y 5, Y 2 - Y 5]).det < 0 ∧
    (Matrix.of ![Y 6 - Y 5, Y 2 - Y 5, Y 3 - Y 5]).det < 0 ∧
    (Matrix.of ![Y 6 - Y 5, Y 3 - Y 5, Y 0 - Y 5]).det < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 5 - Y 0]).det =
        (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det * (-1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]; exact H.f0
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 6 - Y 0]).det =
        -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]; exact neg_lt_zero.mpr H.d0
  · have h : (Matrix.of ![Y 6 - Y 5, Y 0 - Y 5, Y 2 - Y 5]).det =
        (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]; exact H.c6
  · have h : (Matrix.of ![Y 6 - Y 5, Y 2 - Y 5, Y 3 - Y 5]).det =
        (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h]; linarith only [H.f6]
  · have h3 : Y 3 = Y 0 + s • (Y 4 - Y 0) + t • (Y 5 - Y 0) := by
      rw [← sub_add_cancel (Y 3) (Y 0), H.hx3]; abel
    have h : (Matrix.of ![Y 6 - Y 5, Y 3 - Y 5, Y 0 - Y 5]).det =
        -s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h, neg_mul]; exact neg_lt_zero.mpr (mul_pos H.hs H.a6)

set_option maxHeartbeats 800000 in
/-- Cramer's rule: the 5 strict determinant signs in `Fin 3 → ℝ` yield a positive affine
piercing relation `a0 • Y 0 + a2 • Y 2 + a3 • Y 3 = m5 • Y 5 + m6 • Y 6`. -/
private theorem pierce_affine_of_det {Y : Fin 7 → Fin 3 → ℝ}
    (ho1 : 0 < (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 5 - Y 0]).det)
    (ho2 : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 6 - Y 0]).det < 0)
    (ho3 : (Matrix.of ![Y 6 - Y 5, Y 0 - Y 5, Y 2 - Y 5]).det < 0)
    (ho4 : (Matrix.of ![Y 6 - Y 5, Y 2 - Y 5, Y 3 - Y 5]).det < 0)
    (ho5 : (Matrix.of ![Y 6 - Y 5, Y 3 - Y 5, Y 0 - Y 5]).det < 0) :
    ∃ a0 a2 a3 m5 m6 : ℝ, 0 < a0 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < m5 ∧ 0 < m6 ∧
      a0 + a2 + a3 = 1 ∧ m5 + m6 = 1 ∧
      a0 • Y 0 + a2 • Y 2 + a3 • Y 3 = m5 • Y 5 + m6 • Y 6 := by
  let w0 := -(Matrix.of ![Y 6 - Y 5, Y 2 - Y 5, Y 3 - Y 5]).det
  let w2 := -(Matrix.of ![Y 6 - Y 5, Y 3 - Y 5, Y 0 - Y 5]).det
  let w3 := -(Matrix.of ![Y 6 - Y 5, Y 0 - Y 5, Y 2 - Y 5]).det
  let k5 := -(Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 6 - Y 0]).det
  let k6 := (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 5 - Y 0]).det
  have hw0 : 0 < w0 := neg_pos.mpr ho4
  have hw2 : 0 < w2 := neg_pos.mpr ho5
  have hw3 : 0 < w3 := neg_pos.mpr ho3
  have hk5 : 0 < k5 := neg_pos.mpr ho2
  have hk6 : 0 < k6 := ho1
  let S := w0 + w2 + w3
  have hS : 0 < S := by positivity
  have hS_eq : w0 + w2 + w3 = k5 + k6 := by
    dsimp [w0, w2, w3, k5, k6]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  refine ⟨w0 / S, w2 / S, w3 / S, k5 / S, k6 / S,
    div_pos hw0 hS, div_pos hw2 hS, div_pos hw3 hS, div_pos hk5 hS, div_pos hk6 hS,
    ?_, ?_, ?_⟩
  · rw [← add_div, ← add_div]; exact div_self hS.ne'
  · rw [← add_div, ← hS_eq]; exact div_self hS.ne'
  · ext c
    have hnum : w0 * Y 0 c + w2 * Y 2 c + w3 * Y 3 c = k5 * Y 5 c + k6 * Y 6 c := by
      fin_cases c <;>
      · dsimp [w0, w2, w3, k5, k6]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
        ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdiv := congrArg (· / S) hnum
    simpa [add_div, div_mul_eq_mul_div] using hdiv

/-- **HT146 Part A (`hpierce` on `x`)**: from `F : S0xFac 9 s0x_S24 x` and `hs, ht, hx3`,
produces the `hpierce` hypothesis of `isRupert_mid_quad`. -/
theorem hpierce_of_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ∃ a0 a2 a3 m5 m6 : ℝ, 0 < a0 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < m5 ∧ 0 < m6 ∧
      a0 + a2 + a3 = 1 ∧ m5 + m6 = 1 ∧
      a0 • x 0 + a2 • x 2 + a3 • x 3 = m5 • x 5 + m6 • x 6 := by
  have H := facts_of_fac F hs ht hx3
  obtain ⟨ho1, ho2, ho3, ho4, ho5⟩ := pierce_of_facts H
  obtain ⟨a0, a2, a3, m5, m6, ha0, ha2, ha3, hm5, hm6, hasum, hmsum, hY⟩ :=
    pierce_affine_of_det ho1 ho2 ho3 ho4 ho5
  have hE := frameE_det_ne_of_fac F
  have hrepr : ∀ v : Fin 7,
      WithLp.ofLp (x v - x 1) = Matrix.mulVec (frameE x 1 0 2 6) (frameY x 1 0 2 6 v) := by
    intro v
    rw [frameY, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE),
      Matrix.one_mulVec]
  refine ⟨a0, a2, a3, m5, m6, ha0, ha2, ha3, hm5, hm6, hasum, hmsum, ?_⟩
  apply PiLp.ext
  intro c
  have hmul : Matrix.mulVec (frameE x 1 0 2 6)
      (a0 • frameY x 1 0 2 6 0 + a2 • frameY x 1 0 2 6 2 + a3 • frameY x 1 0 2 6 3) =
      Matrix.mulVec (frameE x 1 0 2 6)
      (m5 • frameY x 1 0 2 6 5 + m6 • frameY x 1 0 2 6 6) := by
    rw [hY]
  have hm := congrFun hmul c
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ← hrepr, Pi.add_apply, Pi.smul_apply,
    PiLp.sub_apply, smul_eq_mul] at hm
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination hm + (hasum - hmsum) * x 1 c

/-! ### Parts B & C: `mid_tilt_Rupert_g0` and `isRupert_mid_quad_ev` -/

end Minimality.MidQuad2
