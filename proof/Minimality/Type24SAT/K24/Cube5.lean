module

public import Minimality.GenericCorner
public import Minimality.LevelCorner2
public import Minimality.Type24SAT.K24.StrS2

@[expose] public section

/-!
# Type 24: two strata with a cube corner at vertex 5

The edges from `5` to `0`, `2`, `3` are pairwise orthogonal.  `csl5_strict`: `1` and `6` are lower than `2` over the quad `0345`;
`csl5_level`: `1`, `2`, `6` are level and `46` is orthogonal to the quad.  In both, `4` lies beyond `3`.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.CSLCorner Minimality.T24.SAT
namespace Minimality.Cube5
variable {x : Fin 7 → ℝ³}

/-- Clause CS: cube corner at 5, `1` and `6` lower than `2` over the quad, `4` beyond `3`. -/
theorem csl5_strict (F : S0xFac 9 s0x_S24 x) (hx : Function.Injective x)
    (h02 : ⟪x 2 - x 5, x 0 - x 5⟫ = 0) (h03 : ⟪x 3 - x 5, x 0 - x 5⟫ = 0) (h23 : ⟪x 2 - x 5, x 3 - x 5⟫ = 0)
    (h1 : ⟪x 1 - x 2, x 2 - x 5⟫ < 0) (h6 : ⟪x 6 - x 2, x 2 - x 5⟫ < 0)
    (h4 : 0 < ⟪x 4 - x 3, x 3 - x 5⟫) : IsRupert (univ.image x) := by
  refine csl_corner F hx 5 2 3 0 6 3 2 (by decide) (by decide) (by decide) h23 h02 h03 (by decide) (by decide)
    (by decide) (by decide) ?_ 4 h4
  intro i hi hi2
  have : i = 1 ∨ i = 6 := by revert i; decide
  rcases this with rfl | rfl
  exacts [h1, h6]

/-- Clause LV: cube corner at 5, `1`, `2`, `6` level over the quad, `46` orthogonal to the quad, `4` beyond `3`. -/
theorem csl5_level (F : S0xFac 9 s0x_S24 x) (hx : Function.Injective x)
    (h02 : ⟪x 2 - x 5, x 0 - x 5⟫ = 0) (h03 : ⟪x 3 - x 5, x 0 - x 5⟫ = 0) (h23 : ⟪x 2 - x 5, x 3 - x 5⟫ = 0)
    (h1 : ⟪x 1 - x 2, x 2 - x 5⟫ = 0) (h6 : ⟪x 6 - x 2, x 2 - x 5⟫ = 0)
    (h46a : ⟪x 4 - x 0, x 6 - x 4⟫ = 0) (h46b : ⟪x 5 - x 0, x 6 - x 4⟫ = 0)
    (h4 : 0 < ⟪x 4 - x 3, x 3 - x 5⟫) : IsRupert (univ.image x) := by
  have ne : ∀ i j : Fin 7, i ≠ j → x i - x j ≠ 0 := fun i j h => sub_ne_of_ne hx h
  have h32 : ⟪x 3 - x 5, x 2 - x 5⟫ = 0 := by rw [real_inner_comm]; exact h23
  have h30 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h20 : ⟪x 0 - x 5, x 2 - x 5⟫ = 0 := by rw [real_inner_comm]; exact h02
  obtain ⟨gN, gpar⟩ := edge_par F hx 5 0 2 3 6 (by decide) (by decide) h30 h20 h23 (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨eN, epar⟩ := edge_par F hx 5 2 3 0 3 (by decide) (by decide) h02 h23 h03 (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨fN, fpar⟩ := edge_par F hx 5 3 2 0 2 (by decide) (by decide) h03 h32 h02 (by decide) (by decide)
    (by decide) (by decide)
  have ee : 0 < ⟪x 2 - x 5, x 2 - x 5⟫ := real_inner_self_pos.2 (ne 2 5 (by decide))
  have ff : 0 < ⟪x 3 - x 5, x 3 - x 5⟫ := real_inner_self_pos.2 (ne 3 5 (by decide))
  have gg : 0 < ⟪x 0 - x 5, x 0 - x 5⟫ := real_inner_self_pos.2 (ne 0 5 (by decide))
  have gp : ∀ i, i ∉ s0x_S24 6 → 0 < ⟪x i - x 5, x 0 - x 5⟫ := fun i hi =>
    (sign_tr (gpar _) gN gg).2.1 (by rw [real_inner_comm]; exact fac_neg F hi (by decide))
  have fp : ∀ i, i ∉ s0x_S24 2 → 0 < ⟪x i - x 5, x 3 - x 5⟫ := fun i hi =>
    (sign_tr (fpar _) fN ff).2.1 (by rw [real_inner_comm]; exact fac_neg F hi (by decide))
  have f0 : ∀ i, 0 ≤ ⟪x i - x 5, x 3 - x 5⟫ := fun i =>
    (sign_tr (fpar _) fN ff).1 (by rw [real_inner_comm]; exact fac_le F i (by decide))
  have e0 : ∀ i, 0 ≤ ⟪x i - x 5, x 2 - x 5⟫ := fun i =>
    (sign_tr (epar _) eN ee).1 (by rw [real_inner_comm]; exact fac_le F i (by decide))
  have ez : ∀ i, i ∈ s0x_S24 3 → ⟪x i - x 5, x 2 - x 5⟫ = 0 := fun i hi =>
    (sign_tr (epar _) eN ee).2.2 (by rw [real_inner_comm]; exact fac_zero F hi (by decide))
  have ep : ∀ i, i ∉ s0x_S24 3 → 0 < ⟪x i - x 5, x 2 - x 5⟫ := fun i hi =>
    (sign_tr (epar _) eN ee).2.1 (by rw [real_inner_comm]; exact fac_neg F hi (by decide))
  have lev : ∀ i, ⟪x i - x 2, x 2 - x 5⟫ = 0 → ⟪x i - x 5, x 2 - x 5⟫ = ⟪x 2 - x 5, x 2 - x 5⟫ := by
    intro i h
    have : ⟪x i - x 5, x 2 - x 5⟫ = ⟪x i - x 2, x 2 - x 5⟫ + ⟪x 2 - x 5, x 2 - x 5⟫ := by
      rw [← inner_add_left]; congr 1; abel
    linarith
  have H := S2.orth_expand (ne 2 5 (by decide)) (ne 3 5 (by decide)) (ne 0 5 (by decide)) h23 h02 h03
  have h4e := ez 4 (by decide)
  -- `x 6 - x 4` is orthogonal to `x 0 - x 5` and to `x 3 - x 5`
  have a0 : ⟪x 6 - x 4, x 0 - x 5⟫ = 0 := by
    have : x 0 - x 5 = -(x 5 - x 0) := by abel
    rw [this, inner_neg_right, real_inner_comm, h46b, neg_zero]
  have a45 : ⟪x 6 - x 4, x 4 - x 5⟫ = 0 := by
    have : x 4 - x 5 = (x 4 - x 0) - (x 5 - x 0) := by abel
    rw [this, inner_sub_right, real_inner_comm, h46a, real_inner_comm, h46b, sub_zero]
  have f4 := fp 4 (by decide)
  have g4 := gp 4 (by decide)
  have a3 : ⟪x 6 - x 4, x 3 - x 5⟫ = 0 := by
    have h := a45
    rw [H (x 4 - x 5), h4e] at h
    simp only [inner_add_right, real_inner_smul_right, a0, mul_zero, zero_div, zero_mul, zero_add, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (div_pos f4 ff).ne'
  have s6 : ∀ v : ℝ³, ⟪x 6 - x 4, v⟫ = 0 → ⟪x 6 - x 5, v⟫ = ⟪x 4 - x 5, v⟫ := by
    intro v h
    have : x 6 - x 5 = (x 6 - x 4) + (x 4 - x 5) := by abel
    rw [this, inner_add_left, h, zero_add]
  -- facet `236`: `x 1` is on the side of `x 0`
  have key : ⟪x 1 - x 5, x 3 - x 5⟫ * ⟪x 4 - x 5, x 0 - x 5⟫ ≤ ⟪x 4 - x 5, x 3 - x 5⟫ * ⟪x 1 - x 5, x 0 - x 5⟫ := by
    have n5 := fac_neg F (t := 7) (i := 5) (j := 2) (by decide) (by decide)
    have n1 := fac_neg F (t := 7) (i := 1) (j := 2) (by decide) (by decide)
    have n3 := fac_zero F (t := 7) (i := 3) (j := 2) (by decide) (by decide)
    have n6 := fac_zero F (t := 7) (i := 6) (j := 2) (by decide) (by decide)
    set N := F.N 7
    have nf : 0 < ⟪N, x 3 - x 5⟫ := by
      have : x 3 - x 5 = (x 3 - x 2) - (x 5 - x 2) := by abel
      rw [this, inner_sub_right, n3]; linarith
    have ex : ∀ i, ⟪x i - x 5, x 2 - x 5⟫ = ⟪x 2 - x 5, x 2 - x 5⟫ →
        ⟪N, x i - x 2⟫ = ⟪x i - x 5, x 3 - x 5⟫ / ⟪x 3 - x 5, x 3 - x 5⟫ * ⟪N, x 3 - x 5⟫ +
          ⟪x i - x 5, x 0 - x 5⟫ / ⟪x 0 - x 5, x 0 - x 5⟫ * ⟪N, x 0 - x 5⟫ := by
      intro i hi
      have h := H (x i - x 5)
      rw [hi, div_self ee.ne', one_smul] at h
      have : x i - x 2 = (x i - x 5) - (x 2 - x 5) := by abel
      have h' := congrArg (fun z => ⟪N, z⟫) h
      simp only [inner_add_right, real_inner_smul_right] at h'
      rw [this, inner_sub_right, h']; ring
    rw [ex 1 (lev 1 h1)] at n1
    rw [ex 6 (lev 6 h6), s6 _ a3, s6 _ a0] at n6
    generalize ⟪x 1 - x 5, x 3 - x 5⟫ = b1 at *
    generalize ⟪x 1 - x 5, x 0 - x 5⟫ = c1 at *
    generalize ⟪x 4 - x 5, x 3 - x 5⟫ = b4 at *
    generalize ⟪x 4 - x 5, x 0 - x 5⟫ = c4 at *
    generalize ⟪x 3 - x 5, x 3 - x 5⟫ = L at *
    generalize ⟪x 0 - x 5, x 0 - x 5⟫ = M at *
    generalize ⟪N, x 3 - x 5⟫ = n at *
    generalize ⟪N, x 0 - x 5⟫ = m at *
    have e1 : b4 * M * n + c4 * L * m = 0 := by field_simp at n6; linarith
    have e2 : b1 * M * n + c1 * L * m < 0 := by
      have := mul_neg_of_neg_of_pos n1 (mul_pos ff gg)
      have e : (b1 / L * n + c1 / M * m) * (L * M) = b1 * M * n + c1 * L * m := by field_simp
      rwa [e] at this
    have e3 : (b1 * c4 - b4 * c1) * (M * n) < 0 := by
      have := mul_neg_of_neg_of_pos e2 g4
      linear_combination this - c1 * e1
    have := neg_of_mul_neg_left e3 (mul_pos gg nf).le
    linarith
  refine IsLocallyRupert.isRupert <| Minimality.Split.LevelCorner.level_corner_euclid2 x 5 2 3 6 4 (x 2 - x 5) (x 3 - x 5) (x 0 - x 5)
    rfl rfl (ne 2 5 (by decide)) (ne 3 5 (by decide)) (ne 0 5 (by decide)) h23 h02 h03 ?_
    (fun i => ⟨e0 i, f0 i⟩) (lev 6 h6) (fp 6 (by decide)) ?_ h4e ?_ ?_
  · intro i h5 h2 h3
    exact gp i (by clear * - h5 h2 h3; revert i; decide)
  · intro i hi
    by_cases h : i ∈ s0x_S24 3
    · left; rw [ez i h]; exact ee
    · have : i = 1 ∨ i = 6 := by clear * - h hi; revert i; decide
      right
      rcases this with rfl | rfl
      · exact ⟨lev 1 h1, fp 1 (by decide), key⟩
      · exact ⟨lev 6 h6, fp 6 (by decide), by rw [s6 _ a3, s6 _ a0]⟩
  · have : ⟪x 4 - x 5, x 3 - x 5⟫ = ⟪x 4 - x 3, x 3 - x 5⟫ + ⟪x 3 - x 5, x 3 - x 5⟫ := by
      rw [← inner_add_left]; congr 1; abel
    linarith
  · intro i h4' h0
    have hi : i ∈ s0x_S24 3 := by by_contra h; exact (ep i h).ne' h0
    have : i = 0 ∨ i = 3 ∨ i = 5 := by clear * - h4' hi; revert i; decide
    rcases this with rfl | rfl | rfl
    · rw [h30]; exact ff.le
    · exact le_refl _
    · rw [sub_self, inner_zero_left]; exact ff.le
end Minimality.Cube5
