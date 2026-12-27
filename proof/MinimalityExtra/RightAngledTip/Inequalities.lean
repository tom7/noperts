module

public import MinimalityExtra.AllAltitudes
public import MinimalityExtra.CloseView
public import MinimalityExtra.ViewFromVertex

/-!
# Inequalities for a right-angled tip with coordinates below one

Let `x` be a solid with the ten faces of the type of the Septopert, with right angles at the tip `x 6` and with all coordinates `q i l < 1` for `i ≠ l`. Suppose that it is not locally Rupert.

- `RightTip`: these hypotheses, with normals `g i` that are scaled such that the product with `x i - x 6` is 1.
- `rise`, `drop`: the two products that have to be positive for the view from `x k` to `x (3 + i)`.
- `Letters`: what we know about the numbers `q i l`, the products `b i l` of `g i` with the edges at the tip, and the squared lengths `W i`. No geometry is left. Each fact is for all orders `i`, `j`, `k` of the indices.
- `RightTip.letters`: the numbers of a solid satisfy `Letters`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.NonpositiveProduct

open TipPiercing RightAngledTipBounds
open Below (prod)

/-- The hypotheses about the solid: the ten faces, coordinates below one, right angles at the tip, not locally Rupert. The vectors `g i` are the outer normals of the faces at `x i` that are not at the tip. -/
structure RightTip (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (g : Fin 3 → ℝ³) (W : Fin 3 → ℝ) : Prop where
  faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m
  coordinates : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)
  below : ∀ i l, i ≠ l → q i l < 1
  perp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0
  lengths : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2
  normal : ∀ i, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) (g i)
  unit : ∀ i, ⟪g i, ![x 0, x 1, x 2] i - x 6⟫ = 1
  notRupert : ¬ IsLocallyRupert (Finset.univ.image x)

/-- The product of the view `x (3 + i) - x k` with `x (3 + j) - x i`. -/
def rise (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ) (i j k : Fin 3) : ℝ := W j * q i j * q j j - W i * q i i * (1 - q j i) - W k * (1 - q i k) * q j k

/-- The product of the view `x (3 + i) - x k` with `x (3 + i) - x (3 + j)`. -/
def drop (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ) (i j k : Fin 3) : ℝ := W i * q i i * (q i i - q j i) + W j * q i j * (q i j - q j j) - W k * (1 - q i k) * (q i k - q j k)

/-- The facts about the numbers. The number `b i l` is the product of `g i` with the edge from the tip to `x l`. -/
structure Letters (q b : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ) : Prop where
  length : ∀ i, 0 < W i
  pos : ∀ i l, 0 < q i l
  below : ∀ i l, i ≠ l → q i l < 1
  normal : ∀ i l, i ≠ l → b i l < 1
  /-- The vertex `x (3 + j)` is on the face at `x i`. -/
  row : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → q j i + q j j * b i j + q j k * b i k = 1
  altitude : ∀ i l, i ≠ l → 1 ≤ q i i + q i l
  excess : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 1 < q i j + q i k
  /-- The view through two piercing points. -/
  piercing : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → W i * q i i * (q j j + (q j i + q j k - 1)) ≤ W k * ((q i j + q i k - 1) * (q j i + q j k - 1) - q i i * q j j)
  /-- The view close to the direction from `x k` to `x j`. -/
  edge : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ l, 0 < l → l ≤ 1 → 0 < b i j - l * b i k → W j * q j j < l * W k * q j k → b k j ≤ l
  /-- The view from `x k` to `x (3 + i)`. -/
  view : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 ≤ q i i + q i j * b i j - (1 - q i k) * b i k → 0 < rise q W i j k → drop q W i j k ≤ 0

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {g : Fin 3 → ℝ³} {W : Fin 3 → ℝ}

/-- The normals of a `RightTip` are part of a `Solid`. -/
theorem RightTip.solid (R : RightTip x q g W) : ∃ t f, Solid x q t f g := by
  obtain ⟨t, f, g', H⟩ := exists_solid (nine R.faces) R.coordinates
  exact ⟨t, f, { H with g0 := R.normal 0, g1 := R.normal 1, g2 := R.normal 2, ng0 := R.unit 0, ng1 := R.unit 1, ng2 := R.unit 2 }⟩

/-- **From the solid to the numbers.** Why: each fact is one of the views for which the solid would be locally Rupert. -/
theorem RightTip.letters (R : RightTip x q g W) : Letters q (prod x g) W := by
  obtain ⟨t, f, H⟩ := R.solid
  have N := H.nums
  have hN' := not_opens R.notRupert
  have hs := Below.sum_le H.toCap hN'
  refine ⟨Below.length_pos H R.lengths, N.pos, R.below, N.below, fun i j k => N.row, ?_, fun i j k hij hjk hik => N.one hij hjk hik hs, ?_, ?_, ?_⟩
  · exact altitudesForCoordinatesBelowOne x q R.faces R.coordinates R.below R.perp R.notRupert
  · intro i j k hij hjk hik
    have a := (Below.lengths_general H R.below hN' (fun _ => rfl) R.perp R.lengths hij hjk hik).1
    have r1 := N.height' hij hjk hik
    have r2 : 0 < q j i + q j j + q j k - 1 := by linarith [N.height' hij.symm hik hjk]
    rw [sum_three _ hij hjk hik, sum_three _ hij hjk hik] at a
    have e1 := div_mul_cancel₀ (q i i) r1.ne'
    have e2 := div_mul_cancel₀ (q j j) r2.ne'
    generalize q i i / (q i i + q i j + q i k - 1) = c at a e1
    generalize q j j / (q j i + q j j + q j k - 1) = c' at a e2
    have m := mul_le_mul_of_nonneg_right a (mul_pos r1 r2).le
    have l1 : W i * c * ((q i i + q i j + q i k - 1) * (q j i + q j j + q j k - 1)) = W i * q i i * (q j j + (q j i + q j k - 1)) := by
      linear_combination W i * (q j i + q j j + q j k - 1) * e1
    have l2 : W k * (1 - c - c') * ((q i i + q i j + q i k - 1) * (q j i + q j j + q j k - 1)) = W k * ((q i j + q i k - 1) * (q j i + q j k - 1) - q i i * q j j) := by
      linear_combination -W k * (q j i + q j j + q j k - 1) * e1 - W k * (q i i + q i j + q i k - 1) * e2
    rwa [l1, l2] at m
  · intro i j k hij hjk hik l l0 l1 h1 h2
    by_contra! h3
    obtain ⟨n, hn⟩ := R.faces {3, 4, 5} (by decide)
    refine Below.close_right hij hjk hik H hn R.notRupert R.below R.perp R.lengths l0 l1 h1 h2 (.inl ?_)
    rw [N.diag k]; linarith
  · intro i j k hij hjk hik h1 h2
    by_contra! h3
    have a0 : ![x 3, x 4, x 5] i - x 6 = q i i • (![x 0, x 1, x 2] i - x 6) + q i j • (![x 0, x 1, x 2] j - x 6) + q i k • (![x 0, x 1, x 2] k - x 6) := (H.perm hij hjk hik).a0
    have a1 : ![x 3, x 4, x 5] j - x 6 = q j i • (![x 0, x 1, x 2] i - x 6) + q j j • (![x 0, x 1, x 2] j - x 6) + q j k • (![x 0, x 1, x 2] k - x 6) := (H.perm hij hjk hik).a1
    have ei := (real_inner_self_eq_norm_sq _).trans (R.lengths i).symm
    have ej := (real_inner_self_eq_norm_sq _).trans (R.lengths j).symm
    have ek := (real_inner_self_eq_norm_sq _).trans (R.lengths k).symm
    have o1 := R.perp i j hij
    have o2 := R.perp i k hik
    have o3 := R.perp j k hjk
    have o1' := R.perp j i hij.symm
    have o2' := R.perp k i hik.symm
    have o3' := R.perp k j hjk.symm
    have v0 : ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k = q i i • (![x 0, x 1, x 2] i - x 6) + q i j • (![x 0, x 1, x 2] j - x 6) + (q i k - 1) • (![x 0, x 1, x 2] k - x 6) := by
      rw [← sub_sub_sub_cancel_right _ (![x 0, x 1, x 2] k) (x 6), a0]; module
    obtain ⟨n, hn⟩ := R.faces {3, 4, 5} (by decide)
    refine R.notRupert ?_
    rw [← Below.image_perm hij hjk hik]
    refine Below.triangle_first (H.perm hij hjk hik) (top_perm hn i j k hij hjk hik) (a := 0) (b := 1) (c := 0) le_rfl zero_le_one le_rfl (by norm_num) (v := ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k) ?_ ?_ ?_ ?_ (.inl rfl) (.inl ?_) ?_ ?_
    · change ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k = (0 : ℝ) • (![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k) + (1 : ℝ) • (![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k) + (0 : ℝ) • (![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k)
      module
    · change 1 * q i k + 0 * q j k < 1
      linarith [R.below i k hik]
    · change 0 ≤ ⟪g i, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫
      rw [v0, TipPiercing.comb, R.unit]
      unfold prod at h1; linarith
    · have c := less (top_perm hn i j k hij hjk hik) (i := 3) (j := 2) (by decide) (by decide)
      change ⟪n, ![x 0, x 1, x 2] k - x 6⟫ < ⟪n, ![x 3, x 4, x 5] i - x 6⟫ at c
      rw [← sub_sub_sub_cancel_right _ (![x 0, x 1, x 2] k) (x 6), inner_sub_right]; linarith
    · change 0 < ⟪![x 0, x 1, x 2] i - x 6, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫
      rw [v0, TipPiercing.comb, ei, o1, o2]
      linarith [mul_pos (N.pos i i) (Below.length_pos H R.lengths i)]
    · change 0 < ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫
      rw [v0, ← sub_sub_sub_cancel_right _ (![x 0, x 1, x 2] i) (x 6), a1]
      unfold rise at h2
      generalize ![x 0, x 1, x 2] i - x 6 = u₀ at *
      generalize ![x 0, x 1, x 2] j - x 6 = u₁ at *
      generalize ![x 0, x 1, x 2] k - x 6 = u₂ at *
      simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right, ei, ej, ek, o1, o2, o3, o1', o2', o3']
      linarith
    · change 0 < ⟪![x 3, x 4, x 5] i - ![x 3, x 4, x 5] j, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫
      rw [v0, ← sub_sub_sub_cancel_right _ (![x 3, x 4, x 5] j) (x 6), a0, a1]
      unfold drop at h3
      generalize ![x 0, x 1, x 2] i - x 6 = u₀ at *
      generalize ![x 0, x 1, x 2] j - x 6 = u₁ at *
      generalize ![x 0, x 1, x 2] k - x 6 = u₂ at *
      simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right, ei, ej, ek, o1, o2, o3, o1', o2', o3']
      linarith

end MinimalityExtra.NonpositiveProduct
