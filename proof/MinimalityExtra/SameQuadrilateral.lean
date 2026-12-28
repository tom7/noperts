module

public import MinimalityExtra.IsolatedStatements
public import MinimalityExtra.ParallelogramShadow
public import MinimalityLibrary.Farkas

/-!
# The same quadrilateral in two views

Proof of `SameQuadrilateralInTwoViewsIsRupert`. The outer view tilts by `s`, and the inner copy moves with the velocity `τ` and turns by `q`. The
inequalities at the eight pairs of a corner and a side are those of `SameShadow.isRupert_of_corners`. They have a solution by Gordan's lemma.

- `no_direction`: In a quadrilateral without parallel sides, the corners are not all highest or lowest in the same direction.
- `inner_side`: The forces at a corner push toward the inner side of both lines.
-/

@[expose] public section

namespace MinimalityExtra.SameQuadrilateral

open scoped RealInnerProductSpace
open Finset MinimalityLibrary.Farkas

local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring))

/-- Two vectors perpendicular to the same direction of the screen are parallel on the screen. -/
theorem det3_eq_zero {g p q u : ℝ³} (hg : g ≠ 0) (hu : ⟪g, u⟫ = 0) (hp : ⟪g, p⟫ = 0) (hq : ⟪g, q⟫ = 0) : det3 p q u = 0 := by
  have h : det3 p q u • g = ⟪g, p⟫ • cross q u + ⟪g, q⟫ • cross u p + ⟪g, u⟫ • cross p q := by
    ext i; fin_cases i <;> simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three] <;> ring
  rw [hu, hp, hq, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at h
  exact (smul_eq_zero.1 h).resolve_right hg

/-- The corners of a convex quadrilateral without parallel sides are not all highest or lowest in the direction `g`. -/
theorem no_direction {x : ZMod 4 → ℝ³} {u g : ℝ³} (hx : ∀ i, 0 < det3 (x (i + 1) - x i) (x (i + 2) - x (i + 1)) u)
    (hp : ∀ i, det3 (x (i + 1) - x i) (x (i + 3) - x (i + 2)) u ≠ 0) (hu : ⟪g, u⟫ = 0)
    (h : ∀ i, (∀ j, ⟪g, x i⟫ ≤ ⟪g, x j⟫) ∨ ∀ j, ⟪g, x j⟫ ≤ ⟪g, x i⟫) : g = 0 := by
  by_contra hg
  have e1 : (1 : ZMod 4) + 1 = 2 := rfl
  have e2 : (1 : ZMod 4) + 2 = 3 := rfl
  have e3 : (1 : ZMod 4) + 3 = 0 := rfl
  have e4 : (2 : ZMod 4) + 1 = 3 := rfl
  have e5 : (2 : ZMod 4) + 2 = 0 := rfl
  have e6 : (3 : ZMod 4) + 1 = 0 := rfl
  have e7 : (3 : ZMod 4) + 2 = 1 := rfl
  have h3 : ∀ i, ¬ (⟪g, x i⟫ = ⟪g, x (i + 1)⟫ ∧ ⟪g, x (i + 1)⟫ = ⟪g, x (i + 2)⟫) := fun i ⟨h1, h2⟩ =>
    (hx i).ne' (det3_eq_zero hg hu (by rw [inner_sub_right]; linarith) (by rw [inner_sub_right]; linarith))
  have h4 : ∀ i, ¬ (⟪g, x i⟫ = ⟪g, x (i + 1)⟫ ∧ ⟪g, x (i + 2)⟫ = ⟪g, x (i + 3)⟫) := fun i ⟨h1, h2⟩ =>
    hp i (det3_eq_zero hg hu (by rw [inner_sub_right]; linarith) (by rw [inner_sub_right]; linarith))
  have h5 : ¬ (⟪g, x 0⟫ = ⟪g, x 2⟫ ∧ ⟪g, x 1⟫ = ⟪g, x 3⟫) := fun ⟨h1, h2⟩ => by
    have h6 := det3_eq_zero (p := x 2 - x 0) (q := x 3 - x 1) hg hu (by rw [inner_sub_right]; linarith)
      (by rw [inner_sub_right]; linarith)
    have h7 : 2 * det3 (x 2 - x 0) (x 3 - x 1) u = det3 (x 1 - x 0) (x 2 - x 1) u + det3 (x 2 - x 1) (x 3 - x 2) u +
        det3 (x 3 - x 2) (x 0 - x 3) u + det3 (x 0 - x 3) (x 1 - x 0) u := by coords
    have := hx 0; have := hx 1; have := hx 2; have := hx 3
    simp only [zero_add, e1, e2, e4, e5, e6, e7] at *
    linarith
  have a0 := h3 0; have a1 := h3 1; have a2 := h3 2; have a3 := h3 3
  have b0 := h4 0; have b1 := h4 1
  have c0 := h 0; have c1 := h 1; have c2 := h 2; have c3 := h 3
  simp only [zero_add, e1, e2, e3, e4, e5, e6, e7] at a0 a1 a2 a3 b0 b1
  -- the four numbers take only two values
  have key : ∀ i j, ⟪g, x i⟫ = ⟪g, x j⟫ ∨ ((∀ k, ⟪g, x i⟫ ≤ ⟪g, x k⟫) ∧ ∀ k, ⟪g, x k⟫ ≤ ⟪g, x j⟫) ∨
      ((∀ k, ⟪g, x j⟫ ≤ ⟪g, x k⟫) ∧ ∀ k, ⟪g, x k⟫ ≤ ⟪g, x i⟫) := fun i j => by
    rcases h i with hi | hi <;> rcases h j with hj | hj
    exacts [Or.inl (le_antisymm (hi j) (hj i)), Or.inr (Or.inl ⟨hi, hj⟩), Or.inr (Or.inr ⟨hj, hi⟩), Or.inl (le_antisymm (hj i) (hi j))]
  have two : ∀ i j k, ⟪g, x i⟫ = ⟪g, x j⟫ ∨ ⟪g, x j⟫ = ⟪g, x k⟫ ∨ ⟪g, x i⟫ = ⟪g, x k⟫ := fun i j k => by
    rcases key i j with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1
    · rcases h k with h3 | h3
      exacts [Or.inr (Or.inr (le_antisymm (h1 k) (h3 i))), Or.inr (Or.inl (le_antisymm (h3 j) (h2 k)))]
    · rcases h k with h3 | h3
      exacts [Or.inr (Or.inl (le_antisymm (h1 k) (h3 j))), Or.inr (Or.inr (le_antisymm (h3 i) (h2 k)))]
  have t0 := two 0 1 2; have t1 := two 1 2 3; have t2 := two 2 3 0; have t3 := two 3 0 1
  grind

/-- All corners are on the inner side of the two sides at a corner. -/
theorem inner_side {x : ZMod 4 → ℝ³} {u : ℝ³} (hx : ∀ i, 0 < det3 (x (i + 1) - x i) (x (i + 2) - x (i + 1)) u) (i j : ZMod 4) :
    0 ≤ ⟪cross u (x i - x (i + 3)), x j - x i⟫ ∧ 0 ≤ ⟪cross u (x (i + 1) - x i), x j - x i⟫ := by
  have e1 : i + 3 + 1 = i := by rw [add_assoc]; exact add_zero i
  have e2 : i + 3 + 2 = i + 1 := by rw [add_assoc]; rfl
  have e3 : i + 2 + 1 = i + 3 := by rw [add_assoc]; rfl
  have e4 : i + 2 + 2 = i := by rw [add_assoc]; exact add_zero i
  have h0 := hx i
  have h2 := hx (i + 2)
  have h3 := hx (i + 3)
  rw [e1, e2] at h3
  rw [e3, e4] at h2
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by abel⟩
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
  rcases hk with rfl | rfl | rfl | rfl
  · rw [add_zero, sub_self, inner_zero_right, inner_zero_right]; exact ⟨le_rfl, le_rfl⟩
  · exact ⟨h3.le.trans_eq (by coords), le_of_eq (by coords)⟩
  · exact ⟨h2.le.trans_eq (by coords), h0.le.trans_eq (by coords)⟩
  · exact ⟨le_of_eq (by coords), h3.le.trans_eq (by coords)⟩

theorem _root_.MinimalityExtra.sameQuadrilateralInTwoViewsIsRupert : SameQuadrilateralInTwoViewsIsRupert := by
  intro V x y u t δ L hL hxV hy hV hx hp hd
  have hu : u ≠ 0 := by
    rintro rfl
    have := hx 0
    simp [det3] at this
  -- the heights of the corners in the outer view
  let a : ZMod 4 → ℝ := fun i => ⟪u, x i⟫
  -- the speed of a corner to the inner side of the two sides next to it, for tilts `s`, `q` and a shift `τ`
  let n : ZMod 4 → Bool → ℝ³ := fun i b => cross u (if b then x (i + 1) - x i else x i - x (i + 3))
  let F : ZMod 4 × Bool → (ℝ³ × ℝ³ × ℝ³) →ₗ[ℝ] ℝ := fun k => innerₗ ℝ³ (n k.1 k.2) ∘ₗ
    (a k.1 • LinearMap.fst ℝ _ _ + (LinearMap.fst ℝ _ _ + δ k.1 • LinearMap.snd ℝ _ _) ∘ₗ LinearMap.snd ℝ _ _)
  have hF : ∀ k s τ q, F k (s, τ, q) = ⟪n k.1 k.2, a k.1 • s + (τ + δ k.1 • q)⟫ := fun k s τ q => rfl
  obtain ⟨⟨s, τ, q⟩, h⟩ := gordan F fun c c0 hc => by
    -- forces in balance at the corners
    let f : ZMod 4 → ℝ³ := fun i => c (i, false) • n i false + c (i, true) • n i true
    have hc' : ∀ s τ q, ∑ i, ⟪f i, a i • s + (τ + δ i • q)⟫ = 0 := fun s τ q => by
      have h1 := LinearMap.congr_fun hc (s, τ, q)
      rw [LinearMap.sum_apply, Fintype.sum_prod_type] at h1
      refine Eq.trans (sum_congr rfl fun i _ => ?_) h1
      rw [Fintype.sum_bool, LinearMap.smul_apply, LinearMap.smul_apply, hF, hF, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, add_comm]
      rfl
    have all : ∀ G : ZMod 4 → ℝ, ∑ i, G i = G 0 + G 1 + G 2 + G 3 := fun G => Fin.sum_univ_four G
    let C : ZMod 4 → ℝ := ![
      (a 2 - a 1) * (δ 3 - δ 1) - (a 3 - a 1) * (δ 2 - δ 1), -((a 3 - a 2) * (δ 0 - δ 2) - (a 0 - a 2) * (δ 3 - δ 2)),
      (a 0 - a 3) * (δ 1 - δ 3) - (a 1 - a 3) * (δ 0 - δ 3), -((a 1 - a 0) * (δ 2 - δ 0) - (a 2 - a 0) * (δ 1 - δ 0))]
    have hC : ∀ i, C i ≠ 0 := by
      have d0 := hd 0; have d1 := hd 1; have d2 := hd 2; have d3 := hd 3
      intro i
      fin_cases i
      exacts [sub_ne_zero.2 d1, neg_ne_zero.2 (sub_ne_zero.2 d2), sub_ne_zero.2 d3, neg_ne_zero.2 (sub_ne_zero.2 d0)]
    have hf : ∀ i, C 0 • f i = C i • f 0 := fun i => ext_inner_right ℝ fun z => by
      have h1 := hc' z 0 0; have h2 := hc' 0 z 0; have h3 := hc' 0 0 z
      simp only [all, smul_zero, add_zero, zero_add, inner_smul_right] at h1 h2 h3
      rw [real_inner_smul_left, real_inner_smul_left]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
      rcases hi with rfl | rfl | rfl | rfl
      · rfl
      · change ((a 2 - a 1) * (δ 3 - δ 1) - (a 3 - a 1) * (δ 2 - δ 1)) * _ = -((a 3 - a 2) * (δ 0 - δ 2) - (a 0 - a 2) * (δ 3 - δ 2)) * _
        linear_combination (a 2 * δ 3 - a 3 * δ 2) * h2 + (δ 2 - δ 3) * h1 + (a 3 - a 2) * h3
      · change ((a 2 - a 1) * (δ 3 - δ 1) - (a 3 - a 1) * (δ 2 - δ 1)) * _ = ((a 0 - a 3) * (δ 1 - δ 3) - (a 1 - a 3) * (δ 0 - δ 3)) * _
        linear_combination -((a 1 * δ 3 - a 3 * δ 1) * h2 + (δ 1 - δ 3) * h1 + (a 3 - a 1) * h3)
      · change ((a 2 - a 1) * (δ 3 - δ 1) - (a 3 - a 1) * (δ 2 - δ 1)) * _ = -((a 1 - a 0) * (δ 2 - δ 0) - (a 2 - a 0) * (δ 1 - δ 0)) * _
        linear_combination (a 1 * δ 2 - a 2 * δ 1) * h2 + (δ 1 - δ 2) * h1 + (a 2 - a 1) * h3
    have h0 : f 0 = 0 := by
      refine no_direction hx hp (by simp only [f, n]; coords) fun i => ?_
      have h1 : ∀ j, 0 ≤ C i / C 0 * ⟪f 0, x j - x i⟫ := fun j => by
        have h2 : f i = (C i / C 0) • f 0 := by
          rw [div_eq_inv_mul, mul_smul, ← hf, smul_smul, inv_mul_cancel₀ (hC 0), one_smul]
        rw [← real_inner_smul_left, ← h2, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        exact add_nonneg (mul_nonneg (c0 _) (inner_side hx i j).1) (mul_nonneg (c0 _) (inner_side hx i j).2)
      rcases lt_or_gt_of_ne (div_ne_zero (hC i) (hC 0)) with h2 | h2
      · exact Or.inr fun j => by have := nonpos_of_mul_nonneg_right (h1 j) h2; rw [inner_sub_right] at this; linarith
      · exact Or.inl fun j => by have := nonneg_of_mul_nonneg_right (h1 j) h2; rw [inner_sub_right] at this; linarith
    have h1 : ∀ i, f i = 0 := fun i => by
      have := hf i
      rw [h0, smul_zero] at this
      exact (smul_eq_zero.1 this).resolve_left (hC 0)
    rintro ⟨i, b⟩
    have e1 : i + 3 + 1 = i := by rw [add_assoc]; exact add_zero i
    have e2 : i + 3 + 2 = i + 1 := by rw [add_assoc]; rfl
    have h3 := hx (i + 3)
    rw [e1, e2] at h3
    cases b
    · have h2 : ⟪f i, x (i + 1) - x i⟫ = c (i, false) * det3 (x i - x (i + 3)) (x (i + 1) - x i) u := by
        simp only [f, n, ite_true, Bool.false_eq_true, ite_false]; coords
      rw [h1, inner_zero_left] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_right h3.ne'
    · have h2 : ⟪f i, x (i + 3) - x i⟫ = c (i, true) * det3 (x i - x (i + 3)) (x (i + 1) - x i) u := by
        simp only [f, n, ite_true, Bool.false_eq_true, ite_false]; coords
      rw [h1, inner_zero_left] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_right h3.ne'
  -- the motion
  have e : ∀ p q r, Minimality.det3 p q r = det3 p q r := fun p q r => by
    simp only [Minimality.det3, Minimality.cross]; coords
  refine SameShadow.isRupert_of_corners hL t (cross u s) τ (⟪u, u⟫ • s - q) hu fun v hv => ?_
  rcases hV v hv with ⟨i, rfl⟩ | h1
  · have h3 := hx (i + 3)
    rw [show i + 3 + 1 = i by rw [add_assoc]; exact add_zero i, show i + 3 + 2 = i + 1 by rw [add_assoc]; rfl] at h3
    refine Or.inr ⟨x (i + 3), hxV _, x i, hxV _, x (i + 1), hxV _, δ i, hy i, (e _ _ _).symm ▸ h3, ?_, ?_⟩
    · refine (h (i, false)).trans_eq ?_
      rw [hF, e, e]; simp only [Minimality.cross, n, a, Bool.false_eq_true, ite_false]; coords
    · refine (h (i, true)).trans_eq ?_
      rw [hF, e, e]; simp only [Minimality.cross, n, a, ite_true]; coords
  · exact Or.inl h1

end MinimalityExtra.SameQuadrilateral
