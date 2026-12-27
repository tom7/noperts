module

public import MinimalityExtra.EdgeMeetsPlaneViews

/-!
# An edge, a kite and two more points: all cases

`locallyRupert_solid`: The solid with the seven points of `EdgeMeetsPlaneViews` is locally Rupert. The cases are: `D` and `E` on different sides of the level plane (`mixed`), and both above it (`up`). The case in which
both have the same place in the level view perpendicular to `O Q` is special (`up_same`, `along_diagonal`).
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.EdgeMeetsPlane

variable {b p q a₁ a₂ c₁ c₂ d₁ d₂ d₃ e₁ e₂ e₃ x₁ z : ℝ} {D E : ℝ³}

theorem exists_large (q0 : 0 < q) (r s : ℝ) : ∃ k : ℝ, b < k * q ∧ (0 < s → r < k * s) := by
  refine ⟨max (b / q) (r / s) + 1, ?_, fun s0 => ?_⟩
  · rw [← div_lt_iff₀ q0]; linarith [le_max_left (b / q) (r / s)]
  · rw [← div_lt_iff₀ s0]; linarith [le_max_right (b / q) (r / s)]

theorem ev_small {r : ℝ} (r0 : 0 < r) (s : ℝ) : ∀ᶠ m in 𝓝[>] (0 : ℝ), m * s < r := by
  refine nhdsWithin_le_nhds ?_
  have c : Continuous fun m : ℝ => m * s := by fun_prop
  exact c.continuousAt.eventually_lt_const (by simpa using r0)

/-! ### Both points above the level plane -/

/-- Seen from the foot, `D` is steeper than `E`. -/
theorem up_first (K : Kite b p q a₁ a₂ c₁ c₂) (ID : In q a₁ a₂ c₁ c₂ d₁ d₂) (IE : In q a₁ a₂ c₁ c₂ e₁ e₂) (d0 : 0 < d₃) (e0 : 0 < e₃) (h : e₃ * d₁ < e₁ * d₃) :
    IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) := by
  have b0 := K.b0; have p0 := K.p0; have q0 := K.q0
  obtain ⟨d1, d2⟩ := ID.d1 K; obtain ⟨e1, e2⟩ := IE.d1 K
  have ho : ∀ v, ∀ᶠ w in Near (pt 0 (-1) 0) v, 0 < T w (pt 0 0 0) (pt e₁ e₂ e₃) (pt d₁ d₂ d₃) := fun v => near_T (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; linarith))
  rcases le_or_gt e₂ d₂ with c | c
  · obtain ⟨k, k1, k2⟩ := exists_large (b := b) q0 (e₃ - d₃) (e₁ - d₁)
    refine upper_view K ID IE d0 e0 (pt k 0 (-1)) ((ho _).mono fun _ k _ _ => k) ?_
    have PB : ∀ᶠ w in Near (pt 0 (-1) 0) (pt k 0 (-1)), ⟪w, pt 0 0 p⟫ < ⟪w, pt 0 0 (-b)⟫ := near_lt (.inr ⟨by simp only [inner_pt]; ring, by simp only [inner_pt]; linarith⟩)
    have BQ : ∀ᶠ w in Near (pt 0 (-1) 0) (pt k 0 (-1)), ⟪w, pt 0 0 (-b)⟫ < ⟪w, pt q 0 0⟫ := near_lt (.inr ⟨by simp only [inner_pt]; ring, by simp only [inner_pt]; linarith⟩)
    have DE : (⟪pt 0 (-1) 0, pt d₁ d₂ d₃⟫ < ⟪pt 0 (-1) 0, pt e₁ e₂ e₃⟫ ∨ ⟪pt 0 (-1) 0, pt d₁ d₂ d₃⟫ = ⟪pt 0 (-1) 0, pt e₁ e₂ e₃⟫ ∧ ⟪pt k 0 (-1), pt d₁ d₂ d₃⟫ < ⟪pt k 0 (-1), pt e₁ e₂ e₃⟫) → 
        ∀ᶠ w in Near (pt 0 (-1) 0) (pt k 0 (-1)), UpperHeights (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) w (pt 0 0 (-b)) (pt 0 0 p) (pt q 0 0) (pt d₁ d₂ d₃) (pt e₁ e₂ e₃) := fun h => by
      filter_upwards [PB, BQ, near_lt h] with w h1 h2 h3 using .inl ⟨h1, h2, .inl h3⟩
    rcases c.lt_or_eq with c | rfl
    · exact DE (.inl (by simp only [inner_pt]; linarith))
    rcases lt_trichotomy e₂ 0 with c | rfl | c
    · filter_upwards [PB, BQ, near_lt (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt q 0 0) (b := pt e₁ e₂ e₃) (.inl (by simp only [inner_pt]; linarith))] with w h1 h2 h3
        using .inl ⟨h1, h2, .inr (.inl h3)⟩
    · -- both points are over the diagonal
      have de : e₁ ≤ d₁ → e₃ < d₃ := fun g => by
        by_contra k; push Not at k
        have := mul_le_mul g k d0.le d1.le
        linarith
      rcases lt_trichotomy e₁ d₁ with g | g | g
      · have k3 := de g.le
        filter_upwards [PB, BQ,
          near_T (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt 0 0 0) (b := pt q 0 0) (c := pt e₁ 0 e₃) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos q0 e0; linarith)),
          near_T (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt q 0 0) (b := pt d₁ 0 d₃) (c := pt e₁ 0 e₃) (.inl (by
            simp only [T_eq, pt_0, pt_1, pt_2]
            have m1 := mul_pos (sub_pos.2 k3) (sub_pos.2 e2); have m2 := mul_pos e0 (sub_pos.2 g); linarith)),
          near_T (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt d₁ 0 d₃) (b := pt 0 0 0) (c := pt e₁ 0 e₃) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; linarith))]
          with w h1 h2 h3 h4 h5
        have cO : pt 0 0 0 ∈ convexHull ℝ (solid b p q a₁ a₂ c₁ c₂ (pt d₁ 0 d₃) (pt e₁ 0 e₃) : Set ℝ³) := by
          rw [foot_eq b0 p0]
          have bp : 0 < b + p := add_pos b0 p0
          exact convex_convexHull ℝ _ (mem_hull (by simp [solid])) (mem_hull (by simp [solid])) (sub_nonneg.2 ((div_le_one bp).2 (by linarith))) (div_pos b0 bp).le (by ring)
        exact .inl ⟨h1, h2, .inr (.inr (.inr (.inr (not_outer cO (mem_hull (by simp [solid])) (mem_hull (by simp [solid])) h3 h4 h5))))⟩
      · exact DE (.inr ⟨by simp only [inner_pt]; ring, by simp only [inner_pt, g]; linarith [de g.le]⟩)
      · exact DE (.inr ⟨by simp only [inner_pt]; ring, by simp only [inner_pt]; linarith [k2 (sub_pos.2 g)]⟩)
    · filter_upwards [PB, BQ, near_lt (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt d₁ e₂ d₃) (b := pt 0 0 p) (.inl (by simp only [inner_pt]; linarith))] with w h1 h2 h3
        using .inl ⟨h1, h2, .inr (.inr (.inl h3))⟩
  · obtain ⟨k, k1, -⟩ := exists_large (b := b) q0 0 0
    refine upper_view K ID IE d0 e0 (pt (-k) 0 1) ((ho _).mono fun _ k _ _ => k) ?_
    filter_upwards [near_lt (u := pt 0 (-1) 0) (v := pt (-k) 0 1) (a := pt q 0 0) (b := pt 0 0 (-b)) (.inr ⟨by simp only [inner_pt]; ring, by simp only [inner_pt]; linarith⟩),
      near_lt (u := pt 0 (-1) 0) (v := pt (-k) 0 1) (a := pt 0 0 (-b)) (b := pt 0 0 p) (.inr ⟨by simp only [inner_pt]; ring, by simp only [inner_pt]; linarith⟩),
      near_lt (u := pt 0 (-1) 0) (v := pt (-k) 0 1) (a := pt e₁ e₂ e₃) (b := pt d₁ d₂ d₃) (.inl (by simp only [inner_pt]; linarith))] with w h1 h2 h3 using .inr (.inl ⟨h1, h2, h3⟩)

/-- Seen from the foot, `E` is on the segment to `D`. So it is hidden. -/
theorem up_tie (K : Kite b p q a₁ a₂ c₁ c₂) (ID : In q a₁ a₂ c₁ c₂ d₁ d₂) (IE : In q a₁ a₂ c₁ c₂ e₁ e₂) (d0 : 0 < d₃) (e0 : 0 < e₃) (h : e₃ * d₁ = e₁ * d₃) (g : e₁ < d₁) :
    IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) := by
  have b0 := K.b0; have p0 := K.p0; have q0 := K.q0
  obtain ⟨e1, e2⟩ := IE.d1 K
  obtain ⟨k, k1, -⟩ := exists_large (b := b) q0 0 0
  have hE : ∀ᶠ w in Near (pt 0 (-1) 0) (pt k 0 (-1)), ¬ Outer (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) w (pt e₁ e₂ e₃) := by
    filter_upwards [
      near_T (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt 0 0 (-b)) (b := pt d₁ d₂ d₃) (c := pt e₁ e₂ e₃) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos b0 (sub_pos.2 g); linarith)),
      near_T (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt d₁ d₂ d₃) (b := pt 0 0 p) (c := pt e₁ e₂ e₃) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos p0 (sub_pos.2 g); linarith)),
      near_T (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt 0 0 p) (b := pt 0 0 (-b)) (c := pt e₁ e₂ e₃) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos (add_pos b0 p0) e1; linarith))]
      with w h1 h2 h3 using not_outer (mem_hull (by simp [solid])) (mem_hull (by simp [solid])) (mem_hull (by simp [solid])) h1 h2 h3
  refine upper_view K ID IE d0 e0 (pt k 0 (-1)) (hE.mono fun w k _ o => absurd o k) ?_
  filter_upwards [hE, near_lt (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt 0 0 p) (b := pt 0 0 (-b)) (.inr ⟨by simp only [inner_pt]; ring, by simp only [inner_pt]; linarith⟩),
    near_lt (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt 0 0 (-b)) (b := pt q 0 0) (.inr ⟨by simp only [inner_pt]; ring, by simp only [inner_pt]; linarith⟩)] with w h1 h2 h3
    using .inl ⟨h2, h3, .inr (.inr (.inr (.inr h1)))⟩

/-- The view along the diagonal `O Q`, tilted. The two points have the same image in the level view perpendicular to `O Q`, and they are not lower than `P`. -/
theorem along_diagonal (K : Kite b p q a₁ a₂ c₁ c₂) (ID : In q a₁ a₂ c₁ c₂ x₁ d₂) (IE : In q a₁ a₂ c₁ c₂ x₁ e₂) (d0 : 0 < d₂) (e0 : e₂ < 0) (pz : p ≤ z) (hb : q * (q - x₁) ≤ z * b) :
    IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z)) := by
  have b0 := K.b0; have p0 := K.p0; have q0 := K.q0; have A2 := K.a0; have C2 := K.c0
  obtain ⟨a1, a1'⟩ := K.a1; obtain ⟨c1, c1'⟩ := K.c1; obtain ⟨x1, x1'⟩ := ID.d1 K
  have dA := (ID.d2 K).2; have eC := (IE.d2 K).1
  have z0 : 0 < z := p0.trans_le pz
  have main : ∀ m κ : ℝ, 0 < m → m * (q - x₁) < z → (∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 κ 0),
      (⟪w, pt 0 0 (-b)⟫ < ⟪w, pt a₁ a₂ 0⟫ ∧ ⟪w, pt 0 0 (-b)⟫ < ⟪w, pt c₁ (-c₂) 0⟫ ∧ ⟪w, pt c₁ (-c₂) 0⟫ < ⟪w, pt x₁ e₂ z⟫ ∧ ⟪w, pt x₁ e₂ z⟫ < ⟪w, pt x₁ d₂ z⟫) ∨
      (⟪w, pt 0 0 (-b)⟫ < ⟪w, pt a₁ a₂ 0⟫ ∧ ⟪w, pt 0 0 (-b)⟫ < ⟪w, pt c₁ (-c₂) 0⟫ ∧ ⟪w, pt a₁ a₂ 0⟫ < ⟪w, pt x₁ d₂ z⟫ ∧ ⟪w, pt x₁ d₂ z⟫ < ⟪w, pt x₁ e₂ z⟫) ∨
      (⟪w, pt x₁ d₂ z⟫ < ⟪w, pt a₁ a₂ 0⟫ ∧ ⟪w, pt x₁ d₂ z⟫ < ⟪w, pt c₁ (-c₂) 0⟫ ∧ ⟪w, pt x₁ e₂ z⟫ < ⟪w, pt a₁ a₂ 0⟫ ∧ ⟪w, pt x₁ e₂ z⟫ < ⟪w, pt c₁ (-c₂) 0⟫ ∧
        (⟪w, pt a₁ a₂ 0⟫ < ⟪w, pt 0 0 (-b)⟫ ∨ ⟪w, pt c₁ (-c₂) 0⟫ < ⟪w, pt 0 0 (-b)⟫))) →
      IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z)) := by
    intro m κ m0 mq hh
    have mx := mul_pos m0 x1
    have mc := mul_pos m0 c1
    have ma := mul_pos m0 a1
    -- the points `D`, `E` are higher on the screen than all others
    have GA : 0 < z + m * x₁ - m * a₁ := by have := mul_pos m0 (sub_pos.2 a1'); linarith
    have GC : 0 < z + m * x₁ - m * c₁ := by have := mul_pos m0 (sub_pos.2 c1'); linarith
    have GQ : 0 < z + m * x₁ - m * q := by linarith
    have GP : 0 < z + m * x₁ - p := by linarith
    have GB : 0 < z + m * x₁ + b := by linarith
    have DE : 0 < d₂ - e₂ := by linarith
    have t : ∀ {x y z' x' y' z'' x3 y3 z3 : ℝ}, 0 < (y' - y) * (z3 - z' + m * (x3 - x)) - (z'' - z' + m * (x' - x)) * (y3 - y) →
        ∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 κ 0), 0 < T w (pt x y z') (pt x' y' z'') (pt x3 y3 z3) := fun h => near_T (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; linarith))
    have nc := solid_not_collinear (a₁ := a₁) (a₂ := a₂) (c₁ := c₁) (c₂ := c₂) (D := pt x₁ d₂ z) (E := pt x₁ e₂ z) (show -b < p by linarith) K.q0.ne'
    have cov : ∀ x ∈ solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z), x = pt 0 0 p ∨ x = pt q 0 0 ∨ x = pt 0 0 (-b) ∨ x = pt a₁ a₂ 0 ∨ x = pt x₁ d₂ z ∨ x = pt x₁ e₂ z ∨ x = pt c₁ (-c₂) 0 := by
      intro x hx; simp only [solid, mem_insert, mem_singleton] at hx; tauto
    have mB : pt 0 0 (-b) ∈ solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z) := by simp [solid]
    have mD : pt x₁ d₂ z ∈ solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z) := by simp [solid]
    have mE : pt x₁ e₂ z ∈ solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z) := by simp [solid]
    generalize solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z) = V at *
    refine locallyRupert_of_near nc (u := pt 1 0 (-m)) (v := pt 0 κ 0) ?_
    have s1 : ∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 κ 0), 0 < T w (pt 0 0 (-b)) (pt a₁ a₂ 0) (pt x₁ d₂ z) := t (by have := mul_pos (sub_pos.2 dA) GB; have := mul_pos d0 GA; linarith)
    have s2 : ∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 κ 0), 0 < T w (pt 0 0 (-b)) (pt a₁ a₂ 0) (pt x₁ e₂ z) := t (by have := mul_pos A2 GB; have := mul_pos (add_pos ma b0) (neg_pos.2 e0); linarith)
    have s3 : ∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 κ 0), 0 < T w (pt 0 0 (-b)) (pt a₁ a₂ 0) (pt c₁ (-c₂) 0) := t (by have := mul_pos A2 (add_pos mc b0); have := mul_pos (add_pos ma b0) C2; linarith)
    have s4 : ∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 κ 0), 0 < T w (pt 0 0 (-b)) (pt x₁ d₂ z) (pt x₁ e₂ z) := t (by have := mul_pos DE GB; linarith)
    have s5 : ∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 κ 0), 0 < T w (pt 0 0 (-b)) (pt x₁ d₂ z) (pt c₁ (-c₂) 0) := t (by have := mul_pos d0 (add_pos mc b0); have := mul_pos GB C2; linarith)
    have s6 : ∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 κ 0), 0 < T w (pt 0 0 (-b)) (pt x₁ e₂ z) (pt c₁ (-c₂) 0) := t (by have := mul_pos (sub_pos.2 eC) GB; have := mul_pos (neg_pos.2 e0) GC; linarith)
    have s7 : ∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 κ 0), 0 < T w (pt a₁ a₂ 0) (pt x₁ d₂ z) (pt x₁ e₂ z) := t (by have := mul_pos DE GA; linarith)
    have s8 : ∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 κ 0), 0 < T w (pt a₁ a₂ 0) (pt x₁ d₂ z) (pt c₁ (-c₂) 0) := t (by have := mul_pos GA (add_pos C2 d0); have := mul_pos (sub_pos.2 dA) GC; linarith)
    have s9 : ∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 κ 0), 0 < T w (pt a₁ a₂ 0) (pt x₁ e₂ z) (pt c₁ (-c₂) 0) := t (by have := mul_pos GA (sub_pos.2 eC); have := mul_pos (sub_pos.2 (e0.trans A2)) GC; linarith)
    have s10 : ∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 κ 0), 0 < T w (pt x₁ d₂ z) (pt x₁ e₂ z) (pt c₁ (-c₂) 0) := t (by have := mul_pos DE GC; linarith)
    -- `P` and `Q` are in the triangle `B D E`
    have hid : ∀ {x z' : ℝ}, 0 < z' + m * x + b → 0 < z + m * x₁ - (z' + m * x) → ∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 κ 0), ¬ Outer V w (pt x 0 z') := fun {x z'} h1 h2 => by
      filter_upwards [
        t (x := 0) (y := 0) (z' := -b) (x' := x₁) (y' := d₂) (z'' := z) (x3 := x) (y3 := 0) (z3 := z') (by have := mul_pos d0 h1; linarith),
        t (x := x₁) (y := d₂) (z' := z) (x' := x₁) (y' := e₂) (z'' := z) (x3 := x) (y3 := 0) (z3 := z') (by have := mul_pos DE h2; linarith),
        t (x := x₁) (y := e₂) (z' := z) (x' := 0) (y' := 0) (z'' := -b) (x3 := x) (y3 := 0) (z3 := z') (by have := mul_pos (neg_pos.2 e0) h1; linarith)]
        with w k1 k2 k3 using not_outer (mem_hull mB) (mem_hull mD) (mem_hull mE) k1 k2 k3
    have hP := hid (x := 0) (z' := p) (by linarith) (by linarith)
    have hQ := hid (x := q) (z' := 0) (by have := mul_pos m0 q0; linarith) (by linarith)
    filter_upwards [hh, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, hP, hQ] with w hh s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 hP hQ
    have F : Flat w (pt 0 0 (-b)) (pt a₁ a₂ 0) (pt x₁ d₂ z) (pt x₁ e₂ z) ∧ Flat w (pt 0 0 (-b)) (pt a₁ a₂ 0) (pt x₁ d₂ z) (pt c₁ (-c₂) 0) ∧ Flat w (pt 0 0 (-b)) (pt a₁ a₂ 0) (pt x₁ e₂ z) (pt c₁ (-c₂) 0) ∧
        Flat w (pt 0 0 (-b)) (pt x₁ d₂ z) (pt x₁ e₂ z) (pt c₁ (-c₂) 0) ∧ Flat w (pt a₁ a₂ 0) (pt x₁ d₂ z) (pt x₁ e₂ z) (pt c₁ (-c₂) 0) := by
      unfold Flat
      rcases hh with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5 | h5⟩
      all_goals
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals constructor <;> rintro ⟨k1, k2, k3, k4⟩ <;> linarith
    obtain ⟨F1, F2, F3, F4, F5⟩ := F
    exact oneTop_of_five (fun x hx ox => by
        rcases cov x hx with rfl | rfl | h
        · exact absurd ox hP
        · exact absurd ox hQ
        · exact h) (fun _ _ => s1.le) (fun _ _ => s2.le) (fun _ => s3.le) (fun _ _ => s4.le) (fun _ => s5.le) (fun _ => s6.le) (fun _ _ _ => s7.le) (fun _ _ => s8.le)
      (fun _ _ => s9.le) (fun _ _ => s10.le) (fun _ _ _ => F1) (fun _ _ => F2) (fun _ _ => F3) (fun _ _ => F4) fun _ _ _ => F5
  by_cases h : x₁ ≤ a₁ ∧ x₁ ≤ c₁
  · -- tilt until `B` is higher than one of `A`, `C`
    obtain ⟨r, r0, rq, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < q ∧ (r = a₁ ∨ r = c₁) := ⟨a₁, a1, a1', .inl rfl⟩
    obtain ⟨m, m1, m2⟩ := exists_between (show r / b < z / (q - x₁) by
      rw [div_lt_div_iff₀ b0 (sub_pos.2 x1')]; have := mul_pos (sub_pos.2 rq) (sub_pos.2 x1'); linarith)
    rw [div_lt_iff₀ b0] at m1
    rw [lt_div_iff₀ (sub_pos.2 x1')] at m2
    have m0 : 0 < m := pos_of_mul_pos_left (r0.trans m1) b0.le
    have mz := mul_pos m0 z0
    refine main m 0 m0 m2 ?_
    have lt : ∀ {x y z' x' y' z'' : ℝ}, x - m * z' < x' - m * z'' → ∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 0 0), ⟪w, pt x y z'⟫ < ⟪w, pt x' y' z''⟫ := fun h => near_lt (.inl (by simp only [inner_pt]; linarith))
    have hB : ∀ᶠ w in Near (pt 1 0 (-m)) (pt 0 0 0), ⟪w, pt a₁ a₂ 0⟫ < ⟪w, pt 0 0 (-b)⟫ ∨ ⟪w, pt c₁ (-c₂) 0⟫ < ⟪w, pt 0 0 (-b)⟫ := by
      rcases hr with rfl | rfl
      · exact (lt (by linarith)).mono fun _ => .inl
      · exact (lt (by linarith)).mono fun _ => .inr
    filter_upwards [hB, lt (x := x₁) (y := d₂) (z' := z) (x' := a₁) (y' := a₂) (z'' := 0) (by linarith [h.1]), lt (x := x₁) (y := d₂) (z' := z) (x' := c₁) (y' := -c₂) (z'' := 0) (by linarith [h.2]),
      lt (x := x₁) (y := e₂) (z' := z) (x' := a₁) (y' := a₂) (z'' := 0) (by linarith [h.1]), lt (x := x₁) (y := e₂) (z' := z) (x' := c₁) (y' := -c₂) (z'' := 0) (by linarith [h.2])]
      with w h0 h1 h2 h3 h4 using .inr (.inr ⟨h1, h2, h3, h4, h0⟩)
  · -- a small tilt
    have small : ∀ r, 0 < r → r < x₁ → ∃ m : ℝ, 0 < m ∧ m * b < r ∧ m * z < x₁ - r ∧ m * (q - x₁) < z := fun r r0 r1 => by
      obtain ⟨m, ⟨h1, h2, h3⟩, m0⟩ := (((ev_small r0 b).and ((ev_small (sub_pos.2 r1) z).and (ev_small z0 (q - x₁)))).and self_mem_nhdsWithin).exists
      exact ⟨m, m0, h1, h2, h3⟩
    rcases le_or_gt c₁ a₁ with ca | ca
    · have cx : c₁ < x₁ := by by_contra k; push Not at k; exact h ⟨k.trans ca, k⟩
      obtain ⟨m, m0, m1, m2, m3⟩ := small c₁ c1 cx
      refine main m 1 m0 m3 ?_
      filter_upwards [near_lt (u := pt 1 0 (-m)) (v := pt 0 1 0) (a := pt 0 0 (-b)) (b := pt a₁ a₂ 0) (.inl (by simp only [inner_pt]; linarith)),
        near_lt (u := pt 1 0 (-m)) (v := pt 0 1 0) (a := pt 0 0 (-b)) (b := pt c₁ (-c₂) 0) (.inl (by simp only [inner_pt]; linarith)),
        near_lt (u := pt 1 0 (-m)) (v := pt 0 1 0) (a := pt c₁ (-c₂) 0) (b := pt x₁ e₂ z) (.inl (by simp only [inner_pt]; linarith)),
        near_lt (u := pt 1 0 (-m)) (v := pt 0 1 0) (a := pt x₁ e₂ z) (b := pt x₁ d₂ z) (.inr ⟨by simp only [inner_pt]; ring, by simp only [inner_pt]; linarith⟩)]
        with w h1 h2 h3 h4 using .inl ⟨h1, h2, h3, h4⟩
    · have ax : a₁ < x₁ := by by_contra k; push Not at k; exact h ⟨k, k.trans ca.le⟩
      obtain ⟨m, m0, m1, m2, m3⟩ := small a₁ a1 ax
      refine main m (-1) m0 m3 ?_
      filter_upwards [near_lt (u := pt 1 0 (-m)) (v := pt 0 (-1) 0) (a := pt 0 0 (-b)) (b := pt a₁ a₂ 0) (.inl (by simp only [inner_pt]; linarith)),
        near_lt (u := pt 1 0 (-m)) (v := pt 0 (-1) 0) (a := pt 0 0 (-b)) (b := pt c₁ (-c₂) 0) (.inl (by simp only [inner_pt]; linarith)),
        near_lt (u := pt 1 0 (-m)) (v := pt 0 (-1) 0) (a := pt a₁ a₂ 0) (b := pt x₁ d₂ z) (.inl (by simp only [inner_pt]; linarith)),
        near_lt (u := pt 1 0 (-m)) (v := pt 0 (-1) 0) (a := pt x₁ d₂ z) (b := pt x₁ e₂ z) (.inr ⟨by simp only [inner_pt]; ring, by simp only [inner_pt]; linarith⟩)]
        with w h1 h2 h3 h4 using .inr (.inl ⟨h1, h2, h3, h4⟩)

/-- The two points have the same image in the level view perpendicular to `O Q`. -/
theorem up_same (K : Kite b p q a₁ a₂ c₁ c₂) (ID : In q a₁ a₂ c₁ c₂ x₁ d₂) (IE : In q a₁ a₂ c₁ c₂ x₁ e₂) (z0 : 0 < z) (h : e₂ < d₂) :
    IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z)) := by
  have b0 := K.b0; have p0 := K.p0; have q0 := K.q0
  obtain ⟨x1, x1'⟩ := ID.d1 K
  have δ : 0 < d₂ - e₂ := sub_pos.2 h
  -- the order after a tilt
  have DE : ∀ k m : ℝ, 0 < k * z - m * x₁ → ∀ᶠ w in Near (pt 0 (-1) 0) (pt k 0 m), 0 < T w (pt 0 0 0) (pt x₁ d₂ z) (pt x₁ e₂ z) := fun k m h => near_T (.inr ⟨by simp only [T_eq, pt_0, pt_1, pt_2]; ring, by
    simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos δ h; linarith⟩)
  have ED : ∀ k m : ℝ, k * z - m * x₁ < 0 → ∀ᶠ w in Near (pt 0 (-1) 0) (pt k 0 m), 0 < T w (pt 0 0 0) (pt x₁ e₂ z) (pt x₁ d₂ z) := fun k m h => near_T (.inr ⟨by simp only [T_eq, pt_0, pt_1, pt_2]; ring, by
    simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos δ (neg_pos.2 h); linarith⟩)
  have tie : ∀ {k m x z' x' z'' : ℝ}, k * x + m * z' < k * x' + m * z'' → ∀ᶠ w in Near (pt 0 (-1) 0) (pt k 0 m), ⟪w, pt x 0 z'⟫ < ⟪w, pt x' 0 z''⟫ := fun h =>
    near_lt (.inr ⟨by simp only [inner_pt]; ring, by simp only [inner_pt]; linarith⟩)
  have str : ∀ {k m x y z' x' y' z'' : ℝ}, y' < y → ∀ᶠ w in Near (pt 0 (-1) 0) (pt k 0 m), ⟪w, pt x y z'⟫ < ⟪w, pt x' y' z''⟫ := fun h =>
    near_lt (.inl (by simp only [inner_pt]; linarith))
  have cO : pt 0 0 0 ∈ convexHull ℝ (solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z) : Set ℝ³) := by
    rw [foot_eq b0 p0]
    have bp : 0 < b + p := add_pos b0 p0
    exact convex_convexHull ℝ _ (mem_hull (by simp [solid])) (mem_hull (by simp [solid])) (sub_nonneg.2 ((div_le_one bp).2 (by linarith))) (div_pos b0 bp).le (by ring)
  have mP : pt 0 0 p ∈ solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z) := by simp [solid]
  have mQ : pt q 0 0 ∈ solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z) := by simp [solid]
  have mD : pt x₁ d₂ z ∈ solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z) := by simp [solid]
  have mE : pt x₁ e₂ z ∈ solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z) := by simp [solid]
  by_cases same : d₂ < 0 ∨ 0 < e₂
  · obtain ⟨k, k1, -⟩ := exists_large (b := b) q0 0 0
    have k0 : 0 < k := pos_of_mul_pos_left (b0.trans k1) q0.le
    rw [solid_swap]
    refine upper_view K IE ID z0 z0 (pt k 0 (-1)) ((DE k (-1) (by have := mul_pos k0 z0; linarith)).mono fun _ k _ _ => k) ?_
    rcases same with g | g
    · filter_upwards [tie (k := k) (m := -1) (x := 0) (z' := p) (x' := 0) (z'' := -b) (by linarith), tie (k := k) (m := -1) (x := 0) (z' := -b) (x' := q) (z'' := 0) (by linarith),
        str (k := k) (m := -1) (x := q) (y := 0) (z' := 0) (x' := x₁) (y' := d₂) (z'' := z) g] with w h1 h2 h3 using .inl ⟨h1, h2, .inr (.inl h3)⟩
    · filter_upwards [tie (k := k) (m := -1) (x := 0) (z' := p) (x' := 0) (z'' := -b) (by linarith), tie (k := k) (m := -1) (x := 0) (z' := -b) (x' := q) (z'' := 0) (by linarith),
        str (k := k) (m := -1) (x := x₁) (y := e₂) (z' := z) (x' := 0) (y' := 0) (z'' := p) g] with w h1 h2 h3 using .inl ⟨h1, h2, .inr (.inr (.inl h3))⟩
  push Not at same
  obtain ⟨d0, e0⟩ := same
  rcases lt_or_ge z p with zp | zp
  · -- one of the two points is hidden by the line from the other one to `P`
    obtain ⟨k, -, k2⟩ := exists_large (b := b) q0 x₁ (p - z)
    have k2 := k2 (sub_pos.2 zp)
    have k0 : 0 < k := pos_of_mul_pos_left (x1.trans k2) (sub_pos.2 zp).le
    have kz := mul_pos k0 z0
    rcases e0.lt_or_eq with e0 | rfl
    · have hD : ∀ᶠ w in Near (pt 0 (-1) 0) (pt (-k) 0 1), ¬ Outer (solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z)) w (pt x₁ d₂ z) := by
        filter_upwards [ED (-k) 1 (by linarith),
          near_T (u := pt 0 (-1) 0) (v := pt (-k) 0 1) (a := pt x₁ e₂ z) (b := pt 0 0 p) (c := pt x₁ d₂ z) (.inr ⟨by simp only [T_eq, pt_0, pt_1, pt_2]; ring, by
            simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos δ (sub_pos.2 k2); linarith⟩),
          near_T (u := pt 0 (-1) 0) (v := pt (-k) 0 1) (a := pt 0 0 p) (b := pt 0 0 0) (c := pt x₁ d₂ z) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos p0 x1; linarith))]
          with w h1 h2 h3 using not_outer cO (mem_hull mE) (mem_hull mP) h1 h2 h3
      refine upper_view K ID IE z0 z0 (pt (-k) 0 1) (hD.mono fun _ k o _ => absurd o k) ?_
      filter_upwards [hD, tie (k := -k) (m := 1) (x := 0) (z' := -b) (x' := 0) (z'' := p) (by linarith), str (k := -k) (m := 1) (x := q) (y := 0) (z' := 0) (x' := x₁) (y' := e₂) (z'' := z) e0]
        with w h1 h2 h3 using .inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3⟩))))
    · have hE : ∀ᶠ w in Near (pt 0 (-1) 0) (pt k 0 (-1)), 0 < T w (pt 0 0 0) (pt x₁ d₂ z) (pt x₁ 0 z) := DE k (-1) (by linarith)
      have hE' : ∀ᶠ w in Near (pt 0 (-1) 0) (pt k 0 (-1)), ¬ Outer (solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ 0 z)) w (pt x₁ 0 z) := by
        filter_upwards [hE,
          near_T (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt x₁ d₂ z) (b := pt 0 0 p) (c := pt x₁ 0 z) (.inr ⟨by simp only [T_eq, pt_0, pt_1, pt_2]; ring, by
            simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos δ (sub_pos.2 k2); linarith⟩),
          near_T (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt 0 0 p) (b := pt 0 0 0) (c := pt x₁ 0 z) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos p0 x1; linarith))]
          with w h1 h2 h3 using not_outer cO (mem_hull mD) (mem_hull mP) h1 h2 h3
      refine upper_view K ID IE z0 z0 (pt k 0 (-1)) (hE'.mono fun _ k _ o => absurd o k) ?_
      filter_upwards [hE', tie (k := k) (m := -1) (x := 0) (z' := p) (x' := 0) (z'' := -b) (by linarith), str (k := k) (m := -1) (x := x₁) (y := d₂) (z' := z) (x' := q) (y' := 0) (z'' := 0) h]
        with w h1 h2 h3 using .inr (.inr (.inr (.inr (.inr ⟨h1, h2, h3⟩))))
  -- one of the two points is over the diagonal
  have zero : d₂ = 0 ∨ e₂ = 0 → IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z)) := by
    intro g
    obtain ⟨k, k1, k0⟩ := ((ev_small x1 z).and self_mem_nhdsWithin).exists
    have k0 : 0 < k := k0
    have kx := mul_pos k0 x1
    have kq := mul_pos k0 q0
    rcases g with rfl | rfl
    · refine upper_view K ID IE z0 z0 (pt k 0 1) ((ED k 1 (by linarith)).mono fun _ k _ _ => k) ?_
      filter_upwards [tie (k := k) (m := 1) (x := 0) (z' := -b) (x' := q) (z'' := 0) (by linarith), str (k := k) (m := 1) (x := q) (y := 0) (z' := 0) (x' := x₁) (y' := e₂) (z'' := z) h,
        tie (k := k) (m := 1) (x := 0) (z' := -b) (x' := 0) (z'' := p) (by linarith), tie (k := k) (m := 1) (x := 0) (z' := p) (x' := x₁) (z'' := z) (by linarith),
        str (k := k) (m := 1) (x := x₁) (y := 0) (z' := z) (x' := x₁) (y' := e₂) (z'' := z) h] with w h1 h2 h3 h4 h5 using .inr (.inr (.inl ⟨h1, h2, h3, h4, h5⟩))
    · rw [solid_swap]
      refine upper_view K IE ID z0 z0 (pt (-k) 0 (-1)) ((DE (-k) (-1) (by linarith)).mono fun _ k _ _ => k) ?_
      filter_upwards [tie (k := -k) (m := -1) (x := q) (z' := 0) (x' := 0) (z'' := -b) (by linarith), str (k := -k) (m := -1) (x := x₁) (y := d₂) (z' := z) (x' := q) (y' := 0) (z'' := 0) h,
        tie (k := -k) (m := -1) (x := 0) (z' := p) (x' := 0) (z'' := -b) (by linarith), tie (k := -k) (m := -1) (x := x₁) (z' := z) (x' := 0) (z'' := p) (by linarith),
        str (k := -k) (m := -1) (x := x₁) (y := d₂) (z' := z) (x' := x₁) (y' := 0) (z'' := z) h] with w h1 h2 h3 h4 h5 using .inr (.inr (.inr (.inl ⟨h1, h2, h3, h4, h5⟩)))
  rcases d0.eq_or_lt with g | d0
  · exact zero (.inl g.symm)
  rcases e0.eq_or_lt with g | e0
  · exact zero (.inr g)
  rcases le_or_gt (q * (q - x₁)) (z * b) with zb | zb
  · exact along_diagonal K ID IE d0 e0 zp zb
  -- `D` is hidden by the line from `E` to `Q`
  obtain ⟨k, k1, k2⟩ := exists_between (show b / q < (q - x₁) / z by rw [div_lt_div_iff₀ q0 z0]; linarith)
  rw [div_lt_iff₀ q0] at k1
  rw [lt_div_iff₀ z0] at k2
  have k0 : 0 < k := pos_of_mul_pos_left (b0.trans k1) q0.le
  have hD : ∀ᶠ w in Near (pt 0 (-1) 0) (pt k 0 (-1)), ¬ Outer (solid b p q a₁ a₂ c₁ c₂ (pt x₁ d₂ z) (pt x₁ e₂ z)) w (pt x₁ d₂ z) := by
    filter_upwards [
      near_T (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt x₁ e₂ z) (b := pt 0 0 0) (c := pt x₁ d₂ z) (.inr ⟨by simp only [T_eq, pt_0, pt_1, pt_2]; ring, by
        simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos δ (add_pos (mul_pos k0 z0) x1); linarith⟩),
      near_T (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt 0 0 0) (b := pt q 0 0) (c := pt x₁ d₂ z) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos q0 z0; linarith)),
      near_T (u := pt 0 (-1) 0) (v := pt k 0 (-1)) (a := pt q 0 0) (b := pt x₁ e₂ z) (c := pt x₁ d₂ z) (.inr ⟨by simp only [T_eq, pt_0, pt_1, pt_2]; ring, by
        simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos δ (sub_pos.2 k2); linarith⟩)]
      with w h1 h2 h3 using not_outer (mem_hull mE) cO (mem_hull mQ) h1 h2 h3
  refine upper_view K ID IE z0 z0 (pt k 0 (-1)) (hD.mono fun _ k o _ => absurd o k) ?_
  filter_upwards [hD, tie (k := k) (m := -1) (x := 0) (z' := p) (x' := 0) (z'' := -b) (by linarith), tie (k := k) (m := -1) (x := 0) (z' := -b) (x' := q) (z'' := 0) (by linarith)]
    with w h1 h2 h3 using .inl ⟨h2, h3, .inr (.inr (.inr (.inl h1)))⟩

theorem up (K : Kite b p q a₁ a₂ c₁ c₂) (ID : In q a₁ a₂ c₁ c₂ d₁ d₂) (IE : In q a₁ a₂ c₁ c₂ e₁ e₂) (d0 : 0 < d₃) (e0 : 0 < e₃) (ne : pt d₁ d₂ d₃ ≠ pt e₁ e₂ e₃) :
    IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) := by
  rcases lt_trichotomy (e₃ * d₁) (e₁ * d₃) with h | h | h
  · exact up_first K ID IE d0 e0 h
  · rcases lt_trichotomy e₁ d₁ with g | rfl | g
    · exact up_tie K ID IE d0 e0 h g
    · obtain rfl : e₃ = d₃ := mul_right_cancel₀ (IE.d1 K).1.ne' (by linarith)
      rcases lt_trichotomy e₂ d₂ with g | rfl | g
      · exact up_same K ID IE d0 g
      · exact absurd rfl ne
      · rw [solid_swap]; exact up_same K IE ID d0 g
    · rw [solid_swap]; exact up_tie K IE ID e0 d0 (by linarith) g
  · rw [solid_swap]; exact up_first K IE ID e0 d0 (by linarith)

/-! ### One point above, one below -/

/-- Both points are over the triangle `O A Q`. -/
theorem side (K : Kite b p q a₁ a₂ c₁ c₂) (ID : In q a₁ a₂ c₁ c₂ d₁ d₂) (IE : In q a₁ a₂ c₁ c₂ e₁ e₂) (d0 : 0 ≤ d₃) (e0 : e₃ ≤ 0) (d2 : 0 ≤ d₂) (e2 : 0 ≤ e₂) :
    IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) := by
  have b0 := K.b0; have p0 := K.p0; have q0 := K.q0; have A2 := K.a0; have C2 := K.c0
  obtain ⟨a1, a1'⟩ := K.a1; obtain ⟨c1, c1'⟩ := K.c1; obtain ⟨x1, x1'⟩ := ID.d1 K; obtain ⟨y1, y1'⟩ := IE.d1 K
  have hA := K.a; have hC := K.c
  rcases le_or_gt (a₂ * c₂) (a₁ * c₁) with h | h
  · obtain ⟨η, ⟨h1, h2⟩, η0⟩ := (((ev_small (sub_pos.2 ID.oa) d₂).and (ev_small (sub_pos.2 IE.oa) e₂)).and self_mem_nhdsWithin).exists
    have η0 : 0 < η := η0
    have m1 := mul_pos η0 a1; have m2 := mul_pos η0 c1; have m3 := mul_pos a1 a1; have m4 := mul_pos A2 A2; have m5 := mul_pos η0 (sub_pos.2 a1'); have m6 := mul_pos η0 (sub_pos.2 c1')
    have m7 := mul_pos a1 (sub_pos.2 c1'); have m8 := mul_pos A2 C2
    have w0 : 0 < a₁ + η := by linarith
    have n1 := mul_nonneg w0.le d2; have n2 := mul_nonneg w0.le e2; have n3 := mul_pos A2 (sub_pos.2 x1'); have n4 := mul_pos A2 (sub_pos.2 y1')
    refine middle_view K ID IE d0 e0 (w₁ := a₁ + η) (w₂ := a₂) (by linarith) (by linarith) (by linarith) (by linarith) 0 ?_
    filter_upwards [near_lt (u := pt a₂ (-(a₁ + η)) 0) (v := 0) (a := pt 0 0 (-b)) (b := pt d₁ d₂ d₃) (.inl (by simp only [inner_pt]; linarith)),
      near_lt (u := pt a₂ (-(a₁ + η)) 0) (v := 0) (a := pt 0 0 p) (b := pt d₁ d₂ d₃) (.inl (by simp only [inner_pt]; linarith)),
      near_lt (u := pt a₂ (-(a₁ + η)) 0) (v := 0) (a := pt 0 0 (-b)) (b := pt e₁ e₂ e₃) (.inl (by simp only [inner_pt]; linarith)),
      near_lt (u := pt a₂ (-(a₁ + η)) 0) (v := 0) (a := pt 0 0 p) (b := pt e₁ e₂ e₃) (.inl (by simp only [inner_pt]; linarith)),
      near_lt (u := pt a₂ (-(a₁ + η)) 0) (v := 0) (a := pt d₁ d₂ d₃) (b := pt q 0 0) (.inl (by simp only [inner_pt]; linarith)),
      near_lt (u := pt a₂ (-(a₁ + η)) 0) (v := 0) (a := pt e₁ e₂ e₃) (b := pt q 0 0) (.inl (by simp only [inner_pt]; linarith))] with w h1 h2 h3 h4 h5 h6 using .inl ⟨h1, h2, h3, h4, h5, h6⟩
  · -- the angle at `O` is obtuse
    have below : ∀ {x y : ℝ}, x < q → y * (q - a₁) < a₂ * (q - x) → 0 < a₁ * (q - x) - a₂ * y := fun {x y} h1 h2 => by
      have k1 := mul_pos A2 (sub_pos.2 h2)
      have k2 := mul_nonneg (sub_nonneg.2 hA) (sub_pos.2 h1).le
      have k3 : 0 < (q - a₁) * (a₁ * (q - x) - a₂ * y) := by linarith
      exact pos_of_mul_pos_right k3 (sub_pos.2 a1').le
    obtain ⟨η, ⟨h1, h2⟩, η0⟩ := (((ev_small (below x1' ID.aq) d₂).and (ev_small (below y1' IE.aq) e₂)).and self_mem_nhdsWithin).exists
    have η0 : 0 < η := η0
    have cw : 0 < a₂ * (q - c₁) - a₁ * c₂ := by
      have k1 := mul_nonneg A2.le (sub_nonneg.2 hC)
      have k2 := mul_pos C2 (sub_pos.2 h)
      have k3 : 0 < c₁ * (a₂ * (q - c₁) - a₁ * c₂) := by linarith
      exact pos_of_mul_pos_right k3 c1.le
    have m1 := mul_pos η0 a1; have m2 := mul_pos η0 c1; have m3 := mul_pos A2 c1; have m4 := mul_pos a1 C2; have m5 := mul_pos η0 (sub_pos.2 a1'); have m6 := mul_pos η0 (sub_pos.2 c1')
    have m7 := mul_pos A2 q0
    have w0 : 0 < a₂ + η := by linarith
    have n1 := mul_nonneg w0.le d2; have n2 := mul_nonneg w0.le e2; have n3 := mul_pos a1 x1; have n4 := mul_pos a1 y1
    refine middle_view K ID IE d0 e0 (w₁ := a₂ + η) (w₂ := -a₁) (by linarith) (by linarith) (by linarith) (by linarith) 0 ?_
    filter_upwards [near_lt (u := pt (-a₁) (-(a₂ + η)) 0) (v := 0) (b := pt 0 0 (-b)) (a := pt d₁ d₂ d₃) (.inl (by simp only [inner_pt]; linarith)),
      near_lt (u := pt (-a₁) (-(a₂ + η)) 0) (v := 0) (b := pt 0 0 p) (a := pt d₁ d₂ d₃) (.inl (by simp only [inner_pt]; linarith)),
      near_lt (u := pt (-a₁) (-(a₂ + η)) 0) (v := 0) (b := pt 0 0 (-b)) (a := pt e₁ e₂ e₃) (.inl (by simp only [inner_pt]; linarith)),
      near_lt (u := pt (-a₁) (-(a₂ + η)) 0) (v := 0) (b := pt 0 0 p) (a := pt e₁ e₂ e₃) (.inl (by simp only [inner_pt]; linarith)),
      near_lt (u := pt (-a₁) (-(a₂ + η)) 0) (v := 0) (b := pt d₁ d₂ d₃) (a := pt q 0 0) (.inl (by simp only [inner_pt]; linarith)),
      near_lt (u := pt (-a₁) (-(a₂ + η)) 0) (v := 0) (b := pt e₁ e₂ e₃) (a := pt q 0 0) (.inl (by simp only [inner_pt]; linarith))] with w h1 h2 h3 h4 h5 h6 using .inr (.inl ⟨h1, h2, h3, h4, h5, h6⟩)

theorem mirror_z (h : IsLocallyRupert (solid p b q a₁ a₂ c₁ c₂ (pt d₁ d₂ (-d₃)) (pt e₁ e₂ (-e₃)))) : IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) := by
  have := locallyRupert_mirror (s := 1) (t := -1) (.inl rfl) (.inr rfl) h
  convert this using 1
  ext x
  simp only [solid, image_insert, image_singleton, pt_0, pt_1, pt_2, mem_insert, mem_singleton, one_mul, neg_mul, neg_neg, neg_zero]
  tauto

theorem mirror_y (h : IsLocallyRupert (solid b p q c₁ c₂ a₁ a₂ (pt d₁ (-d₂) d₃) (pt e₁ (-e₂) e₃))) : IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) := by
  have := locallyRupert_mirror (s := -1) (t := 1) (.inr rfl) (.inl rfl) h
  convert this using 1
  ext x
  simp only [solid, image_insert, image_singleton, pt_0, pt_1, pt_2, mem_insert, mem_singleton, one_mul, neg_mul, neg_neg, neg_zero]
  tauto

theorem Kite.flip_z (K : Kite b p q a₁ a₂ c₁ c₂) : Kite p b q a₁ a₂ c₁ c₂ := ⟨K.p0, K.b0, K.q0, K.a0, K.c0, K.a, K.c⟩
theorem Kite.flip_y (K : Kite b p q a₁ a₂ c₁ c₂) : Kite b p q c₁ c₂ a₁ a₂ := ⟨K.b0, K.p0, K.q0, K.c0, K.a0, K.c, K.a⟩
theorem In.flip_y (I : In q a₁ a₂ c₁ c₂ d₁ d₂) : In q c₁ c₂ a₁ a₂ d₁ (-d₂) := ⟨I.oc, by rw [neg_neg]; exact I.oa, I.cq, by rw [neg_neg]; exact I.aq⟩

theorem mixed (K : Kite b p q a₁ a₂ c₁ c₂) (ID : In q a₁ a₂ c₁ c₂ d₁ d₂) (IE : In q a₁ a₂ c₁ c₂ e₁ e₂) (d0 : 0 ≤ d₃) (e0 : e₃ ≤ 0) :
    IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) := by
  have b0 := K.b0; have p0 := K.p0
  obtain ⟨a1, a1'⟩ := K.a1; obtain ⟨c1, c1'⟩ := K.c1
  have opp : (0 < d₂ ∧ e₂ < 0) ∨ (d₂ < 0 ∧ 0 < e₂) → IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) := by
    have str : ∀ {m x y z' x' y' z'' : ℝ}, y' < y → ∀ᶠ w in Near (pt 0 (-1) 0) (pt 0 0 m), ⟪w, pt x y z'⟫ < ⟪w, pt x' y' z''⟫ := fun h =>
      near_lt (.inl (by simp only [inner_pt]; linarith))
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine middle_view K ID IE d0 e0 (w₁ := 1) (w₂ := 0) (by linarith) (by linarith) (by linarith) (by linarith) (pt 0 0 (-1)) ?_
      filter_upwards [str (m := -1) (x := d₁) (z' := d₃) (x' := 0) (z'' := -b) h1, str (m := -1) (x := d₁) (z' := d₃) (x' := 0) (z'' := p) h1, str (m := -1) (x := d₁) (z' := d₃) (x' := q) (z'' := 0) h1,
        str (m := -1) (x := 0) (z' := -b) (x' := e₁) (z'' := e₃) h2, str (m := -1) (x := 0) (z' := p) (x' := e₁) (z'' := e₃) h2, str (m := -1) (x := q) (z' := 0) (x' := e₁) (z'' := e₃) h2,
        near_lt (u := pt 0 (-1) 0) (v := pt 0 0 (-1)) (a := pt 0 0 p) (b := pt 0 0 (-b)) (.inr ⟨by simp only [inner_pt]; ring, by simp only [inner_pt]; linarith⟩)] with w h1 h2 h3 h4 h5 h6 h7
        using .inr (.inr (.inl ⟨h1, h2, h3, h4, h5, h6, h7⟩))
    · refine middle_view K ID IE d0 e0 (w₁ := 1) (w₂ := 0) (by linarith) (by linarith) (by linarith) (by linarith) (pt 0 0 1) ?_
      filter_upwards [str (m := 1) (x := e₁) (z' := e₃) (x' := 0) (z'' := -b) h2, str (m := 1) (x := e₁) (z' := e₃) (x' := 0) (z'' := p) h2, str (m := 1) (x := e₁) (z' := e₃) (x' := q) (z'' := 0) h2,
        str (m := 1) (x := 0) (z' := -b) (x' := d₁) (z'' := d₃) h1, str (m := 1) (x := 0) (z' := p) (x' := d₁) (z'' := d₃) h1, str (m := 1) (x := q) (z' := 0) (x' := d₁) (z'' := d₃) h1,
        near_lt (u := pt 0 (-1) 0) (v := pt 0 0 1) (a := pt 0 0 (-b)) (b := pt 0 0 p) (.inr ⟨by simp only [inner_pt]; ring, by simp only [inner_pt]; linarith⟩)] with w h1 h2 h3 h4 h5 h6 h7
        using .inr (.inr (.inr ⟨h1, h2, h3, h4, h5, h6, h7⟩))
  rcases lt_trichotomy d₂ 0 with h | h | h <;> rcases lt_trichotomy e₂ 0 with g | g | g
  · exact mirror_y (side K.flip_y ID.flip_y IE.flip_y d0 e0 (by linarith) (by linarith))
  · exact mirror_y (side K.flip_y ID.flip_y IE.flip_y d0 e0 (by linarith) (by linarith))
  · exact opp (.inr ⟨h, g⟩)
  · exact mirror_y (side K.flip_y ID.flip_y IE.flip_y d0 e0 (by linarith) (by linarith))
  · exact side K ID IE d0 e0 h.ge g.ge
  · exact side K ID IE d0 e0 h.ge g.le
  · exact opp (.inl ⟨h, g⟩)
  · exact side K ID IE d0 e0 h.le g.ge
  · exact side K ID IE d0 e0 h.le g.le

/-- **All cases.** -/
theorem locallyRupert_solid (K : Kite b p q a₁ a₂ c₁ c₂) (ID : In q a₁ a₂ c₁ c₂ d₁ d₂) (IE : In q a₁ a₂ c₁ c₂ e₁ e₂) (ne : pt d₁ d₂ d₃ ≠ pt e₁ e₂ e₃) :
    IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) := by
  rcases le_or_gt 0 d₃ with d0 | d0
  · rcases le_or_gt e₃ 0 with e0 | e0
    · exact mixed K ID IE d0 e0
    · rcases d0.eq_or_lt with h | h
      · rw [solid_swap]; exact mixed K IE ID e0.le h.ge
      · exact up K ID IE h e0 ne
  · rcases le_or_gt 0 e₃ with e0 | e0
    · rw [solid_swap]; exact mixed K IE ID e0 d0.le
    · refine mirror_z (up K.flip_z ID IE (by linarith) (by linarith) fun h => ne ?_)
      have h0 := congrArg (fun x : ℝ³ => x 0) h
      have h1 := congrArg (fun x : ℝ³ => x 1) h
      have h2 := congrArg (fun x : ℝ³ => x 2) h
      simp only [pt_0, pt_1, pt_2, neg_inj] at h0 h1 h2
      rw [h0, h1, h2]

end MinimalityExtra.EdgeMeetsPlane
