module

public import MinimalityExtra.Hinge
public import MinimalityExtra.TricappedViews

/-!
# A pentagon with a level side

The shadow of seven points is a pentagon with the side `ab`, and `a` and `b` have the same height. No corner of the pentagon is on the other side of
this level, and the feet of the corners on the line `ab` are in the same order as the corners. Then the turn about `ab` opens the solid.

First tilt the view a little about `ab`. Then all other corners are strictly on one side of the level of `ab`, also those that were at this level.
The points on the screen are described by the coordinates `X` (along `ab`) and `Y` (from `ab` into the shadow). The tilt does not change `X`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra

namespace Minimality.LevelSide

/-! ### The pentagon on the screen -/

section Plane
variable {X Y : Fin 7 → ℝ} {r : Fin 5 → Fin 7}

/-- Twice the signed area of the triangle of the side `i` and the point `j`. -/
def area (X Y : Fin 7 → ℝ) (r : Fin 5 → Fin 7) (i : Fin 5) (j : Fin 7) : ℝ :=
  (X (r (i + 1)) - X (r i)) * (Y j - Y (r i)) - (Y (r (i + 1)) - Y (r i)) * (X j - X (r i))

theorem chain (hX : ∀ i, i ≠ 0 → X (r (i + 1)) < X (r i)) :
    X (r 2) < X (r 1) ∧ X (r 3) < X (r 2) ∧ X (r 4) < X (r 3) ∧ X (r 0) < X (r 4) :=
  ⟨hX 1 (by decide), hX 2 (by decide), hX 3 (by decide), hX 4 (by decide)⟩

theorem lo (hX : ∀ i, i ≠ 0 → X (r (i + 1)) < X (r i)) (i : Fin 5) : X (r 0) ≤ X (r i) := by
  obtain ⟨h1, h2, h3, h4⟩ := chain hX
  fin_cases i <;> simp <;> linarith

theorem hi (hX : ∀ i, i ≠ 0 → X (r (i + 1)) < X (r i)) (i : Fin 5) : X (r i) ≤ X (r 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := chain hX
  fin_cases i <;> simp <;> linarith

theorem not_both (hX : ∀ i, i ≠ 0 → X (r (i + 1)) < X (r i)) (i : Fin 5) (hi : i ≠ 0) :
    X (r i) < X (r 1) ∨ X (r 0) < X (r (i + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := chain hX
  by_cases h : i = 1
  · subst h; right; change X (r 0) < X (r 2); linarith
  · left; fin_cases i <;> simp at hi h ⊢ <;> linarith

/-- All points are on the inner side of each side of the pentagon. -/
theorem area_pos (hX : ∀ i, i ≠ 0 → X (r (i + 1)) < X (r i)) (ha : Y (r 0) = 0) (hb : Y (r 1) = 0)
    (hY : ∀ j, j ≠ r 0 → j ≠ r 1 → 0 < Y j) {i : Fin 5} (i0 : i ≠ 0) {α β : ℝ}
    (h0 : α * (X (r (i + 1)) - X (r i)) + β * (Y (r (i + 1)) - Y (r i)) = 0)
    (h : ∀ j, j ≠ r i → j ≠ r (i + 1) → α * (X j - X (r i)) + β * (Y j - Y (r i)) < 0) :
    ∀ j, j ≠ r i → j ≠ r (i + 1) → 0 < area X Y r i j := by
  have hd := hX i i0
  have hle : ∀ j, α * (X j - X (r i)) + β * (Y j - Y (r i)) ≤ 0 := fun j => by
    by_cases h1 : j = r i
    · subst h1; simp
    by_cases h2 : j = r (i + 1)
    · subst h2; exact h0.le
    exact (h j h1 h2).le
  have key : ∀ j, (X (r (i + 1)) - X (r i)) * (α * (X j - X (r i)) + β * (Y j - Y (r i))) = β * area X Y r i j := fun j => by
    unfold area; linear_combination (X j - X (r i)) * h0
  have Y0 : ∀ j, 0 ≤ Y j := fun j => by
    by_cases h1 : j = r 0
    · rw [h1, ha]
    by_cases h2 : j = r 1
    · rw [h2, hb]
    exact (hY j h1 h2).le
  have ne : ∀ s t, X s < X t → s ≠ t := fun s t hst e => by rw [e] at hst; exact lt_irrefl _ hst
  have hβ : 0 < β := by
    by_contra hβ
    push Not at hβ
    have hβ' : β < 0 := by
      refine lt_of_le_of_ne hβ fun e => ?_
      subst e
      have hα : α = 0 := by
        have : α * (X (r (i + 1)) - X (r i)) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by linarith)
      subst hα
      have : ∃ j, j ≠ r i ∧ j ≠ r (i + 1) := by
        by_contra hc; push Not at hc
        have h7 : (univ : Finset (Fin 7)) ⊆ {r i, r (i + 1)} := fun j _ => by
          by_cases h1 : j = r i
          · simp [h1]
          · simp [hc j h1]
        have := (card_le_card h7).trans card_le_two
        simp at this
      obtain ⟨j, h1, h2⟩ := this
      have := h j h1 h2
      simp at this
    have pa : area X Y r i (r 0) ≤ 0 := by
      by_contra hc; push Not at hc
      nlinarith [key (r 0), mul_nonneg_of_nonpos_of_nonpos (sub_neg.2 hd).le (hle (r 0)), mul_neg_of_neg_of_pos hβ' hc]
    have pb : area X Y r i (r 1) ≤ 0 := by
      by_contra hc; push Not at hc
      nlinarith [key (r 1), mul_nonneg_of_nonpos_of_nonpos (sub_neg.2 hd).le (hle (r 1)), mul_neg_of_neg_of_pos hβ' hc]
    unfold area at pa pb
    rw [ha] at pa; rw [hb] at pb
    have l0 := lo hX i
    have l1 := lo hX (i + 1)
    have u0 := hi hX i
    have y0 := Y0 (r i)
    have y1 := Y0 (r (i + 1))
    have e0 := mul_nonneg y0 (sub_pos.2 hd).le
    rcases not_both hX i i0 with hs | hs
    · -- the corner `r i` is not `b`, and not `a`
      have yi := hY (r i) (ne _ _ (lt_of_le_of_lt l1 hd)).symm (ne _ _ hs)
      have e1 := mul_pos yi (sub_pos.2 hd)
      rcases le_total (Y (r i)) (Y (r (i + 1))) with hy | hy
      · nlinarith [mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 l0)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 u0)]
    · have yi := hY (r (i + 1)) (ne _ _ hs).symm (ne _ _ (lt_of_lt_of_le hd u0))
      have e1 := mul_pos yi (sub_pos.2 hd)
      have e2 := mul_nonneg y0 (sub_nonneg.2 l1)
      nlinarith [mul_pos yi (sub_pos.2 (lt_trans hs hd))]
  intro j h1 h2
  have := mul_pos_of_neg_of_neg (sub_neg.2 hd) (h j h1 h2)
  rw [key] at this
  exact (pos_iff_pos_of_mul_pos this).1 hβ

/-- A point that is extreme in some direction is a corner. If it is not on the side `r 0 r 1`, the direction points away from this side. -/
theorem support (hX : ∀ i, i ≠ 0 → X (r (i + 1)) < X (r i)) (ha : Y (r 0) = 0) (hb : Y (r 1) = 0)
    (hP : ∀ i j, j ≠ r i → j ≠ r (i + 1) → 0 < area X Y r i j) {α β : ℝ} (hαβ : ¬ (α = 0 ∧ β = 0)) {j : Fin 7}
    (j0 : j ≠ r 0) (j1 : j ≠ r 1) (hmax : ∀ l, α * X l + β * Y l ≤ α * X j + β * Y j) : 0 < β ∧ j ∈ Set.range r := by
  obtain ⟨c1, c2, c3, c4⟩ := chain hX
  have ne : ∀ s t, X s < X t → s ≠ t := fun s t hst e => by rw [e] at hst; exact lt_irrefl _ hst
  have hY : ∀ j, j ≠ r 0 → j ≠ r 1 → 0 < Y j := fun j h0 h1 => by
    have h := hP 0 j h0 h1
    change 0 < (X (r 1) - X (r 0)) * (Y j - Y (r 0)) - (Y (r 1) - Y (r 0)) * (X j - X (r 0)) at h
    rw [ha, hb] at h
    exact (pos_iff_pos_of_mul_pos (by linarith : 0 < (X (r 1) - X (r 0)) * Y j)).1 (by linarith)
  have yj := hY j j0 j1
  have xb : X j < X (r 1) := by
    by_cases h2 : j = r 2
    · rw [h2]; exact c1
    have h := hP 1 j j1 h2
    change 0 < (X (r 2) - X (r 1)) * (Y j - Y (r 1)) - (Y (r 2) - Y (r 1)) * (X j - X (r 1)) at h
    rw [hb] at h
    have y2 := hY (r 2) (ne _ _ (by linarith)).symm (ne _ _ c1)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg y2.le (sub_nonneg.2 hc), mul_pos yj (sub_pos.2 c1)]
  have xa : X (r 0) < X j := by
    by_cases h2 : j = r 4
    · rw [h2]; exact c4
    have h := hP 4 j h2 j0
    change 0 < (X (r 0) - X (r 4)) * (Y j - Y (r 4)) - (Y (r 0) - Y (r 4)) * (X j - X (r 4)) at h
    rw [ha] at h
    have y4 := hY (r 4) (ne _ _ c4).symm (ne _ _ (by linarith))
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg y4.le (sub_nonneg.2 hc), mul_pos yj (sub_pos.2 c4)]
  have ma := hmax (r 0)
  have mb := hmax (r 1)
  rw [ha] at ma; rw [hb] at mb
  have hβ : 0 < β := by
    by_contra hβ
    push Not at hβ
    have e := mul_nonneg_of_nonpos_of_nonpos hβ (neg_nonpos.2 yj.le)
    have a0 : 0 ≤ α := by by_contra hc; push Not at hc; nlinarith [mul_pos_of_neg_of_neg hc (sub_neg.2 xa)]
    have a1 : α ≤ 0 := by by_contra hc; push Not at hc; nlinarith [mul_pos hc (sub_pos.2 xb)]
    have a2 : α = 0 := le_antisymm a1 a0
    refine hαβ ⟨a2, ?_⟩
    rw [a2] at ma
    by_contra hc
    nlinarith [mul_pos_of_neg_of_neg (lt_of_le_of_ne hβ hc) (neg_neg_of_pos yj)]
  refine ⟨hβ, ?_⟩
  by_contra hr
  have nr : ∀ i, j ≠ r i := fun i e => hr ⟨i, e.symm⟩
  obtain ⟨i, h1, h2⟩ : ∃ i, X (r (i + 1)) ≤ X j ∧ X j ≤ X (r i) := by
    rcases le_total (X (r 2)) (X j) with h | h
    · exact ⟨1, h, xb.le⟩
    rcases le_total (X (r 3)) (X j) with h' | h'
    · exact ⟨2, h', h⟩
    rcases le_total (X (r 4)) (X j) with h'' | h''
    · exact ⟨3, h'', h'⟩
    · exact ⟨4, xa.le, h''⟩
  have hp := mul_pos hβ (hP i j (nr _) (nr _))
  unfold area at hp
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (hmax (r (i + 1)))), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (hmax (r i)))]

end Plane

/-! ### Cross products -/

open TricappedViews (inner3 eventually_pos)

theorem cross_eq (a b : ℝ³) : MinimalityExtra.cross a b = Minimality.cross a b := by
  ext i; fin_cases i <;> simp [MinimalityExtra.cross, Minimality.cross]

theorem cross_self_smul (s : ℝ) (d : ℝ³) : Minimality.cross (s • d) d = 0 := by
  ext i; fin_cases i <;> simp [Minimality.cross] <;> ring

theorem expand {d v m : ℝ³} (y : ℝ³) (hd : ⟪d, v⟫ = 0) (hm : ⟪m, v⟫ = 0) :
    ⟪d, d⟫ * ⟪v, v⟫ * ⟪m, y⟫ = ⟪v, v⟫ * ⟪m, d⟫ * ⟪d, y⟫ + ⟪cross d v, m⟫ * ⟪cross d v, y⟫ := by
  have e : ⟪cross d v, m⟫ * ⟪cross d v, y⟫ = ⟪m, y⟫ * (⟪d, d⟫ * ⟪v, v⟫ - ⟪d, v⟫ * ⟪d, v⟫) - ⟪m, d⟫ * (⟪d, y⟫ * ⟪v, v⟫ - ⟪d, v⟫ * ⟪v, y⟫) +
      ⟪m, v⟫ * (⟪d, y⟫ * ⟪d, v⟫ - ⟪d, d⟫ * ⟪v, y⟫) := by
    simp only [inner3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring
  rw [e, hd, hm]; ring

theorem turn {d v m : ℝ³} (y : ℝ³) (hd : ⟪d, v⟫ = 0) (hm : ⟪m, v⟫ = 0) : ⟪v, v⟫ * ⟪m, cross d y⟫ = ⟪v, y⟫ * ⟪cross d v, m⟫ := by
  have e : ⟪v, v⟫ * ⟪m, cross d y⟫ - ⟪v, y⟫ * ⟪cross d v, m⟫ = ⟪m, v⟫ * ⟪d, cross y v⟫ - ⟪d, v⟫ * ⟪m, cross y v⟫ := by
    simp only [inner3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring
  rw [hd, hm] at e; linarith

theorem tilt {d u : ℝ³} (s ε : ℝ) (hs : s * s = 1) (hd : ⟪d, u⟫ = 0) (y : ℝ³) :
    s * ⟪cross d (u + (ε * s) • cross d u), y⟫ = s * ⟪cross d u, y⟫ - ε * (⟪d, d⟫ * ⟪u, y⟫) := by
  have e : ⟪cross d (u + (ε * s) • cross d u), y⟫ = ⟪cross d u, y⟫ + ε * s * (⟪d, u⟫ * ⟪d, y⟫ - ⟪d, d⟫ * ⟪u, y⟫) := by
    simp only [inner3, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e, hd]; linear_combination (-ε * ⟪d, d⟫ * ⟪u, y⟫) * hs

/-! ### The theorem -/

theorem opens {x : Fin 7 → ℝ³} {u : ℝ³} {r : Fin 5 → Fin 7} (h : HasOutline x u r) (hl : ⟪u, x (r 1) - x (r 0)⟫ = 0)
    (hh : ∀ i, 0 ≤ ⟪u, x (r i) - x (r 0)⟫) (hX : ∀ i, i ≠ 0 → ⟪x (r 1) - x (r 0), x (r (i + 1)) - x (r i)⟫ < 0) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨hu, h⟩ := h
  set d := x (r 1) - x (r 0) with hd
  have du : ⟪d, u⟫ = 0 := by rw [real_inner_comm]; exact hl
  set X : Fin 7 → ℝ := fun j => ⟪d, x j - x (r 0)⟫ with X_def
  have sub : ∀ (m : ℝ³) (i j : Fin 7), ⟪m, x i - x j⟫ = ⟪m, x i - x (r 0)⟫ - ⟪m, x j - x (r 0)⟫ := fun m i j => by
    simp only [inner_sub_right]; ring
  replace hX : ∀ i, i ≠ 0 → X (r (i + 1)) < X (r i) := fun i i0 => by
    have := hX i i0; rw [sub] at this; simp only [X_def]; linarith
  have Xa : X (r 0) = 0 := by simp [X_def]
  have Xb : X (r 1) = ⟪d, d⟫ := by simp [X_def, hd]
  have dd : 0 < ⟪d, d⟫ := by obtain ⟨h1, h2, h3, h4⟩ := chain hX; linarith
  have uu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  -- the side `r 0 r 1` gives the orientation
  obtain ⟨m, mu, md, hm⟩ := h 0
  change ⟪m, x (r 1) - x (r 0)⟫ = 0 at md
  change ∀ j, j ≠ r 0 → j ≠ r 1 → _ at hm
  obtain ⟨s, hs, hsY⟩ : ∃ s : ℝ, s * s = 1 ∧ ∀ j, j ≠ r 0 → j ≠ r 1 → 0 < s * ⟪cross d u, x j - x (r 0)⟫ := by
    have k : ∀ j, j ≠ r 0 → j ≠ r 1 → ⟪cross d u, m⟫ * ⟪cross d u, x j - x (r 0)⟫ < 0 := fun j j0 j1 => by
      have e := expand (x j - x (r 0)) du mu
      rw [show ⟪m, d⟫ = 0 from md] at e
      linarith [mul_neg_of_pos_of_neg (mul_pos dd uu) (hm j j0 j1)]
    rcases le_total 0 ⟪cross d u, m⟫ with h0 | h0
    · refine ⟨-1, by norm_num, fun j j0 j1 => ?_⟩
      by_contra hc; push Not at hc
      nlinarith [k j j0 j1, mul_nonneg h0 (by linarith : 0 ≤ ⟪cross d u, x j - x (r 0)⟫)]
    · refine ⟨1, by norm_num, fun j j0 j1 => ?_⟩
      by_contra hc; push Not at hc
      nlinarith [k j j0 j1, mul_nonneg_of_nonpos_of_nonpos h0 (by linarith : ⟪cross d u, x j - x (r 0)⟫ ≤ 0)]
  set Y : Fin 7 → ℝ := fun j => s * ⟪cross d u, x j - x (r 0)⟫ with Y_def
  set H : Fin 7 → ℝ := fun j => ⟪u, x j - x (r 0)⟫ with H_def
  have Ya : Y (r 0) = 0 := by simp [Y_def]
  have Yb : Y (r 1) = 0 := by simp only [Y_def]; rw [← hd, inner_cross_left, mul_zero]
  have hP : ∀ i j, j ≠ r i → j ≠ r (i + 1) → 0 < area X Y r i j := by
    intro i j ji ji'
    by_cases i0 : i = 0
    · subst i0
      change 0 < (X (r 1) - X (r 0)) * (Y j - Y (r 0)) - (Y (r 1) - Y (r 0)) * (X j - X (r 0))
      rw [Ya, Yb, Xa, Xb]
      nlinarith [mul_pos dd (hsY j ji ji')]
    obtain ⟨n, nu, n0, hn⟩ := h i
    have e : ∀ p q, ⟪d, d⟫ * ⟪u, u⟫ * ⟪n, x p - x q⟫ = ⟪u, u⟫ * ⟪n, d⟫ * (X p - X q) + s * ⟪cross d u, n⟫ * (Y p - Y q) := fun p q => by
      rw [expand _ du nu, sub d p q, sub (cross d u) p q]
      simp only [X_def, Y_def]
      linear_combination (-(⟪cross d u, n⟫ * (⟪cross d u, x p - x (r 0)⟫ - ⟪cross d u, x q - x (r 0)⟫))) * hs
    refine area_pos hX Ya Yb hsY i0 (α := ⟪u, u⟫ * ⟪n, d⟫) (β := s * ⟪cross d u, n⟫) ?_ (fun j h1 h2 => ?_) j ji ji'
    · rw [← e, n0, mul_zero]
    · rw [← e]; exact mul_neg_of_pos_of_neg (mul_pos dd uu) (hn j h1 h2)
  -- the tilt
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, j ≠ r i → j ≠ r (i + 1) → 0 < area X Y r i j + ε * -(⟪d, d⟫ * area X H r i j) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h1 : j = r i
    · exact Eventually.of_forall fun _ h => absurd h1 h
    by_cases h2 : j = r (i + 1)
    · exact Eventually.of_forall fun _ _ h => absurd h2 h
    · exact (eventually_pos _ (hP i j h1 h2)).mono fun _ h _ _ => h
  obtain ⟨ε, hε, ε0⟩ := (ev.and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  set v := u + (ε * s) • cross d u with hv
  have dv : ⟪d, v⟫ = 0 := by rw [hv, inner_add_right, inner_smul_right, du, real_inner_comm, inner_cross_left]; ring
  have vy : ∀ y : ℝ³, ⟪v, y⟫ = ⟪u, y⟫ + ε * (s * ⟪cross d u, y⟫) := fun y => by rw [hv, inner_add_left, real_inner_smul_left]; ring
  have v0 : v ≠ 0 := by
    intro h0
    have := vy u
    rw [h0, inner_zero_left, inner_cross_right] at this
    linarith
  have vv : 0 < ⟪v, v⟫ := real_inner_self_pos.2 v0
  set Z : Fin 7 → ℝ := fun j => s * ⟪cross d v, x j - x (r 0)⟫ with Z_def
  have ZY : ∀ j, Z j = Y j - ε * (⟪d, d⟫ * H j) := fun j => tilt s ε hs du _
  have Za : Z (r 0) = 0 := by simp [Z_def]
  have Zb : Z (r 1) = 0 := by simp only [Z_def]; rw [← hd, inner_cross_left, mul_zero]
  have hQ : ∀ i j, j ≠ r i → j ≠ r (i + 1) → 0 < area X Z r i j := fun i j h1 h2 => by
    refine lt_of_lt_of_eq (hε i j h1 h2) ?_
    simp only [area, ZY]; ring
  have r2 : r 2 ≠ r 0 ∧ r 2 ≠ r 1 := by
    obtain ⟨h1, h2, h3, h4⟩ := chain hX
    constructor <;> intro e <;> rw [e] at h1 h2 <;> linarith
  refine hingeIsLocallyRupert _ v (x (r 0)) ((-s) • d) v0 ⟨x (r 2), by simp, fun h0 => ?_⟩ fun m m0 mv y hy hmax => ?_
  · have e : ⟪cross d u, x (r 2) - x (r 0)⟫ = s * ⟪u, cross ((-s) • d) (x (r 2) - x (r 0))⟫ := by
      have e' : ⟪u, cross ((-s) • d) (x (r 2) - x (r 0))⟫ = s * ⟪cross d u, x (r 2) - x (r 0)⟫ := by
        simp only [inner3, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e', ← mul_assoc, hs, one_mul]
    have := hsY _ r2.1 r2.2
    rw [e, ← cross_eq, h0, inner_zero_right] at this
    simp at this
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hy
    by_cases j0 : j = r 0
    · left; rw [j0, sub_self]; ext i; fin_cases i <;> simp [MinimalityExtra.cross]
    by_cases j1 : j = r 1
    · left; rw [j1, ← hd, cross_eq]; exact cross_self_smul _ _
    right
    have e : ∀ l, ⟪d, d⟫ * ⟪v, v⟫ * ⟪m, x l - x (r 0)⟫ = ⟪v, v⟫ * ⟪m, d⟫ * X l + s * ⟪cross d v, m⟫ * Z l := fun l => by
      rw [expand _ dv mv]; simp only [X_def, Z_def]
      linear_combination (-(⟪cross d v, m⟫ * ⟪cross d v, x l - x (r 0)⟫)) * hs
    have hne : ¬ (⟪v, v⟫ * ⟪m, d⟫ = 0 ∧ s * ⟪cross d v, m⟫ = 0) := by
      rintro ⟨h1, h2⟩
      refine m0 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
      have e3 := expand m dv mv
      have h1' : ⟪m, d⟫ = 0 := (mul_eq_zero.1 h1).resolve_left vv.ne'
      have h2' : ⟪cross d v, m⟫ = 0 := (mul_eq_zero.1 h2).resolve_left fun h => by simp [h] at hs
      rw [h1', h2'] at e3
      exact (mul_eq_zero.1 (by linarith : ⟪d, d⟫ * ⟪v, v⟫ * ⟪m, m⟫ = 0)).resolve_left (mul_pos dd vv).ne'
    have hle : ∀ l, ⟪v, v⟫ * ⟪m, d⟫ * X l + s * ⟪cross d v, m⟫ * Z l ≤ ⟪v, v⟫ * ⟪m, d⟫ * X j + s * ⟪cross d v, m⟫ * Z j := fun l => by
      rw [← e, ← e]
      refine mul_le_mul_of_nonneg_left ?_ (mul_pos dd vv).le
      have := hmax (x l) (by simp)
      rw [inner_sub_right, inner_sub_right]; linarith
    obtain ⟨hβ, i, rfl⟩ := support hX Za Zb hQ hne j0 j1 hle
    have t := turn (x (r i) - x (r 0)) dv mv
    have hz : 0 < ⟪v, x (r i) - x (r 0)⟫ := by
      rw [vy]; exact add_pos_of_nonneg_of_pos (hh i) (mul_pos ε0 (hsY _ j0 j1))
    have e2 : ⟪m, cross ((-s) • d) (x (r i) - x (r 0))⟫ = -(s * ⟪m, cross d (x (r i) - x (r 0))⟫) := by
      simp only [inner3, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.smul_apply, smul_eq_mul]; ring
    rw [cross_eq, e2, neg_neg_iff_pos]
    refine (pos_iff_pos_of_mul_pos (a := ⟪v, v⟫) ?_).1 vv
    calc 0 < ⟪v, x (r i) - x (r 0)⟫ * (s * ⟪cross d v, m⟫) := mul_pos hz hβ
      _ = _ := by linear_combination (-s) * t

theorem opens' {x : Fin 7 → ℝ³} {u : ℝ³} {r : Fin 5 → Fin 7} (h : HasOutline x u r) (hl : ⟪u, x (r 1) - x (r 0)⟫ = 0)
    (hh : (∀ i, 0 ≤ ⟪u, x (r i) - x (r 0)⟫) ∨ ∀ i, ⟪u, x (r i) - x (r 0)⟫ ≤ 0)
    (hX : ∀ i, i ≠ 0 → ⟪x (r 1) - x (r 0), x (r (i + 1)) - x (r i)⟫ < 0) : IsLocallyRupert (univ.image x) := by
  rcases hh with hh | hh
  · exact opens h hl hh hX
  · refine opens (u := -u) ⟨neg_ne_zero.2 h.1, fun i => ?_⟩ (by rw [inner_neg_left, hl, neg_zero]) (fun i => ?_) hX
    · obtain ⟨m, h1, h2⟩ := h.2 i
      exact ⟨m, by rw [inner_neg_right, h1, neg_zero], h2⟩
    · rw [inner_neg_left]; linarith [hh i]

end Minimality.LevelSide

namespace MinimalityExtra

theorem pentagonWithLevelSideIsLocallyRupert : PentagonWithLevelSideIsLocallyRupert := fun _ _ _ h hl hh hX =>
  Minimality.LevelSide.opens' h hl hh hX

theorem tricappedNopertsHaveAWideAngleAtASide : TricappedNopertsHaveAWideAngleAtASide := by
  intro x u hL h1 h2 h hh f6 f5
  by_contra hc
  push Not at hc
  have ang : ∀ a b c : ℝ³, EuclideanGeometry.angle a b c < Real.pi / 2 → 0 < ⟪a - b, c - b⟫ := fun a b c h0 => by
    by_contra hn; push Not at hn
    refine absurd h0 (not_lt.2 ?_)
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle, Real.pi_div_two_le_arccos]
    exact div_nonpos_of_nonpos_of_nonneg hn (by positivity)
  have a1 := ang _ _ _ hc.1
  have a2 := ang _ _ _ hc.2
  refine hL (Minimality.LevelSide.opens' h ?_ ?_ ?_)
  · change ⟪u, x 2 - x 1⟫ = 0
    simp only [inner_sub_right] at *; linarith
  · rcases mul_nonneg_iff.1 hh with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · left; intro i
      fin_cases i <;> simp only [inner_sub_right] at * <;> simp <;> linarith
    · right; intro i
      fin_cases i <;> simp only [inner_sub_right] at * <;> simp <;> linarith
  · intro i i0
    change ⟪x 2 - x 1, _⟫ < 0
    fin_cases i
    · exact absurd rfl i0
    · change ⟪x 2 - x 1, x 5 - x 2⟫ < 0
      rw [← neg_sub (x 1) (x 2), inner_neg_left]; linarith
    · change ⟪x 2 - x 1, x 0 - x 5⟫ < 0
      rw [← neg_sub (x 5) (x 0), inner_neg_right]; linarith
    · change ⟪x 2 - x 1, x 6 - x 0⟫ < 0
      rw [← neg_sub (x 0) (x 6), inner_neg_right]; linarith
    · change ⟪x 2 - x 1, x 1 - x 6⟫ < 0
      rw [← neg_sub (x 6) (x 1), inner_neg_right]; linarith

end MinimalityExtra
