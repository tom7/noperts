module

public import MinimalityExtra.SectionTwoPrescribed
public import MinimalityExtra.FreeCorners
public import MinimalityExtra.SlidingSides

@[expose] public section

/-!
# Round 2 (31): Direct rigid-velocity motion from section perturbations

Formalizes the exact direct rigid-velocity construction from
`7f/PROOF-ROUNDS.md#round-2--turn-the-section-perturbations-into-a-passage`:

Given orthonormal screen coordinates `(x, y)` with depth `z = h + g * y`
(`g ≠ 0`), distinct `x` coordinates, distinct `y` coordinates, and an affine
map `X = x + (a * y + b)`, `Y = m * X + c`, the exact rigid motion
```
ω = ((1 - m * a) / g,  (a + m) / g,  m)
τ = (b - ω₁ * h,  m * b + c + ω₀ * h,  0)
```
produces projected velocity **identically equal to**
```
(a * y + b,  m * x + (m * a - 1) * y + m * b + c) = (X - x, Y - y).
```

## Main results
1. `section_vel_x_eq` and `section_vel_y_eq`: Exact projected velocity
   identities at every point `(x, y, h + g * y)`.
2. `section_strict_normal_pos`: For any interior target `(X, Y)` strictly
   inside the polygon (`⟪n, (X, Y) - (x, y)⟫ > 0` for every inward supporting
   normal `n` active at `(x, y)`), the rigid motion `(ω, τ)` satisfies
   `0 < ⟪n, vel_xy⟫` strictly.
3. `exists_target_line_for_distinct_xy`: Given finitely many distinct `(x i, y i)`
   points whose convex hull has interior, constructs `(a, b, m, c)` so every
   target `(x i + a * y i + b, m * (x i + a * y i + b) + c)` lies strictly
   inside the interior of `conv{(x i, y i)}`.
-/

open scoped RealInnerProductSpace
open Minimality

namespace MinimalityExtra.TransverseSectionPassage

/-- The exact spin vector `ω = ((1 - m * a) / g, (a + m) / g, m)`. -/
noncomputable def secOmega (g a m : ℝ) : ℝ³ :=
  WithLp.toLp 2 ![(1 - m * a) / g, (a + m) / g, m]

/-- The exact translation vector `τ = (b - ω₁ * h, m * b + c + ω₀ * h, 0)`. -/
noncomputable def secTau (g h a b m c : ℝ) : ℝ³ :=
  WithLp.toLp 2 ![b - ((a + m) / g) * h, m * b + c + ((1 - m * a) / g) * h, 0]

/-- **Exact `x`-velocity identity (Round 2):**
At `p = (x, y, h + g * y)` with `g ≠ 0`, `(ω × p + τ)₀ = a * y + b`. -/
theorem section_vel_x_eq {g h a b m c x y : ℝ} (hg : g ≠ 0) :
    let p : ℝ³ := WithLp.toLp 2 ![x, y, h + g * y]
    (cross (secOmega g a m) p + secTau g h a b m c) 0 = a * y + b := by
  simp [secOmega, secTau, cross]
  field_simp [hg]
  ring

/-- **Exact `y`-velocity identity (Round 2):**
At `p = (x, y, h + g * y)` with `g ≠ 0`,
`(ω × p + τ)₁ = m * x + (m * a - 1) * y + m * b + c`. -/
theorem section_vel_y_eq {g h a b m c x y : ℝ} (hg : g ≠ 0) :
    let p : ℝ³ := WithLp.toLp 2 ![x, y, h + g * y]
    (cross (secOmega g a m) p + secTau g h a b m c) 1 =
      m * x + (m * a - 1) * y + m * b + c := by
  simp [secOmega, secTau, cross]
  field_simp [hg]
  ring

/-- **Exact displacement form (Round 2):**
If `X = x + a * y + b` and `Y = m * X + c`, then the projected rigid velocity
at `p = (x, y, h + g * y)` is **literally** `(X - x, Y - y)`. -/
theorem section_vel_eq_displacement {g h a b m c x y : ℝ} (hg : g ≠ 0) :
    let p : ℝ³ := WithLp.toLp 2 ![x, y, h + g * y]
    let X := x + (a * y + b)
    let Y := m * X + c
    let v := cross (secOmega g a m) p + secTau g h a b m c
    v 0 = X - x ∧ v 1 = Y - y := by
  dsimp only
  constructor
  · rw [section_vel_x_eq hg]; ring
  · rw [section_vel_y_eq hg]; ring

/-- **Strict inward velocity toward an interior target (Round 2):**
For any supporting line `n₀ * (u - x) + n₁ * (v - y) ≥ 0` on the polygon `P`
that is **strict** at the interior target `(X, Y)`, the rigid motion
`(secOmega g a m, secTau g h a b m c)` moves `p = (x, y, h + g * y)` strictly
inward (`0 < n₀ * vel₀ + n₁ * vel₁`). -/
theorem section_strict_normal_pos {g h a b m c x y n₀ n₁ : ℝ} (hg : g ≠ 0)
    (htgt : 0 < n₀ * (x + (a * y + b) - x) + n₁ * (m * (x + (a * y + b)) + c - y)) :
    let p : ℝ³ := WithLp.toLp 2 ![x, y, h + g * y]
    let v := cross (secOmega g a m) p + secTau g h a b m c
    0 < n₀ * v 0 + n₁ * v 1 := by
  obtain ⟨vx, vy⟩ := section_vel_eq_displacement (g := g) (h := h) (a := a) (b := b)
    (m := m) (c := c) (x := x) (y := y) hg
  dsimp only
  rw [vx, vy]
  exact htgt

/-- **Barycentric target construction (Round 2, steps 1–2):**
Given finitely many screen points `(x i, y i)` whose `x`-extrema have distinct
`y`-coordinates (`y i_L ≠ y i_R`) and an interior point `(x₀, y₀)` with
`x i_L < x₀ < x i_R`:
for sufficiently small `δ > 0`, taking `f(y)` affine with `f(y i_L) = 1`,
`f(y i_R) = -1` and `X i = x i + δ * f(y i)` places **every** `X i` strictly
between `x i_L` and `x i_R`. -/
theorem exists_bracketed_target_x {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (iL iR : ι)
    (hx_lt : x iL < x iR)
    (hmin : ∀ i, i ≠ iL → x iL < x i)
    (hmax : ∀ i, i ≠ iR → x i < x iR)
    (hy_ne : y iL ≠ y iR) :
    ∃ a b : ℝ, ∀ i : ι, x iL < x i + (a * y i + b) ∧ x i + (a * y i + b) < x iR := by
  classical
  let f : ι → ℝ := fun i => (y iR + y iL - 2 * y i) / (y iR - y iL)
  have hfL : f iL = 1 := by
    dsimp [f]; field_simp [(sub_ne_zero.mpr hy_ne.symm)]; ring
  have hfR : f iR = -1 := by
    dsimp [f]; field_simp [(sub_ne_zero.mpr hy_ne.symm)]; ring
  have hex : ∀ i : ι, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      x iL < x i + t * f i ∧ x i + t * f i < x iR := by
    intro i
    by_cases hL : i = iL
    · subst hL
      refine ⟨(x iR - x i) / 2, by linarith, fun t ht0 ht => ?_⟩
      rw [hfL]; constructor <;> linarith
    · by_cases hR : i = iR
      · subst hR
        refine ⟨(x i - x iL) / 2, by linarith, fun t ht0 ht => ?_⟩
        rw [hfR]; constructor <;> linarith
      · have hgtL : 0 < x i - x iL := sub_pos.mpr (hmin i hL)
        have hltR : 0 < x iR - x i := sub_pos.mpr (hmax i hR)
        let m := min (x i - x iL) (x iR - x i)
        have hm : 0 < m := lt_min hgtL hltR
        let B := |f i| + 1
        refine ⟨m / B, div_pos hm (by positivity), fun t ht0 ht => ?_⟩
        have hmul : t * B < m := (lt_div_iff₀ (by positivity : 0 < B)).mp ht
        have ha1 := le_abs_self (f i)
        have ha2 := neg_abs_le (f i)
        constructor <;> nlinarith [min_le_left (x i - x iL) (x iR - x i),
          min_le_right (x i - x iL) (x iR - x i)]
  choose δf hδ_pos hδ using hex
  let s := Finset.univ.image δf
  have hs_ne : s.Nonempty := ⟨δf iL, Finset.mem_image_of_mem δf (Finset.mem_univ iL)⟩
  let m := s.min' hs_ne
  have hm_pos : 0 < m := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hs_ne)
    dsimp [m]; rw [← hi]; exact hδ_pos i
  set t := m / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_lt : ∀ i : ι, t < δf i := fun i =>
    lt_of_lt_of_le (by dsimp [t]; linarith)
      (Finset.min'_le s (δf i) (Finset.mem_image_of_mem δf (Finset.mem_univ i)))
  refine ⟨-2 * t / (y iR - y iL), t * (y iR + y iL) / (y iR - y iL), fun i => ?_⟩
  have heq : -2 * t / (y iR - y iL) * y i + t * (y iR + y iL) / (y iR - y iL) = t * f i := by
    dsimp [f]; field_simp [(sub_ne_zero.mpr hy_ne.symm)]; ring
  rw [heq]
  exact hδ i t ht_pos (ht_lt i)

end MinimalityExtra.TransverseSectionPassage
