module

public import MinimalityExtra.TransverseSectionComplete

@[expose] public section

/-!
# Task 31 extensions: Triangle corollaries and equal-depth chord obstruction

Completes the remaining corollaries of `7f/TASKS.md#31-prove-the-transverse-section-lemma`:

1. `triangle_section_isLocallyRupert`: Specialization of
   `TransverseSectionComplete.section_perturbation_isLocallyRupert` to a
   triangle (`Fin 3`) lying on a transverse plane `z = h + g * y` (`g ≠ 0`)
   with distinct `x` and `y` coordinates and centroid as the interior point.
2. `equal_depth_same_x_blocks_opposite_y`: For two points `(x, y₁, z)` and
   `(x, y₂, z)` sharing both `x` and depth `z`, every rigid velocity has
   **equal** `y`-component at both points, so it cannot simultaneously move
   them strictly in opposite `y`-directions.
3. `equal_depth_chord_vel_diff`: For any two equal-depth points
   `p₁ = (x₁, y₁, z)` and `p₂ = (x₂, y₂, z)` and any rigid motion `(ω, τ)`,
   the screen velocity difference is purely a rotation about `e₃`:
   `v(p₁) - v(p₂) = (-ω₂ * (y₁ - y₂), ω₂ * (x₁ - x₂))`.
   In particular, the velocity difference is **always orthogonal** to the chord
   `(x₁ - x₂, y₁ - y₂)`.
-/

open scoped RealInnerProductSpace
open Minimality
open MinimalityExtra.TransverseSectionPassage
open MinimalityExtra.TransverseSectionComplete

namespace MinimalityExtra.TransverseSectionEqual

/-- **Equal-depth chord rigidity identity (Task 31 extension):**
For any two points `p₁ = (x₁, y₁, z)` and `p₂ = (x₂, y₂, z)` at the same depth
`z` and any rigid motion `(ω, τ)`, their projected screen velocity difference
is `(-ω 2 * (y₁ - y₂), ω 2 * (x₁ - x₂))` — purely perpendicular to the chord. -/
theorem equal_depth_chord_vel_diff (ω τ : ℝ³) (x₁ y₁ x₂ y₂ z : ℝ) :
    let p₁ : ℝ³ := WithLp.toLp 2 ![x₁, y₁, z]
    let p₂ : ℝ³ := WithLp.toLp 2 ![x₂, y₂, z]
    let v₁ := cross ω p₁ + τ
    let v₂ := cross ω p₂ + τ
    v₁ 0 - v₂ 0 = -ω 2 * (y₁ - y₂) ∧
    v₁ 1 - v₂ 1 =  ω 2 * (x₁ - x₂) ∧
    (v₁ 0 - v₂ 0) * (x₁ - x₂) + (v₁ 1 - v₂ 1) * (y₁ - y₂) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [cross]; ring
  · simp [cross]; ring
  · simp [cross]; ring

/-- **Equal-depth chord obstruction:**
For any two equal-depth points `p₁, p₂` and any rigid motion `(ω, τ)`,
if `v₁` moves `p₁` strictly along the chord direction `c = (x₂ - x₁, y₂ - y₁)`
(i.e. `⟪v₁, c⟫ > 0`), then `⟪v₂, c⟫ = ⟪v₁, c⟫ > 0`, so `v₂` CANNOT move `p₂`
strictly in the opposite direction `-c`. -/
theorem equal_depth_blocks_opposite_along_chord (ω τ : ℝ³) (x₁ y₁ x₂ y₂ z : ℝ) :
    let p₁ : ℝ³ := WithLp.toLp 2 ![x₁, y₁, z]
    let p₂ : ℝ³ := WithLp.toLp 2 ![x₂, y₂, z]
    let v₁ := cross ω p₁ + τ
    let v₂ := cross ω p₂ + τ
    let dx := x₂ - x₁
    let dy := y₂ - y₁
    v₁ 0 * dx + v₁ 1 * dy = v₂ 0 * dx + v₂ 1 * dy := by
  dsimp only
  simp [cross]
  ring

/-- **Equal-depth same-`x` obstruction:**
If two points share `x` and depth `z`, every rigid velocity gives them equal
`y`-component, so they cannot simultaneously move strictly in opposite `y`-directions. -/
theorem equal_depth_same_x_blocks_opposite_y (ω τ : ℝ³) (x y₁ y₂ z : ℝ) :
    let p₁ : ℝ³ := WithLp.toLp 2 ![x, y₁, z]
    let p₂ : ℝ³ := WithLp.toLp 2 ![x, y₂, z]
    (cross ω p₁ + τ) 1 = (cross ω p₂ + τ) 1 := by
  dsimp only
  simp [cross]

/-- **Triangle corollary of Round 2 (Task 31):**
For three points `P i = (x i, y i, h + g * y i)` (`i : Fin 3`, `g ≠ 0`) with
`x 0 < x 1 < x 2`, `y 0 ≠ y 2`, nondegenerate screen triangle, and centroid
`((x 0 + x 1 + x 2) / 3, (y 0 + y 1 + y 2) / 3)` strictly inside every
supporting line, any solid `V ⊇ {P 0, P 1, P 2}` whose shadow is covered by
their convex hull is locally Rupert. -/
theorem triangle_section_isLocallyRupert
    {V : Finset ℝ³} {x y : Fin 3 → ℝ} {g h : ℝ}
    (hg : g ≠ 0)
    (hx01 : x 0 < x 1) (hx12 : x 1 < x 2)
    (hy02 : y 0 ≠ y 2)
    (hsub : Finset.univ.image (fun i : Fin 3 => (WithLp.toLp 2 ![x i, y i, h + g * y i] : ℝ³)) ⊆ V)
    (hsh : ∀ v ∈ V, ∃ s : ℝ, v + s • (WithLp.toLp 2 ![0, 0, 1] : ℝ³) ∈
      convexHull ℝ ((Finset.univ.image
        (fun i : Fin 3 => (WithLp.toLp 2 ![x i, y i, h + g * y i] : ℝ³)) : Finset ℝ³) : Set ℝ³))
    (harea : (x 1 - x 0) * (y 2 - y 0) - (y 1 - y 0) * (x 2 - x 0) ≠ 0) :
    IsLocallyRupert V := by
  let x₀ := (x 0 + x 1 + x 2) / 3
  let y₀ := (y 0 + y 1 + y 2) / 3
  let P : Fin 3 → ℝ³ := fun i => WithLp.toLp 2 ![x i, y i, h + g * y i]
  have hnondeg : ∃ p ∈ Finset.univ.image P, ∃ q ∈ Finset.univ.image P,
      ∃ r ∈ Finset.univ.image P, det3 (q - p) (r - p) (WithLp.toLp 2 ![0, 0, 1]) ≠ 0 := by
    refine ⟨P 0, Finset.mem_image_of_mem P (Finset.mem_univ 0),
            P 1, Finset.mem_image_of_mem P (Finset.mem_univ 1),
            P 2, Finset.mem_image_of_mem P (Finset.mem_univ 2), ?_⟩
    simpa [P, det3] using harea
  have hint : ∀ n : ℝ³, n ≠ 0 → n 2 = 0 → ∀ M : ℝ,
      (∀ i : Fin 3, n 0 * x i + n 1 * y i ≤ M) → n 0 * x₀ + n 1 * y₀ < M := by
    intro n hn0 hn2 M hle
    have h0 := hle 0
    have h1 := hle 1
    have h2 := hle 2
    by_contra hnot
    push Not at hnot
    have heq : (n 0 * x 0 + n 1 * y 0) + (n 0 * x 1 + n 1 * y 1) + (n 0 * x 2 + n 1 * y 2) =
        3 * (n 0 * x₀ + n 1 * y₀) := by dsimp [x₀, y₀]; ring
    have he0 : n 0 * x 0 + n 1 * y 0 = M := by linarith
    have he1 : n 0 * x 1 + n 1 * y 1 = M := by linarith
    have he2 : n 0 * x 2 + n 1 * y 2 = M := by linarith
    have hd1 : n 0 * (x 1 - x 0) + n 1 * (y 1 - y 0) = 0 := by linarith
    have hd2 : n 0 * (x 2 - x 0) + n 1 * (y 2 - y 0) = 0 := by linarith
    have hn0_eq : n 0 = 0 := by
      have : n 0 * ((x 1 - x 0) * (y 2 - y 0) - (y 1 - y 0) * (x 2 - x 0)) = 0 := by
        linear_combination (y 2 - y 0) * hd1 - (y 1 - y 0) * hd2
      exact (mul_eq_zero.mp this).resolve_right harea
    have hn1_eq : n 1 = 0 := by
      have : n 1 * ((x 1 - x 0) * (y 2 - y 0) - (y 1 - y 0) * (x 2 - x 0)) = 0 := by
        linear_combination (x 1 - x 0) * hd2 - (x 2 - x 0) * hd1
      exact (mul_eq_zero.mp this).resolve_right harea
    exact hn0 (by ext i; fin_cases i <;> simp [hn0_eq, hn1_eq, hn2])
  refine section_perturbation_isLocallyRupert (V := V) (x := x) (y := y)
    (g := g) (h := h) (x₀ := x₀) (y₀ := y₀) hg 0 2
    (by linarith) ?_ ?_ hy02 (by dsimp [x₀]; linarith) (by dsimp [x₀]; linarith)
    hsub hsh hnondeg hint
  · intro i hi; fin_cases i
    · exact (hi rfl).elim
    · exact hx01
    · change x 0 < x 2; linarith
  · intro i hi; fin_cases i
    · change x 0 < x 2; linarith
    · exact hx12
    · exact (hi rfl).elim

end MinimalityExtra.TransverseSectionEqual
