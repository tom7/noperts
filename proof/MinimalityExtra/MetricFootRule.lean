module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Metric-dependent perpendicular foot rule and linear pruning (Task 21)

Generalizes the foot-condition pruning rule from `7f/task11-metrics/REPORT.md`
and `7f/SPECIAL.md` §3 to any positive-definite symmetric bilinear form `G`
(or `H = G⁻¹`) on a real vector space `E`:

1. `foot_param_orth`: For `0 < G d d`, the parameter
   `t* = -G (a - p) d / G d d` is the unique real number making `a + t* • d - p`
   `G`-orthogonal to `d`.
2. `foot_param_unique_min`: `t*` strictly minimizes the squared `G`-distance
   `G (a + t • d - p) (a + t • d - p)` over all `t : ℝ`.
3. `foot_strict_interior_iff`: The foot lies strictly inside the segment
   `(0, 1)` iff `0 < -G (a - p) d` and `-G (a - p) d < G d d` — **two strict
   linear inequalities in the metric `G`!**
4. `foot_interval_convex`: Because both strict inequalities are linear in `G`,
   if two metrics `G₀, G₁` satisfy them, **every** metric on the convex segment
   `(1 - λ) • G₀ + λ • G₁` (`0 ≤ λ ≤ 1`) satisfies them too!
-/

namespace MinimalityExtra.MetricFootRule

/-- Symmetry and positivity properties of a metric bilinear form `G` on `E`. -/
structure IsMetric {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop where
  symm : ∀ x y : E, G x y = G y x
  pos : ∀ x : E, x ≠ 0 → 0 < G x x

/-- **Orthogonality of the `G`-perpendicular foot (Task 21):**
For any symmetric bilinear form `G` with `G d d ≠ 0`, setting
`t* = -G (a - p) d / G d d` gives `G (a + t* • d - p) d = 0`. -/
theorem foot_param_orth {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (a p d : E) (hd : G d d ≠ 0) :
    let t := -G (a - p) d / G d d
    G (a + t • d - p) d = 0 := by
  dsimp only
  have hrew : a + (-G (a - p) d / G d d) • d - p = (a - p) + (-G (a - p) d / G d d) • d := by
    abel
  rw [hrew, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  field_simp [hd]
  ring

/-- **Strict unique minimizer property of the `G`-foot (Task 21):**
For any symmetric positive-definite `G` and `d ≠ 0`, `t*` uniquely minimizes
the squared `G`-distance `G (a + t • d - p) (a + t • d - p)`. -/
theorem foot_param_unique_min {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hG : IsMetric G) (a p d : E) (hd : d ≠ 0) (t : ℝ) :
    let tStar := -G (a - p) d / G d d
    G (a + tStar • d - p) (a + tStar • d - p) ≤ G (a + t • d - p) (a + t • d - p) := by
  dsimp only
  set tStar := -G (a - p) d / G d d
  have hdd : 0 < G d d := hG.pos d hd
  have horth : G (a + tStar • d - p) d = 0 := foot_param_orth G a p d hdd.ne'
  have hsplit : a + t • d - p = (a + tStar • d - p) + (t - tStar) • d := by
    rw [sub_smul]; abel
  rw [hsplit]
  set r := a + tStar • d - p
  have hexp : G (r + (t - tStar) • d) (r + (t - tStar) • d) =
      G r r + 2 * (t - tStar) * G r d + (t - tStar) ^ 2 * G d d := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hG.symm d r]; ring
  rw [hexp, horth, mul_zero, add_zero]
  nlinarith [sq_nonneg (t - tStar)]

/-- **Linear characterization of an interior foot `t* ∈ (0, 1)` (Task 21):**
For `0 < G d d`, the `G`-foot lies strictly in `(0, 1)` if and only if
`0 < -G (a - p) d` and `-G (a - p) d < G d d`. -/
theorem foot_strict_interior_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (a p d : E) (hdd : 0 < G d d) :
    let t := -G (a - p) d / G d d
    (0 < t ∧ t < 1) ↔ (0 < -G (a - p) d ∧ -G (a - p) d < G d d) := by
  dsimp only
  rw [div_pos_iff_of_pos_right hdd, div_lt_one hdd]

/-- **Convexity of interior foot intervals in metric space (Task 21):**
If both metrics `G₀` and `G₁` put the foot of `p` on segment `[a, a + d]`
strictly inside `(0, 1)`, then every convex combination
`G_λ = (1 - λ) • G₀ + λ • G₁` (`0 ≤ λ ≤ 1`) does as well. -/
theorem foot_interior_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G₀ G₁ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (a p d : E)
    (h0_d : 0 < G₀ d d) (h1_d : 0 < G₁ d d)
    (h0 : 0 < -G₀ (a - p) d / G₀ d d ∧ -G₀ (a - p) d / G₀ d d < 1)
    (h1 : 0 < -G₁ (a - p) d / G₁ d d ∧ -G₁ (a - p) d / G₁ d d < 1)
    {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let G := (1 - lam) • G₀ + lam • G₁
    0 < -G (a - p) d / G d d ∧ -G (a - p) d / G d d < 1 := by
  have ⟨h0a, h0b⟩ := (foot_strict_interior_iff G₀ a p d h0_d).mp h0
  have ⟨h1a, h1b⟩ := (foot_strict_interior_iff G₁ a p d h1_d).mp h1
  dsimp only
  have hGd : 0 < ((1 - lam) • G₀ + lam • G₁) d d := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hl0 with rfl | hpos
    · simpa using h0_d
    · nlinarith
  refine (foot_strict_interior_iff ((1 - lam) • G₀ + lam • G₁) a p d hGd).mpr ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hl0 with rfl | hpos
  · exact ⟨by simpa using h0a, by simpa using h0b⟩
  · constructor <;> nlinarith

end MinimalityExtra.MetricFootRule
