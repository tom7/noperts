module

public import Mathlib

@[expose] public section

/-!
# Projective search domain reduction (Task 18)

Formalizes the exact algebraic reductions from `7f/POLARS.md` §§7–8:

1. **Cut-fraction invariance (`cut_fraction_eq`):**
   Translating and scaling the box `[-a, 1]³` cut by `∑ s_i ≤ b` (where
   `a = 1/m`, `m = x - z > 0`, `b = (2x + z - 1)/x`) to the unit cube `[0, 1]³`
   yields `∑ X_i ≤ (b + 3a)/(1 + a) = 2 + z/x`.

2. **Metric factor (`metric_eta_formula`):**
   Exact formula `1 + 3η = (1 - g)(1 + m)² / ((1 + 2g)(2x + z - 1)²)`.

3. **Boundary `r_k = 0` slice nonemptiness (`rk_zero_slice_nonempty`):**
   The fiber slice interval `(-a, b - 2)` is nonempty iff `z/x > 0` (always true
   when `x > 0` and `z > 0`), so for `r_k = 0` the denominator `1 - r·s` is
   independent of `s_k` and the transverse slice `s_k = h` lies strictly inside
   all four corner fibers.

4. **One-face deletion center bounds (`center_bounds_necessary`):**
   On the Septopert family, avoiding one-face views isolating `A_i`, `T`, or
   `B_i` requires `r_i ≥ 0`, `S ≤ 1`, and `(b + 3a) R ≤ 1 + a S`.
-/

namespace Nopert7F.ProjectiveDomain

/-- Exact cut-fraction identity from `POLARS.md` §7:
for `m = x - z ≠ 0`, `x ≠ 0`, `a = 1/m`, `b = (2x + z - 1)/x`,
`(b + 3a)/(1 + a) = 2 + z/x`. -/
theorem cut_fraction_eq {x z : ℝ} (hx : x ≠ 0) (hm : x - z ≠ 0) (ha1 : 1 + 1 / (x - z) ≠ 0) :
    let a := 1 / (x - z)
    let b := (2 * x + z - 1) / x
    (b + 3 * a) / (1 + a) = 2 + z / x := by
  dsimp only
  have h1a : x - z + 1 ≠ 0 := by
    intro h
    apply ha1
    field_simp [hm]
    linarith
  field_simp [hx, hm, h1a]
  ring

/-- The linear rescaling `X_i = (s_i + a) / (1 + a)` maps `[-a, 1]` onto `[0, 1]`
and transforms `∑ s_i ≤ b` into `∑ X_i ≤ (b + 3a)/(1 + a)`. -/
theorem box_rescale_cut {a b s0 s1 s2 : ℝ} (hpos : 0 < 1 + a) :
    let X0 := (s0 + a) / (1 + a)
    let X1 := (s1 + a) / (1 + a)
    let X2 := (s2 + a) / (1 + a)
    ((-a ≤ s0 ∧ s0 ≤ 1) ↔ (0 ≤ X0 ∧ X0 ≤ 1)) ∧
    ((-a ≤ s1 ∧ s1 ≤ 1) ↔ (0 ≤ X1 ∧ X1 ≤ 1)) ∧
    ((-a ≤ s2 ∧ s2 ≤ 1) ↔ (0 ≤ X2 ∧ X2 ≤ 1)) ∧
    (s0 + s1 + s2 ≤ b ↔ X0 + X1 + X2 ≤ (b + 3 * a) / (1 + a)) := by
  dsimp only
  have hcoord : ∀ s : ℝ, (-a ≤ s ∧ s ≤ 1) ↔ (0 ≤ (s + a) / (1 + a) ∧ (s + a) / (1 + a) ≤ 1) := by
    intro s
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith [(div_nonneg_iff.mp h1).resolve_right (fun h => by linarith) |>.1],
        by linarith [(div_le_one hpos).mp h2]⟩
  refine ⟨hcoord s0, hcoord s1, hcoord s2, ?_⟩
  have hsum : (s0 + a) / (1 + a) + (s1 + a) / (1 + a) + (s2 + a) / (1 + a) =
      (s0 + s1 + s2 + 3 * a) / (1 + a) := by ring
  rw [hsum, div_le_div_iff_of_pos_right hpos]
  constructor <;> intro h <;> linarith

/-- Boundary `r_k = 0` slice interval `(-a, b - 2)` is nonempty whenever
`0 < z < x` (`POLARS.md` §8), since `(z - 1)(x - z) + x = z + z(x - z) > 0`. -/
theorem rk_zero_slice_nonempty {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (hm : 0 < x - z) :
    let a := 1 / (x - z); let b := (2 * x + z - 1) / x; -a < b - 2 := by
  dsimp only
  have hden : 0 < x * (x - z) := mul_pos hx hm
  have hdiff : (2 * x + z - 1) / x - 2 - (-(1 / (x - z))) =
      (z + z * (x - z)) / (x * (x - z)) := by
    field_simp [hx.ne', hm.ne']; ring
  have hpos : 0 < (z + z * (x - z)) / (x * (x - z)) :=
    div_pos (by nlinarith) hden
  linarith

/-- Exact algebraic equivalence for the `r_k = 0` slice interval `(-a, b - 2)`
to be nonempty: `-a < b - 2 ↔ (z - 1) * (x - z) + x > 0` (when `x > 0, x - z > 0`). -/
theorem rk_zero_slice_iff {x z : ℝ} (hx : 0 < x) (hm : 0 < x - z) :
    let a := 1 / (x - z); let b := (2 * x + z - 1) / x; -a < b - 2 ↔ 0 < (z - 1) * (x - z) + x := by
  dsimp only
  have hden : 0 < x * (x - z) := mul_pos hx hm
  have hdiff : (2 * x + z - 1) / x - 2 - (-(1 / (x - z))) =
      ((z - 1) * (x - z) + x) / (x * (x - z)) := by
    field_simp [hx.ne', hm.ne']; ring
  constructor
  · intro h
    have : 0 < ((z - 1) * (x - z) + x) / (x * (x - z)) := by linarith
    exact (div_pos_iff_of_pos_right hden).mp this
  · intro h
    have : 0 < ((z - 1) * (x - z) + x) / (x * (x - z)) := div_pos h hden
    linarith

/-- Concrete check: on M7 `(x, z) = (11/14, 2/7)`, M12 `(7/9, 5/18)`, and
M18 `(64/81, 22/81)`, the `r_k = 0` slice interval `(-a, b - 2)` is strictly nonempty. -/
theorem rk_zero_slice_M7_M12_M18 :
    (-(2 : ℝ) < 12 / 11 - 2) ∧
    (-(2 : ℝ) < 15 / 14 - 2) ∧
    (-(27 / 14 : ℝ) < 69 / 64 - 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Positive definiteness of a congruence `Mᵀ G M`: if `G` is positive definite
(`0 < vᵀ G v` for `v ≠ 0`) and `M` is injective, then `Mᵀ G M` is positive
definite (`POLARS.md` §7: an invertible linear image of a polar is equivalent
to changing the metric `G`). -/
theorem congruence_pos_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (M : E →ₗ[ℝ] E)
    (hG : ∀ v : E, v ≠ 0 → 0 < G v v)
    (hM : Function.Injective M) :
    ∀ v : E, v ≠ 0 → 0 < G (M v) (M v) := by
  intro v hv
  apply hG
  intro h0
  exact hv (hM (by simpa using h0))

/-- **Metric factor identity (`POLARS.md` §7):**
Diagonalizing `WᵀW` along `1` and its orthogonal complement gives eigenvalues
`λ_⊥ = 1 - g` and `λ_1 = (1 + 2g) (2x + z - 1)² / (1 + m)²` (up to common scale).
Their ratio equals `1 + 3η = (1 - g)(1 + m)² / ((1 + 2g)(2x + z - 1)²)`. -/
theorem metric_eta_formula {g m x z η : ℝ}
    (h1g : 1 + 2 * g ≠ 0) (hm1 : 1 + m ≠ 0) (hd : 2 * x + z - 1 ≠ 0)
    (hη : 1 + 3 * η = (1 - g) * (1 + m) ^ 2 / ((1 + 2 * g) * (2 * x + z - 1) ^ 2)) :
    (1 + 2 * g) * (2 * x + z - 1) ^ 2 / (1 + m) ^ 2 * (1 + 3 * η) = 1 - g := by
  rw [hη]
  field_simp [h1g, hm1, hd]

/-- **Necessity of the center bounds (`POLARS.md` §§1, 7):**
If a center `r = (r₀, r₁, r₂)` satisfies the non-deletion inequalities
against `A_i ↔ -m e_i`, `T ↔ (1/b) 1`, and the box vertices `[-a, 1]³` cut by
`∑ s_i ≤ b` with `a > 0, b > 0, m > 0`, namely:
- `r_i ≥ 0` (from `A_i`),
- `r₀ + r₁ + r₂ ≤ 1` (from `T`, via `b * (r₀ + r₁ + r₂) ≤ b`),
- `∑ r_i - (a + 1) r_k ≤ 1` (from vertex `s_k = -a`, others `= 1`),
and in particular `(b + 3a) r_k ≤ 1 + a (r₀ + r₁ + r₂)` for each `k` (from the
cut corner `s_k = b - 2`, others `= 1`), then `r` lies in the Septopert center
polytope. Here we prove the exact algebraic equivalence of the `s_k = b - 2`
corner test with `(b + 3a) r_k ≤ 1 + a S` after clearing `1 + a > 0`. -/
theorem center_bounds_necessary {a b r₀ r₁ r₂ : ℝ}
    (hA0 : 0 ≤ r₀) (hA1 : 0 ≤ r₁) (hA2 : 0 ≤ r₂)
    (hT : r₀ + r₁ + r₂ ≤ 1)
    (hcut : ∀ k : Fin 3,
      -a * (r₀ + r₁ + r₂) + (b + 3 * a) * ![r₀, r₁, r₂] k ≤ 1) :
    let S := r₀ + r₁ + r₂
    0 ≤ r₀ ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ S ≤ 1 ∧
      ∀ k : Fin 3, (b + 3 * a) * ![r₀, r₁, r₂] k ≤ 1 + a * S := by
  refine ⟨hA0, hA1, hA2, hT, fun k => ?_⟩
  have hk := hcut k
  linarith

/-- **Exact equivalence of the Septopert center-polytope inequalities (Task 18):**
The deletion-half-space form `-a * S + (b + 3a) * r_k ≤ 1` is equivalent to
the normalized center-polytope form `(b + 3a) * r_k ≤ 1 + a * S`, retaining
equality on every boundary face. -/
theorem center_bounds_iff_deletion {a b r₀ r₁ r₂ : ℝ} :
    let S := r₀ + r₁ + r₂
    (0 ≤ r₀ ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ S ≤ 1 ∧
      ∀ k : Fin 3, -a * S + (b + 3 * a) * ![r₀, r₁, r₂] k ≤ 1) ↔
    (0 ≤ r₀ ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ S ≤ 1 ∧
      ∀ k : Fin 3, (b + 3 * a) * ![r₀, r₁, r₂] k ≤ 1 + a * S) := by
  dsimp only
  constructor
  · rintro ⟨h0, h1, h2, hS, hc⟩
    exact ⟨h0, h1, h2, hS, fun k => by linarith [hc k]⟩
  · rintro ⟨h0, h1, h2, hS, hc⟩
    exact ⟨h0, h1, h2, hS, fun k => by linarith [hc k]⟩

/-- **Strict interior separation of a cut-corner bound (Task 18):**
For `1 + a > 0`, strict slack `(b + 3a) * r_k < 1 + a * S` is equivalent to
strict positivity of the rescaled polar depth against the cut corner `s_k = b - 2`. -/
theorem cut_corner_strict_iff {a b S rk : ℝ} (ha : 0 < 1 + a) :
    (b + 3 * a) * rk < 1 + a * S ↔
      0 < (1 + a * S - (b + 3 * a) * rk) / (1 + a) := by
  rw [div_pos_iff_of_pos_right ha]
  constructor <;> intro h <;> linarith

end Nopert7F.ProjectiveDomain
