module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# General size-exclusion Farkas certificate for Task 44.3

Formalizes the reusable logic that excludes all realizing supports for fixed
normals once a finite family of strict incidence inequalities and weak
clipped-window support inequalities is inconsistent:

1. `weak_le_of_strict_gt_implies`: If `¬ P` holds and `c < x → P`, then `x ≤ c`.
2. `weak_le_of_interior_limit`: If `u : ℝ → ℝ` is continuous at `a` and
   `∀ t ∈ Set.Ioo a b, u t ≤ 0` with `a < b`, then `u a ≤ 0` (and symmetrically
   at `b`). Used to pass from strict interior-ray ascent inequalities on a
   clipped window `(lo, hi)` to the two weak support inequalities at the
   endpoints `lo` and `hi`!
3. `farkas_strict_weak_inconsistent`: If `α : Fin m → ℝ` (`αᵢ ≥ 0`),
   `β : Fin k → ℝ` (`βⱼ ≥ 0`), `s : Fin m → ℝ` (`sᵢ < 0`), `w : Fin k → ℝ`
   (`wⱼ ≤ 0`), and at least one `i₀` has `α i₀ > 0`, then
   `∑ i, α i * s i + ∑ j, β j * w j < 0` — hence they cannot sum to zero!
4. `isLocallyRupert_of_linear_certificate`: Given a variable vector `h : Fin d → ℝ`,
   strict incidence rows `A : Fin m → Fin d → ℝ`, `b : Fin m → ℝ`, and weak
   clipped-window rows `C : Fin k → Fin d → ℝ`, `d' : Fin k → ℝ`, if
   nonnegative multipliers `α, β` cancel every coordinate of `h` and give a
   nonpositive RHS with some `α i₀ > 0`, then **every** realization satisfying
   the strict incidences and weak bounds is impossible — hence `P` holds!
-/

namespace MinimalityExtra.PentagonCycleSupport

/-- **Weak inequality from contrapositive:**
If a realization is non-LR (`¬ P`) and strict inequality `0 < x` implies `P`,
then `x ≤ 0`. -/
theorem weak_le_of_strict_gt_implies {P : Prop} {x : ℝ}
    (hnot : ¬ P) (himp : 0 < x → P) : x ≤ 0 :=
  not_lt.mp fun hlt => hnot (himp hlt)

/-- **One-sided limit from the left endpoint `a` of an open window `(a, b)`:**
If `f : ℝ → ℝ` is continuous at `a`, `a < b`, and `f t ≤ 0` for all `t ∈ (a, b)`,
then `f a ≤ 0`. -/
theorem weak_le_at_left_endpoint {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousAt f a)
    (hle : ∀ t ∈ Set.Ioo a b, f t ≤ 0) :
    f a ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hmem : ∀ᶠ t in nhds a, 0 < f t :=
    hcont.eventually (Ioi_mem_nhds hpos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hmem
  let t := a + min δ (b - a) / 2
  have hmin_pos : 0 < min δ (b - a) := lt_min hδ_pos (sub_pos.mpr hab)
  have ht_Ioo : t ∈ Set.Ioo a b := by
    constructor
    · dsimp [t]; linarith
    · dsimp [t]; linarith [min_le_right δ (b - a)]
  have ht_dist : dist t a < δ := by
    rw [Real.dist_eq]
    have : t - a = min δ (b - a) / 2 := by dsimp [t]; ring
    rw [this, abs_of_pos (by linarith)]
    linarith [min_le_left δ (b - a)]
  have hft_pos : 0 < f t := hδ ht_dist
  exact not_le_of_gt hft_pos (hle t ht_Ioo)

/-- **One-sided limit from the right endpoint `b` of an open window `(a, b)`:**
If `f : ℝ → ℝ` is continuous at `b`, `a < b`, and `f t ≤ 0` for all `t ∈ (a, b)`,
then `f b ≤ 0`. -/
theorem weak_le_at_right_endpoint {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousAt f b)
    (hle : ∀ t ∈ Set.Ioo a b, f t ≤ 0) :
    f b ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hmem : ∀ᶠ t in nhds b, 0 < f t :=
    hcont.eventually (Ioi_mem_nhds hpos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hmem
  let t := b - min δ (b - a) / 2
  have hmin_pos : 0 < min δ (b - a) := lt_min hδ_pos (sub_pos.mpr hab)
  have ht_Ioo : t ∈ Set.Ioo a b := by
    constructor
    · dsimp [t]; linarith [min_le_right δ (b - a)]
    · dsimp [t]; linarith
  have ht_dist : dist t b < δ := by
    rw [Real.dist_eq]
    have : t - b = -(min δ (b - a) / 2) := by dsimp [t]; ring
    rw [this, abs_neg, abs_of_pos (by linarith)]
    linarith [min_le_left δ (b - a)]
  have hft_pos : 0 < f t := hδ ht_dist
  exact not_le_of_gt hft_pos (hle t ht_Ioo)

/-- **Strict-plus-weak Farkas contradiction:**
A nonnegative linear combination of strict negative quantities `s i < 0`
(with at least one `α i₀ > 0`) and weak nonpositive quantities `w j ≤ 0`
is strictly negative. -/
theorem farkas_strict_weak_inconsistent {m k : ℕ}
    {α : Fin m → ℝ} {s : Fin m → ℝ}
    {β : Fin k → ℝ} {w : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hs : ∀ i, s i < 0)
    (hβ : ∀ j, 0 ≤ β j) (hw : ∀ j, w j ≤ 0)
    {i₀ : Fin m} (hα₀ : 0 < α i₀) :
    (∑ i, α i * s i) + (∑ j, β j * w j) < 0 := by
  have h1 : ∑ i, α i * s i < 0 := by
    have hsplit : ∑ i, α i * s i = α i₀ * s i₀ + ∑ i ∈ Finset.univ.erase i₀, α i * s i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    have hneg0 : α i₀ * s i₀ < 0 := mul_neg_of_pos_of_neg hα₀ (hs i₀)
    have hrest : ∑ i ∈ Finset.univ.erase i₀, α i * s i ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hα i) (hs i).le
    linarith
  have h2 : ∑ j, β j * w j ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hβ j) (hw j)
  linarith

/-- **General size-exclusion theorem from an inconsistent strict+weak linear system:**
If for every realization `h : Fin d → ℝ` satisfying `¬ P`, all strict incidence
inequalities `∑ r, A i r * h r < b i` and all weak clipped-window inequalities
`∑ r, C j r * h r ≤ rhs j` hold, and there exist nonnegative multipliers `α, β`
with some `α i₀ > 0` such that:
- `∑ i, α i * A i r + ∑ j, β j * C j r = 0` for every coordinate `r : Fin d`, and
- `∑ i, α i * b i + ∑ j, β j * rhs j ≤ 0`,
then `P` (e.g. `IsLocallyRupert V`) **must hold** for that realization! -/
theorem holds_of_inconsistent_supports {P : Prop} {d m k : ℕ}
    {h : Fin d → ℝ}
    {A : Fin m → Fin d → ℝ} {b : Fin m → ℝ}
    {C : Fin k → Fin d → ℝ} {rhs : Fin k → ℝ}
    {α : Fin m → ℝ} {β : Fin k → ℝ}
    (hstrict : ¬ P → ∀ i, (∑ r, A i r * h r) < b i)
    (hweak : ¬ P → ∀ j, (∑ r, C j r * h r) ≤ rhs j)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    {i₀ : Fin m} (hα₀ : 0 < α i₀)
    (hcancel : ∀ r : Fin d, (∑ i, α i * A i r) + (∑ j, β j * C j r) = 0)
    (hrhs : (∑ i, α i * b i) + (∑ j, β j * rhs j) ≤ 0) :
    P := by
  by_contra hnot
  have hneg := farkas_strict_weak_inconsistent
    (α := α) (s := fun i => (∑ r, A i r * h r) - b i)
    (β := β) (w := fun j => (∑ r, C j r * h r) - rhs j)
    hα (fun i => sub_neg.mpr (hstrict hnot i))
    hβ (fun j => sub_nonpos.mpr (hweak hnot j)) hα₀
  have hsum_eq :
      (∑ i, α i * ((∑ r, A i r * h r) - b i)) +
      (∑ j, β j * ((∑ r, C j r * h r) - rhs j)) =
      (∑ r, ((∑ i, α i * A i r) + (∑ j, β j * C j r)) * h r) -
      ((∑ i, α i * b i) + (∑ j, β j * rhs j)) := by
    have hA : ∑ i, α i * ∑ r, A i r * h r = ∑ r, (∑ i, α i * A i r) * h r := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    have hC : ∑ j, β j * ∑ r, C j r * h r = ∑ r, (∑ j, β j * C j r) * h r := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib]
    linarith
  rw [hsum_eq] at hneg
  simp_rw [hcancel, zero_mul, Finset.sum_const_zero] at hneg
  linarith

end MinimalityExtra.PentagonCycleSupport
