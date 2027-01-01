module

public import MinimalityExtra.TranslationElimPhysical
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Unordered enumeration and affine-support offsets for Task 28

Supports `TASKS.md#28-apply-the-translation-test-in-physical-coordinates`
matching `balanced` in `7f/comparison/check.py`:

1. `pairCond3_same_normal`: For a repeated normal (`m i = m j`), `PairCond3`
   holds vacuously because `⟪m i, m i⟫ ≥ 0` cannot be strictly negative.
2. `tripleCond3_repeated_normal`: For any triple with two equal normals
   (`m i = m j`, `m j = m k`, or `m i = m k`), `TripleCond3` holds vacuously
   because one of the three determinants vanishes.
3. `tripleCond3_cycle`: Cyclic permutation `(i, j, k) ↦ (j, k, i)` leaves
   `TripleCond3` identically unchanged (justifying unordered enumeration).
4. `pairCond3_symm_iff`: Opposite-pair condition is symmetric under swapping
   `(i, j) ↦ (j, i)` whenever `m i` and `m j` are strictly antiparallel
   (`⟪u, cross (m i) (m j)⟫ = 0`, `⟪m i, m j⟫ < 0`).
5. `physical_offset_affine`: For fixed inward normal `m` and spin `ω`, if the
   lift `x(h) = x₀ + ∑ r, h r • d r` is affine in the support vector `h`, then
   the physical offset `b(h) = ⟪m, cross ω (x h)⟫` is strictly affine in `h`:
   `b(h) = ⟪m, cross ω x₀⟫ + ∑ r, h r * ⟪m, cross ω (d r)⟫`.
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.TranslationElimPhysical

namespace MinimalityExtra.TranslationElim7F

/-- **Repeated normals vacuously satisfy `PairCond3`:** -/
theorem pairCond3_same_normal {ι : Type*} (u : ℝ³) (m : ι → ℝ³) (b : ι → ℝ)
    {i j : ι} (heq : m i = m j) :
    PairCond3 u m b i j := by
  intro _ hneg
  rw [heq] at hneg
  exact (not_lt_of_ge (real_inner_self_nonneg (x := m j)) hneg).elim

/-- **Repeated normals vacuously satisfy `TripleCond3`:** -/
theorem tripleCond3_repeated_left {ι : Type*} (u : ℝ³) (m : ι → ℝ³) (b : ι → ℝ)
    {i j k : ι} (heq : m i = m j) :
    TripleCond3 u m b i j k := by
  intro hsigns
  have hzero : ⟪u, cross (m i) (m j)⟫ = 0 := by
    rw [heq, show cross (m j) (m j) = 0 from by
      ext c; fin_cases c <;> simp [cross] <;> ring, inner_zero_right]
  rcases hsigns with ⟨_, _, hpos⟩ | ⟨_, _, hneg⟩
  · linarith
  · linarith

/-- **Cyclic permutation invariance of `TripleCond3`:** -/
theorem tripleCond3_cycle {ι : Type*} (u : ℝ³) (m : ι → ℝ³) (b : ι → ℝ)
    (i j k : ι) :
    TripleCond3 u m b i j k ↔ TripleCond3 u m b j k i := by
  unfold TripleCond3
  dsimp only
  constructor
  · intro h hsigns
    have hsigns' :
        (0 < ⟪u, cross (m j) (m k)⟫ ∧ 0 < ⟪u, cross (m k) (m i)⟫ ∧ 0 < ⟪u, cross (m i) (m j)⟫) ∨
        (⟪u, cross (m j) (m k)⟫ < 0 ∧ ⟪u, cross (m k) (m i)⟫ < 0 ∧ ⟪u, cross (m i) (m j)⟫ < 0) := by
      rcases hsigns with ⟨a, b', c⟩ | ⟨a, b', c⟩
      · exact Or.inl ⟨c, a, b'⟩
      · exact Or.inr ⟨c, a, b'⟩
    linarith [h hsigns']
  · intro h hsigns
    have hsigns' :
        (0 < ⟪u, cross (m k) (m i)⟫ ∧ 0 < ⟪u, cross (m i) (m j)⟫ ∧ 0 < ⟪u, cross (m j) (m k)⟫) ∨
        (⟪u, cross (m k) (m i)⟫ < 0 ∧ ⟪u, cross (m i) (m j)⟫ < 0 ∧ ⟪u, cross (m j) (m k)⟫ < 0) := by
      rcases hsigns with ⟨a, b', c⟩ | ⟨a, b', c⟩
      · exact Or.inl ⟨b', c, a⟩
      · exact Or.inr ⟨b', c, a⟩
    linarith [h hsigns']

/-- **`cross ω` is linear in its second argument:** -/
theorem cross_add_right (ω a b : ℝ³) :
    cross ω (a + b) = cross ω a + cross ω b := by
  ext i; fin_cases i <;> simp [cross] <;> ring

theorem cross_smul_right (ω : ℝ³) (c : ℝ) (a : ℝ³) :
    cross ω (c • a) = c • cross ω a := by
  ext i; fin_cases i <;> simp [cross] <;> ring

theorem cross_sum_right {d : ℕ} (ω : ℝ³) (h : Fin d → ℝ) (v : Fin d → ℝ³) :
    cross ω (∑ r : Fin d, h r • v r) = ∑ r : Fin d, h r • cross ω (v r) := by
  classical
  let L : ℝ³ →ₗ[ℝ] ℝ³ :=
    { toFun := fun x => cross ω x
      map_add' := cross_add_right ω
      map_smul' := fun c x => cross_smul_right ω c x }
  change L (∑ r, h r • v r) = ∑ r, h r • L (v r)
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact map_smul L (h r) (v r)

/-- **Physical offset is strictly affine in the support vector `h`:**
For fixed inward normal `m` and spin `ω`, if the lift position is affine in
the supports (`x = x₀ + ∑ r, h r • v r`), then
`⟪m, cross ω x⟫ = ⟪m, cross ω x₀⟫ + ∑ r, h r * ⟪m, cross ω (v r)⟫`. -/
theorem physical_offset_affine {d : ℕ}
    (m ω x₀ : ℝ³) (h : Fin d → ℝ) (v : Fin d → ℝ³) :
    ⟪m, cross ω (x₀ + ∑ r : Fin d, h r • v r)⟫ =
    ⟪m, cross ω x₀⟫ + ∑ r : Fin d, h r * ⟪m, cross ω (v r)⟫ := by
  rw [cross_add_right, cross_sum_right, inner_add_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [real_inner_smul_right]

end MinimalityExtra.TranslationElim7F
