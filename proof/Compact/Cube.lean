module

public import Compact.Main
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The reduction for solids with the rotations of the cube

`cube_reduces`: the domain `Symmetry.cube` is enough for the group of the 24 rotations of the cube. A view has no sign, so the domain of the views is the same as for all 48 symmetries.
Each threefold axis `a = (±1, ±1, ±1)` gives `|a · u| ≤ |q₀|` for the relative rotation, and each fourfold axis `a` gives `|a · u| ≤ (√2 - 1) |q₀|`.
-/

namespace Compact

open scoped Matrix

namespace Symmetry

/-- The rotations of the cube. The fourfold axes have 29 / 70 instead of `√2 - 1`, which is a little weaker. -/
def cube : Symmetry where
  walls := [.turn (1, 1, 1), .turn (-1, 1, 1), .turn (1, -1, 1), .turn (1, 1, -1), .turn (70, 0, 0) 29, .turn (0, 70, 0) 29, .turn (0, 0, 70) 29]
  small := by decide
  sorted := true
  low := 0
  charts := 1

/-- The rotations of the cube as matrices: the permutations of the coordinates times their signs, with an even number of changes of the sign. -/
def cubeList : List (Matrix (Fin 3) (Fin 3) ℤ) := signs.flatMap fun d =>
  [!![1, 0, 0; 0, 1, 0; 0, 0, 1], !![0, 1, 0; 0, 0, 1; 1, 0, 0], !![0, 0, 1; 1, 0, 0; 0, 1, 0],
   !![-1, 0, 0; 0, 0, -1; 0, -1, 0], !![0, 0, -1; 0, -1, 0; -1, 0, 0], !![0, -1, 0; -1, 0, 0; 0, 0, -1]].map (· * d)

theorem cube_group : IsIntegerGroup cubeList := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Symmetry

/-- The inequality for a fourfold axis. -/
theorem wall_quarter {n u a : Fin 3 → ℝ} {t : ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : IsMax (reals Symmetry.cubeList) n R) (hq : 0 < qsq t u) (hR : qsq t u • R = turnMat t u)
    {g : Matrix (Fin 3) (Fin 3) ℤ} (hg : g ∈ Symmetry.cubeList) (hd : g.det = 1) (ha : a ⬝ᵥ a = 1) (e : (2 : ℝ) • real g = turnMat 1 a) : 70 * |u ⬝ᵥ a| ≤ 29 * |t| := by
  have hG := Symmetry.cube_group.isFiniteGroup
  have hg : real g ∈ reals Symmetry.cubeList := ⟨g, hg, rfl⟩
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1 := h.turn_abs hq hR hg (hG.inv _ hg) (by rw [real_det, hd]; simp) (k := √2) (m₀ := 1) (m := a) (Real.sqrt_nonneg 2) (by rw [qsq, ha, s2]; norm_num) (by rw [s2, e])
  have h2 : √2 ≤ 99 / 70 := Real.sqrt_le_iff.mpr (by norm_num)
  nlinarith [abs_nonneg t]

/-- **The reduction for solids with the rotations of the cube.** -/
theorem cube_reduces : Symmetry.cube.Reduces (reals Symmetry.cubeList) where
  group := Symmetry.cube_group.isFiniteGroup
  low := by decide
  view n hn := by
    -- up to the sign, the rotations are the symmetries of the tetrahedron
    have hs : ∀ g ∈ Symmetry.tetra, g ∈ Symmetry.cubeList ∨ -g ∈ Symmetry.cubeList := by decide +kernel
    obtain ⟨_, ⟨g, hg, rfl⟩, c, p, q, hc, hd, h⟩ := td_reduces.view n hn
    have hd : Symmetry.cube.View p q := ⟨hd.low_p, hd.low_q, hd.p_le, hd.q_le, hd.sorted, by simp [Symmetry.cube]⟩
    rcases hs g hg with h' | h'
    · exact ⟨_, ⟨g, h', rfl⟩, c, p, q, hc, hd, h⟩
    · refine ⟨_, ⟨-g, h', rfl⟩, -c, p, q, neg_ne_zero.mpr hc, hd, ?_⟩
      have e : real (-g) = -real g := by ext i j; simp [real]
      rw [e, Matrix.neg_mulVec, neg_smul_neg, h]
  cell {n R} hn h q₀ u hq hR := by
    have h3 := cell_of_isMax (W := [.turn (1, 1, 1), .turn (-1, 1, 1), .turn (1, -1, 1), .turn (1, 1, -1)]) Symmetry.cube_group (by decide +kernel) hn h hq hR
    have q := fun {a g} (hg : g ∈ Symmetry.cubeList) hd ha e => wall_quarter (a := a) h hq hR hg hd ha e
    have x := q (a := ![1, 0, 0]) (g := !![1, 0, 0; 0, 0, -1; 0, 1, 0]) (by decide +kernel) (by decide +kernel) (by simp [dotProduct, Fin.sum_univ_three])
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [turnMat])
    have y := q (a := ![0, 1, 0]) (g := !![0, 0, 1; 0, 1, 0; -1, 0, 0]) (by decide +kernel) (by decide +kernel) (by simp [dotProduct, Fin.sum_univ_three])
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [turnMat])
    have z := q (a := ![0, 0, 1]) (g := !![0, -1, 0; 1, 0, 0; 0, 0, 1]) (by decide +kernel) (by decide +kernel) (by simp [dotProduct, Fin.sum_univ_three])
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [turnMat])
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val, mul_zero, mul_one, add_zero, zero_add] at x y z
    simp only [Cell, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h3
    have s : ∀ {v : ℝ}, 70 * |v| ≤ 29 * |q₀| → |70 * v| ≤ 29 * |q₀| := fun h => by rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 70)]
    simp only [Cell, Symmetry.cube, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, ?_, ?_, ?_⟩ <;>
      simp only [Wall.Holds, vec, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Int.cast_zero, zero_mul, add_zero, zero_add] <;> push_cast
    exacts [s x, s y, s z]
  chart {n q₀ u} h hc := by
    simp only [Cell, Symmetry.cube, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Wall.Holds, vec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val, Int.cast_zero, zero_mul, add_zero, zero_add, abs_mul] at hc
    push_cast at hc
    norm_num at hc
    obtain ⟨-, -, -, -, x, y, z⟩ := hc
    have := abs_nonneg q₀
    refine inChart_zero h (fun i => ?_) (by decide)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

end Compact

end
