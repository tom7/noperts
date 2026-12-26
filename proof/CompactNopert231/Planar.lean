module

public import CompactNopert231.Models
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# The quadrilaterals of #231

The height `z1` is chosen so that seed 1 is in one plane with seed 2, seed 3 and seed 2 turned back by 72 degrees. These are the corners of a quadrilateral; the other four are its images. Here we
prove that they are planar, and that `z1` is within `10⁻¹⁵` of the height in the table.
-/

namespace CompactNopert231

open Nopert231 Real

theorem cos72_sin72_close : |cos (2 * π / 5) - 309016994374947424 / 10 ^ 18| ≤ 1 / 10 ^ 17 ∧ |sin (2 * π / 5) - 951056516295153572 / 10 ^ 18| ≤ 1 / 10 ^ 17 := by
  have h := cosine_sine_close 1
  simpa [cosine, sine] using h

/-- The coordinate `nz` in the definition of `z1` isn't 0: the plane isn't vertical. -/
theorem normal_pos : 1 / 10 < ((seedVertex 3 0 : ℝ) - seedVertex 2 0) * (-sin (2 * π / 5) * seedVertex 2 0 + (cos (2 * π / 5) - 1) * seedVertex 2 1) -
    ((seedVertex 3 1 : ℝ) - seedVertex 2 1) * ((cos (2 * π / 5) - 1) * seedVertex 2 0 + sin (2 * π / 5) * seedVertex 2 1) := by
  obtain ⟨hc, hs⟩ := cos72_sin72_close
  rw [abs_le] at hc hs
  simp only [seedVertex, Matrix.cons_val]
  push_cast
  linarith

theorem z1_close : |z1 - seedVertex 1 2| ≤ 1 / 10 ^ 15 := by
  have hn := normal_pos
  obtain ⟨hc, hs⟩ := cos72_sin72_close
  rw [abs_le] at hc hs
  simp only [z1]
  have h0 := lt_trans (by norm_num : (0 : ℝ) < 1 / 10) hn
  rw [sub_right_comm, sub_div' h0.ne', abs_div, abs_of_pos h0, div_le_iff₀ h0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn.le (by norm_num))
  rw [abs_le]
  simp only [seedVertex, Matrix.cons_val]
  push_cast
  constructor <;> linarith

/-- The seeds of #231 are within `10⁻¹⁵` of the table. -/
theorem seed_close (j : Fin 4) (i : Fin 3) : |seed j i - seedVertex j i| ≤ 1 / 10 ^ 15 := by
  fin_cases i
  · simp [seed]
  · simp [seed]
  · by_cases h : j = 1
    · subst h
      simpa [seed] using z1_close
    · simp [seed, h]

/-- One turn less is a turn by the same angle, and then one back. -/
theorem turn_sub_one (k : Fin 5) (p : ℝ³) : turn (k - 1) p =
    turn k (WithLp.toLp 2 ![cos (2 * π / 5) * p 0 + sin (2 * π / 5) * p 1, -sin (2 * π / 5) * p 0 + cos (2 * π / 5) * p 1, p 2]) := by
  obtain ⟨hc, hs⟩ := angle_add_one (k - 1)
  rw [sub_add_cancel] at hc hs
  have h := Real.sin_sq_add_cos_sq (2 * π / 5)
  ext i
  fin_cases i <;> simp only [turn, hc, hs, Real.cos_add, Real.sin_add] <;> simp
  · linear_combination -(cos (2 * π * ((k - 1 : Fin 5) : ℕ) / 5) * p 0 - sin (2 * π * ((k - 1 : Fin 5) : ℕ) / 5) * p 1) * h
  · linear_combination -(sin (2 * π * ((k - 1 : Fin 5) : ℕ) / 5) * p 0 + cos (2 * π * ((k - 1 : Fin 5) : ℕ) / 5) * p 1) * h

/-- **The five quadrilaterals of #231 are planar.** -/
theorem quad_planar (k : Fin 5) : Coplanar ℝ {turn k (seed 1), turn k (seed 2), turn k (seed 3), turn (k - 1) (seed 2)} := by
  -- seed 1 is seed 2 plus a combination of the other two sides
  obtain ⟨a, b, h⟩ : ∃ a b : ℝ, turn k (seed 1) = a • (turn (k - 1) (seed 2) - turn k (seed 2)) + b • (turn k (seed 3) - turn k (seed 2)) + turn k (seed 2) := by
    have hn := (lt_trans (by norm_num : (0 : ℝ) < 1 / 10) normal_pos).ne'
    have hz : z1 = z1 := rfl
    conv_rhs at hz => simp only [z1]
    have e1 : ∀ j ≠ 1, seed j = WithLp.toLp 2 ![(seedVertex j 0 : ℝ), (seedVertex j 1 : ℝ), (seedVertex j 2 : ℝ)] := fun j h => by simp [seed, h]
    have e2 : seed 1 = WithLp.toLp 2 ![(seedVertex 1 0 : ℝ), (seedVertex 1 1 : ℝ), z1] := by simp [seed]
    rw [turn_sub_one, e1 2 (by decide), e1 3 (by decide), e2]
    generalize cos (2 * π / 5) = c at *
    generalize sin (2 * π / 5) = s at *
    generalize (seedVertex 1 0 : ℝ) = x1 at *; generalize (seedVertex 1 1 : ℝ) = y1 at *
    generalize (seedVertex 2 0 : ℝ) = x2 at *; generalize (seedVertex 2 1 : ℝ) = y2 at *; generalize (seedVertex 2 2 : ℝ) = z2 at *
    generalize (seedVertex 3 0 : ℝ) = x3 at *; generalize (seedVertex 3 1 : ℝ) = y3 at *; generalize (seedVertex 3 2 : ℝ) = z3 at *
    rw [hz]
    set n := (x3 - x2) * (-s * x2 + (c - 1) * y2) - (y3 - y2) * ((c - 1) * x2 + s * y2) with hN
    set a := ((x3 - x2) * (y1 - y2) - (y3 - y2) * (x1 - x2)) / n with ha
    set b := ((-s * x2 + (c - 1) * y2) * (x1 - x2) - ((c - 1) * x2 + s * y2) * (y1 - y2)) / n with hb
    have hx : x1 = a * ((c - 1) * x2 + s * y2) + b * (x3 - x2) + x2 := by
      rw [ha, hb]; field_simp; rw [hN]; ring
    have hy : y1 = a * (-s * x2 + (c - 1) * y2) + b * (y3 - y2) + y2 := by
      rw [ha, hb]; field_simp; rw [hN]; ring
    have hz : z2 - (-(z3 - z2) * (-s * x2 + (c - 1) * y2) * (x1 - x2) + (z3 - z2) * ((c - 1) * x2 + s * y2) * (y1 - y2)) / n = b * (z3 - z2) + z2 := by
      rw [hb]; field_simp; ring
    refine ⟨a, b, ?_⟩
    rw [hz]
    clear_value a b
    ext i
    fin_cases i <;> simp [turn]
    · linear_combination cos (2 * π * k / 5) * hx - sin (2 * π * k / 5) * hy
    · linear_combination sin (2 * π * k / 5) * hx + cos (2 * π * k / 5) * hy
  have hd : ∀ {p q}, p ∈ ({turn k (seed 2), turn k (seed 3), turn (k - 1) (seed 2)} : Set (ℝ³)) → q ∈ ({turn k (seed 2), turn k (seed 3), turn (k - 1) (seed 2)} : Set (ℝ³)) →
      p - q ∈ (affineSpan ℝ {turn k (seed 2), turn k (seed 3), turn (k - 1) (seed 2)}).direction := fun hp hq =>
    AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hp) (mem_affineSpan ℝ hq)
  refine (coplanar_insert_iff_of_mem_affineSpan ?_).mpr (coplanar_triple ℝ _ _ _)
  rw [h]
  exact AffineSubspace.vadd_mem_of_mem_direction (add_mem (Submodule.smul_mem _ _ (hd (by simp) (by simp))) (Submodule.smul_mem _ _ (hd (by simp) (by simp)))) (mem_affineSpan ℝ (by simp))

end CompactNopert231

end

/-- info: 'CompactNopert231.quad_planar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactNopert231.quad_planar
