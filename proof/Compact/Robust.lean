module

public import Compact.Main
public import MinimalityExtra.IntegerSolid

@[expose] public section

/-!
# The far part of a robust nopert

`fitsOnlyWithin_of_covered` puts the result for a solid without symmetries into the form of `MinimalityExtra.FitsOnlyWithin`. Together with a proof for small relative rotations
(`MinimalityExtra.IntegerSolid.near_points`), `MinimalityExtra.robust_of_far_near` shows that the solid is a robust nopert.
-/

namespace Compact

open scoped Matrix
open MinimalityExtra IntegerSolid

/-- **A shadow fits into a shadow, also with contact, only if the relative rotation has an angle `θ` with `tan (θ / 2) ≤ 1 / R`**, if the twelve root boxes are covered up to the
cube `|w i| ≤ 1 / k` in this ball. -/
theorem fitsOnlyWithin_of_covered (P : Solid) {n k R : ℕ} (hn : P.pts.length = n) (hk : 0 < k) (hR : 3 * R ^ 2 ≤ k ^ 2)
    (H : ∀ i < 3, ∀ c < 4, Covered (P.chart i).vert .none [cube k] c root) : FitsOnlyWithin (points n P.pts) R := by
  subst hn
  intro I hI O hO o h
  have e : ∀ j, points P.pts.length P.pts j = WithLp.toLp 2 (P.vert j) := fun j => by
    ext i
    fin_cases i <;> simp [points, IntegerSolid.vec, entry, Solid.vert, Compact.vec]
  have h2 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1
  obtain ⟨w, hw, hQ⟩ := exists_small_rotation hk H (view_ne_zero hO) (relative_mem hI hO) (insideM_of_fits h2 (o := o) fun i => by simpa only [ShadowFits, e] using h i)
  -- the trace of the relative rotation
  have ht := congrArg Matrix.trace hQ
  rw [Matrix.trace_smul, smul_eq_mul] at ht
  have e1 : (turnMat 1 w).trace = 3 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by simp [turnMat, Matrix.trace, Fin.sum_univ_three]; ring
  have e2 : qsq 1 w = 1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by simp [qsq, dotProduct, Fin.sum_univ_three]; ring
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have sq : ∀ i, (k : ℝ) ^ 2 * w i ^ 2 ≤ 1 := fun i => by
    have := pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
    rw [sq_abs, div_pow, one_pow, le_div_iff₀ (by positivity)] at this
    linarith
  have hR' : (3 : ℝ) * R ^ 2 ≤ k ^ 2 := by exact_mod_cast hR
  have hW : 0 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by positivity
  have hs : (R : ℝ) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR' hW
    linarith [sq 0, sq 1, sq 2]
  rw [e1, e2] at ht
  generalize w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = W at ht hs hW
  have et : (Oᵀ * I).trace = (3 - W) / (1 + W) := by rw [eq_div_iff (by positivity)]; linarith
  rw [et, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end Compact

end
