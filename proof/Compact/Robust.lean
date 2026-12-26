module

public import Compact.Main
public import MinimalityExtra.IntegerSolid

@[expose] public section

/-!
# The far part of a robust nopert

`fitsOnlyWithin_of_regions` puts the result for a solid without symmetries into the form of `MinimalityExtra.FitsOnlyWithin`. Together with a proof for small relative rotations
(`MinimalityExtra.IntegerSolid.near_points`), `MinimalityExtra.robust_of_far_near` shows that the solid is a robust nopert.
-/

namespace Compact

open scoped Matrix
open MinimalityExtra IntegerSolid

/-- **A shadow fits into a shadow, also with contact, only if the relative rotation has an angle `θ` with `tan (θ / 2) ≤ 1 / R`**, if the twelve root boxes are covered up to
regions in this ball. The vertices are real; `covered_chart` gives the hypothesis for a solid between integer solids. -/
theorem fitsOnlyWithin_of_real {n R : ℕ} [Nonempty (Fin n)] {V : Fin n → Fin 3 → ℝ} {T : ℕ → List Region} (hT : ∀ i < 3, ∀ A ∈ T i, A.InBall R)
    (H : ∀ i : Fin 3, ∀ c < 4, Covered (fun j => V j ∘ shift i) .none (T i) c root) : FitsOnlyWithin (fun j => WithLp.toLp 2 (V j)) R := by
  intro I hI O hO o h
  have h2 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1
  obtain ⟨i, w, hw, hQ⟩ := exists_region H (view_ne_zero hO) (relative_mem hI hO) (insideM_of_fits h2 (o := o) fun i => by simpa only [ShadowFits] using h i)
  have hs : (R : ℝ) ^ 2 * (w ⬝ᵥ w) ≤ 1 := by
    rcases hw with rfl | ⟨A, hA, p, q, hin⟩
    · simp
    · exact hT i i.2 A hA p q w hin
  -- the trace of the relative rotation
  have ht := congrArg Matrix.trace hQ
  rw [Matrix.trace_smul, smul_eq_mul] at ht
  have e1 : (turnMat 1 (w ∘ (shift i).symm)).trace = 3 - w ⬝ᵥ w := by
    have e : (w ∘ (shift i).symm) ⬝ᵥ (w ∘ (shift i).symm) = w ⬝ᵥ w := Equiv.sum_comp (shift i).symm fun j => w j * w j
    rw [← e]
    simp [turnMat, Matrix.trace, Fin.sum_univ_three, dotProduct]; ring
  have hW : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have e2 : qsq 1 w = 1 + w ⬝ᵥ w := by simp [qsq]
  rw [e1, e2] at ht
  generalize w ⬝ᵥ w = W at ht hs hW
  have et : (Oᵀ * I).trace = (3 - W) / (1 + W) := by rw [eq_div_iff (by positivity)]; linarith
  rw [et, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The same for a solid with integer vertices. -/
theorem fitsOnlyWithin_of_regions (P : Solid) {n R : ℕ} (hn : P.pts.length = n) {T : ℕ → List Region} (hT : ∀ i < 3, ∀ A ∈ T i, A.InBall R)
    (H : ∀ i < 3, ∀ c < 4, Covered (P.chart i).vert .none (T i) c root) : FitsOnlyWithin (points n P.pts) R := by
  subst hn
  have e : points P.pts.length P.pts = fun j => WithLp.toLp 2 (P.vert j) := by
    funext j; ext i
    fin_cases i <;> simp [points, IntegerSolid.vec, entry, Solid.vert, Compact.vec]
  rw [e]
  exact fitsOnlyWithin_of_real hT fun i c hc => (H i i.2 c hc).of_chart

/-- The same with a cube as the region. -/
theorem fitsOnlyWithin_of_covered (P : Solid) {n k R : ℕ} (hn : P.pts.length = n) (hk : 0 < k) (hR : 3 * R ^ 2 ≤ k ^ 2)
    (H : ∀ i < 3, ∀ c < 4, Covered (P.chart i).vert .none [Region.cube k] c root) : FitsOnlyWithin (points n P.pts) R := by
  refine fitsOnlyWithin_of_regions P hn (T := fun _ => [Region.cube k]) (fun i _ A hA => ?_) H
  rw [List.mem_singleton.mp hA]
  exact Region.cuboid_inBall hk hk hk (by nlinarith [Nat.mul_le_mul_right (k ^ 4) hR])

end Compact

end
