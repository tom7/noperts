module

public import MinimalityExtra.TriakisTetrahedronFits
import MinimalityExtra.TriakisNear
import MinimalityExtra.TriakisTetrahedronRigid

/-!
# A family of triakis tetrahedra that are Noperts

`family_of_farTables` puts together the rigid views of `TriakisTetrahedronRigid.lean`, the limit argument of `TriakisTetrahedronNear.lean`, the
fits of `TriakisTetrahedronFits.lean` and the certificates of `TriakisNear.lean`.
-/

@[expose] public section

namespace TriakisTetrahedron

open Noperts TriakisTetrahedron.Model

/-- For `1/2 < a < 1/√3` the views `(x, y, z)` with `0 ≤ z ≤ y ≤ x` and `(1 - a) (x - y) ≤ 2 a z` are rigid to first order, except the normal `(1, 1, 0)`. -/
theorem rigidAt_views {a : ℝ} (h0 : 1 / 2 < a) (h1 : 3 * a ^ 2 < 1) (x y z : ℝ) (_hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (h : (1 - a) * (x - y) ≤ 2 * a * z) (hM : ¬ (x = y ∧ z = 0)) : Robust.RigidAt (solid a) !₂[x, y, z] := by
  have ha : 0 < a := by linarith
  have e : !₂[x, y, z] = at3 a (y - z) ((x - y) / (2 * a)) (z - (1 - a) * ((x - y) / (2 * a))) := by
    have hw : (x - y) / (2 * a) * (2 * a) = x - y := div_mul_cancel₀ _ (by positivity)
    generalize (x - y) / (2 * a) = w at hw ⊢
    ext k; fin_cases k
    all_goals simp [at3]
    linarith
  rw [e]
  refine rigidAt_at3 h0 h1 (by linarith) (div_nonneg (by linarith) (by linarith)) ?_ ?_
  · rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ (by linarith)]; linarith
  · rintro ⟨g1, g2⟩
    rw [g1, mul_zero, sub_zero] at g2
    exact hM ⟨by linarith [(div_eq_zero_iff.1 g1).resolve_right (by linarith)], g2⟩

/-- **The triakis tetrahedra with `a` close to `11/20` are Noperts, and no two of them are similar.** `FarTablesValid` is checked by the program
`checkTriakisTetrahedronFar`. `CapFitHolds` has a certificate too, but this is not connected to Lean. -/
theorem family_of_farTables (hF : FarTablesValid) (hC : CapFitHolds) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ a, |a - 11 / 20| < ε → IsNopert (Finset.univ.image (solid a))) ∧
      ∀ a b, |a - 11 / 20| < ε → |b - 11 / 20| < ε → (∃ σ : Equiv.Perm (Fin 8), Similar (solid a) (solid b ∘ σ)) → a = b :=
  family_of_facts hF hC MinimalityExtra.TriakisNear.near_fit fun x y z hz hy hx _ h hM => rigidAt_views (by norm_num) (by norm_num) x y z hz hy hx h hM

end TriakisTetrahedron
