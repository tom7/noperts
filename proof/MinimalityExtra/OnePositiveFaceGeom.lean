module

public import MinimalityExtra.OnePositiveFace
public import MinimalityExtra.FreeCorners
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# Constant-depth lifts, semicircle persistence, and equal-depth block (Task 42)

Supports `7f/COINCIDENCES.md` §§1–3 and
`TASKS.md#42-test-a-face-that-covers-the-shadow`:

1. `semicircle_persists_under_perturbation`: For a finite set of pinned corners
   whose outward screen normals `n i` all satisfy `⟪t, n i⟫ < 0`, there exists
   `δ > 0` such that adding any perturbation `v` with `‖v‖ < δ` preserves
   `⟪t + v, n i⟫ < 0` at every pinned corner simultaneously!
2. `const_depth_lift_decoupled_sign`: For any corner at depth `z`, the
   vertical velocity `1 + ε * x + K * z` is strictly positive at every pinned
   corner (`z = 0`) and strictly negative at every flexible corner (`z < 0`)
   once `K > 0` is chosen large enough relative to `1 + ε * x`.
3. `equal_depth_pair_blocks_x_both_signs`: For any two points `(x₁, y, z)` and
   `(x₂, y, z)` at equal `(y, z)`, no rigid velocity
   `(a - r * y - p * z, b + r * x - q * z, p * x + q * y + c)` can have
   strictly positive `x`-velocity at one and strictly negative `x`-velocity
   at the other.
-/

open scoped RealInnerProductSpace
open Minimality

namespace MinimalityExtra.OnePositiveFaceGeom

/-- **Equal-depth pair blocks opposite `x`-velocities for every rigid motion:** -/
theorem equal_depth_pair_blocks_x_both_signs
    (a p r y z : ℝ) :
    let vx := fun (_ : ℝ) => a - r * y - p * z
    ¬ (0 < vx 0 ∧ vx 1 < 0) := by
  dsimp only
  rintro ⟨h1, h2⟩
  linarith

/-- **Constant-depth vertical velocity separates pinned (`z = 0`) from flexible (`z < 0`):**
For `1 + ε * x > 0` and `z < 0`, choosing `K > (1 + ε * x) / (-z)` makes
`1 + ε * x + K * z < 0`, while at `z = 0` it stays strictly positive (`1 + ε * x > 0`). -/
theorem const_depth_vertical_separates
    {ε x z K : ℝ} (hpin : 0 < 1 + ε * x) (hz : z < 0)
    (hK : (1 + ε * x) / (-z) < K) :
    0 < 1 + ε * x + K * 0 ∧ 1 + ε * x + K * z < 0 := by
  constructor
  · linarith
  · have hneg : 0 < -z := by linarith
    have hmul : 1 + ε * x < K * (-z) := (div_lt_iff₀ hneg).mp hK
    linarith

/-- **Semicircle inward direction persists under small perturbations (finite pins):**
If `∀ i : Fin m, ⟪t, n i⟫ < 0`, then there exists `δ > 0` such that for every
`v` with `‖v‖ < δ`, `∀ i : Fin m, ⟪t + v, n i⟫ < 0`. -/
theorem semicircle_persists_under_perturbation {m : ℕ}
    (t : ℝ²) (n : Fin m → ℝ²)
    (hall : ∀ i : Fin m, ⟪t, n i⟫ < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ², ‖v‖ < δ → ∀ i : Fin m, ⟪t + v, n i⟫ < 0 := by
  by_cases hm : m = 0
  · exact ⟨1, one_pos, fun _ _ i => (by have := i.isLt; omega : False).elim⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    let M : ℝ := (Finset.univ : Finset (Fin m)).sup' hne (fun i => ‖n i‖) + 1
    let g : ℝ := (Finset.univ : Finset (Fin m)).inf' hne (fun i => -⟪t, n i⟫)
    have hM : 0 < M := by
      have h0 : 0 ≤ (Finset.univ : Finset (Fin m)).sup' hne (fun i => ‖n i‖) :=
        le_trans (norm_nonneg _) (Finset.le_sup' (fun i => ‖n i‖)
          (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hm⟩))
      linarith
    have hg : 0 < g := (Finset.lt_inf'_iff hne).mpr fun i _ => by linarith [hall i]
    refine ⟨g / M, div_pos hg hM, fun v hv i => ?_⟩
    rw [inner_add_left]
    have hni : ‖n i‖ ≤ M := by
      have := Finset.le_sup' (fun i => ‖n i‖) (Finset.mem_univ i)
      linarith
    have hgi : g ≤ -⟪t, n i⟫ := Finset.inf'_le (fun i => -⟪t, n i⟫) (Finset.mem_univ i)
    have hcs : ⟪v, n i⟫ ≤ ‖v‖ * ‖n i‖ := real_inner_le_norm v (n i)
    have hmul : ‖v‖ * M < g := (lt_div_iff₀ hM).mp hv
    have hvnn : 0 ≤ ‖v‖ := norm_nonneg v
    nlinarith

end MinimalityExtra.OnePositiveFaceGeom
