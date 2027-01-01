module

public import MinimalityExtra.PentagonCycleDispsHex
public import MinimalityExtra.PentagonCycleEndpoint
public import MinimalityExtra.PentagonCycleSupport

@[expose] public section

/-!
# Combined Task 44.1–44.2 bridge: from a strict interior ray to an avoiding view

Chains `PentagonCycleEndpoint.m_views_of_strict_interior_ray` directly into
`PentagonCycleDispsHex.views_avoid_bad_disps`:

1. `exists_avoiding_view_of_strict_interior_ray`: Given a nonzero strict
   interior ray `u₀ ∈ nF⊥` satisfying finitely many strict linear inequalities
   `0 < ⟪u₀, g j⟫` (for all edges/faces/rays defining the open window), and any
   `m` bad displacements `v : Fin m → ℝ³` whose nonzero entries are orthogonal
   to a transverse edge `e` (`⟪e, nF⟫ ≠ 0`), there exists a view `u ∈ nF⊥`
   that **simultaneously**:
   - satisfies every strict linear inequality `0 < ⟪u, g j⟫`, **and**
   - avoids every nonzero bad displacement (`∀ k, v k ≠ 0 → ⟪u, v k⟫ ≠ 0`)!

This works uniformly for **both pentagons (`m = 5`, `6` views) and hexagons
(`m = 7`, `8` views)**, and allows zero/missing entries in `v`!
-/

open scoped RealInnerProductSpace
open Minimality
open MinimalityExtra.PentagonCycleDisps
open MinimalityExtra.PentagonCycleDispsHex
open MinimalityExtra.PentagonCycleEndpoint

namespace MinimalityExtra.PentagonCycleChain

/-- **From a strict interior ray to a valid view avoiding all `m` bad displacements:**
Given `nF ≠ 0`, `u₀ ≠ 0`, `⟪u₀, nF⟫ = 0`, finitely many strict inequalities
`0 < ⟪u₀, g j⟫`, a transverse edge `e` (`⟪e, nF⟫ ≠ 0`), and `m` displacements
`v : Fin m → ℝ³` all orthogonal to `e` (allowing zero/missing entries):
there exists a view `u ∈ nF⊥` satisfying ALL strict inequalities `0 < ⟪u, g j⟫`
AND avoiding ALL nonzero bad displacements (`⟪u, v k⟫ ≠ 0`). -/
theorem exists_avoiding_view_of_strict_interior_ray {m p : ℕ}
    {nF u₀ e : ℝ³} {g : Fin p → ℝ³} {v : Fin m → ℝ³}
    (hnF : nF ≠ 0) (hu₀ : u₀ ≠ 0) (hun : ⟪u₀, nF⟫ = 0)
    (htrans : ⟪e, nF⟫ ≠ 0)
    (hpos : ∀ j : Fin p, 0 < ⟪u₀, g j⟫)
    (hv_orth : ∀ k : Fin m, ⟪v k, e⟫ = 0) :
    ∃ u : ℝ³,
      ⟪u, nF⟫ = 0 ∧
      (∀ j : Fin p, 0 < ⟪u, g j⟫) ∧
      (∀ k : Fin m, v k ≠ 0 → ⟪u, v k⟫ ≠ 0) := by
  obtain ⟨w, hwn, hindep⟩ := exists_transverse_in_perp hnF hu₀ hun
  obtain ⟨u, hu_n, hu_indep, hu_pos⟩ :=
    m_views_of_strict_interior_ray (m := m + 1) hun hwn hindep hpos
  obtain ⟨i, hi_avoid⟩ :=
    views_avoid_bad_disps nF u v hu_n hu_indep
      (fun k hne => cross_ne_zero_of_perp_transverse hne (hv_orth k) htrans)
  exact ⟨u i, hu_n i, hu_pos i, hi_avoid⟩

end MinimalityExtra.PentagonCycleChain
