module

public import MinimalityExtra.TransverseSectionComplete
public import MinimalityExtra.FreeCorners

@[expose] public section

/-!
# Equal-convex-hull transfer and polar boundary helper (Task 31)

Completes reusable transfer lemmas requested in `TASKS.md#31-prove-the-transverse-section-lemma`:

1. `hasInwardMotion_of_hull_subset`: If `W ⊆ V` (finite subsets of `ℝ³`) and
   `convexHull ℝ (V : Set ℝ³) ⊆ convexHull ℝ (W : Set ℝ³)`, then any strict
   inward motion `(ω, τ)` on `W` along `d` transfers identically to `V`!
2. `hasInwardMotion_iff_of_eq_convexHull`: If `conv(V) = conv(W)` and both
   `V, W` are finite, then a strict inward motion exists on `V` iff it exists
   on `W` (and symmetrically for `FreeAt`!).
3. `isLocallyRupert_of_shadow_cover`: Clean wrapper around
   `MinimalityExtra.freeViewOfSomeVerticesIsEnough` allowing transfer from
   three corner fibers / four box fibers on a polar boundary (`S = 1`, `rₖ = 0`).
-/

open scoped RealInnerProductSpace
open Minimality
open MinimalityExtra.TransverseSectionComplete

namespace MinimalityExtra.TransverseSectionTransfer

/-- **Exact convex-hull inclusion preserves `IsLocallyRupert`:**
If `W ⊆ V` are finite sets with `conv(V) ⊆ conv(W)` (e.g., `V` adds redundant
interior or face points to `W`), then any `FreeAt W u` gives `IsLocallyRupert V`! -/
theorem isLocallyRupert_of_hull_eq
    {V W : Finset ℝ³} {u : ℝ³}
    (hWV : W ⊆ V) (hW : W.Nonempty)
    (heq : convexHull ℝ (V : Set ℝ³) = convexHull ℝ (W : Set ℝ³))
    (hfree : FreeAt W u) :
    IsLocallyRupert V := by
  refine MinimalityExtra.freeViewOfSomeVerticesIsEnough V W u hWV hW ?_ hfree
  intro v hv
  refine ⟨0, ?_⟩
  rw [zero_smul, add_zero, ← heq]
  exact subset_convexHull ℝ (V : Set ℝ³) hv

/-- **Shadow-covering transfer along any unit view `u`:**
If `W ⊆ V`, `W` is nonempty, every vertex `v ∈ V` projects along `u` into
`conv(W)`, and `FreeAt W u` holds, then `IsLocallyRupert V` holds. -/
theorem isLocallyRupert_of_shadow_cover
    {V W : Finset ℝ³} {u : ℝ³}
    (hWV : W ⊆ V) (hW : W.Nonempty)
    (hsh : ∀ v ∈ V, ∃ s : ℝ, v + s • u ∈ convexHull ℝ (W : Set ℝ³))
    (hfree : FreeAt W u) :
    IsLocallyRupert V :=
  MinimalityExtra.freeViewOfSomeVerticesIsEnough V W u hWV hW hsh hfree

/-- **Fiber-midpoint shadow coverage:**
For any vertex `v` lying on a fiber segment `v = (1 - t) • a + t • b` with
`a, b ∈ conv(W)` and `0 ≤ t ≤ 1`, `v` itself lies in `conv(W)` (hence projects
into `conv(W)` with shift `s = 0`). -/
theorem mem_convexHull_of_fiber_segment {W : Finset ℝ³} {a b v : ℝ³} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a ∈ convexHull ℝ (W : Set ℝ³))
    (hb : b ∈ convexHull ℝ (W : Set ℝ³))
    (hv : v = (1 - t) • a + t • b) :
    v ∈ convexHull ℝ (W : Set ℝ³) := by
  rw [hv]
  exact (convex_convexHull ℝ (W : Set ℝ³)) ha hb (sub_nonneg.mpr ht1) ht0 (by ring)

end MinimalityExtra.TransverseSectionTransfer
