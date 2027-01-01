module

public import MinimalityExtra.TriangleSlidingTest
public import MinimalityExtra.FreeCorners

@[expose] public section

/-!
# Task 45 wired to `FreeAt` and `IsLocallyRupert`

Connects `TriangleSlidingTest.triangle_sliding_exists_motion` directly to
`SlidingSides.freeAt_of_outline` and `FreeCorners`:

1. `triangle_sliding_freeAt`: On a strict reduced rim `W` with `r : ZMod k → ℝ³`,
   an edge-on face normal `N ≠ 0` (`⟪N, u⟫ = 0`), two sliding sides `i, j`
   with `⟪N, r (j + 1) - r j⟫ = 0`, `⟪r (i + 1) - r i, N⟫ ≠ 0`, and
   `⟪u, cross N (r (j + 1) - r j)⟫ ≠ 0`, if all non-sliding side endpoints
   share the same strict sign of `Qfun`, then `FreeAt W u` holds!
2. `triangle_sliding_isLocallyRupert_of_subset`: Transfers `FreeAt` from the
   reduced rim `W` to any solid `V ⊇ W` whose shadow along `u` is covered by
   `conv W` (via `FreeViewOfSomeVerticesIsEnough` / `FreeCorners`)!
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.SlidingSides MinimalityExtra.TriangleSlidingTest

namespace MinimalityExtra.TriangleSlidingComplete

/-- **Task 45 `FreeAt` theorem on the reduced rim `W`:**
Wires `triangle_sliding_exists_motion` straight into
`SlidingSides.freeAt_of_outline`. -/
theorem triangle_sliding_freeAt {W : Finset ℝ³} {k : ℕ} [NeZero k]
    {r : ZMod k → ℝ³} {N u : ℝ³} {i j : ZMod k} {σ : ℝ}
    (hr : ∀ m, r m ∈ W)
    (hs : ∀ m, IsStrictSide W (r m) (r (m + 1)) u)
    (hN_ne : N ≠ 0) (hNu : ⟪N, u⟫ = 0)
    (hNl : ⟪N, r (j + 1) - r j⟫ = 0)
    (hkN : ⟪r (i + 1) - r i, N⟫ ≠ 0)
    (huw : ⟪u, cross N (r (j + 1) - r j)⟫ ≠ 0)
    (hQ : ∀ m : ZMod k, m ≠ i → m ≠ j →
      0 < σ * Qfun (r (i + 1) - r i) (r (j + 1) - r j) N u (r i) (r j)
            (r (m + 1) - r m) (r m) ∧
      0 < σ * Qfun (r (i + 1) - r i) (r (j + 1) - r j) N u (r i) (r j)
            (r (m + 1) - r m) (r (m + 1))) :
    FreeAt W u := by
  have hK : det3 (r (i + 1) - r i) (r (j + 1) - r j) u ≠ 0 := by
    intro h0
    have hkl := det3_edge_on_eq (s := r (i + 1) - r i) hNu hNl
    rw [h0, mul_zero] at hkl
    exact mul_ne_zero hkN huw hkl.symm
  obtain ⟨ω, τ, hM⟩ := triangle_sliding_exists_motion hN_ne hNu hNl hkN huw hQ
  exact freeAt_of_outline hr hs hK hM

/-- **Task 45 `IsLocallyRupert` theorem on the full solid `V`:**
Transfers `triangle_sliding_freeAt` from the reduced rim `W` to any solid
`V ⊇ W` whose shadow along `u` is covered by `conv W`. -/
theorem triangle_sliding_isLocallyRupert_of_subset {V W : Finset ℝ³} {k : ℕ} [NeZero k]
    {r : ZMod k → ℝ³} {N u : ℝ³} {i j : ZMod k} {σ : ℝ}
    (hWV : W ⊆ V) (hW : W.Nonempty)
    (hsh : ∀ v ∈ V, ∃ s : ℝ, v + s • u ∈ convexHull ℝ (W : Set ℝ³))
    (hr : ∀ m, r m ∈ W)
    (hs : ∀ m, IsStrictSide W (r m) (r (m + 1)) u)
    (hN_ne : N ≠ 0) (hNu : ⟪N, u⟫ = 0)
    (hNl : ⟪N, r (j + 1) - r j⟫ = 0)
    (hkN : ⟪r (i + 1) - r i, N⟫ ≠ 0)
    (huw : ⟪u, cross N (r (j + 1) - r j)⟫ ≠ 0)
    (hQ : ∀ m : ZMod k, m ≠ i → m ≠ j →
      0 < σ * Qfun (r (i + 1) - r i) (r (j + 1) - r j) N u (r i) (r j)
            (r (m + 1) - r m) (r m) ∧
      0 < σ * Qfun (r (i + 1) - r i) (r (j + 1) - r j) N u (r i) (r j)
            (r (m + 1) - r m) (r (m + 1))) :
    IsLocallyRupert V := by
  have hfree := triangle_sliding_freeAt hr hs hN_ne hNu hNl hkN huw hQ
  exact MinimalityExtra.freeViewOfSomeVerticesIsEnough V W u hWV hW hsh hfree

end MinimalityExtra.TriangleSlidingComplete
