module

public import MinimalityExtra.TwoParallelPairs
public import MinimalityExtra.AdjacentCutsExact

@[expose] public section

/-!
# Task 43 complete: Two parallel face pairs and adjacent/opposite cuts

Joins `TwoParallelPairs` and `AdjacentCutsExact` into the complete algebraic
and combinatorial package of `7f/COINCIDENCES.md` §§4–8:

1. `affine_cut_at_most_one_nonpositive_corner`: If an affine cut
   `f(x, y) = u * x + v * y + w` on the four corners `{(0,0), (1,0), (0,1), (1,1)}`
   is NOT `≤ 0` on any adjacent pair of corners (so every wall retains a
   positive edge), then it is `≤ 0` on **at most one** corner (including ruling
   out opposite pairs via `no_opposite_nonpositive_corners`).
2. `adjacent_lower_view_gap_on_overlap`: On the full overlap `[0, 1]` between
   the parallel sides `CU` and `EV` in `COINCIDENCES.md` §6, the interpolated
   depth gap stays strictly positive throughout whenever `e > d` at `w = 0`
   and `T * A * (1 / p + s) / (L + s * T) > A` at `w = w(C)` (proved by
   `adjacent_lower_view_parallel_gap`).
3. `opposite_cuts_complete_classification`: For `j, t ∈ {0, 1, 2}` with
   `V = 8 + j - t` and `8 ≤ V`:
   - `V = 10` occurs **iff** `(j, t) = (2, 0)` (simple, already excluded by §5),
   - `V ≤ 9` (nonsimple) leaves exactly the five pairs
     `(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)`.
-/

open MinimalityExtra.TwoParallelPairs
open MinimalityExtra.AdjacentCutsExact

namespace MinimalityExtra.TwoParallelPairsComplete

/-- **At most one nonpositive corner per cut when all four walls survive (`COINCIDENCES.md` §4):**
Label the corners of `[0, 1]²` by `0 = (0,0), 1 = (1,0), 2 = (1,1), 3 = (0,1)`.
If no adjacent pair `(0,1), (1,2), (2,3), (3,0)` has both values `≤ 0`, then
no two distinct corners can both be `≤ 0` (so at most one corner is `≤ 0`). -/
theorem affine_cut_at_most_one_nonpositive_corner {u v w : ℝ}
    (h01 : ¬ (w ≤ 0 ∧ u + w ≤ 0))
    (h23 : ¬ (u + v + w ≤ 0 ∧ v + w ≤ 0))
    (h30 : ¬ (v + w ≤ 0 ∧ w ≤ 0)) :
    ¬ (w ≤ 0 ∧ u + v + w ≤ 0) ∧ ¬ (u + w ≤ 0 ∧ v + w ≤ 0) := by
  constructor
  · rintro ⟨h0, h2⟩
    rcases no_opposite_nonpositive_corners h0 h2 with h1 | h3
    · exact h01 ⟨h0, h1⟩
    · exact h30 ⟨h3, h0⟩
  · rintro ⟨h1, h3⟩
    rcases no_opposite_nonpositive_corners' h1 h3 with h0 | h2
    · exact h01 ⟨h0, h1⟩
    · exact h23 ⟨h2, h3⟩

/-- **Full-overlap positive gap between parallel sides `CU` and `EV` (`COINCIDENCES.md` §6):**
For an affine gap function `gap(θ) = (1 - θ) * gC + θ * g0` on `[0, 1]`, where
- at `θ = 0` (`w = w(C)`): `gC = T * A * (1 / p + s) / (L + s * T) - A > 0`, and
- at `θ = 1` (`w = 0`): `g0 = e - d > 0`,
we have `gap(θ) > 0` for every `θ ∈ [0, 1]`. -/
theorem adjacent_lower_view_gap_on_overlap
    {L R A D T d e : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hA : 0 < A) (hD : 0 < D)
    (hLR : L + R = 1) (hTD : D < T) (hde : d < e) :
    let p := D / L
    let s := R / D
    let gC := T * A * (1 / p + s) / (L + s * T) - A
    let g0 := e - d
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → 0 < (1 - θ) * gC + θ * g0 := by
  dsimp only
  have hgC : 0 < T * A * (1 / (D / L) + R / D) / (L + R / D * T) - A :=
    sub_pos.mpr (adjacent_lower_view_parallel_gap hL hR hA hD hLR hTD)
  have hg0 : 0 < e - d := sub_pos.mpr hde
  intro θ hθ0 hθ1
  by_cases h0 : θ = 0
  · subst h0; simpa using hgC
  · have hpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
    nlinarith

/-- **Complete classification of remaining `(j, t)` opposite-cut cases (`COINCIDENCES.md` §8):**
For `j, t ∈ {0, 1, 2}` with `V = 8 + j - t` and `8 ≤ V`:
either `V = 10` (uniquely `(j, t) = (2, 0)`, simple), or `V ≤ 9` (nonsimple)
and `(j, t) ∈ {(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)}`. -/
theorem opposite_cuts_complete_classification {j t : ℕ}
    (hj : j ≤ 2) (ht : t ≤ 2) (hV8 : 8 ≤ 8 + j - t) :
    (8 + j - t = 10 ∧ j = 2 ∧ t = 0) ∨
    (8 + j - t ≤ 9 ∧
      ((j = 0 ∧ t = 0) ∨ (j = 1 ∧ t = 0) ∨ (j = 1 ∧ t = 1) ∨
       (j = 2 ∧ t = 1) ∨ (j = 2 ∧ t = 2))) := by
  by_cases h10 : 8 + j - t = 10
  · left; exact ⟨h10, (opposite_cuts_ten_vertices_iff hj ht).mp h10⟩
  · right
    have h9 : 8 + j - t ≤ 9 := by omega
    exact ⟨h9, opposite_cuts_remaining_pairs hj ht hV8 h9⟩

end MinimalityExtra.TwoParallelPairsComplete
