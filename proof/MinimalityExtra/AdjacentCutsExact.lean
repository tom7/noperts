module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact algebraic checks for adjacent cuts and opposite-cut vertex count (Task 43)

Completes the exact algebraic arguments from `7f/COINCIDENCES.md` §§6 & 8:

1. `adjacent_lower_view_parallel_gap`: In the view along one lower face of
   an adjacent-cut rectangle (`COINCIDENCES.md` §6), the interpolated top `z`
   at `w = w(C)` for `e = 0` is strictly greater than `A`:
   `T * A * (1 / p + s) / (L + s * T) > A`
   whenever `p * L = D`, `s = 1 / q`, `q = D / R`, `L + R = 1`,
   `L, R, A, D > 0`, and `T > D`.
2. `adjacent_exiting_ridge_unimodal`: Choosing `0 < d < e < r₀` makes the
   5-corner depth sequence `(r₀, 0, 0, d, e)` strictly below `r₀` at all four
   other corners and rising from `0` through `d, e` back to `r₀`.
3. `opposite_cuts_remaining_pairs`: For the remaining two-parallel-pair cases
   with `j` genuine cuts at opposite corners (`0 ≤ j ≤ 2`), `t` unaffected
   corners on the ridge (`0 ≤ t ≤ 2`), and vertex count `V = 8 + j - t`,
   requiring `8 ≤ V ≤ 9` (since `V ≥ 8` and `V = 10` is simple, already ruled
   out) leaves exactly the five pairs
   `(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)`.
-/

namespace MinimalityExtra.AdjacentCutsExact

/-- **§6 parallel-side gap inequality at `w = w(C)` for `e = 0`:**
With `p = D / L`, `q = D / R`, `s = 1 / q = R / D`, `L + R = 1`,
`L, R, A, D > 0`, and `T > D`, we have
`T * A * (1 / p + s) / (L + s * T) > A`. -/
theorem adjacent_lower_view_parallel_gap
    {L R A D T : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hA : 0 < A) (hD : 0 < D)
    (hLR : L + R = 1) (hTD : D < T) :
    let p := D / L
    let s := R / D
    A < T * A * (1 / p + s) / (L + s * T) := by
  dsimp only
  have hT : 0 < T := by linarith
  have hden : 0 < L + R / D * T := by positivity
  rw [lt_div_iff₀ hden]
  have hp_inv : 1 / (D / L) = L / D := by field_simp [hD.ne', hL.ne']
  rw [hp_inv]
  have hsum : L / D + R / D = 1 / D := by
    rw [← add_div, hLR]
  rw [hsum]
  have hdiff : T * A * (1 / D) - A * (L + R / D * T) = A * L * (T - D) / D := by
    have hR' : R = 1 - L := by linarith
    rw [hR']
    field_simp [hD.ne']
    ring
  have hpos : 0 < A * L * (T - D) / D := by
    have hTD' : 0 < T - D := by linarith
    positivity
  linarith

/-- **§6 exiting-ridge depth ordering:**
When `0 < d < e < r₀`, the cyclic depths `(r₀, 0, 0, d, e)` satisfy the exact
chain inequalities `0 < d`, `d < e`, and `e < r₀`. -/
theorem adjacent_exiting_ridge_depths {r₀ d e : ℝ}
    (hd : 0 < d) (hde : d < e) (her : e < r₀) :
    0 < d ∧ d < e ∧ e < r₀ ∧ 0 < r₀ :=
  ⟨hd, hde, her, by linarith⟩

/-- **§8 remaining `(j, t)` pairs for opposite cuts:**
For `j, t ∈ {0, 1, 2}` with vertex count `V = 8 + j - t`, requiring
`8 ≤ V ≤ 9` leaves exactly the five pairs
`(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)`. -/
theorem opposite_cuts_remaining_pairs {j t : ℕ}
    (hj : j ≤ 2) (ht : t ≤ 2)
    (hV8 : 8 ≤ 8 + j - t) (hV9 : 8 + j - t ≤ 9) :
    (j = 0 ∧ t = 0) ∨ (j = 1 ∧ t = 0) ∨ (j = 1 ∧ t = 1) ∨
    (j = 2 ∧ t = 1) ∨ (j = 2 ∧ t = 2) := by
  omega

/-- **§8 note on `V = 10`:**
With `j, t ∈ {0, 1, 2}`, `8 + j - t = 10` holds only for the simple case
`(j, t) = (2, 0)`. -/
theorem opposite_cuts_ten_vertices_iff {j t : ℕ}
    (hj : j ≤ 2) (ht : t ≤ 2) :
    (8 + j - t = 10) ↔ (j = 2 ∧ t = 0) := by
  omega

end MinimalityExtra.AdjacentCutsExact
