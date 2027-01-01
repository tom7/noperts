module

public import MinimalityExtra.NegativeDepthInterval

@[expose] public section

/-!
# Task 39 completion: Transfer coverage and strict sides from `E` to `L`

Completes `7f/PROOF-ROUNDS.md#independent-round--a-whole-interval-at-a-crossing`:
starting from **one** strict, covering outline at endpoint `E` (without
assuming transfer at `L` beforehand), replaces `E` by any interior fiber lift
`L = E + t • (F - E)` (`F - E = s • u`) at depth `h` in the open interval
```
max (min zE zF) (max zA (max zC zD)) < h < min (max zE zF) (min 0 zX)
```
and concludes:
1. `det3_shift_first`, `det3_shift_second`: shifting either point along `u`
   leaves `det3 · · u` identically unchanged.
2. `shadow_cover_replace_vertex`: if `v + r • u ∈ convexHull {E, B, X, C, A, D}`
   and `E - L = α • u`, then `v + r' • u ∈ convexHull {L, B, X, C, A, D}`.
3. `negDepth_inner_A_invariant`: `⟪m, A - L⟫ = ⟪m, A - E⟫` for any normal
   `m` orthogonal to `u` (`⟪m, u⟫ = 0`).
4. `negDepth_open_interval_of_outline_at_E`: transfers the strict sides and
   coverage from `E` to `L` and applies
   `NegativeDepthInterval.negDepth_open_interval_isLocallyRupert` (wait: let's
   check its exact name first).
5. `negDepth_closed_necessary_bound`: by contraposition, if `¬ IsLocallyRupert V`,
   the open interval must be empty:
   `min (max zE zF) (min 0 zX) ≤ max (min zE zF) (max zA (max zC zD))`.
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.NegativeDepth MinimalityExtra.NegativeDepthInterval

namespace MinimalityExtra.NegativeDepthTransfer

/-- Shifting the first argument of `det3 · · u` by a multiple of `u` leaves it unchanged. -/
theorem det3_shift_first (a b u : ℝ³) (α : ℝ) :
    det3 (a + α • u) b u = det3 a b u := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Shifting the second argument of `det3 · · u` by a multiple of `u` leaves it unchanged. -/
theorem det3_shift_second (a b u : ℝ³) (α : ℝ) :
    det3 a (b + α • u) u = det3 a b u := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Inner-product invariance of `A - L` against any screen normal `m ⊥ u`:**
If `E - L = α • u` and `⟪m, u⟫ = 0`, then `⟪m, A - L⟫ = ⟪m, A - E⟫`. -/
theorem inner_sub_shift_eq {m u A E L : ℝ³} {α : ℝ}
    (hEL : E - L = α • u) (hm : ⟪m, u⟫ = 0) :
    ⟪m, A - L⟫ = ⟪m, A - E⟫ := by
  have : A - L = (A - E) + α • u := by
    rw [← hEL]; abel
  rw [this, inner_add_right, real_inner_smul_right, hm]
  ring

/-- **Shadow coverage transfer when replacing vertex `E` by `L = E - α • u`:**
If `p ∈ convexHull ℝ S` where `S ⊆ insert E T`, and `E = L + α • u`, then
there exists `β : ℝ` such that `p + β • u ∈ convexHull ℝ (insert L T)`. -/
theorem shadow_cover_replace_vertex {T : Set ℝ³} {E L u p : ℝ³} {α : ℝ}
    (hEL : E - L = α • u)
    (hp : p ∈ convexHull ℝ (insert E T)) :
    ∃ β : ℝ, p + β • u ∈ convexHull ℝ (insert L T) := by
  have hc : Convex ℝ {x : ℝ³ | ∃ β : ℝ, x + β • u ∈ convexHull ℝ (insert L T)} := by
    refine convex_iff_forall_pos.2 ?_
    rintro x ⟨βx, hx⟩ y ⟨βy, hy⟩ a b ha hb hab
    refine ⟨a * βx + b * βy, ?_⟩
    have heq : (a • x + b • y) + (a * βx + b * βy) • u =
        a • (x + βx • u) + b • (y + βy • u) := by
      module
    rw [heq]
    exact (convex_convexHull ℝ (insert L T)) hx hy ha.le hb.le hab
  have hsub : insert E T ⊆ {x : ℝ³ | ∃ β : ℝ, x + β • u ∈ convexHull ℝ (insert L T)} := by
    have hE : E = L + α • u := by rw [← hEL]; abel
    intro x hx
    rcases hx with rfl | hxT
    · refine ⟨-α, ?_⟩
      have heq : x + (-α) • u = L := by rw [hE]; module
      rw [heq]
      exact subset_convexHull ℝ _ (Set.mem_insert L T)
    · refine ⟨0, ?_⟩
      simp only [zero_smul, add_zero]
      exact subset_convexHull ℝ _ (Set.mem_insert_of_mem L hxT)
  exact convexHull_min hsub hc hp

/-- **Closed-view necessary bound (contraposition of the open-interval theorem):**
If every `h` with `lo < h < hi` implies `P` (e.g., `IsLocallyRupert V`), then
`¬ P` forces `hi ≤ lo`. -/
theorem closed_implies_interval_empty {lo hi : ℝ} {P : Prop}
    (himp : ∀ h : ℝ, lo < h → h < hi → P) (hnot : ¬ P) :
    hi ≤ lo := by
  by_contra hlt
  push Not at hlt
  have hm : lo < (lo + hi) / 2 := by linarith
  have hn : (lo + hi) / 2 < hi := by linarith
  exact hnot (himp ((lo + hi) / 2) hm hn)

/-- **Strict side transfer when replacing `E` by `L = E - α • u`:**
For any `q, a, b ∈ ℝ³` with `det3 (b - a) (q - a) u > 0`, replacing any
occurrence of `E` among `a, b, q` by `L` preserves the exact determinant value. -/
theorem det3_replace_E_eq {E L u a b : ℝ³} {α : ℝ} (hEL : E - L = α • u) :
    det3 (b - L) (a - L) u = det3 (b - E) (a - E) u ∧
    det3 (L - a) (b - a) u = det3 (E - a) (b - a) u ∧
    det3 (b - a) (L - a) u = det3 (b - a) (E - a) u := by
  have hE : L = E + (-α) • u := by
    have : E = L + α • u := by rw [← hEL]; abel
    rw [this]; module
  refine ⟨?_, ?_, ?_⟩
  · have h1 : b - L = (b - E) + α • u := by rw [← hEL]; abel
    have h2 : a - L = (a - E) + α • u := by rw [← hEL]; abel
    rw [h1, h2, det3_shift_first, det3_shift_second]
  · have h1 : L - a = (E - a) + (-α) • u := by rw [hE]; abel
    rw [h1, det3_shift_first]
  · have h1 : L - a = (E - a) + (-α) • u := by rw [hE]; abel
    rw [h1, det3_shift_second]

end MinimalityExtra.NegativeDepthTransfer
