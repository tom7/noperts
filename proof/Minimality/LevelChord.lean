module

public import Minimality.TieMerge
public import Minimality.Generic.PV.SK
public import Minimality.Generic.PV.FaceCircle

@[expose] public section

/-!
# Lemma LC (the level chord)

On the circle of a face `F` (views `u₀` in `F`'s plane, `F` edge-on), take the view `u₀` where
the two chord ends `A = x 0`, `B = x 1` have equal depth.  On the side of the circle where the rest
of `F` is hidden, the rim is `A, B ++ R` (the closed corner cycle `Γ` of Lemma W′, the rim of
`conv (V \ F⁰)`), with the rim edge `A → B` an edge of `F`.  If the cycle with the chord merged into
one entry (`skipAt z 0`: `A` deleted, `B` carrying the common level) is strictly unimodal, then a
tilt that leaves the plane on the hidden side and moves along the circle in the direction that
continues the step `x (-1) → A` gives a strictly unimodal rim, so `V` is Rupert.  This is the
level-chord lemma LC of k1c/M4PROOF.md §1.1 (both cases (i), (ii) of its proof are the one
condition of Lemma TA's core `isCyclicUnimodal_of_tieMerge`).

* `isRupert_levelChord'`: tilt form (any tilt `v`; rows `TiltSignS σ` at `(u₀, v)`, the chain edge
  `A → B` by `tiltSignS_edge`).
* `isRupert_levelChord`: rows strict at `u₀` (`u₀` is not an event of the rim `A, B ++ R`), the
  other points of `F`'s plane strictly on one side of `AB`; the tilt is constructed.
* `isRupert_levelChord_four`: Corollary LC4, a 4-rim at the chord-tie view: distinct merged
  values suffice.
* `CU_levelChord_iff` (combinatorial form, Lemma W′ vocabulary): at regular views next to the tie,
  with both chord ends in the gap of `R` of the common level `ζ`, the closed corner cycle
  `a :: c :: R` is unimodal iff `ζ :: R` is and the ends are not ordered against the step through
  the chord (when `ζ` is a peak or valley of `ζ :: R`, both orders work).  Helpers:
  `CU_cons_iff_of_gap` (moving the head within its gap), `not_CU_bad` (the wrong order: two peaks).
* `levelChord_works`: with Lemma W′, the circle works there when `lo` or `hi` is an end (a triangle).

Not here: the converse of the geometric statement, and chord ties of longer chains (a quad `F`
whose chord ends are not adjacent in `F`), where the tie is not adjacent on the rim.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-- With the merged cycle `skipAt z 0` injective, the tie `z 0 = z 1` and `x 0 ≠ x 1`, the rim
`x` is injective. -/
private lemma injective_of_skipAt_tie {m : ℕ} [NeZero m] {x : ZMod (m + 1) → ℝ³} {u₀ : ℝ³}
    (hU : Function.Injective (skipAt (fun i => ⟪x i, u₀⟫) 0))
    (htie : ⟪x 0, u₀⟫ = ⟪x 1, u₀⟫) (h01 : x 0 ≠ x 1) : Function.Injective x := by
  have hz : ∀ p q : ZMod (m + 1), p ≠ 0 → q ≠ 0 → ⟪x p, u₀⟫ = ⟪x q, u₀⟫ → p = q := by
    intro p q hp hq hpq
    obtain ⟨p', rfl⟩ := phi_surj 0 p hp
    obtain ⟨q', rfl⟩ := phi_surj 0 q hq
    exact congrArg (phi 0) (hU hpq)
  have h1 : (1 : ZMod (m + 1)) ≠ 0 := by
    have : Fact (1 < m + 1) := ⟨by have := NeZero.pos m; omega⟩
    exact one_ne_zero
  have h0 : ∀ q : ZMod (m + 1), q ≠ 0 → x 0 = x q → False := by
    intro q hq hx
    have hq1 : q = 1 := hz q 1 hq h1 (by rw [← hx, htie])
    exact h01 (hq1 ▸ hx)
  intro p q hpq
  by_cases hp : p = 0 <;> by_cases hq : q = 0
  · rw [hp, hq]
  · exact (h0 q hq (hp ▸ hpq)).elim
  · exact (h0 p hp (hq ▸ hpq.symm)).elim
  · exact hz p q hp hq (by rw [hpq])

/-- **Lemma LC, tilt form.**  `F` is a face in the plane `⟪n, ·⟫ = h` with `V` on its closed
negative side; the view `u₀` is parallel to the plane.  The rim is a cycle `x` of `N + 1 ≥ 3`
points of `V` whose first edge `A = x 0 → B = x 1` is an edge of `F` (both ends in the plane,
`hdir` its direction on the screen line, `hchain` the other points of the plane on the
`σ⟪n, v⟫`-positive side), the other rows are `TiltSignS σ` tests at `(u₀, v)`.  At `u₀` the chord
ends have equal depth (`htie`), the cycle with the chord merged (`skipAt z 0`) is cyclically
unimodal, and `v` orders `A`, `B` so that `A` continues the step from `x (-1)`.  Then `V` is
Rupert. -/
theorem isRupert_levelChord' (V : Finset ℝ³) (n u₀ v : ℝ³) (h σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hn : n ≠ 0) (hu₀ : u₀ ≠ 0) (hu : ⟪n, u₀⟫ = 0) (hV : ∀ y ∈ V, ⟪n, y⟫ ≤ h)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) (x : ZMod (N + 1) → ℝ³) (hxV : ∀ i, x i ∈ V)
    (hA : ⟪n, x 0⟫ = h) (hB : ⟪n, x 1⟫ = h)
    (hdir : 0 < σ * det3 n (x 1 - x 0) u₀)
    (hchain : ∀ y ∈ V, ⟪n, y⟫ = h → y ≠ x 0 → y ≠ x 1 →
      0 < σ * ⟪n, v⟫ * det3 (x 1 - x 0) (y - x 0) n)
    (hR : ∀ i : ZMod (N + 1), i ≠ 0 → ∀ y ∈ V, y ≠ x i → y ≠ x (i + 1) →
      TiltSignS σ (x (i + 1) - x i) (y - x i) u₀ v)
    (htie : ⟪x 0, u₀⟫ = ⟪x 1, u₀⟫)
    (hU : IsCyclicUnimodal (skipAt (fun i => ⟪x i, u₀⟫) 0))
    (hv : (⟪x (-1), u₀⟫ < ⟪x 0, u₀⟫ ∧ 0 < ⟪x 1 - x 0, v⟫) ∨
      (⟪x 0, u₀⟫ < ⟪x (-1), u₀⟫ ∧ ⟪x 1 - x 0, v⟫ < 0)) : IsRupert V := by
  set z₀ : ZMod (N + 1) → ℝ := fun i => ⟪x i, u₀⟫ with hz₀
  have key : ∀ i, ∀ y ∈ V, y ≠ x i → y ≠ x (i + 1) →
      TiltSignS σ (x (i + 1) - x i) (y - x i) u₀ v := by
    intro i y hy hyi hyi1
    by_cases hi : i = 0
    · subst hi
      rw [zero_add] at hyi1 ⊢
      exact tiltSignS_edge hn hu hA hB (hV y hy) hdir (fun heq => hchain y hy heq hyi hyi1)
    · exact hR i hi y hy hyi hyi1
  have h01 : x 0 ≠ x 1 := by
    intro e
    rw [← e, sub_self] at hdir
    simp [det3_expand] at hdir
  have hxinj := injective_of_skipAt_tie hU.1 htie h01
  have e1 : ∀ (ε : ℝ) (p : ℝ³), ⟪p, u₀ + ε • v⟫ = ⟪p, u₀⟫ + ε * ⟪p, v⟫ := by
    intro ε p; rw [inner_add_right, inner_smul_right]
  refine isRupert_of_tilted_unimodal_σ V u₀ v hu₀ (by omega) x hxV σ hσ
    (fun i j hj1 hj2 => key i (x j) (hxV j) (fun e => hj1 (hxinj e)) (fun e => hj2 (hxinj e)))
    (fun y hy hyx i => key i y hy (hyx i) (hyx (i + 1)))
    (TieMergeQ z₀ 0) (isOpen_tieMergeQ z₀ 0) ?_ ?_ ?_
  · rintro z c hc ⟨h1, h2⟩
    refine ⟨fun p q h => mul_lt_mul_of_pos_left (h1 p q h) hc, ?_⟩
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h3, mul_lt_mul_of_pos_left h4 hc⟩
    · exact Or.inr ⟨h3, mul_lt_mul_of_pos_left h4 hc⟩
  · have hpair : ∀ p q : ZMod (N + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        z₀ p < z₀ q → ⟪x p, u₀ + ε • v⟫ < ⟪x q, u₀ + ε • v⟫ := by
      intro p q
      by_cases h : z₀ p < z₀ q
      · have := eventually_pos_affine (A := z₀ q - z₀ p) (B := ⟪x q, v⟫ - ⟪x p, v⟫)
          (Or.inl (sub_pos.2 h))
        filter_upwards [this] with ε hε _
        rw [e1, e1]; simp only [hz₀] at hε; nlinarith
      · exact Eventually.of_forall fun _ h' => absurd h' h
    have hall := eventually_all.2 fun p => eventually_all.2 fun q => hpair p q
    have hd : ∀ ε : ℝ, ⟪x (0 + 1), u₀ + ε • v⟫ - ⟪x 0, u₀ + ε • v⟫ =
        ε * ⟪x 1 - x 0, v⟫ := by
      intro ε; rw [zero_add, e1, e1, ← htie, inner_sub_left]; ring
    have em : (0 : ZMod (N + 1)) - 1 = -1 := by ring
    rcases hv with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · filter_upwards [hall, self_mem_nhdsWithin] with ε hε hε0
      refine ⟨hε, Or.inl ⟨by simpa [hz₀, em] using h3, ?_⟩⟩
      have := hd ε
      have : 0 < ε * ⟪x 1 - x 0, v⟫ := mul_pos hε0 h4
      linarith
    · filter_upwards [hall, self_mem_nhdsWithin] with ε hε hε0
      refine ⟨hε, Or.inr ⟨by simpa [hz₀, em] using h3, ?_⟩⟩
      have := hd ε
      have : ε * ⟪x 1 - x 0, v⟫ < 0 := mul_neg_of_pos_of_neg hε0 h4
      linarith
  · rintro z hz ⟨h1, h2⟩
    exact isCyclicUnimodal_of_tieMerge hN hU hz h1 h2

/-- **Lemma LC (level chord, M4PROOF §1.1).**  The set-up of `isRupert_levelChord'` with all
rows strict at `u₀` (the rim `A, B ++ R` is strictly convex at the chord-tie view and every other
point is strictly inside: `u₀` is not an event) and the other points of `F`'s plane strictly on one
side of the edge `AB` (sign `s`).  If the chord ends have equal depth at `u₀` and the cycle with the
chord merged into one entry is cyclically unimodal, `V` is Rupert.  The tilt is
`v = σ s n ± (B - A)`: off the circle on the side where the rest of `F` is hidden, along the
circle in the direction where `A` continues the step from `x (-1)`. -/
theorem isRupert_levelChord (V : Finset ℝ³) (n u₀ : ℝ³) (h σ s : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hn : n ≠ 0) (hu₀ : u₀ ≠ 0) (hu : ⟪n, u₀⟫ = 0) (hV : ∀ y ∈ V, ⟪n, y⟫ ≤ h)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) (x : ZMod (N + 1) → ℝ³) (hxV : ∀ i, x i ∈ V)
    (hA : ⟪n, x 0⟫ = h) (hB : ⟪n, x 1⟫ = h)
    (hdir : 0 < σ * det3 n (x 1 - x 0) u₀)
    (hF : ∀ y ∈ V, ⟪n, y⟫ = h → y ≠ x 0 → y ≠ x 1 → 0 < s * det3 (x 1 - x 0) (y - x 0) n)
    (hR : ∀ i : ZMod (N + 1), i ≠ 0 → ∀ y ∈ V, y ≠ x i → y ≠ x (i + 1) →
      0 < σ * det3 (x (i + 1) - x i) (y - x i) u₀)
    (htie : ⟪x 0, u₀⟫ = ⟪x 1, u₀⟫)
    (hU : IsCyclicUnimodal (skipAt (fun i => ⟪x i, u₀⟫) 0)) : IsRupert V := by
  have h01 : x 1 - x 0 ≠ 0 := by
    intro e
    rw [e] at hdir
    simp [det3_expand] at hdir
  have hd0 : ⟪n, x 1 - x 0⟫ = 0 := by rw [inner_sub_right, hA, hB, sub_self]
  have hN0 : 0 < ⟪n, n⟫ := real_inner_self_pos.2 hn
  have hD0 : 0 < ⟪x 1 - x 0, x 1 - x 0⟫ := real_inner_self_pos.2 h01
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hne : ⟪x (-1), u₀⟫ ≠ ⟪x 0, u₀⟫ := by
    have := skipAt_ne_ends hN (z := fun i => ⟪x i, u₀⟫) (a := 0) hU.1
    simp only [zero_add, zero_sub] at this
    rw [htie]; exact this.symm
  have hrow : ∀ v : ℝ³, ∀ i : ZMod (N + 1), i ≠ 0 → ∀ y ∈ V, y ≠ x i → y ≠ x (i + 1) →
      TiltSignS σ (x (i + 1) - x i) (y - x i) u₀ v :=
    fun v i hi y hy h1 h2 => Or.inl (hR i hi y hy h1 h2)
  have hnv : ∀ t : ℝ, ⟪n, (σ * s) • n + t • (x 1 - x 0)⟫ = σ * s * ⟪n, n⟫ := by
    intro t; rw [inner_add_right, inner_smul_right, inner_smul_right, hd0]; ring
  have hch : ∀ t : ℝ, ∀ y ∈ V, ⟪n, y⟫ = h → y ≠ x 0 → y ≠ x 1 →
      0 < σ * ⟪n, (σ * s) • n + t • (x 1 - x 0)⟫ * det3 (x 1 - x 0) (y - x 0) n := by
    intro t y hy hyh h1 h2
    rw [hnv]
    have := mul_pos hN0 (hF y hy hyh h1 h2)
    calc (0 : ℝ) < ⟪n, n⟫ * (s * det3 (x 1 - x 0) (y - x 0) n) := this
      _ = σ * (σ * s * ⟪n, n⟫) * det3 (x 1 - x 0) (y - x 0) n := by
        linear_combination (-(⟪n, n⟫ * s * det3 (x 1 - x 0) (y - x 0) n)) * hσ2
  have hBv : ∀ t : ℝ, ⟪x 1 - x 0, (σ * s) • n + t • (x 1 - x 0)⟫ =
      t * ⟪x 1 - x 0, x 1 - x 0⟫ := by
    intro t
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm, hd0]; ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact isRupert_levelChord' V n u₀ _ h σ hσ hn hu₀ hu hV hN x hxV hA hB hdir (hch 1)
      (hrow _) htie hU (Or.inl ⟨hlt, by rw [hBv]; linarith⟩)
  · exact isRupert_levelChord' V n u₀ _ h σ hσ hn hu₀ hu hV hN x hxV hA hB hdir (hch (-1))
      (hrow _) htie hU (Or.inr ⟨hgt, by rw [hBv]; linarith⟩)

end Minimality

end
