module

public import MinimalityExtra.NegativeDepth

@[expose] public section

/-!
# Independent Round (39): A whole open interval of valid lifts at a crossing

Formalizes the exact open-interval theorem from
`7f/PROOF-ROUNDS.md#independent-round--a-whole-interval-at-a-crossing`:

For the six-corner shadow `E, B, X, C, A, D` with view `u`, nontrivial fiber
endpoints `E, F` parallel to `u` (`F - E = s • u`, `s ≠ 0`), and depth
`z(p) = ⟪u, p - B⟫`:

For **every** depth `h` in the open interval
```
max (min (z E) (z F)) (max (z A) (max (z C) (z D))) < h < min (max (z E) (z F)) (min 0 (z X)),
```
the unique interior lift `L = E + ((h - z E) / (z F - z E)) • (F - E)` on segment
`EF` satisfies **all twelve** `negDepthVel` leading-positive sign conditions
(with `C` and `D` allowed even above `A`!) and hence admits a strictly inward
rigid motion `negDepthVel u w L A ε` for sufficiently small `ε > 0`.

## Main results
1. `lift_at_depth_eq`: `L = E + t • (F - E)` has `t ∈ (0, 1)`, `E - L = (-t * s) • u`,
   and exact depth `⟪u, L - B⟫ = h`.
2. `negDepth_open_interval_row_signs`: Discharges all three residual
   disjunctions (`CAC`, `ADD`, `DLD`) in
   `NegativeDepth.six_corner_negDepth_row_signs` via the first branch
   (`⟪u, y - L⟫ * ⟪m, w⟫ > 0`), since `z C, z D < h` and the signs are negative.
3. `negDepth_open_interval_isLocallyRupert`: Concludes `IsLocallyRupert V`
   for **every** `h` in the open interval.
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.NegativeDepth

namespace MinimalityExtra.NegativeDepthInterval

/-- **Exact interior lift at depth `h` on `EF`:**
If `min (z E) (z F) < h < max (z E) (z F)` and `F - E = s • u`, then
`t = (h - z E) / (z F - z E)` lies strictly in `(0, 1)`, `E - L = (-t * s) • u`,
and `⟪u, L - B⟫ = h`. -/
theorem lift_at_depth_eq {u B E F : ℝ³} {s h : ℝ}
    (hpar : F - E = s • u)
    (hlo : min ⟪u, E - B⟫ ⟪u, F - B⟫ < h)
    (hhi : h < max ⟪u, E - B⟫ ⟪u, F - B⟫) :
    let t := (h - ⟪u, E - B⟫) / (⟪u, F - B⟫ - ⟪u, E - B⟫)
    let L := E + t • (F - E)
    0 < t ∧ t < 1 ∧ E - L = (-t * s) • u ∧ ⟪u, L - B⟫ = h := by
  dsimp only
  set zE := ⟪u, E - B⟫
  set zF := ⟪u, F - B⟫
  change min zE zF < h at hlo
  change h < max zE zF at hhi
  have hne : zF ≠ zE := by
    intro heq
    rw [heq, min_self] at hlo
    rw [heq, max_self] at hhi
    linarith
  set t := (h - zE) / (zF - zE)
  have ht01 : 0 < t ∧ t < 1 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_right hlt.le] at hlo
      rw [max_eq_left hlt.le] at hhi
      exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
             (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
    · rw [min_eq_left hgt.le] at hlo
      rw [max_eq_right hgt.le] at hhi
      exact ⟨div_pos (by linarith) (by linarith),
             (div_lt_one (by linarith)).mpr (by linarith)⟩
  refine ⟨ht01.1, ht01.2, ?_, ?_⟩
  · have : E - (E + t • (F - E)) = (-t) • (F - E) := by module
    rw [this, hpar, smul_smul]
  · have hLB : E + t • (F - E) - B = (E - B) + t • (F - E) := by abel
    rw [hLB, inner_add_right, real_inner_smul_right]
    have hdiff : ⟪u, F - E⟫ = zF - zE := by
      have : F - E = (F - B) - (E - B) := by abel
      rw [this, inner_sub_right]
    rw [hdiff]
    dsimp [t]
    field_simp [sub_ne_zero.mpr hne]
    ring

/-- **All 12 `negDepthVel` signs for every `h` in the open interval (Task 39):**
Assumes the six signs of `⟪m q, w⟫` (`LB, BX > 0`, `XC = 0`, `CA, AD, DL < 0`),
the strict `XC` spin sign, and the two `A` inequalities at `L`. Does NOT
require `C` or `D` to lie below `A`. -/
theorem negDepth_open_interval_row_signs
    {u w B E F X C A D : ℝ³} {s h : ℝ}
    (hw : w = C - X) (hpar : F - E = s • u)
    (hlo : min ⟪u, E - B⟫ ⟪u, F - B⟫ < h)
    (hhi : h < max ⟪u, E - B⟫ ⟪u, F - B⟫)
    (hA_lt : ⟪u, A - B⟫ < h)
    (hC_lt : ⟪u, C - B⟫ < h)
    (hD_lt : ⟪u, D - B⟫ < h)
    (hh_lt_0 : h < 0)
    (hh_lt_X : h < ⟪u, X - B⟫)
    (m : ZMod 6 → ℝ³)
    (hm_XC : m 2 = cross u w)
    (hw_LB : 0 < ⟪m 0, w⟫) (hw_BX : 0 < ⟪m 1, w⟫)
    (hw_CA : ⟪m 3, w⟫ < 0) (hw_AD : ⟪m 4, w⟫ < 0) (hw_DL : ⟪m 5, w⟫ < 0)
    (hc1_XCC : 0 < ⟪cross u w, cross (C - E) u⟫)
    (hA_LB : 0 < ⟪m 0, A - (E + ((h - ⟪u, E - B⟫) / (⟪u, F - B⟫ - ⟪u, E - B⟫)) • (F - E))⟫)
    (hA_DL : 0 < ⟪m 5, A - (E + ((h - ⟪u, E - B⟫) / (⟪u, F - B⟫ - ⟪u, E - B⟫)) • (F - E))⟫) :
    let L := E + ((h - ⟪u, E - B⟫) / (⟪u, F - B⟫ - ⟪u, E - B⟫)) • (F - E)
    let r : ZMod 6 → ℝ³ := ![L, B, X, C, A, D]
    ∀ (q : ZMod 6) (p : Bool),
      let y := if p then r (q + 1) else r q
      0 < ⟪u, y - L⟫ * ⟪m q, w⟫ ∨
      (⟪u, y - L⟫ * ⟪m q, w⟫ = 0 ∧ 0 < ⟪m q, cross (y - L) u⟫) ∨
      (⟪u, y - L⟫ * ⟪m q, w⟫ = 0 ∧ ⟪m q, cross (y - L) u⟫ = 0 ∧ 0 < ⟪m q, A - L⟫) := by
  obtain ⟨_, _, hEL, hLd⟩ := lift_at_depth_eq hpar hlo hhi
  set L := E + ((h - ⟪u, E - B⟫) / (⟪u, F - B⟫ - ⟪u, E - B⟫)) • (F - E)
  have hzC : ⟪u, C - L⟫ < 0 := by
    have : C - L = (C - B) - (L - B) := by abel
    rw [this, inner_sub_right, hLd]; linarith
  have hzD : ⟪u, D - L⟫ < 0 := by
    have : D - L = (D - B) - (L - B) := by abel
    rw [this, inner_sub_right, hLd]; linarith
  exact six_corner_negDepth_row_signs hw hEL hLd hA_lt hh_lt_0 hh_lt_X m hm_XC
    hw_LB hw_BX hw_CA hw_AD hA_LB hA_DL hc1_XCC
    (Or.inl (mul_pos_of_neg_of_neg hzC hw_CA))
    (Or.inl (mul_pos_of_neg_of_neg hzD hw_AD))
    (Or.inl (mul_pos_of_neg_of_neg hzD hw_DL))

/-- **Local Rupert conclusion for every `h` in the open interval (Task 39):**
Connects `negDepth_open_interval_row_signs` directly to
`NegativeDepth.negDepth_isLocallyRupert_of_outline` and `FreeCorners`. -/
theorem negDepth_open_interval_isLocallyRupert
    {V W : Finset ℝ³}
    {u w B E F X C A D : ℝ³} {s h : ℝ} {i j : ZMod 6}
    (hw : w = C - X) (hpar : F - E = s • u)
    (hlo : min ⟪u, E - B⟫ ⟪u, F - B⟫ < h)
    (hhi : h < max ⟪u, E - B⟫ ⟪u, F - B⟫)
    (hA_lt : ⟪u, A - B⟫ < h)
    (hC_lt : ⟪u, C - B⟫ < h)
    (hD_lt : ⟪u, D - B⟫ < h)
    (hh_lt_0 : h < 0)
    (hh_lt_X : h < ⟪u, X - B⟫)
    (m : ZMod 6 → ℝ³)
    (hmu : ∀ q, ⟪m q, u⟫ = 0)
    (hm_XC : m 2 = cross u w)
    (hw_LB : 0 < ⟪m 0, w⟫) (hw_BX : 0 < ⟪m 1, w⟫)
    (hw_CA : ⟪m 3, w⟫ < 0) (hw_AD : ⟪m 4, w⟫ < 0) (hw_DL : ⟪m 5, w⟫ < 0)
    (hc1_XCC : 0 < ⟪cross u w, cross (C - E) u⟫)
    (hA_LB : 0 < ⟪m 0, A - (E + ((h - ⟪u, E - B⟫) / (⟪u, F - B⟫ - ⟪u, E - B⟫)) • (F - E))⟫)
    (hA_DL : 0 < ⟪m 5, A - (E + ((h - ⟪u, E - B⟫) / (⟪u, F - B⟫ - ⟪u, E - B⟫)) • (F - E))⟫)
    (hWV : (W : Set ℝ³) ⊆ convexHull ℝ (V : Set ℝ³))
    (hsh : ∀ v ∈ V, ∃ t : ℝ, v + t • u ∈ convexHull ℝ (W : Set ℝ³))
    (hr : ∀ q : ZMod 6, (![E + ((h - ⟪u, E - B⟫) / (⟪u, F - B⟫ - ⟪u, E - B⟫)) • (F - E), B, X, C, A, D] : ZMod 6 → ℝ³) q ∈ W)
    (hs : ∀ q : ZMod 6,
      let r : ZMod 6 → ℝ³ := ![E + ((h - ⟪u, E - B⟫) / (⟪u, F - B⟫ - ⟪u, E - B⟫)) • (F - E), B, X, C, A, D]
      IsStrictSide W (r q) (r (q + 1)) u)
    (hK : let r : ZMod 6 → ℝ³ := ![E + ((h - ⟪u, E - B⟫) / (⟪u, F - B⟫ - ⟪u, E - B⟫)) • (F - E), B, X, C, A, D]
      det3 (r (i + 1) - r i) (r (j + 1) - r j) u ≠ 0)
    (horient : ∀ q (v : ℝ³),
      let r : ZMod 6 → ℝ³ := ![E + ((h - ⟪u, E - B⟫) / (⟪u, F - B⟫ - ⟪u, E - B⟫)) • (F - E), B, X, C, A, D]
      det3 (r (q + 1) - r q) v u = ⟪m q, v⟫) :
    IsLocallyRupert V := by
  exact negDepth_isLocallyRupert_of_outline hWV hsh hr hs hK m hmu horient
    (negDepth_open_interval_row_signs hw hpar hlo hhi hA_lt hC_lt hD_lt hh_lt_0 hh_lt_X
      m hm_XC hw_LB hw_BX hw_CA hw_AD hw_DL hc1_XCC hA_LB hA_DL)

end MinimalityExtra.NegativeDepthInterval
