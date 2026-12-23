module

public import Minimality.Type29

@[expose] public section

/-!
# Two-test certificates: the angle lemma and the octahedral axis lemma (§13)

In Euclidean form: the metric is the one of `ℝ³` (a statement "for every metric" is not needed, since a point set's own inner product is one metric), and
the depth along a view `u` is `⟪·, u⟫`.  `[s t] = galeD G.l G.m s t` for Gale data `G`.

* **The angle lemma** (Lemma 13.2 and Corollary 13.3, for 4-corner rims): with distinct
  depths a 4-corner rim is unimodal unless its diagonals are depth-separated (`DepthSep`,
  both ends of one above both ends of the other; `overlap4_of_not_depthSep`).  If the
  projections of the diagonals meet along `u` and along `v` (`SegMeet`), separation at `u`
  forces `λ μ ⟪u, v⟫ > 0` for the two meeting parameters (`depthSep_meet_sign`), in the
  shared-diagonal form `⟪u, v⟫ det(u, ā, s̄) det(v, ā, s̄) ≥ 0` with `⟪u, v⟫ ≠ 0`
  (`depthSep_det_sign`); two tests sharing the diagonal `A` whose four determinants have a
  negative product are not both depth-separated (`not_both_depthSep`).
* **Lemma 13.4 (cluster signs, every octahedron)** — `cluster_signs`, after
  `dep_eq_zero_of_two` (a dependency vanishing at two adjacent vertices vanishes),
  `galeD_ne_zero` (`[s t] ≠ 0` for adjacent `s, t`) and `pole_signs'`.  No planar-equator
  exclusion.
* **Lemma 13.5 (views and far ends)** — the view `u₁ = [a b] (b − a') + [a c] (c − a')` of the
  vertex crossing at `a'` (`axisView`), its second form `axisView_eq_neg`, and, under the
  far-end inequalities, the middles `c`, `c'` over the sides at `a'` with the screen
  orientation (`axis_test_facts`).  The view of the crossing at `a` is
  `u₂ = axisView G.l G.m a' a c' b = [a' c'] (c' − a) + [a' b] (b − a)` (the paper's `u₂` up to
  sign, which does not matter).
* **Lemma 13.6 (sign identity)** — `axis_sign`, `axis_sign_two`: applying the dependencies
  `[a ·]`, `[b ·]` to the linear function `det(u₁, ā, ·)` and the Plücker relation; no division
  by `[a a']`, so the paper's continuity step is not needed.
* **The test** — `isRupert_of_vertexView` (Proposition 8.8 with Theorem 7.3 from determinant
  tests, through `isRupert_of_chords_unimodal`); `isRupert_axisTest_core`: the rim is the
  triangle `a' b b'` (unimodal with distinct depths) or the quadrilateral `a' b a b'`
  (unimodal unless its diagonals are depth-separated); extra points that are hidden or middles
  at the apex (`AxisExtra`: `AxisHidden`, `ApexMid`) are allowed.  `axisTest_meets` (via
  `segMeet_of_sides`) gives the crossings of the diagonals used by Corollary 13.3, and
  `isRupert_axisTest` packages one test of an octahedron.
* **Theorem 13.7 (the octahedral axis lemma)** — `isRupert_octAxis_gen` (with admissible extra
  points), `isRupert_octAxis` (the octahedron), and **the lift** `isRupert_octAxis_lift`
  (Lemma 13.8 (i), (ii) and clause AX for `K = O ∪ {m}`).

Not formalized: Observation 13.1 and the remark on general two-test certificates (statements
about all metrics), Lemma 13.8 (iii) (the edge-crossing lift at a ridge), and the coverage
dictionary for types 21 and 29 (a relabelling of `isRupert_octAxis_lift`).
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### Gale determinants of an octahedron: Lemma 13.4 -/

/-! ### Lemmas 13.5 and 13.6: the view and the sign identity -/

/-! ### The angle lemma for 4-corner rims (Lemma 13.2, Corollary 13.3) -/

/-- The projections of the segments `[d₀, d₁]` and `[e₀, e₁]` along `u` meet: `e − d = μ u`
for points `d`, `e` of the segments (possibly ends). -/
def SegMeet (d₀ d₁ e₀ e₁ u : ℝ³) : Prop :=
  ∃ s t μ : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    (e₀ + t • (e₁ - e₀)) - (d₀ + s • (d₁ - d₀)) = μ • u

/-! ### The vertex crossing at `a'`: Lemma 13.5 and the rim -/

/-! ### Proposition 8.8 with a unimodal `K′` at a vertex view, from determinant tests -/

/-! ### The test: the rim is a triangle or a quadrilateral -/

/-! ### The crossings of the diagonals (the hypotheses of Corollary 13.3) -/

/-- **Two segments whose projections cross.**  If `r`, `s` are strictly on opposite sides of
the line `p q` and `p`, `q` weakly on opposite sides of the line `r s` (on the screen along
`u`), the projections of `[p, q]` and `[r, s]` meet. -/
theorem segMeet_of_sides {p q r s u : ℝ³}
    (hD : det3 (q - p) (r - p) u * det3 (q - p) (s - p) u < 0)
    (hE : det3 (s - r) (p - r) u * det3 (s - r) (q - r) u ≤ 0) : SegMeet p q r s u := by
  set Dr := det3 (q - p) (r - p) u
  set Ds := det3 (q - p) (s - p) u
  set Ep := det3 (s - r) (p - r) u
  set Eq := det3 (s - r) (q - r) u
  set Δ := det3 (q - p) (s - r) u with hΔ
  have hΔD : Δ = Ds - Dr := by
    simp only [Δ, Ds, Dr, det3_expand, PiLp.sub_apply]; ring
  have hΔE : Δ = Ep - Eq := by
    simp only [Δ, Ep, Eq, det3_expand, PiLp.sub_apply]; ring
  have hΔ0 : Δ ≠ 0 := by
    rw [hΔD]; intro h0
    have : Ds = Dr := by linarith
    rw [this] at hD; nlinarith [mul_self_nonneg Dr]
  set t := -Dr / Δ with ht
  set l := Ep / Δ with hl
  have htΔ : t * Δ = -Dr := by rw [ht]; field_simp
  have hlΔ : l * Δ = Ep := by rw [hl]; field_simp
  set X := (r + t • (s - r)) - (p + l • (q - p)) with hX
  have c1 : det3 (q - p) X u = 0 := by
    have e : det3 (q - p) X u = Dr + t * Δ := by
      simp only [X, Dr, Δ, det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
    rw [e, htΔ]; ring
  have c2 : det3 X (s - r) u = 0 := by
    have e : det3 X (s - r) u = Ep - l * Δ := by
      simp only [X, Ep, Δ, det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
    rw [e, hlΔ]; ring
  have hcr := cramer (q - p) (s - r) u X
  rw [c1, c2, zero_smul, zero_smul, zero_add, zero_add] at hcr
  have hXu : X = (det3 (q - p) (s - r) X / Δ) • u := by
    rw [div_eq_inv_mul, mul_smul, ← hcr, smul_smul, inv_mul_cancel₀ hΔ0, one_smul]
  have hbounds : ∀ {x y : ℝ}, x * y < 0 → 0 ≤ x / (x - y) ∧ x / (x - y) ≤ 1 := by
    intro x y hxy
    rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp at hxy) with hx | hx
    · have hy : 0 < y := by nlinarith
      exact ⟨div_nonneg_of_nonpos hx.le (by linarith), (div_le_one_of_neg (by linarith)).mpr
        (by linarith)⟩
    · have hy : y < 0 := by nlinarith
      exact ⟨div_nonneg hx.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have ht' : t = Dr / (Dr - Ds) := by
    rw [ht, hΔD, show Ds - Dr = -(Dr - Ds) by ring]; field_simp
  have hl' : 0 ≤ l ∧ l ≤ 1 := by
    rw [hl, hΔE]
    rcases lt_or_eq_of_le hE with hE' | hE'
    · exact hbounds hE'
    · rcases mul_eq_zero.mp hE' with h0 | h0
      · rw [h0]; simp
      · rw [h0, sub_zero, div_self]
        · simp
        · intro h1; apply hΔ0; rw [hΔE, h0, h1]; ring
  obtain ⟨t0, t1⟩ := hbounds hD
  exact ⟨l, t, _, hl'.1, hl'.2, by rw [ht']; exact t0, by rw [ht']; exact t1, hXu⟩

/-! ### Theorem 13.7 and the lift 13.8 -/

end Minimality

end
