module

public import Minimality.EdgeView
public import Minimality.Type08Lemmas

@[expose] public section

/-!
# Crossing segments on the screen

Tools in Euclidean form for two-test certificates: the metric is the one of `ℝ³` (a point set's own
inner product is one metric), and the depth along a view `u` is `⟪·, u⟫`.

* `SegMeet`: the projections of two segments along `u` meet.
* `segMeet_of_sides`: two segments whose ends are on opposite sides of each other's lines on the
  screen have projections that meet.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### Gale determinants of an octahedron -/

/-! ### Lemmas 13.5 and 13.6: the view and the sign identity -/

/-! ### The angle lemma for 4-corner rims -/

/-- The projections of the segments `[d₀, d₁]` and `[e₀, e₁]` along `u` meet: `e − d = μ u`
for points `d`, `e` of the segments (possibly ends). -/
def SegMeet (d₀ d₁ e₀ e₁ u : ℝ³) : Prop :=
  ∃ s t μ : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    (e₀ + t • (e₁ - e₀)) - (d₀ + s • (d₁ - d₀)) = μ • u

/-! ### The vertex crossing at `a'`: the view and the rim -/

/-! ### Edge-on faces with a unimodal `K′` at a vertex view, from determinant tests -/

/-! ### The test: the rim is a triangle or a quadrilateral -/

/-! ### The crossings of the diagonals -/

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
    rw [this] at hD; linarith only [hD, mul_self_nonneg Dr]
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
    · have hy : 0 < y := by nlinarith only [hxy, hx]
      exact ⟨div_nonneg_of_nonpos hx.le (by linarith), (div_le_one_of_neg (by linarith)).mpr
        (by linarith)⟩
    · have hy : y < 0 := by nlinarith only [hxy, hx]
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

/-! ### The octahedral axis lemma and its lift -/

end Minimality

end
