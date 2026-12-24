module

public import Minimality.EdgeChords
public import Minimality.EdgeView

@[expose] public section

/-!
# Edge pairs: Lemma E

Lemma E concerns an edge crossing along the edge `v w`, seen along `u = w − v`.  The two closings
`K_v` (keep `v`, drop `w`) and `K_w` have the 4-corner rims `(v, a, c, b)` and `(w, a, c, b)`, with one
far path `a, c, b`.  It is stated in Euclidean form: the metric is the inner product of `ℝ³`, so the
depth along the view `u` is `⟪·, u⟫`.

* `edgePair_param`: over the crossing of the diagonals, `e − d_v = μ u` with `0 ≤ μ ≤ 1 − s`, if `v`
  and `w` lie weakly on opposite sides of the plane `abc`: the two closings can fail only in opposite
  directions.
* `EdgeHidden`, `EdgeMid`: a point strictly inside the 4-corner shadow, and a middle of the edge
  crossing; `EdgeMid.edgeMiddle_v`, `EdgeMid.edgeMiddle_w`: a middle is a middle of either closing.
* `det3_vw_both`, `det3_vw_right`, `det3_vw_left`, `EdgeHidden.shift`: screen tests along `u = w − v`
  do not distinguish `v` from `w`.

The form of Lemma E with ties, and the resulting Rupert statement, are in `RobustEdge.lean`.
-/

namespace Minimality

open scoped RealInnerProductSpace
open Finset

/-! ### Lemma E: the depth core -/

/-- **Lemma E, (iii) ⇒ (ii) in parameter form.**  Over the crossing of the diagonals,
`e − d_v = μ u` with `e ∈ [a, b]`, `d_v = v + s (c − v)` and `u = w − v`; if `v`, `w` lie
weakly on opposite sides of the plane `abc` (and `u` is not parallel to it), then
`0 ≤ μ ≤ 1 − s`: the two closings can fail only in opposite directions. -/
theorem edgePair_param {v w a b c : ℝ³} {s t μ : ℝ} (hs1 : s ≤ 1)
    (hm : a + t • (b - a) - (v + s • (c - v)) = μ • (w - v))
    (hL : det3 (b - a) (c - a) (w - v) ≠ 0)
    (hE : det3 (b - a) (c - a) (v - a) * det3 (b - a) (c - a) (w - a) ≤ 0) :
    0 ≤ μ ∧ μ ≤ 1 - s := by
  have key : μ * det3 (b - a) (c - a) (w - a) =
      (μ - (1 - s)) * det3 (b - a) (c - a) (v - a) := by
    have e := congrArg (fun x => det3 (b - a) (c - a) x) hm
    simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at e ⊢
    linear_combination -e
  have hLe : det3 (b - a) (c - a) (w - v) =
      det3 (b - a) (c - a) (w - a) - det3 (b - a) (c - a) (v - a) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  rw [hLe] at hL
  set Fv := det3 (b - a) (c - a) (v - a)
  set Fw := det3 (b - a) (c - a) (w - a)
  constructor
  · by_contra hμ
    push Not at hμ
    have h1 : (μ - (1 - s)) * (Fv * Fv) = μ * (Fv * Fw) := by linear_combination (-Fv) * key
    have p1 : 0 ≤ μ * (Fv * Fw) := mul_nonneg_of_nonpos_of_nonpos hμ.le hE
    have p3 : Fv * Fv ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_neg_of_neg_of_pos (show μ - (1 - s) < 0 by linarith) hc
      linarith
    have hFv : Fv = 0 := mul_self_eq_zero.mp (le_antisymm p3 (mul_self_nonneg _))
    rw [hFv, mul_zero] at key
    have hFw : Fw = 0 := (mul_eq_zero.mp key).resolve_left hμ.ne
    exact hL (by rw [hFv, hFw]; ring)
  · by_contra hμ
    push Not at hμ
    have hμ0 : 0 < μ := by linarith
    have h1 : μ * (Fw * Fw) = (μ - (1 - s)) * (Fv * Fw) := by linear_combination Fw * key
    have p1 : (μ - (1 - s)) * (Fv * Fw) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hE
    have p3 : Fw * Fw ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos hμ0 hc
      linarith
    have hFw : Fw = 0 := mul_self_eq_zero.mp (le_antisymm p3 (mul_self_nonneg _))
    rw [hFw, mul_zero] at key
    have hFv : Fv = 0 :=
      (mul_eq_zero.mp key.symm).resolve_left (by linarith)
    exact hL (by rw [hFv, hFw]; ring)

/-! ### (ii) ⟺ (iii) -/

/-! ### The converse, at the level of depth functionals -/

/-! ### The Rupert form -/

/-- A point strictly inside the 4-corner shadow `(v, a, c, b)` at the view `u` (strictly left
of its four sides). -/
def EdgeHidden (u v a c b z : ℝ³) : Prop :=
  0 < det3 (a - v) (z - v) u ∧ 0 < det3 (c - a) (z - a) u ∧ 0 < det3 (b - c) (z - c) u ∧
    0 < det3 (v - b) (z - b) u

/-- A *middle* of the edge crossing along `v w` (`isRupert_of_edgeChords`), on a face at `v w` with far end
`a` or `b`: over the side `q a` (or `b q`) of the shadow, on the chain from `v` (below the
chord from `v`, along `u = w − v`) or from `w` (above the chord from `w`). -/
def EdgeMid (v w a b m : ℝ³) : Prop :=
  ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ 0 < δ ∧
    (m = v + s • (a - v) - δ • (w - v) ∨ m = b + s • (v - b) - δ • (w - v) ∨
      m = w + s • (a - w) + δ • (w - v) ∨ m = b + s • (w - b) + δ • (w - v))

/-- A middle is a middle of the closing `K_v` (`w = v − (−1) u`). -/
theorem EdgeMid.edgeMiddle_v {v w a b m : ℝ³} (h : EdgeMid v w a b m) :
    EdgeMiddle (w - v) v w a b (-1) m := by
  obtain ⟨s, δ, hs0, hs1, hδ, h | h | h | h⟩ := h
  · exact ⟨v, s, -δ, Or.inl rfl, hs0, hs1, neg_ne_zero.mpr hδ.ne', Or.inl (by rw [h]; module)⟩
  · exact ⟨v, s, -δ, Or.inl rfl, hs0, hs1, neg_ne_zero.mpr hδ.ne', Or.inr (by rw [h]; module)⟩
  · exact ⟨w, s, δ, Or.inr ⟨rfl, by linarith⟩, hs0, hs1, hδ.ne', Or.inl h⟩
  · exact ⟨w, s, δ, Or.inr ⟨rfl, by linarith⟩, hs0, hs1, hδ.ne', Or.inr h⟩

/-- A middle is a middle of the closing `K_w` (`v = w − 1 u`). -/
theorem EdgeMid.edgeMiddle_w {v w a b m : ℝ³} (h : EdgeMid v w a b m) :
    EdgeMiddle (w - v) w v a b 1 m := by
  obtain ⟨s, δ, hs0, hs1, hδ, h | h | h | h⟩ := h
  · exact ⟨v, s, -δ, Or.inr ⟨rfl, by linarith⟩, hs0, hs1, neg_ne_zero.mpr hδ.ne',
      Or.inl (by rw [h]; module)⟩
  · exact ⟨v, s, -δ, Or.inr ⟨rfl, by linarith⟩, hs0, hs1, neg_ne_zero.mpr hδ.ne',
      Or.inr (by rw [h]; module)⟩
  · exact ⟨w, s, δ, Or.inl rfl, hs0, hs1, hδ.ne', Or.inl h⟩
  · exact ⟨w, s, δ, Or.inl rfl, hs0, hs1, hδ.ne', Or.inr h⟩

/-- Screen tests at `u = w − v` do not see the difference between `v` and `w`. -/
theorem det3_vw_both (x y v w : ℝ³) :
    det3 (x - w) (y - w) (w - v) = det3 (x - v) (y - v) (w - v) := by
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem det3_vw_right (x y v w : ℝ³) :
    det3 x (w - y) (w - v) = det3 x (v - y) (w - v) := by
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem det3_vw_left (x y v w : ℝ³) :
    det3 (w - y) x (w - v) = det3 (v - y) x (w - v) := by
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem EdgeHidden.shift {v w a c b z : ℝ³} (h : EdgeHidden (w - v) v a c b z) :
    EdgeHidden (w - v) w a c b z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by rw [det3_vw_both]; exact h1, h2, h3, by rw [det3_vw_left]; exact h4⟩

/-! ### The wedge argument (type 16, the edge `06`) -/

/-! ### Triangle closings -/

end Minimality

end
