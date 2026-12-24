module

public import MinimalityExtra.EdgeShadowLevel

@[expose] public section

/-!
# Two edges of a face

Let three faces `χ`, `φ`, `ψ` contain all the vertices. Let `pq` be the common edge of `χ` and `φ`, and `rs` that of `χ` and `ψ`.
Suppose that the faces `φ` and `ψ` meet outside of `χ`: The vertex `m` on both is joined with `q` by an edge of `φ`, and the
vertex `n` on both is joined with `s` by an edge of `ψ`. Here `q`, `p`, `s`, `r` is the order around the face `χ`. Then
the shadow along `pq` or the shadow along `rs` is a triangle.

Why: If the lines `pq` and `rs` meet beyond `p` and `s`, then `p` is closer to the face `ψ` than `q`. The face `φ` lies on the
side of `p` of the line `mq`. So each of its points is `x m + y q + z p` with `x + y + z = 1` and `z ≥ 0`, and its distance
from `ψ` is at most `1 - x` times the distance of `q`. Its height over `χ` is `x` times the height of `m`. So in
the shadow along `rs` it is not beyond the line through the far ends of the two faces. If the lines meet on the other side, then the
same argument works for `ψ` and the shadow along `pq`.
-/

open scoped RealInnerProductSpace
open Finset Minimality

namespace Minimality.EdgeShadow

/-- The inequality behind the theorem. `x h` is the height, `y Q + z P` the distance from the other face. -/
theorem twoEdges_ineq {x y z h M P Q B : ℝ} (hs : x + y + z = 1) (hz : 0 ≤ z) (hh : 0 < h) (hM : h ≤ M)
    (hP : 0 ≤ P) (hPQ : P < Q) (hB : Q ≤ B) (hx : 0 ≤ x * h) (hR : 0 ≤ y * Q + z * P) :
    x ≤ 1 ∧ (y * Q + z * P) * M + x * h * B ≤ B * M ∧
      ((y * Q + z * P) * M + x * h * B = B * M → z = 0) := by
  have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_left hx hh
  have hzP : 0 ≤ z * (Q - P) := mul_nonneg hz (by linarith)
  have e : y * Q + z * P = (1 - x) * Q - z * (Q - P) := by linear_combination Q * hs
  have hx1 : x ≤ 1 := by
    by_contra hc
    have := mul_pos (show 0 < x - 1 by linarith) (show 0 < Q by linarith)
    linarith
  have hM0 : 0 < M := by linarith
  have h1 : x * h * B ≤ x * M * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hx0) (by linarith)
  have h2 : (1 - x) * Q * M ≤ (1 - x) * B * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by linarith)) hM0.le
  have h3 : 0 ≤ z * (Q - P) * M := mul_nonneg hzP hM0.le
  refine ⟨hx1, by rw [e]; nlinarith, fun h0 => ?_⟩
  rw [e] at h0
  have h4 : z * (Q - P) * M = 0 := by nlinarith
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hM0.ne')).resolve_right (by linarith)

/-- An affine function in affine coordinates. -/
theorem affine_combo (f : ℝ³ →ᵃ[ℝ] ℝ) {u p A B C : ℝ³} {x y z : ℝ}
    (h : u - p = x • (A - p) + y • (B - p) + z • (C - p)) :
    f u = f p + x * (f A - f p) + y * (f B - f p) + z * (f C - f p) := by
  have hl : ∀ v, f.linear (v - p) = f v - f p := fun v => by simpa using f.linear_apply_vsub v p
  have := hl u
  rw [h, map_add, map_add, map_smul, map_smul, map_smul, hl, hl, hl] at this
  simp only [smul_eq_mul] at this
  linarith

/-- If `p` is closer to the face `ψ` than `q`, then the shadow along the edge of `χ` and `ψ` is a triangle. -/
theorem triangularAt_of_closer {V : Finset ℝ³} {χ φ ψ α : ℝ³ →ᵃ[ℝ] ℝ} {p q t m : ℝ³}
    (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hq : q ∈ V) (hm : m ∈ V)
    (hV : ∀ v ∈ V, χ v ≤ 0 ∧ φ v ≤ 0 ∧ ψ v ≤ 0 ∧ (χ v = 0 ∨ φ v = 0 ∨ ψ v = 0))
    (χp : χ p = 0) (χq : χ q = 0) (φp : φ p = 0) (φq : φ q = 0) (φt : φ t ≠ 0)
    (φm : φ m = 0) (ψm : ψ m = 0) (χm : χ m < 0)
    (αm : α m = 0) (αq : α q = 0) (αp : α p < 0) (hα : ∀ v ∈ V, α v ≤ 0)
    (ψp : ψ p ≤ 0) (hψ : ψ q < ψ p) : ∃ a ∈ V, ∃ b ∈ V, TriangularAt V χ ψ b a := by
  classical
  have hline := cross_ne_zero_of_convexIndependent hci
  -- the far ends: `a` on the face `ψ`, `b` on the face `χ`
  obtain ⟨a, ha, amin⟩ := exists_min_image (V.filter fun v => ψ v = 0) χ ⟨m, by simp [hm, ψm]⟩
  obtain ⟨b, hb, bmin⟩ := exists_min_image (V.filter fun v => χ v = 0) ψ ⟨q, by simp [hq, χq]⟩
  obtain ⟨haV, ψa⟩ := mem_filter.1 ha
  obtain ⟨hbV, χb⟩ := mem_filter.1 hb
  have am : χ a ≤ χ m := amin m (by simp [hm, ψm])
  have bq : ψ b ≤ ψ q := bmin q (by simp [hq, χq])
  have hψb : ψ b < 0 := by linarith
  have hχa : χ a < 0 := by linarith
  -- coordinates in the frame `m`, `q`, `t` at `p`
  have hD : det3 (m - p) (q - p) (t - p) ≠ 0 := by
    apply det3_ne_zero_of_linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have h0 : p - p = g 0 • (m - p) + g 1 • (q - p) + g 2 • (t - p) := by rw [hg, sub_self]
    have e1 := affine_combo φ h0
    have e2 := affine_combo χ h0
    have e3 := affine_combo α h0
    rw [φp, φm, φq] at e1
    have g2 : g 2 = 0 := (mul_eq_zero.1 (show g 2 * φ t = 0 by linarith)).resolve_right φt
    rw [χp, χq, g2] at e2
    have g0 : g 0 = 0 := (mul_eq_zero.1 (show g 0 * χ m = 0 by linarith)).resolve_right χm.ne
    rw [αm, αq, g2, g0] at e3
    have g1 : g 1 = 0 := (mul_eq_zero.1 (show g 1 * α p = 0 by linarith)).resolve_right αp.ne
    intro i; fin_cases i <;> assumption
  -- a point of the face `φ`
  have key : ∀ u ∈ V, φ u = 0 → χ u * ψ b + ψ u * χ a ≤ χ a * ψ b ∧
      (χ u * ψ b + ψ u * χ a = χ a * ψ b → χ u = 0 ∨ ψ u = 0) := by
    intro u hu hφu
    obtain ⟨x, y, z, h⟩ := exists_coords hD (u - p)
    have e1 := affine_combo φ h
    have e2 := affine_combo χ h
    have e3 := affine_combo α h
    have e4 := affine_combo ψ h
    rw [φp, φm, φq, hφu] at e1
    have z0 : z = 0 := (mul_eq_zero.1 (show z * φ t = 0 by linarith)).resolve_right φt
    rw [z0] at e2 e3 e4 h
    have e2' : χ u = x * χ m := by rw [e2, χp, χq]; ring
    have e4' : ψ u = y * ψ q + (1 - x - y) * ψ p := by rw [e4, ψm]; ring
    have hz : 0 ≤ 1 - x - y := by
      have h1 : (1 - x - y) * α p ≤ 0 := by
        have := hα u hu
        rw [e3, αm, αq] at this
        linarith
      by_contra hc
      linarith [mul_pos_of_neg_of_neg (not_le.1 hc) αp]
    obtain ⟨hx1, h1, h2⟩ := twoEdges_ineq (x := x) (y := y) (z := 1 - x - y) (h := -χ m) (M := -χ a) (P := -ψ p)
      (Q := -ψ q) (B := -ψ b) (by ring) hz (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith [(hV u hu).1]) (by linarith [(hV u hu).2.2.1])
    refine ⟨by rw [e2', e4']; linarith, fun h0 => ?_⟩
    have hz0 := h2 (by rw [e2', e4'] at h0; linarith)
    -- `u` is on the line `mq`
    have hy : y = 1 - x := by linarith
    subst hy
    by_cases hum : u = m
    · right; rw [hum, ψm]
    by_cases huq : u = q
    · left; rw [huq, χq]
    exfalso
    have hmq : m ≠ q := by rintro rfl; linarith
    apply hline q hq m hm u hu hmq.symm (Ne.symm huq) (Ne.symm hum)
    have : u - q = x • (m - q) := by
      calc u - q = (u - p) - (q - p) := by abel
        _ = _ := by rw [h]; module
    rw [this]
    exact cross_smul_self _ _
  refine ⟨a, haV, b, hbV, fun v hv => ⟨(hV v hv).1, (hV v hv).2.2.1⟩, χb, hψb, ψa, hχa, fun v hv => ?_, fun v hv h => ?_⟩
  · rcases (hV v hv).2.2.2 with h | h | h
    · have := mul_le_mul_of_nonpos_right (bmin v (by simp [hv, h])) hχa.le
      rw [h]; linarith
    · exact (key v hv h).1
    · have := mul_le_mul_of_nonpos_right (amin v (by simp [hv, h])) hψb.le
      rw [h]; linarith
  · rcases (hV v hv).2.2.2 with h' | h' | h'
    · exact Or.inl h'
    · exact (key v hv h').2 h
    · exact Or.inr h'

/-- The two lines meet on one side only. -/
theorem closer_or_closer {φ ψ : ℝ³ →ᵃ[ℝ] ℝ} {p q r s : ℝ³} (φp : φ p = 0) (φq : φ q = 0) (ψr : ψ r = 0) (ψs : ψ s = 0)
    (ψq : ψ q ≤ 0) (φs : φ s ≤ 0) (hφ : φ r ≠ φ s) (hψ : ψ p ≠ ψ q)
    (hX : (segment ℝ p r ∩ segment ℝ q s).Nonempty) : ψ q < ψ p ∨ φ s < φ r := by
  obtain ⟨z, ⟨l, l', hl, hl', hll, h1⟩, ⟨k, k', hk, hk', hkk, h2⟩⟩ := hX
  have hc : ∀ (f : ℝ³ →ᵃ[ℝ] ℝ) (x y : ℝ³) (i j : ℝ), i + j = 1 → f (i • x + j • y) = i * f x + j * f y := by
    intro f x y i j hij
    simpa using Convex.combo_affine_apply (f := f) (x := x) (y := y) hij
  have a1 := hc φ p r l l' hll
  have a2 := hc φ q s k k' hkk
  have b1 := hc ψ p r l l' hll
  have b2 := hc ψ q s k k' hkk
  rw [h1] at a1 b1
  rw [h2] at a2 b2
  rw [φp] at a1
  rw [φq] at a2
  rw [ψr] at b1
  rw [ψs] at b2
  by_contra hcon
  push Not at hcon
  have c1 : ψ p < ψ q := lt_of_le_of_ne hcon.1 hψ
  have c2 : φ r < φ s := lt_of_le_of_ne hcon.2 hφ
  have m1 : l * ψ p = k * ψ q := by linarith
  have m2 : l' * φ r = k' * φ s := by linarith
  -- `l ≤ k` and `l' ≤ k'`, so both are equal
  have d1 : l ≤ k := by
    by_contra h
    nlinarith [mul_pos_of_neg_of_neg (show k - l < 0 by linarith) (show ψ p < 0 by linarith), mul_nonneg hk (sub_pos.2 c1).le]
  have d2 : l' ≤ k' := by
    by_contra h
    nlinarith [mul_pos_of_neg_of_neg (show k' - l' < 0 by linarith) (show φ r < 0 by linarith),
      mul_nonneg hk' (sub_pos.2 c2).le]
  have e1 : k = l := by linarith
  have e2 : k' = l' := by linarith
  subst e1 e2
  have g1 := (mul_eq_zero.1 (show k * (ψ p - ψ q) = 0 by linarith)).resolve_right (by linarith)
  have g2 := (mul_eq_zero.1 (show k' * (φ r - φ s) = 0 by linarith)).resolve_right (by linarith)
  linarith

/-- **Two edges of a face.** -/
theorem hasInwardMotion_of_twoEdges {V : Finset ℝ³} {χ φ ψ α β : ℝ³ →ᵃ[ℝ] ℝ} {p q r s m n : ℝ³}
    (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V) (hs : s ∈ V) (hm : m ∈ V)
    (hn : n ∈ V) (hV : ∀ v ∈ V, χ v ≤ 0 ∧ φ v ≤ 0 ∧ ψ v ≤ 0 ∧ (χ v = 0 ∨ φ v = 0 ∨ ψ v = 0))
    (χp : χ p = 0) (χq : χ q = 0) (φp : φ p = 0) (φq : φ q = 0)
    (χr : χ r = 0) (χs : χ s = 0) (ψr : ψ r = 0) (ψs : ψ s = 0) (hφ : φ r ≠ φ s) (hψ : ψ p ≠ ψ q)
    (hX : (segment ℝ p r ∩ segment ℝ q s).Nonempty)
    (φm : φ m = 0) (ψm : ψ m = 0) (χm : χ m < 0) (φn : φ n = 0) (ψn : ψ n = 0) (χn : χ n < 0)
    (αm : α m = 0) (αq : α q = 0) (αp : α p < 0) (hα : ∀ v ∈ V, α v ≤ 0)
    (βn : β n = 0) (βs : β s = 0) (βr : β r < 0) (hβ : ∀ v ∈ V, β v ≤ 0)
    (e1 : ¬ MinimalityExtra.LevelException V χ φ p q) (e2 : ¬ MinimalityExtra.LevelException V χ ψ r s) : HasInwardMotion V := by
  have hpq : p ≠ q := by rintro rfl; exact hψ rfl
  have hrs : r ≠ s := by rintro rfl; exact hφ rfl
  have ex : ∀ (f g : ℝ³ →ᵃ[ℝ] ℝ) (x y : ℝ³), ¬ MinimalityExtra.LevelException V f g x y →
      ∀ a ∈ V, ∀ b ∈ V, (∀ v ∈ V, v ≠ a → g a < g v) → (∀ v ∈ V, v ≠ b → f b < f v) →
        ⟪b - a, y - x⟫ = 0 → ⟪x - a, b - a⟫ ≠ 0 ∧ ⟪x - b, b - a⟫ ≠ 0 := by
    intro f g x y h a ha b hb h1 h2 h3
    by_contra hc
    refine h ⟨a, ha, b, hb, h1, h2, h3, ?_⟩
    by_contra hc'
    exact hc (not_or.1 hc')
  rcases closer_or_closer φp φq ψr ψs (hV q hq).2.2.1 (hV s hs).2.1 hφ hψ hX with h | h
  · obtain ⟨t, ht⟩ : ∃ t, φ t ≠ 0 := by
      by_cases h0 : φ r = 0
      · exact ⟨s, fun h1 => hφ (h0.trans h1.symm)⟩
      · exact ⟨r, h0⟩
    obtain ⟨a, ha, b, hb, hS⟩ := triangularAt_of_closer hci hq hm hV χp χq φp φq ht φm ψm χm αm αq αp hα
      (hV p hp).2.2.1 h
    exact hS.hasInwardMotion hci hr hs hrs χr χs ψr ψs hb ha (ex _ _ _ _ e2)
  · obtain ⟨t, ht⟩ : ∃ t, ψ t ≠ 0 := by
      by_cases h0 : ψ p = 0
      · exact ⟨q, fun h1 => hψ (h0.trans h1.symm)⟩
      · exact ⟨p, h0⟩
    obtain ⟨a, ha, b, hb, hS⟩ := triangularAt_of_closer hci hs hn
      (fun v hv => ⟨(hV v hv).1, (hV v hv).2.2.1, (hV v hv).2.1, by have := (hV v hv).2.2.2; tauto⟩)
      χr χs ψr ψs ht ψn φn χn βn βs βr hβ (hV r hr).2.1 h
    exact hS.hasInwardMotion hci hp hq hpq χp χq φp φq hb ha (ex _ _ _ _ e1)

/-! ### The statement of `MinimalityExtra.lean` -/

theorem _root_.MinimalityExtra.twoEdgesOfAFaceIsLocallyRupert :
    MinimalityExtra.TwoEdgesOfAFaceIsLocallyRupert := by
  rintro V χ φ ψ p q r s m n hci hp hq hr hs hm hn hV ⟨χp, χq, φp, φq⟩ ⟨χr, χs, ψr, ψs⟩ hφ hψ hX ⟨φm, ψm, χm⟩
    ⟨φn, ψn, χn⟩ ⟨α, hα, αm, αq, αp⟩ ⟨β, hβ, βn, βs, βr⟩ e1 e2
  exact (hasInwardMotion_of_twoEdges hci hp hq hr hs hm hn hV χp χq φp φq χr χs ψr ψs hφ hψ hX φm ψm χm φn ψn χn
    αm αq αp hα βn βs βr hβ e1 e2).isLocallyRupert

end Minimality.EdgeShadow

end
