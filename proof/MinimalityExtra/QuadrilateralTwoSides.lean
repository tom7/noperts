module

public import MinimalityExtra.EdgeShadowLevel
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Two opposite sides of a quadrilateral shadow

Look along `d`, and let the shadow be a quadrilateral with the sides `φ`, `α`, `ψ`, `β`. All vertices over the boundary are over the sides
`φ` and `ψ`, and at both ends `φ` is higher than `ψ`. Take a view `w` close to `d` from which `φ` is visible from below and `ψ` from above.
Let `x`, `y`, `z` be consecutive on the rim at `w`, with `y` higher than `x` and `z`. For every vertex `v`,

  `v - y = r (x - y) + s (z - y) + t w` with `r, s ≥ 0`, so `v` is higher than `y` only if `t > 0`.

* If `y` is on `φ`, apply `φ` to this: `t ≤ 0` for all `v` on `φ`. So `y` is the highest vertex on `φ`.
* If `x`, `y`, `z` are on `ψ`, apply `ψ`: The vertices `v` on `φ` have a negative `t`, which goes to `-∞` for `w → d`. But the heights are bounded.
* If `y` is on `ψ` and `x` is not, then `xy` is over the side `α` or the side `β`, so `x` is higher than `y`.
* If `y` is over the inside of the quadrilateral, then `x`, `y`, `z` have the same shadow along `d`, so they are on a line.

So the rim has only one peak.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.EdgeShadow

namespace Minimality.TwoSides

/-! ### The rim at a generic view -/

/-- A view with an open property `G` that is orthogonal to no `c ≠ 0` in `M`. -/
theorem exists_view {G : ℝ³ → Prop} (hG : IsOpen {w | G w}) (hne : ∃ w, G w) (M : Finset ℝ³) :
    ∃ w, G w ∧ ∀ c ∈ M, c ≠ 0 → ⟪c, w⟫ ≠ 0 := by
  classical
  obtain ⟨w, hwO, hw⟩ := EdgeTieBridge.exists_mem_open_avoid_hyperplanes
    (MeasureTheory.volume : MeasureTheory.Measure ℝ³) hG hne (M.erase 0).finite_toSet
    (fun c hc => ne_of_mem_erase (mem_coe.1 hc))
  exact ⟨w, hwO, fun c hc h => hw c (by simp [hc, h])⟩

theorem plucker (r c z t w : ℝ³) :
    det3 c t w * det3 r z w = det3 c z w * det3 r t w + det3 z t w * det3 r c w := by
  simp only [det3_expand]; ring

theorem exists_third {V : Finset ℝ³} {a b c : ℝ³} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (x y : ℝ³) : ∃ r ∈ V, r ≠ x ∧ r ≠ y := by
  by_contra hcon
  push Not at hcon
  have c1 := hcon a ha
  have c2 := hcon b hb
  have c3 := hcon c hc
  by_cases e1 : a = x <;> by_cases e2 : b = x <;> by_cases e3 : c = x <;> simp_all

/-- The rim has an edge. -/
theorem exists_rimEdge {V : Finset ℝ³} {w a b c : ℝ³}
    (hgen : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → det3 (y - x) (z - x) w ≠ 0)
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y, RimEdge V w x y := by
  classical
  -- a direction `k` that is parallel to no line through two images
  obtain ⟨k, -, hk⟩ := exists_generic_view ((V ×ˢ V).image fun t => cross w (t.2 - t.1)) 0 0
  have hcyc : ∀ u : ℝ³, ⟪cross w u, k⟫ = -det3 k u w := fun u => by
    change det3 w u k = _
    simp only [det3_expand]; ring
  have hk' : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → det3 k (y - x) w ≠ 0 := by
    intro x hx y hy hxy h
    refine hk _ (mem_image.2 ⟨(x, y), by simp [hx, hy], rfl⟩) (fun h0 => ?_) (by rw [hcyc, h, neg_zero])
    obtain ⟨r, hr, r1, r2⟩ : ∃ r ∈ V, r ≠ x ∧ r ≠ y := exists_third ha hb hc hab hac hbc x y
    apply hgen x hx y hy r hr hxy r1.symm r2.symm
    have : det3 (y - x) (r - x) w = ⟪cross w (y - x), r - x⟫ := by
      change _ = det3 w (y - x) (r - x)
      simp only [det3_expand]; ring
    rw [this, h0, inner_zero_left]
  obtain ⟨p, hp, hmin⟩ := exists_min_image V (fun v => det3 k v w) ⟨a, ha⟩
  have hsub : ∀ x y : ℝ³, det3 k (y - x) w = det3 k y w - det3 k x w := fun x y => by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hpos : ∀ z ∈ V, z ≠ p → 0 < det3 k (z - p) w := fun z hz hzp =>
    lt_of_le_of_ne (by rw [hsub]; linarith [hmin z hz]) (hk' p hp z hz hzp.symm).symm
  obtain ⟨l, hl, hlp⟩ : ∃ l ∈ V, l ≠ p := by
    by_cases h : a = p
    · exact ⟨b, hb, fun e => hab (h.trans e.symm)⟩
    · exact ⟨a, ha, h⟩
  obtain ⟨q, hq, hqmin⟩ := exists_min_image (V.erase p) (fun z => det3 (l - p) (z - p) w / det3 k (z - p) w)
    ⟨l, mem_erase.2 ⟨hlp, hl⟩⟩
  obtain ⟨hqp, hq⟩ := mem_erase.1 hq
  refine ⟨p, q, hp, hq, hqp.symm, fun z hz h1 h2 => ?_⟩
  have h3 := hqmin z (mem_erase.2 ⟨h1, hz⟩)
  rw [div_le_div_iff₀ (hpos q hq hqp) (hpos z hz h1)] at h3
  have h4 := plucker k (l - p) (q - p) (z - p) w
  have h5 : 0 ≤ det3 (q - p) (z - p) w * det3 k (l - p) w := by linarith
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left h5 (hpos l hl hlp))
    (hgen p hp q hq z hz hqp.symm h1.symm h2.symm).symm

theorem _root_.Minimality.EdgeShadow.RimEdge.nonneg {V : Finset ℝ³} {w x y : ℝ³} (h : RimEdge V w x y) :
    ∀ v ∈ V, 0 ≤ det3 (y - x) (v - x) w := by
  intro v hv
  by_cases h1 : v = x
  · rw [h1]; simp only [det3_expand, PiLp.sub_apply]; apply le_of_eq; ring
  by_cases h2 : v = y
  · rw [h2]; simp only [det3_expand]; apply le_of_eq; ring
  exact (h.2.2.2 v hv h1 h2).le

/-- All points are in the angle at a corner of the rim. -/
theorem cone {V : Finset ℝ³} {w x y z : ℝ³} (h1 : RimEdge V w x y) (h2 : RimEdge V w y z) (hxz : x ≠ z) :
    ∀ v ∈ V, ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ v - y = r • (x - y) + s • (z - y) + t • w := by
  intro v hv
  have hD := h1.2.2.2 z h2.2.1 hxz.symm h2.2.2.1.symm
  rw [det3_reverse] at hD
  obtain ⟨r, s, t, e⟩ := exists_coords (A := x - y) (B := z - y) (C := w) (by linarith) (v - y)
  have e1 := h1.nonneg v hv
  have e2 := h2.nonneg v hv
  rw [det3_reverse, e] at e1
  rw [e] at e2
  refine ⟨r, s, t, ?_, ?_, e⟩
  · have : det3 (z - y) (r • (x - y) + s • (z - y) + t • w) w = r * -det3 (x - y) (z - y) w := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this] at e2
    exact nonneg_of_mul_nonneg_left e2 hD
  · have : -det3 (x - y) (r • (x - y) + s • (z - y) + t • w) w = s * -det3 (x - y) (z - y) w := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this] at e1
    exact nonneg_of_mul_nonneg_left e1 hD

/-! ### The quadrilateral in coordinates

The corners are `(0, 0)`, `(1, 0)`, `(0, 1)` and `(p, q)`. -/

/-- A line through `(X₁, 0)` and `(X₂, Y₂)` with the quadrilateral on one side is one of the lines `α = 0`, `β = 0`. -/
theorem side_arith {A C p q X₁ X₂ Y₂ : ℝ} (hA : A < 0) (hq : 0 < q)
    (he : A * (1 - p - q) + q * C = 0) (h1 : 0 ≤ X₁) (h2 : A * (1 - X₁) ≤ 0) (hY : 0 < Y₂) (hX : 0 ≤ X₂)
    (hy : A * (1 - X₂ - Y₂) + Y₂ * C ≤ 0)
    (h : (0 ≤ -Y₂ * (1 - X₁) ∧ 0 ≤ (X₂ - X₁) * q - Y₂ * (p - X₁)) ∨ (Y₂ * X₁ ≤ 0 ∧ (X₂ - X₁) - Y₂ * (0 - X₁) ≤ 0)) :
    (X₁ = 0 ∧ X₂ = 0) ∨ (X₁ = 1 ∧ A * (1 - X₂ - Y₂) + Y₂ * C = 0) := by
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · right
    have h5 : X₁ ≤ 1 := by nlinarith only [hA, h2]
    have h6 : X₁ = 1 := by nlinarith only [hY, h3, h5]
    subst h6
    refine ⟨rfl, le_antisymm hy ?_⟩
    have h7 : q * (A * (1 - X₂ - Y₂) + Y₂ * C) = -A * ((X₂ - 1) * q - Y₂ * (p - 1)) := by linear_combination Y₂ * he
    exact nonneg_of_mul_nonneg_right (by rw [h7]; exact mul_nonneg (by linarith) h4) hq
  · left
    have h5 : X₁ = 0 := by nlinarith only [h1, hY, h3]
    subst h5
    exact ⟨rfl, by linarith⟩

/-- No line through a point inside has the quadrilateral on one side. -/
theorem inside_arith {A B A' C p q X Y U W : ℝ} (hA : A < 0) (hA' : A' < 0) (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 < p + q) (e1 : A * (1 - p - q) + p * B = 0) (e2 : A' * (1 - p - q) + q * C = 0) (hX : 0 < X) (hY : 0 < Y)
    (h1 : A * (1 - X - Y) + X * B < 0) (h2 : A' * (1 - X - Y) + Y * C < 0)
    (ga : 0 ≤ W * X - U * Y) (gb : 0 ≤ W * X - U * Y - W) (gc : 0 ≤ W * X - U * Y + U)
    (ge : 0 ≤ W * X - U * Y + U * q - W * p) : U = 0 ∧ W = 0 := by
  rcases lt_or_ge (X + Y) 1 with h | h
  · have k1 := mul_nonneg (show 0 ≤ 1 - X - Y by linarith) ga
    have k2 := mul_nonneg hX.le gb
    have k3 := mul_nonneg hY.le gc
    have k0 : (1 - X - Y) * (W * X - U * Y) + X * (W * X - U * Y - W) + Y * (W * X - U * Y + U) = 0 := by ring
    have z1 := (mul_eq_zero.1 (show (1 - X - Y) * (W * X - U * Y) = 0 by linarith)).resolve_left (by linarith)
    have z2 := (mul_eq_zero.1 (show X * (W * X - U * Y - W) = 0 by linarith)).resolve_left hX.ne'
    have z3 := (mul_eq_zero.1 (show Y * (W * X - U * Y + U) = 0 by linarith)).resolve_left hY.ne'
    exact ⟨by linarith, by linarith⟩
  · have mb : 0 < p * (1 - Y) + X * (q - 1) := by
      have : p * (A * (1 - X - Y) + X * B) = A * (p * (1 - Y) + X * (q - 1)) := by linear_combination X * e1
      have h3 := mul_neg_of_pos_of_neg hp h1
      rw [this] at h3
      exact pos_of_mul_neg_right h3 hA.le
    have mc : 0 < q * (1 - X) + Y * (p - 1) := by
      have : q * (A' * (1 - X - Y) + Y * C) = A' * (q * (1 - X) + Y * (p - 1)) := by linear_combination Y * e2
      have h3 := mul_neg_of_pos_of_neg hq h2
      rw [this] at h3
      exact pos_of_mul_neg_right h3 hA'.le
    have k1 := mul_nonneg (show 0 ≤ X + Y - 1 by linarith) ge
    have k2 := mul_nonneg mb.le gb
    have k3 := mul_nonneg mc.le gc
    have k0 : (X + Y - 1) * (W * X - U * Y + U * q - W * p) + (p * (1 - Y) + X * (q - 1)) * (W * X - U * Y - W) +
      (q * (1 - X) + Y * (p - 1)) * (W * X - U * Y + U) = 0 := by ring
    have z2 := (mul_eq_zero.1 (show (p * (1 - Y) + X * (q - 1)) * (W * X - U * Y - W) = 0 by linarith)).resolve_left mb.ne'
    have z3 := (mul_eq_zero.1 (show (q * (1 - X) + Y * (p - 1)) * (W * X - U * Y + U) = 0 by linarith)).resolve_left mc.ne'
    have hU : U = -W := by linarith only [gb, gc, z2, z3]
    subst hU
    have : W * (1 - p - q) = W * X - -W * Y + -W * q - W * p := by linear_combination -z2
    rw [← this] at ge
    have : W ≤ 0 := by by_contra hc; nlinarith only [hpq, ge, hc]
    have : W = 0 := by linarith
    exact ⟨by linarith, this⟩

/-- The shadow along `d` is a quadrilateral with the sides `φ`, `α`, `ψ`, `β` and the corners `a` (on `φ` and `α`), `b` (on `φ` and `β`),
`c` (on `ψ` and `α`), `e` (on `ψ` and `β`). -/
structure Quad (V : Finset ℝ³) (φ ψ α β : ℝ³ →ᵃ[ℝ] ℝ) (d a b c e : ℝ³) : Prop where
  d0 : d ≠ 0
  φd : φ.linear d = 0
  ψd : ψ.linear d = 0
  αd : α.linear d = 0
  βd : β.linear d = 0
  ha : a ∈ V
  hb : b ∈ V
  hc : c ∈ V
  he : e ∈ V
  a0 : φ a = 0 ∧ α a = 0
  b0 : φ b = 0 ∧ β b = 0
  c0 : ψ c = 0 ∧ α c = 0
  e0 : ψ e = 0 ∧ β e = 0
  le : ∀ v ∈ V, φ v ≤ 0 ∧ ψ v ≤ 0 ∧ α v ≤ 0 ∧ β v ≤ 0
  ne : ∀ v ∈ V, ¬ (φ v = 0 ∧ ψ v = 0) ∧ ¬ (α v = 0 ∧ β v = 0)

section
variable {V : Finset ℝ³} {φ ψ α β : ℝ³ →ᵃ[ℝ] ℝ} {d a b c e x y : ℝ³}

theorem Quad.coords (h : Quad V φ ψ α β d a b c e) : det3 (b - a) (c - a) d ≠ 0 ∧ ∀ v, ∃ X Y Z : ℝ,
    v - a = X • (b - a) + Y • (c - a) + Z • d ∧ φ v = Y * φ c ∧ α v = X * α b ∧
      ψ v = ψ a * (1 - X - Y) + X * ψ b ∧ β v = β a * (1 - X - Y) + Y * β c := by
  have φc : φ c ≠ 0 := fun h0 => (h.ne c h.hc).1 ⟨h0, h.c0.1⟩
  have αb : α b ≠ 0 := fun h0 => (h.ne b h.hb).2 ⟨h0, h.b0.2⟩
  have lin : ∀ (f : ℝ³ →ᵃ[ℝ] ℝ), f.linear d = 0 → ∀ X Y Z : ℝ, f.linear (X • (b - a) + Y • (c - a) + Z • d) =
      X * (f b - f a) + Y * (f c - f a) := fun f hf X Y Z => by
    simp only [map_add, map_smul, linear_sub_eq, hf, smul_eq_mul]; ring
  have hD : det3 (b - a) (c - a) d ≠ 0 := by
    apply det3_ne_zero_of_linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have e1 := lin φ h.φd (g 0) (g 1) (g 2)
    have e2 := lin α h.αd (g 0) (g 1) (g 2)
    rw [hg, map_zero, h.a0.1, h.b0.1] at e1
    rw [hg, map_zero, h.a0.2, h.c0.2] at e2
    have g1 : g 1 = 0 := (mul_eq_zero.1 (show g 1 * φ c = 0 by linarith)).resolve_right φc
    have g0 : g 0 = 0 := (mul_eq_zero.1 (show g 0 * α b = 0 by linarith)).resolve_right αb
    rw [g0, g1, zero_smul, zero_smul, zero_add, zero_add] at hg
    have g2 : g 2 = 0 := (smul_eq_zero.1 hg).resolve_right h.d0
    intro i; fin_cases i <;> assumption
  refine ⟨hD, fun v => ?_⟩
  obtain ⟨X, Y, Z, ev⟩ := exists_coords hD (v - a)
  have val : ∀ (f : ℝ³ →ᵃ[ℝ] ℝ), f.linear d = 0 → f v - f a = X * (f b - f a) + Y * (f c - f a) := fun f hf => by
    rw [← lin f hf X Y Z, ← ev, linear_sub_eq]
  have e1 := val φ h.φd
  have e2 := val α h.αd
  have e3 := val ψ h.ψd
  have e4 := val β h.βd
  rw [h.a0.1, h.b0.1] at e1
  rw [h.a0.2, h.c0.2] at e2
  rw [h.c0.1] at e3
  rw [h.b0.2] at e4
  exact ⟨X, Y, Z, ev, by linarith, by linarith, by linarith, by linarith⟩

/-- All points are on one side of the line `xy`, seen along `d`. -/
def OneSide (V : Finset ℝ³) (d x y : ℝ³) : Prop :=
  (∀ v ∈ V, 0 ≤ det3 (y - x) (v - x) d) ∨ (∀ v ∈ V, det3 (y - x) (v - x) d ≤ 0)

theorem OneSide.symm (h : OneSide V d x y) : OneSide V d y x := by
  rcases h with h | h
  · right; intro v hv; have := h v hv; rw [det3_reverse] at this; linarith
  · left; intro v hv; have := h v hv; rw [det3_reverse] at this; linarith

/-- The two statements on lines with the shadow on one side: from the side `φ` to the side `ψ`, and from a point inside. -/
theorem Quad.oneSide (h : Quad V φ ψ α β d a b c e) (hx : x ∈ V) (hy : y ∈ V) (hs : OneSide V d x y) :
    (φ x = 0 → ψ y = 0 → (α x = 0 ∧ α y = 0) ∨ (β x = 0 ∧ β y = 0)) ∧
      (φ x < 0 → ψ x < 0 → α x < 0 → β x < 0 → ∃ t : ℝ, y - x = t • d) := by
  obtain ⟨hD, hco⟩ := h.coords
  choose X Y Z ev fv av pv bv using hco
  have neg : ∀ {r : ℝ}, r ≤ 0 → r ≠ 0 → r < 0 := fun h1 h2 => lt_of_le_of_ne h1 h2
  have φc : φ c < 0 := neg (h.le c h.hc).1 fun h0 => (h.ne c h.hc).1 ⟨h0, h.c0.1⟩
  have αb : α b < 0 := neg (h.le b h.hb).2.2.1 fun h0 => (h.ne b h.hb).2 ⟨h0, h.b0.2⟩
  have ψa : ψ a < 0 := neg (h.le a h.ha).2.1 fun h0 => (h.ne a h.ha).1 ⟨h.a0.1, h0⟩
  have βa : β a < 0 := neg (h.le a h.ha).2.2.2 fun h0 => (h.ne a h.ha).2 ⟨h.a0.2, h0⟩
  have φe : φ e < 0 := neg (h.le e h.he).1 fun h0 => (h.ne e h.he).1 ⟨h0, h.e0.1⟩
  have αe : α e < 0 := neg (h.le e h.he).2.2.1 fun h0 => (h.ne e h.he).2 ⟨h0, h.e0.2⟩
  have ψb : ψ b < 0 := neg (h.le b h.hb).2.1 fun h0 => (h.ne b h.hb).1 ⟨h.b0.1, h0⟩
  have Xn : ∀ v ∈ V, 0 ≤ X v := fun v hv => by
    by_contra hc; have := mul_pos_of_neg_of_neg (not_le.1 hc) αb; linarith [av v, (h.le v hv).2.2.1]
  have Yn : ∀ v ∈ V, 0 ≤ Y v := fun v hv => by
    by_contra hc; have := mul_pos_of_neg_of_neg (not_le.1 hc) φc; linarith [fv v, (h.le v hv).1]
  have Xp : ∀ v ∈ V, α v < 0 → 0 < X v := fun v hv h0 =>
    lt_of_le_of_ne (Xn v hv) fun e => by rw [av, ← e, zero_mul] at h0; exact lt_irrefl _ h0
  have Yp : ∀ v ∈ V, φ v < 0 → 0 < Y v := fun v hv h0 =>
    lt_of_le_of_ne (Yn v hv) fun e => by rw [fv, ← e, zero_mul] at h0; exact lt_irrefl _ h0
  have Y0 : ∀ v, φ v = 0 → Y v = 0 := fun v h0 => (mul_eq_zero.1 ((fv v).symm.trans h0)).resolve_right φc.ne
  have X0 : ∀ v, α v = 0 → X v = 0 := fun v h0 => (mul_eq_zero.1 ((av v).symm.trans h0)).resolve_right αb.ne
  have Xa := X0 a h.a0.2
  have Ya := Y0 a h.a0.1
  have Xb : X b = 1 := mul_right_cancel₀ αb.ne (by rw [← av b, one_mul])
  have Yb := Y0 b h.b0.1
  have Xc := X0 c h.c0.2
  have Yc : Y c = 1 := mul_right_cancel₀ φc.ne (by rw [← fv c, one_mul])
  have hp := Xp e h.he αe
  have hq := Yp e h.he φe
  have e1 : ψ a * (1 - X e - Y e) + X e * ψ b = 0 := by rw [← pv e]; exact h.e0.1
  have e2 : β a * (1 - X e - Y e) + Y e * β c = 0 := by rw [← bv e]; exact h.e0.2
  have hpq : 1 < X e + Y e := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg ψa.le (show 0 ≤ 1 - X e - Y e by linarith)
    linarith [mul_neg_of_pos_of_neg hp ψb]
  -- the test in coordinates
  have hdet : ∀ v, det3 (y - x) (v - x) d =
      ((X y - X x) * (Y v - Y x) - (Y y - Y x) * (X v - X x)) * det3 (b - a) (c - a) d := fun v => by
    rw [show y - x = (y - a) - (x - a) by abel, show v - x = (v - a) - (x - a) by abel, ev y, ev x, ev v]
    simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hT : (∀ v ∈ V, 0 ≤ (X y - X x) * (Y v - Y x) - (Y y - Y x) * (X v - X x)) ∨
      (∀ v ∈ V, (X y - X x) * (Y v - Y x) - (Y y - Y x) * (X v - X x) ≤ 0) := by
    simp only [OneSide, hdet] at hs
    rcases lt_or_gt_of_ne hD with hD | hD <;> rcases hs with hs | hs
    · right; exact fun v hv => nonpos_of_mul_nonneg_left (hs v hv) hD
    · left; exact fun v hv => nonneg_of_mul_nonpos_left (hs v hv) hD
    · left; exact fun v hv => nonneg_of_mul_nonneg_left (hs v hv) hD
    · right; exact fun v hv => nonpos_of_mul_nonpos_left (hs v hv) hD
  constructor
  · intro φx ψy
    have Yx := Y0 x φx
    have φy : φ y < 0 := neg (h.le y hy).1 fun h0 => (h.ne y hy).1 ⟨h0, ψy⟩
    have bx := (h.le x hx).2.2.2
    have by' := (h.le y hy).2.2.2
    rw [bv, Yx] at bx
    rw [bv] at by'
    have key := side_arith (X₁ := X x) (X₂ := X y) (Y₂ := Y y) βa hq e2 (Xn x hx) (by linarith) (Yp y hy φy) (Xn y hy) by'
      (by
        rcases hT with hT | hT
        · left
          have t1 := hT b h.hb
          have t2 := hT e h.he
          rw [Xb, Yb, Yx] at t1
          rw [Yx] at t2
          exact ⟨by linarith, by linarith⟩
        · right
          have t1 := hT a h.ha
          have t2 := hT c h.hc
          rw [Xa, Ya, Yx] at t1
          rw [Xc, Yc, Yx] at t2
          exact ⟨by linarith, by linarith⟩)
    rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · left; exact ⟨by rw [av x, k1, zero_mul], by rw [av y, k2, zero_mul]⟩
    · right; exact ⟨by rw [bv x, k1, Yx]; ring, by rw [bv y]; exact k2⟩
  · intro φx ψx αx βx
    rw [pv] at ψx
    rw [bv] at βx
    have key : X y - X x = 0 ∧ Y y - Y x = 0 := by
      rcases hT with hT | hT
      · have ta := hT a h.ha
        have tb := hT b h.hb
        have tc := hT c h.hc
        have te := hT e h.he
        rw [Xa, Ya] at ta
        rw [Xb, Yb] at tb
        rw [Xc, Yc] at tc
        exact inside_arith ψa βa hp hq hpq e1 e2 (Xp x hx αx) (Yp x hx φx) ψx βx (by linarith) (by linarith)
          (by linarith) (by linarith)
      · have ta := hT a h.ha
        have tb := hT b h.hb
        have tc := hT c h.hc
        have te := hT e h.he
        rw [Xa, Ya] at ta
        rw [Xb, Yb] at tb
        rw [Xc, Yc] at tc
        have := inside_arith (U := -(X y - X x)) (W := -(Y y - Y x)) ψa βa hp hq hpq e1 e2 (Xp x hx αx) (Yp x hx φx) ψx βx
          (by linarith) (by linarith) (by linarith) (by linarith)
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    refine ⟨Z y - Z x, ?_⟩
    rw [show y - x = (y - a) - (x - a) by abel, ev y, ev x, show X y = X x by linarith only [key.1],
      show Y y = Y x by linarith [key.2]]
    module

/-! ### The rim has one peak -/

theorem Quad.hasInwardMotion (h : Quad V φ ψ α β d a b c e)
    (hline : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0)
    (hin : ∀ v ∈ V, α v = 0 ∨ β v = 0 → φ v = 0 ∨ ψ v = 0)
    (hup : ∀ x ∈ V, ∀ y ∈ V, φ x = 0 → ψ y = 0 → (α x = 0 ∧ α y = 0) ∨ (β x = 0 ∧ β y = 0) → ⟪y, d⟫ < ⟪x, d⟫) :
    HasInwardMotion V := by
  classical
  have φc : φ c < 0 := lt_of_le_of_ne (h.le c h.hc).1 fun h0 => (h.ne c h.hc).1 ⟨h0, h.c0.1⟩
  have ψa : ψ a < 0 := lt_of_le_of_ne (h.le a h.ha).2.1 fun h0 => (h.ne a h.ha).1 ⟨h.a0.1, h0⟩
  have αb : α b ≠ 0 := fun h0 => (h.ne b h.hb).2 ⟨h0, h.b0.2⟩
  have cφ : Continuous φ.linear := φ.linear.continuous_of_finiteDimensional
  have cψ : Continuous ψ.linear := ψ.linear.continuous_of_finiteDimensional
  have dd : 0 < ⟪d, d⟫ := real_inner_self_pos.2 h.d0
  -- the view
  let G₁ : ℝ³ → Prop := fun w => ∀ t ∈ V ×ˢ V ×ˢ V, 0 < det3 (t.2.1 - t.1) (t.2.2 - t.1) d →
    0 < det3 (t.2.1 - t.1) (t.2.2 - t.1) w
  let G₂ : ℝ³ → Prop := fun w => ∀ t ∈ V ×ˢ V, ⟪t.1, d⟫ < ⟪t.2, d⟫ → ⟪t.1, w⟫ < ⟪t.2, w⟫
  let G₃ : ℝ³ → Prop := fun w => ∀ y ∈ V, ψ a * ⟪w, w⟫ < ⟪a - y, w⟫ * ψ.linear w
  have o₁ : IsOpen {w | G₁ w} := by
    have : {w | G₁ w} = ⋂ t ∈ V ×ˢ V ×ˢ V, ⋂ (_ : 0 < det3 (t.2.1 - t.1) (t.2.2 - t.1) d),
        {w | 0 < det3 (t.2.1 - t.1) (t.2.2 - t.1) w} := by ext w; simp [G₁]
    rw [this]
    exact isOpen_biInter_finset fun t _ => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (by unfold det3; fun_prop)
  have o₂ : IsOpen {w | G₂ w} := by
    have : {w | G₂ w} = ⋂ t ∈ V ×ˢ V, ⋂ (_ : ⟪t.1, d⟫ < ⟪t.2, d⟫), {w | ⟪t.1, w⟫ < ⟪t.2, w⟫} := by
      ext w; simp [G₂]
    rw [this]
    exact isOpen_biInter_finset fun t _ => isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop)
  have o₃ : IsOpen {w | G₃ w} := by
    have : {w | G₃ w} = ⋂ y ∈ V, {w | ψ a * ⟪w, w⟫ < ⟪a - y, w⟫ * ψ.linear w} := by ext w; simp [G₃]
    rw [this]
    exact isOpen_biInter_finset fun y _ => isOpen_lt (by fun_prop) (by fun_prop)
  have hG : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (G₁ (d + ε • (c - a)) ∧ G₂ (d + ε • (c - a)) ∧ G₃ (d + ε • (c - a))) ∧
      φ.linear (d + ε • (c - a)) < 0 ∧ 0 < ψ.linear (d + ε • (c - a)) := by
    have hcont : Continuous fun ε : ℝ => d + ε • (c - a) := by fun_prop
    have n1 : {w | G₁ w} ∩ ({w | G₂ w} ∩ {w | G₃ w}) ∈ 𝓝 (d + (0 : ℝ) • (c - a)) := by
      rw [zero_smul, add_zero]
      refine (o₁.inter (o₂.inter o₃)).mem_nhds ⟨fun t _ ht => ht, fun t _ ht => ht, fun y _ => ?_⟩
      rw [h.ψd, mul_zero]
      exact mul_neg_of_neg_of_pos ψa dd
    filter_upwards [(hcont.continuousAt.preimage_mem_nhds n1 |> mem_nhdsWithin_of_mem_nhds), self_mem_nhdsWithin]
      with ε h1 hε
    refine ⟨h1, ?_, ?_⟩
    · rw [map_add, map_smul, h.φd, linear_sub_eq, h.a0.1, smul_eq_mul]
      linarith [mul_neg_of_pos_of_neg (show 0 < ε from hε) φc]
    · rw [map_add, map_smul, h.ψd, linear_sub_eq, h.c0.1, smul_eq_mul]
      linarith [mul_neg_of_pos_of_neg (show 0 < ε from hε) ψa]
  let M : Finset ℝ³ := ((V ×ˢ V ×ˢ V).image fun t => cross (t.2.1 - t.1) (t.2.2 - t.1)) ∪
    ((V ×ˢ V).image fun t => t.2 - t.1)
  obtain ⟨w, ⟨⟨g₁, g₂, g₃⟩, φw, ψw⟩, hgen⟩ := exists_view
    (G := fun w => (G₁ w ∧ G₂ w ∧ G₃ w) ∧ φ.linear w < 0 ∧ 0 < ψ.linear w)
    ((o₁.inter (o₂.inter o₃)).inter ((isOpen_lt cφ continuous_const).inter (isOpen_lt continuous_const cψ)))
    (hG.exists.imp' (fun ε => d + ε • (c - a)) fun _ h => h) M
  have hw0 : w ≠ 0 := by rintro rfl; simp at ψw
  have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.2 hw0
  have hgen3 : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → det3 (y - x) (z - x) w ≠ 0 :=
    fun x hx y hy z hz h1 h2 h3 => hgen _ (mem_union_left _ (mem_image.2 ⟨(x, y, z), by simp [hx, hy, hz], rfl⟩))
      (hline x hx y hy z hz h1 h2 h3)
  have hinj : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ⟪x, w⟫ ≠ ⟪y, w⟫ := by
    intro x hx y hy hne h0
    have := hgen _ (mem_union_right _ (mem_image.2 ⟨(x, y), by simp [hx, hy], rfl⟩)) (sub_ne_zero.2 hne.symm)
    rw [inner_sub_left] at this
    exact this (by linarith)
  have hab : a ≠ b := by rintro rfl; exact αb h.a0.2
  have hac : a ≠ c := by rintro rfl; exact φc.ne h.a0.1
  have hbc : b ≠ c := by rintro rfl; exact φc.ne h.b0.1
  -- an edge of the rim is close to a line with the shadow along `d` on one side
  have hside : ∀ x y, RimEdge V w x y → OneSide V d x y := by
    intro x y hxy
    left
    intro v hv
    by_contra hc
    have h1 := g₁ (x, v, y) (by simp [hxy.1, hxy.2.1, hv]) (by simp only; rw [det3_swap]; linarith)
    simp only at h1
    rw [det3_swap] at h1
    linarith [hxy.nonneg v hv]
  obtain ⟨p, q, hpq⟩ := exists_rimEdge hgen3 h.ha h.hb h.hc hab hac hbc
  have third := exists_third h.ha h.hb h.hc hab hac hbc
  obtain ⟨r, hr, hrp, hrq⟩ := third p q
  obtain ⟨top, htop, hmax⟩ := exists_max_image (V.filter fun z => φ z = 0) (fun z => ⟪z, w⟫) ⟨a, by simp [h.ha, h.a0.1]⟩
  obtain ⟨htop, φtop⟩ := mem_filter.1 htop
  refine hasInwardMotion_of_localPeaks (p := p) (q := q) (r := r) (top := top) (σ := 1) (Or.inl rfl) hw0 hgen3
    (by rwa [one_smul]) hr hrp hrq ?_
  rw [one_smul]
  intro x y z hxy hyz hyt
  by_contra hcon
  push Not at hcon
  obtain ⟨hyx, hzy⟩ := hcon
  have hx := hxy.1
  have hy := hxy.2.1
  have hz := hyz.2.1
  have hxz : x ≠ z := by
    rintro rfl
    obtain ⟨t, ht, t1, t2⟩ := third x y
    have a1 := hxy.2.2.2 t ht t1 t2
    have a2 := hyz.2.2.2 t ht t2 t1
    rw [det3_reverse] at a1
    linarith
  have hcone : ∀ v ∈ V, ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ v - y = r • (x - y) + s • (z - y) + t • w ∧
      ⟪v - y, w⟫ ≤ t * ⟪w, w⟫ := by
    intro v hv
    obtain ⟨r, s, t, hr, hs, e⟩ := cone hxy hyz hxz v hv
    refine ⟨r, s, t, hr, hs, e, ?_⟩
    rw [e]
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left]
    linarith [mul_nonneg hr (sub_nonneg.2 hyx), mul_nonneg hs (sub_nonneg.2 hzy)]
  -- the neighbor of a peak on `ψ`
  have nb : ∀ u ∈ V, OneSide V d u y → ⟪u, w⟫ ≤ ⟪y, w⟫ → ψ y = 0 → ψ u = 0 := by
    intro u hu hs hle ψy
    by_contra ψu
    obtain ⟨k1, k2⟩ := h.oneSide hu hy hs
    have ψu' : ψ u < 0 := lt_of_le_of_ne (h.le u hu).2.1 ψu
    by_cases φu : φ u = 0
    · have := g₂ (y, u) (by simp [hu, hy]) (hup u hu y hy φu ψy (k1 φu ψy))
      simp only at this
      linarith
    · have hn : ¬ (α u = 0 ∨ β u = 0) := fun h0 => (hin u hu h0).elim φu ψu
      push Not at hn
      obtain ⟨t, ht⟩ := k2 (lt_of_le_of_ne (h.le u hu).1 φu) ψu' (lt_of_le_of_ne (h.le u hu).2.2.1 hn.1)
        (lt_of_le_of_ne (h.le u hu).2.2.2 hn.2)
      have := congrArg ψ.linear ht
      rw [linear_sub_eq, map_smul, h.ψd, smul_zero] at this
      linarith
  by_cases φy : φ y = 0
  · -- `y` is the highest vertex on `φ`
    obtain ⟨r, s, t, hr, hs, e, hle⟩ := hcone top htop
    have h1 := congrArg φ.linear e
    simp only [map_add, map_smul, linear_sub_eq, φy, φtop, smul_eq_mul, sub_zero] at h1
    have h2 := mul_nonpos_of_nonneg_of_nonpos hr (h.le x hx).1
    have h3 := mul_nonpos_of_nonneg_of_nonpos hs (h.le z hz).1
    have ht : t ≤ 0 := by
      by_contra hc
      linarith [mul_neg_of_pos_of_neg (not_le.1 hc) φw]
    have h4 := mul_nonpos_of_nonpos_of_nonneg ht hww.le
    rw [inner_sub_left] at hle
    exact hinj y hy top htop hyt (le_antisymm (hmax y (mem_filter.2 ⟨hy, φy⟩)) (by linarith))
  by_cases ψy : ψ y = 0
  · have ψx := nb x hx (hside x y hxy) hyx ψy
    have ψz := nb z hz (hside y z hyz).symm hzy ψy
    obtain ⟨r, s, t, -, -, e, hle⟩ := hcone a h.ha
    have h1 := congrArg ψ.linear e
    simp only [map_add, map_smul, linear_sub_eq, ψx, ψy, ψz, smul_eq_mul, sub_zero, mul_zero, zero_add] at h1
    have h2 := g₃ y hy
    have h3 := mul_le_mul_of_nonneg_right hle ψw.le
    rw [h1] at h2
    linarith
  · -- `y` is over the inside
    have hn : ¬ (α y = 0 ∨ β y = 0) := fun h0 => (hin y hy h0).elim φy ψy
    push Not at hn
    have l1 := lt_of_le_of_ne (h.le y hy).1 φy
    have l2 := lt_of_le_of_ne (h.le y hy).2.1 ψy
    have l3 := lt_of_le_of_ne (h.le y hy).2.2.1 hn.1
    have l4 := lt_of_le_of_ne (h.le y hy).2.2.2 hn.2
    obtain ⟨t₁, e₁⟩ := (h.oneSide hy hx (hside x y hxy).symm).2 l1 l2 l3 l4
    obtain ⟨t₂, e₂⟩ := (h.oneSide hy hz (hside y z hyz)).2 l1 l2 l3 l4
    apply hline y hy x hx z hz hxy.2.2.1.symm hyz.2.2.1 hxz
    rw [e₁, e₂]
    ext i; fin_cases i <;> simp [cross] <;> ring

end

/-! ### Two faces -/

/-- An affine function that is `≤ 0` on a set, and not `0` everywhere, is negative inside of the convex hull. -/
theorem neg_of_mem_interior {S : Set ℝ³} {f : ℝ³ →ᵃ[ℝ] ℝ} (hS : ∀ v ∈ S, f v ≤ 0) {b y : ℝ³} (hb : f b < 0)
    (hy : y ∈ interior (convexHull ℝ S)) : f y < 0 := by
  have hull : ∀ v ∈ convexHull ℝ S, f v ≤ 0 := fun v hv =>
    convexHull_min (t := f ⁻¹' Set.Iic 0) hS ((convex_Iic (0 : ℝ)).affine_preimage f) hv
  have hc : Continuous fun ε : ℝ => y + ε • (y - b) := by fun_prop
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), y + ε • (y - b) ∈ interior (convexHull ℝ S) :=
    mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hy))
  obtain ⟨ε, h1, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  have h2 := hull _ (interior_subset h1)
  have h3 := linear_sub_eq f (y + ε • (y - b)) y
  rw [add_sub_cancel_left, map_smul, linear_sub_eq, smul_eq_mul] at h3
  have hε : 0 < ε := hε
  by_contra hc
  nlinarith [not_lt.1 hc]

theorem hasInwardMotion_of_twoDisjointFaces {V : Finset ℝ³} {φ ψ : ℝ³ →ᵃ[ℝ] ℝ} {d : ℝ³}
    (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (φd : φ.linear d = 0) (ψd : ψ.linear d = 0)
    (hV : ∀ v ∈ V, φ v ≤ 0 ∧ ψ v ≤ 0 ∧ ¬ (φ v = 0 ∧ ψ v = 0))
    (hin : ∀ v ∈ V, φ v = 0 ∨ ψ v = 0 ∨
      ∃ t : ℝ, v + t • d ∈ interior (convexHull ℝ {u : ℝ³ | u ∈ V ∧ (φ u = 0 ∨ ψ u = 0)}))
    (hφ : ∃ u ∈ V, ∃ v ∈ V, φ u = 0 ∧ φ v = 0 ∧ ψ u ≠ ψ v) (hψ : ∃ u ∈ V, ∃ v ∈ V, ψ u = 0 ∧ ψ v = 0 ∧ φ u ≠ φ v)
    (hup : MinimalityExtra.IsHigherAtBothEnds V φ ψ d) : HasInwardMotion V := by
  classical
  obtain ⟨u, hu, u', hu', φu, φu', hne⟩ := hφ
  obtain ⟨v, hv, v', hv', ψv, ψv', hne'⟩ := hψ
  -- the ends of the two faces
  obtain ⟨a, ha, amax⟩ := exists_max_image (V.filter fun v => φ v = 0) ψ ⟨u, by simp [hu, φu]⟩
  obtain ⟨b, hb, bmin⟩ := exists_min_image (V.filter fun v => φ v = 0) ψ ⟨u, by simp [hu, φu]⟩
  obtain ⟨c, hc, cmax⟩ := exists_max_image (V.filter fun v => ψ v = 0) φ ⟨v, by simp [hv, ψv]⟩
  obtain ⟨e, he, emin⟩ := exists_min_image (V.filter fun v => ψ v = 0) φ ⟨v, by simp [hv, ψv]⟩
  simp only [mem_filter, and_imp] at ha hb hc he amax bmin cmax emin
  have ψa : ψ a < 0 := lt_of_le_of_ne (hV a ha.1).2.1 fun h => (hV a ha.1).2.2 ⟨ha.2, h⟩
  have φc : φ c < 0 := lt_of_le_of_ne (hV c hc.1).1 fun h => (hV c hc.1).2.2 ⟨h, hc.2⟩
  have hba : ψ b < ψ a := by
    by_contra h
    exact hne (by linarith [amax u hu φu, amax u' hu' φu', bmin u hu φu, bmin u' hu' φu'])
  have hec : φ e < φ c := by
    by_contra h
    exact hne' (by linarith [cmax v hv ψv, cmax v' hv' ψv', emin v hv ψv, emin v' hv' ψv'])
  have ψb : ψ b < 0 := by linarith
  have φe : φ e < 0 := by linarith
  -- the other two sides
  obtain ⟨α, hα, αd⟩ : ∃ α : ℝ³ →ᵃ[ℝ] ℝ, (∀ v, α v = 1 - φ v / φ c - ψ v / ψ a) ∧ α.linear d = 0 :=
    ⟨AffineMap.const ℝ ℝ³ 1 - (φ c)⁻¹ • φ - (ψ a)⁻¹ • ψ, fun v => by simp [div_eq_inv_mul], by simp [φd, ψd]⟩
  obtain ⟨β, hβ, βd⟩ : ∃ β : ℝ³ →ᵃ[ℝ] ℝ, (∀ v, β v = φ v / φ e + ψ v / ψ b - 1) ∧ β.linear d = 0 :=
    ⟨(φ e)⁻¹ • φ + (ψ b)⁻¹ • ψ - AffineMap.const ℝ ℝ³ 1, fun v => by simp [div_eq_inv_mul], by simp [φd, ψd]⟩
  have onφ : ∀ v ∈ V, φ v = 0 → (α v ≤ 0 ∧ β v ≤ 0) ∧ (α v = 0 → ψ v = ψ a) ∧ (β v = 0 → ψ v = ψ b) := by
    intro v hv h
    rw [hα, hβ, h, zero_div, zero_div, sub_zero, zero_add]
    refine ⟨⟨?_, ?_⟩, fun h1 => ?_, fun h1 => ?_⟩
    · rw [sub_nonpos, one_le_div_of_neg ψa]; exact amax v hv h
    · rw [sub_nonpos, div_le_one_of_neg ψb]; exact bmin v hv h
    · exact ((div_eq_one_iff_eq ψa.ne).1 (by linarith))
    · exact ((div_eq_one_iff_eq ψb.ne).1 (by linarith))
  have onψ : ∀ v ∈ V, ψ v = 0 → (α v ≤ 0 ∧ β v ≤ 0) ∧ (α v = 0 → φ v = φ c) ∧ (β v = 0 → φ v = φ e) := by
    intro v hv h
    rw [hα, hβ, h, zero_div, zero_div, sub_zero, add_zero]
    refine ⟨⟨?_, ?_⟩, fun h1 => ?_, fun h1 => ?_⟩
    · rw [sub_nonpos, one_le_div_of_neg φc]; exact cmax v hv h
    · rw [sub_nonpos, div_le_one_of_neg φe]; exact emin v hv h
    · exact ((div_eq_one_iff_eq φc.ne).1 (by linarith))
    · exact ((div_eq_one_iff_eq φe.ne).1 (by linarith))
  have αa : α a = 0 := by rw [hα, ha.2, div_self ψa.ne]; simp
  have βb : β b = 0 := by rw [hβ, hb.2, div_self ψb.ne]; simp
  have αc : α c = 0 := by rw [hα, hc.2, div_self φc.ne]; simp
  have βe : β e = 0 := by rw [hβ, he.2, div_self φe.ne]; simp
  have αb : α b < 0 := lt_of_le_of_ne (onφ b hb.1 hb.2).1.1 fun h => hba.ne ((onφ b hb.1 hb.2).2.1 h)
  have βa : β a < 0 := lt_of_le_of_ne (onφ a ha.1 ha.2).1.2 fun h => hba.ne' ((onφ a ha.1 ha.2).2.2 h)
  have inside : ∀ v ∈ V, φ v ≠ 0 → ψ v ≠ 0 → α v < 0 ∧ β v < 0 := by
    intro v hv h1 h2
    obtain ⟨t, ht⟩ := ((hin v hv).resolve_left h1).resolve_left h2
    have shift : ∀ f : ℝ³ →ᵃ[ℝ] ℝ, f.linear d = 0 → f (v + t • d) = f v := fun f hf => by
      have := linear_sub_eq f (v + t • d) v
      rw [add_sub_cancel_left, map_smul, hf, smul_zero] at this
      linarith
    constructor
    · rw [← shift α αd]
      exact neg_of_mem_interior (fun u (hu : u ∈ V ∧ (φ u = 0 ∨ ψ u = 0)) => hu.2.elim (fun h => (onφ u hu.1 h).1.1) fun h => (onψ u hu.1 h).1.1) αb ht
    · rw [← shift β βd]
      exact neg_of_mem_interior (fun u (hu : u ∈ V ∧ (φ u = 0 ∨ ψ u = 0)) => hu.2.elim (fun h => (onφ u hu.1 h).1.2) fun h => (onψ u hu.1 h).1.2) βa ht
  have d0 : d ≠ 0 := by
    rintro rfl
    have := hup a ha.1 c hc.1 ha.2 hc.2 (Or.inl ⟨amax, cmax⟩)
    simp at this
  have hQ : Quad V φ ψ α β d a b c e :=
    { d0 := d0, φd := φd, ψd := ψd, αd := αd, βd := βd, ha := ha.1, hb := hb.1, hc := hc.1, he := he.1
      a0 := ⟨ha.2, αa⟩, b0 := ⟨hb.2, βb⟩, c0 := ⟨hc.2, αc⟩, e0 := ⟨he.2, βe⟩
      le := fun v hv => by
        refine ⟨(hV v hv).1, (hV v hv).2.1, ?_⟩
        by_cases h1 : φ v = 0
        · exact (onφ v hv h1).1
        by_cases h2 : ψ v = 0
        · exact (onψ v hv h2).1
        exact ⟨(inside v hv h1 h2).1.le, (inside v hv h1 h2).2.le⟩
      ne := fun v hv => by
        refine ⟨(hV v hv).2.2, fun ⟨k1, k2⟩ => ?_⟩
        by_cases h1 : φ v = 0
        · exact hba.ne (((onφ v hv h1).2.2 k2).symm.trans ((onφ v hv h1).2.1 k1))
        by_cases h2 : ψ v = 0
        · exact hec.ne (((onψ v hv h2).2.2 k2).symm.trans ((onψ v hv h2).2.1 k1))
        exact (inside v hv h1 h2).1.ne k1 }
  refine hQ.hasInwardMotion (cross_ne_zero_of_convexIndependent hci) (fun v hv h => ?_) (fun x hx y hy φx ψy h => ?_)
  · by_contra hcon
    push Not at hcon
    have := inside v hv hcon.1 hcon.2
    exact h.elim this.1.ne this.2.ne
  · refine hup x hx y hy φx ψy (h.imp (fun h => ?_) fun h => ?_)
    · rw [(onφ x hx φx).2.1 h.1, (onψ y hy ψy).2.1 h.2]; exact ⟨amax, cmax⟩
    · rw [(onφ x hx φx).2.2 h.1, (onψ y hy ψy).2.2 h.2]; exact ⟨bmin, emin⟩

end Minimality.TwoSides

namespace MinimalityExtra

open Minimality.TwoSides

theorem twoSidesOfAQuadrilateralShadowIsLocallyRupert : TwoSidesOfAQuadrilateralShadowIsLocallyRupert := by
  rintro V φ ψ α β d hci φd ψd αd βd le ne hin ⟨a, ha, a0⟩ ⟨b, hb, b0⟩ ⟨c, hc, c0⟩ ⟨e, he, e0⟩ hup
  have d0 : d ≠ 0 := by
    rintro rfl
    have := hup a ha c hc a0.1 c0.1 (Or.inl ⟨a0.2, c0.2⟩)
    simp at this
  exact (Quad.hasInwardMotion ⟨d0, φd, ψd, αd, βd, ha, hb, hc, he, a0, b0, c0, e0, le, ne⟩
    (cross_ne_zero_of_convexIndependent hci) hin hup).isLocallyRupert

theorem twoDisjointFacesIsLocallyRupert : TwoDisjointFacesIsLocallyRupert := by
  intro V φ ψ d hci φd ψd hV hin hφ hψ h
  rcases h with h | h
  · exact (hasInwardMotion_of_twoDisjointFaces hci φd ψd hV hin hφ hψ h).isLocallyRupert
  · refine (hasInwardMotion_of_twoDisjointFaces hci ψd φd (fun v hv => ⟨(hV v hv).2.1, (hV v hv).1, fun k =>
      (hV v hv).2.2 k.symm⟩) (fun v hv => ?_) hψ hφ h).isLocallyRupert
    have := hin v hv
    simp only [or_comm (a := ψ _ = 0)]
    tauto

end MinimalityExtra
