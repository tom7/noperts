module

public import MinimalityExtra
public import MinimalityExtra.EdgeViewFan
public import MinimalityExtra.TypeOfFaces
public import MinimalityExtra.TricappedWideAngle
public import MinimalityExtra.ParallelogramShadow
public import MinimalityExtra.Simplicial.Chain
public import Minimality.Witnesses
public import MinimalityExtra.Simplicial.Types

/-!
# Two views of an octahedron with one cap: in the plane of a face at the tip, and along two edges

* `exists_tilt`: a view in general position next to `u`, tilted toward `v`. All strict signs are kept, and a vertex that is strictly inside the shadow at `u` stays inside.
* `isLocallyRupert_of_face_view`: look along a direction in the plane of a face `0 1 6`, perpendicular to the edge `3 4`. If the vertices `2` and `5` are strictly inside the shadow,
  then the solid is locally Rupert.
* `le_of_edgeView`: the inequality that a view along an edge gives for a solid that is not locally Rupert. `isLocallyRupert_of_two_edges` adds two of them.
-/

@[expose] public section

namespace Minimality.TipFaceView

open scoped RealInnerProductSpace
open Minimality.EdgeShadow Minimality.EdgeViewFan
open Minimality.TricappedViews (inner3)
open Simplicial MinimalityExtra

variable {V : Finset ℝ³} {u v w : ℝ³}

/-! ## Algebra -/

/-- Two vectors perpendicular to `N` have a cross product along `N`. -/
theorem cross_of_perp {N p r : ℝ³} (hp : ⟪N, p⟫ = 0) (hr : ⟪N, r⟫ = 0) : ⟪N, N⟫ • cross p r = ⟪N, cross p r⟫ • N := by
  rw [inner3] at hp hr
  rw [inner3 N N, inner3 N (cross p r)]
  ext i
  fin_cases i <;> simp [cross]
  · linear_combination (-(N 1 * p 2 - N 2 * p 1)) * hr + (N 1 * r 2 - N 2 * r 1) * hp
  · linear_combination (-(N 2 * p 0 - N 0 * p 2)) * hr + (N 2 * r 0 - N 0 * r 2) * hp
  · linear_combination (-(N 0 * p 1 - N 1 * p 0)) * hr + (N 0 * r 1 - N 1 * r 0) * hp

theorem smul_of_cross {a u : ℝ³} (h : cross a u = 0) : ⟪u, u⟫ • a = ⟪a, u⟫ • u := by
  have h0 := congrArg (fun v : ℝ³ => v 0) h
  have h1 := congrArg (fun v : ℝ³ => v 1) h
  have h2 := congrArg (fun v : ℝ³ => v 2) h
  simp [cross] at h0 h1 h2
  rw [inner3 u u, inner3 a u]
  ext i
  fin_cases i <;> simp
  · linear_combination u 1 * h2 - u 2 * h1
  · linear_combination u 2 * h0 - u 0 * h2
  · linear_combination u 0 * h1 - u 1 * h0

/-- Three vectors perpendicular to `u` are dependent. -/
theorem det3_of_perp {a b c u : ℝ³} (hu : u ≠ 0) (ha : ⟪a, u⟫ = 0) (hb : ⟪b, u⟫ = 0) (hc : ⟪c, u⟫ = 0) : det3 a b c = 0 := by
  have uu := (real_inner_self_pos.2 hu).ne'
  refine (mul_eq_zero.1 (?_ : ⟪u, u⟫ * det3 a b c = 0)).resolve_left uu
  rw [inner3] at *
  simp only [det3_expand]
  linear_combination ((b 1 * c 2 - b 2 * c 1) * u 0 + (b 2 * c 0 - b 0 * c 2) * u 1 + (b 0 * c 1 - b 1 * c 0) * u 2) * ha +
    ((c 1 * a 2 - c 2 * a 1) * u 0 + (c 2 * a 0 - c 0 * a 2) * u 1 + (c 0 * a 1 - c 1 * a 0) * u 2) * hb +
    ((a 1 * b 2 - a 2 * b 1) * u 0 + (a 2 * b 0 - a 0 * b 2) * u 1 + (a 0 * b 1 - a 1 * b 0) * u 2) * hc

/-- A linear function on a convex quadrilateral `0 a b c` does not have two opposite corners above the two others. -/
theorem not_alternating {A B C a b c : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (h : B < A + C) (e : A * a + C * c = B * b)
    (a0 : a < 0) (c0 : c < 0) (ab : a < b) (cb : c < b) : False := by
  have b0 : b < 0 := by
    by_contra hb
    push Not at hb
    linarith [mul_nonneg hB.le hb, mul_pos hA (neg_pos.2 a0), mul_pos hC (neg_pos.2 c0)]
  linarith [mul_pos hA (sub_pos.2 ab), mul_pos hC (sub_pos.2 cb), mul_pos (sub_pos.2 h) (neg_pos.2 b0)]

/-- Four corners of the same height at `u` do not alternate at any other view. -/
theorem not_level {a b c u w : ℝ³} (hu : u ≠ 0) (ha : ⟪a, u⟫ = 0) (hb : ⟪b, u⟫ = 0) (hc : ⟪c, u⟫ = 0)
    (h1 : 0 < det3 a b w) (h2 : 0 < det3 b c w) (h3 : 0 < det3 a c w) (h4 : 0 < det3 (b - a) (c - a) w) :
    ¬ ((⟪a, w⟫ < 0 ∧ ⟪c, w⟫ < 0 ∧ ⟪a, w⟫ < ⟪b, w⟫ ∧ ⟪c, w⟫ < ⟪b, w⟫) ∨ (0 < ⟪a, w⟫ ∧ 0 < ⟪c, w⟫ ∧ ⟪b, w⟫ < ⟪a, w⟫ ∧ ⟪b, w⟫ < ⟪c, w⟫)) := by
  have z := det3_of_perp hu ha hb hc
  have e : det3 b c w * ⟪a, w⟫ + det3 a b w * ⟪c, w⟫ = det3 a c w * ⟪b, w⟫ := by
    have : det3 b c w * ⟪a, w⟫ + det3 a b w * ⟪c, w⟫ - det3 a c w * ⟪b, w⟫ = det3 a b c * ⟪w, w⟫ := by
      simp only [det3_expand, inner3]; ring
    rw [z] at this; linarith
  have h5 : det3 a c w < det3 b c w + det3 a b w := by
    have : det3 (b - a) (c - a) w = det3 b c w + det3 a b w - det3 a c w := by simp only [det3_expand, PiLp.sub_apply]; ring
    linarith
  rintro (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩)
  · exact not_alternating h2 h3 h1 h5 e g1 g2 g3 g4
  · exact not_alternating (a := -⟪a, w⟫) (b := -⟪b, w⟫) (c := -⟪c, w⟫) h2 h3 h1 h5 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-! ## A tilted view in general position -/

/-- A vertex strictly inside the shadow, in the form of `Inner`. -/
theorem inner_of_interior {z : ℝ³} (h : ∃ t : ℝ, z + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) : Inner V u z := by
  obtain ⟨t, ht⟩ := h
  intro y hy
  by_contra h0
  refine Minimality.WideAngle.not_extreme ht h0 (by simp only [cross, inner3]; simp; ring) fun p hp => ?_
  have h1 := hy p hp
  have e : det3 y (p - z) u = ⟪cross y u, z⟫ - ⟪cross y u, p⟫ := by
    simp only [det3_expand, inner3]; simp [cross]; ring
  linarith

/-- **A tilted view in general position.** Tilt the view `u` a little toward `v`. All strict signs are kept, and a sign that is zero at `u` is decided by `v`. -/
theorem exists_tilt (hcol : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0) (huv : cross v u ≠ 0) :
    ∃ w, (∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → det3 (y - x) (z - x) w ≠ 0) ∧
      (∀ x ∈ V, ∀ y ∈ V, x ≠ y → ⟪x, w⟫ ≠ ⟪y, w⟫) ∧
      (∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, (0 < det3 (y - x) (z - x) u ∨ det3 (y - x) (z - x) u = 0 ∧ 0 < det3 (y - x) (z - x) v) → 0 < det3 (y - x) (z - x) w) ∧
      (∀ x ∈ V, ∀ y ∈ V, (⟪x, u⟫ < ⟪y, u⟫ ∨ ⟪x, u⟫ = ⟪y, u⟫ ∧ ⟪x, v⟫ < ⟪y, v⟫) → ⟪x, w⟫ < ⟪y, w⟫) ∧
      ∀ z ∈ V, Inner V u z → ¬ OnRim V w z := by
  classical
  let M : Finset ℝ³ := ((V ×ˢ V ×ˢ V).image fun q => cross (q.2.1 - q.1) (q.2.2 - q.1)) ∪ ((V ×ˢ V).image fun q => q.2 - q.1)
  obtain ⟨w, hw, hw0⟩ := exists_generic_view M u v
  have M1 : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, cross (y - x) (z - x) ∈ M := fun x hx y hy z hz => by
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x, y, z), ?_, rfl⟩); simp [hx, hy, hz]
  have M2 : ∀ x ∈ V, ∀ y ∈ V, y - x ∈ M := fun x hx y hy => by
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, y), ?_, rfl⟩); simp [hx, hy]
  have P : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, (0 < det3 (y - x) (z - x) u ∨ det3 (y - x) (z - x) u = 0 ∧ 0 < det3 (y - x) (z - x) v) →
      0 < det3 (y - x) (z - x) w := fun x hx y hy z hz h => hw _ (M1 x hx y hy z hz) h
  refine ⟨w, fun x hx y hy z hz h1 h2 h3 => hw0 _ (M1 x hx y hy z hz) (hcol x hx y hy z hz h1 h2 h3), fun x hx y hy h1 h2 =>
    hw0 _ (M2 y hy x hx) (sub_ne_zero.2 h1) (by rw [inner_sub_left, h2, sub_self]), P, fun x hx y hy h => ?_, ?_⟩
  · have := hw _ (M2 x hx y hy) (by
      simp only [inner_sub_left]
      rcases h with h | ⟨h, h'⟩
      · left; linarith
      · right; exact ⟨by linarith, by linarith⟩)
    rw [inner_sub_left] at this; linarith
  · rintro z hz hI ⟨y, h⟩
    have hy := h.2.1
    have edge : ∀ p ∈ V, 0 ≤ det3 (y - z) (p - z) w := fun p hp => by
      by_cases e1 : p = z
      · rw [e1, sub_self]; simp [det3_expand]
      · by_cases e2 : p = y
        · rw [e2]; simp only [det3_expand]; apply le_of_eq; ring
        · exact (h.2.2.2 p hp e1 e2).le
    have cr := hI (y - z) fun p hp => by
      by_contra hc
      push Not at hc
      have := P z hz p hp y hy (Or.inl (by rw [det3_swap]; linarith))
      rw [det3_swap] at this; linarith [edge p hp]
    have e2 : ∀ p ∈ V, 0 ≤ det3 (y - z) (p - z) v := fun p hp => by
      by_contra hc
      push Not at hc
      have := P z hz p hp y hy (Or.inr ⟨by rw [det3_swap, cross_symm' cr, neg_zero], by rw [det3_swap]; linarith⟩)
      rw [det3_swap] at this; linarith [edge p hp]
    have u0 : u ≠ 0 := fun h0 => huv (by rw [h0]; ext i; fin_cases i <;> simp [cross])
    have uu := real_inner_self_pos.2 u0
    have sm := smul_of_cross cr
    have s0 : ⟪y - z, u⟫ ≠ 0 := fun h0 => by
      rw [h0, zero_smul] at sm
      exact h.2.2.1 (sub_eq_zero.1 ((smul_eq_zero.1 sm).resolve_left uu.ne')).symm
    have cr2 := hI (-⟪y - z, u⟫ • v) fun p hp => by
      have e : det3 (-⟪y - z, u⟫ • v) (p - z) u = det3 (⟪y - z, u⟫ • u) (p - z) v := by
        simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
      have e' : det3 (⟪u, u⟫ • (y - z)) (p - z) v = ⟪u, u⟫ * det3 (y - z) (p - z) v := by
        simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e, ← sm, e']
      exact mul_nonneg uu.le (e2 p hp)
    have e3 : cross (-⟪y - z, u⟫ • v) u = -⟪y - z, u⟫ • cross v u := by
      ext i; fin_cases i <;> simp [cross] <;> ring
    rw [e3] at cr2
    exact huv ((smul_eq_zero.1 cr2).resolve_left (neg_ne_zero.2 s0))

/-! ## A view in the plane of a face -/

/-- One tilt. The points `q`, `g`, `e` of a face are seen on a line, in this order, and the tilt moves `g` inside. The points `X` and `Y` have the same height, and the tilt makes `X` higher. -/
theorem one_tilt {q e g X Y : ℝ³}
    (hcol : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0)
    (hq : q ∈ V) (he : e ∈ V) (hg : g ∈ V) (hX : X ∈ V) (hY : Y ∈ V)
    (hV : ∀ z ∈ V, z = q ∨ z = e ∨ z = g ∨ z = X ∨ z = Y ∨ Inner V u z)
    (hs : ∀ z ∈ V, z ≠ q → z ≠ e → z ≠ g → 0 < det3 (e - q) (z - q) u)
    (sX : 0 < det3 (e - q) (X - q) u) (sY : 0 < det3 (e - q) (Y - q) u)
    (g0 : det3 (e - q) (g - q) u = 0) (g1 : 0 < det3 (e - q) (g - q) v) (g2 : 0 < det3 (X - e) (g - e) u) (g3 : 0 < det3 (q - X) (g - X) u)
    (hl : ⟪X, u⟫ = ⟪Y, u⟫) (hv : ⟪Y, v⟫ < ⟪X, v⟫) (hN : ¬ HasInwardMotion V) :
    ((0 ≤ det3 (X - q) (Y - q) u ∧ 0 ≤ det3 (X - e) (Y - e) u ∧ ⟪e, u⟫ ≤ ⟪X, u⟫ ∧ ⟪X, u⟫ ≤ ⟪q, u⟫) ∨
      (0 ≤ det3 (Y - q) (X - q) u ∧ 0 ≤ det3 (Y - e) (X - e) u ∧ ⟪q, u⟫ ≤ ⟪X, u⟫ ∧ ⟪X, u⟫ ≤ ⟪e, u⟫)) ∧
    ¬ (⟪q, u⟫ = ⟪X, u⟫ ∧ ⟪e, u⟫ = ⟪X, u⟫) := by
  have u0 : u ≠ 0 := fun h => by rw [h] at sX; simp [det3_expand] at sX
  have uu := real_inner_self_pos.2 u0
  have huv : cross v u ≠ 0 := fun h => by
    have sm := smul_of_cross h
    have e1 : ⟪u, u⟫ * det3 (e - q) (g - q) v = ⟪v, u⟫ * det3 (e - q) (g - q) u := by
      have a1 : det3 (e - q) (g - q) (⟪u, u⟫ • v) = ⟪u, u⟫ * det3 (e - q) (g - q) v := by
        simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
      have a2 : det3 (e - q) (g - q) (⟪v, u⟫ • u) = ⟪v, u⟫ * det3 (e - q) (g - q) u := by
        simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
      rw [← a1, ← a2, sm]
    rw [g0, mul_zero] at e1
    exact (mul_pos uu g1).ne' e1
  obtain ⟨w, hgen, hdep, hd, hh, hI⟩ := exists_tilt hcol huv
  have dle : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, 0 < det3 (y - x) (z - x) w → 0 ≤ det3 (y - x) (z - x) u := fun x hx y hy z hz h => by
    by_contra hc
    push Not at hc
    have := hd x hx z hz y hy (Or.inl (by rw [det3_swap]; linarith))
    rw [det3_swap] at this; linarith
  have hle : ∀ x ∈ V, ∀ y ∈ V, ⟪x, w⟫ < ⟪y, w⟫ → ⟪x, u⟫ ≤ ⟪y, u⟫ := fun x hx y hy h => by
    by_contra hc
    push Not at hc
    linarith [hh y hy x hx (Or.inl hc)]
  have qe : q ≠ e := fun h => by rw [h] at sX; simp [det3_expand] at sX
  have gq : g ≠ q := fun h => by rw [h] at g1; simp [det3_expand] at g1
  have wX := hd q hq e he X hX (Or.inl sX)
  have wY := hd q hq e he Y hY (Or.inl sY)
  have wg := hd q hq e he g hg (Or.inr ⟨g0, g1⟩)
  have ng : ¬ OnRim V w g := not_inside hq he hX wg (hd e he X hX g hg (Or.inl g2)) (hd X hX q hq g hg (Or.inl g3))
  have hrim : OnRim V w q := ⟨e, hq, he, qe, fun z hz h1 h2 => by
    by_cases h3 : z = g
    · rw [h3]; exact wg
    · exact hd q hq e he z hz (Or.inl (hs z hz h1 h2 h3))⟩
  have w0 : w ≠ 0 := fun h => hdep q hq e he qe (by simp [h])
  have hYX := hh Y hY X hX (Or.inr ⟨hl.symm, hv⟩)
  have lev : ∀ {P R : ℝ³}, ⟪P, u⟫ = ⟪X, u⟫ → ⟪R, u⟫ = ⟪X, u⟫ → 0 < det3 (e - q) (P - q) w → 0 < det3 (P - q) (R - q) w → 0 < det3 (e - q) (R - q) w →
      0 < det3 (P - e) (R - e) w → ((⟪e, w⟫ < ⟪P, w⟫ ∧ ⟪e, w⟫ < ⟪q, w⟫ ∧ ⟪R, w⟫ < ⟪P, w⟫ ∧ ⟪R, w⟫ < ⟪q, w⟫) ∨
        (⟪P, w⟫ < ⟪e, w⟫ ∧ ⟪q, w⟫ < ⟪e, w⟫ ∧ ⟪P, w⟫ < ⟪R, w⟫ ∧ ⟪q, w⟫ < ⟪R, w⟫)) → ¬ (⟪q, u⟫ = ⟪X, u⟫ ∧ ⟪e, u⟫ = ⟪X, u⟫) := by
    rintro P R hP hR k1 k2 k3 k4 hk ⟨l1, l2⟩
    refine not_level (a := e - q) (b := P - q) (c := R - q) u0 ?_ ?_ ?_ k1 k2 k3 (by rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]) ?_
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · simp only [inner_sub_left]
      rcases hk with ⟨m1, m2, m3, m4⟩ | ⟨m1, m2, m3, m4⟩
      · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨x, y, z, Rx, Ry, Rz, a1, a2, a3, a4, a5, a6, o1, o2, o3, o4, hk⟩ := fan_of_generic w0 hgen hdep hrim
    ⟨g, hg, gq, fun y hy h => ng (h ▸ hy.exists_next hgen)⟩ hN
  have cls : ∀ {p}, OnRim V w p → p ≠ q → p = e ∨ p = X ∨ p = Y := fun {p} hp hpq => by
    have pV : p ∈ V := by obtain ⟨_, h⟩ := hp; exact h.1
    rcases hV p pV with h | h | h | h | h | h
    · exact absurd h hpq
    · exact Or.inl h
    · exact absurd (h ▸ hp) ng
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd hp (hI p pV h)
  have first : ∀ {p}, OnRim V w p → p ≠ q → ¬ 0 < det3 (p - q) (e - q) w := fun {p} hp hpq h => by
    rw [det3_swap] at h
    rcases cls hp hpq with rfl | rfl | rfl
    · have : det3 (p - q) (p - q) w = 0 := by simp only [det3_expand]; ring
      linarith
    · linarith
    · linarith
  have ye : y ≠ e := fun h => first Rx a1 (h ▸ o1)
  have ze : z ≠ e := fun h => first Ry a2 (h ▸ o2)
  have hy := (cls Ry a2).resolve_left ye
  have hz := (cls Rz a3).resolve_left ze
  have hx : x = e := by
    rcases cls Rx a1 with h | h | h
    · exact h
    · rcases hy with h1 | h1 <;> rcases hz with h2 | h2
      · exact absurd (h1.trans h2.symm) a5
      · exact absurd (h.trans h1.symm) a4
      · exact absurd (h.trans h2.symm) a6
      · exact absurd (h1.trans h2.symm) a5
    · rcases hy with h1 | h1 <;> rcases hz with h2 | h2
      · exact absurd (h1.trans h2.symm) a5
      · exact absurd (h.trans h2.symm) a6
      · exact absurd (h.trans h1.symm) a4
      · exact absurd (h1.trans h2.symm) a5
  subst hx
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact absurd rfl a5
  · refine ⟨Or.inl ⟨dle _ hq _ hX _ hY o2, dle _ he _ hX _ hY o4, ?_⟩, lev rfl hl.symm o1 o2 o3 o4 hk⟩
    rcases hk with ⟨m1, m2, m3, m4⟩ | ⟨m1, m2, m3, m4⟩
    · exact ⟨hle _ he _ hX m1, hl ▸ hle _ hY _ hq m4⟩
    · linarith
  · refine ⟨Or.inr ⟨dle _ hq _ hY _ hX o2, dle _ he _ hY _ hX o4, ?_⟩, lev hl.symm rfl o1 o2 o3 o4 hk⟩
    rcases hk with ⟨m1, m2, m3, m4⟩ | ⟨m1, m2, m3, m4⟩
    · linarith
    · exact ⟨hle _ hq _ hX m4, hl ▸ hle _ hY _ he m1⟩
  · exact absurd rfl a5

/-- Two points of the same height are not on a line with `q` and with `e`. -/
theorem not_on_line {q e X Y : ℝ³} (sX : 0 < det3 (e - q) (X - q) u) (hl : ⟪X, u⟫ = ⟪Y, u⟫) (hXY : X ≠ Y)
    (h1 : det3 (X - q) (Y - q) u = 0) (h2 : det3 (X - e) (Y - e) u = 0) : False := by
  have u0 : u ≠ 0 := fun h => by rw [h] at sX; simp [det3_expand] at sX
  have e1 : det3 (X - q) (Y - X) u = 0 := by rw [← h1]; simp only [det3_expand, PiLp.sub_apply]; ring
  have e2 : det3 (e - q) (Y - X) u = 0 := by
    have : det3 (e - q) (Y - X) u = det3 (X - q) (Y - q) u - det3 (X - e) (Y - e) u := by simp only [det3_expand, PiLp.sub_apply]; ring
    rw [this, h1, h2, sub_self]
  have key : det3 (e - q) (X - q) u • (Y - X) = det3 (e - q) (X - q) (Y - X) • u := by
    have : det3 (e - q) (X - q) u • (Y - X) = -det3 (X - q) (Y - X) u • (e - q) + det3 (e - q) (Y - X) u • (X - q) + det3 (e - q) (X - q) (Y - X) • u := by
      ext i
      fin_cases i <;> simp [det3_expand] <;> ring
    rw [this, e1, e2]; simp
  have h3 := congrArg (fun p => ⟪p, u⟫) key
  simp only [real_inner_smul_left] at h3
  rw [inner_sub_left, hl, sub_self, mul_zero] at h3
  have h4 := (mul_eq_zero.1 h3.symm).resolve_right (real_inner_self_pos.2 u0).ne'
  rw [h4, zero_smul] at key
  exact hXY (sub_eq_zero.1 ((smul_eq_zero.1 key).resolve_left sX.ne')).symm

/-- **Both tilts together.** `N` is a normal of the face, and `u` is a view in its plane. -/
theorem hasInwardMotion_of_ordered {q e g X Y N : ℝ³}
    (hcol : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0)
    (hq : q ∈ V) (he : e ∈ V) (hg : g ∈ V) (hX : X ∈ V) (hY : Y ∈ V)
    (hV : ∀ z ∈ V, z = q ∨ z = e ∨ z = g ∨ z = X ∨ z = Y ∨ Inner V u z)
    (hs : ∀ z ∈ V, z ≠ q → z ≠ e → z ≠ g → 0 < det3 (e - q) (z - q) u)
    (sX : 0 < det3 (e - q) (X - q) u) (sY : 0 < det3 (e - q) (Y - q) u)
    (g2 : 0 < det3 (X - e) (g - e) u) (g3 : 0 < det3 (q - X) (g - X) u) (g2' : 0 < det3 (Y - e) (g - e) u) (g3' : 0 < det3 (q - Y) (g - Y) u)
    (hN : cross (e - q) (g - q) = N ∨ cross (e - q) (g - q) = -N) (hNu : ⟪N, u⟫ = 0) (hNX : cross N (X - Y) ≠ 0)
    (hl : ⟪X, u⟫ = ⟪Y, u⟫) : HasInwardMotion V := by
  by_contra hno
  have hXY : X ≠ Y := fun h => hNX (by rw [h, sub_self]; ext i; fin_cases i <;> simp [cross])
  obtain ⟨A, hA⟩ : ∃ A, A = cross (e - q) (g - q) := ⟨_, rfl⟩
  have hAX : cross A (X - Y) ≠ 0 := by
    rcases hN with h | h
    · rwa [hA, h]
    · rw [hA, h]
      have : cross (-N) (X - Y) = -cross N (X - Y) := by ext i; fin_cases i <;> simp [cross] <;> ring
      rw [this]; exact neg_ne_zero.2 hNX
  have g0 : det3 (e - q) (g - q) u = 0 := by
    rw [det3_eq]
    rcases hN with h | h <;> rw [h]
    · exact hNu
    · rw [inner_neg_left, hNu, neg_zero]
  set C := cross A (X - Y) with hC
  have CC := real_inner_self_pos.2 hAX
  have p1 : ∀ σ : ℝ, det3 (e - q) (g - q) (cross (X - Y) C + σ • cross C A) = ⟪C, C⟫ := fun σ => by
    rw [det3_eq, ← hA, hC]; simp only [inner3]; simp [cross]; ring
  have p2 : ∀ σ : ℝ, ⟪X, cross (X - Y) C + σ • cross C A⟫ - ⟪Y, cross (X - Y) C + σ • cross C A⟫ = σ * ⟪C, C⟫ := fun σ => by
    rw [hC]; simp only [inner3]; simp [cross]; ring
  have k1 := one_tilt (v := cross (X - Y) C + (1 : ℝ) • cross C A) hcol hq he hg hX hY hV hs sX sY g0 (by rw [p1]; exact CC) g2 g3 hl
    (by linarith [p2 1]) hno
  have k2 := one_tilt (v := cross (X - Y) C + (-1 : ℝ) • cross C A) hcol hq he hg hY hX
    (fun z hz => by rcases hV z hz with h | h | h | h | h | h <;> simp [h]) hs sY sX g0 (by rw [p1]; exact CC) g2' g3' hl.symm
    (by linarith [p2 (-1)]) hno
  have sw : ∀ p, det3 (Y - p) (X - p) u = -det3 (X - p) (Y - p) u := fun p => det3_swap _ _ _
  obtain ⟨k1, k3⟩ := k1
  obtain ⟨k2, -⟩ := k2
  rw [sw, sw, ← hl] at k2
  rw [sw, sw] at k1
  rcases k1 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> rcases k2 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
  · exact not_on_line sX hl hXY (by linarith) (by linarith)
  · exact k3 ⟨by linarith, by linarith⟩
  · exact k3 ⟨by linarith, by linarith⟩
  · exact not_on_line sX hl hXY (by linarith) (by linarith)

/-- A view with the vertex `k` strictly inside is not parallel to the opposite side of a face at `k`. -/
theorem side_not_parallel {a b k z₀ : ℝ³} {ε : ℝ} (hI : Inner V u k) (hu : u ≠ 0) (hpos : ∀ z ∈ V, 0 ≤ ε * det3 (b - a) (k - a) (z - a))
    (h0 : 0 < ε * det3 (b - a) (k - a) (z₀ - a)) : cross (b - a) u ≠ 0 := by
  intro h
  have sm := smul_of_cross h
  have uu := real_inner_self_pos.2 hu
  have e : ∀ z, det3 ((ε * ⟪b - a, u⟫) • (k - a)) (z - k) u = ⟪u, u⟫ * (ε * det3 (b - a) (k - a) (z - a)) := fun z => by
    have e1 : ⟪u, u⟫ * (ε * det3 (b - a) (k - a) (z - a)) = ε * det3 (⟪u, u⟫ • (b - a)) (k - a) (z - a) := by
      simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e1, sm]
    simp only [det3_expand, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have c := hI _ fun z hz => by rw [e]; exact mul_nonneg uu.le (hpos z hz)
  have := e z₀
  rw [cross_symm' c] at this
  exact (mul_pos uu h0).ne this

/-! ## An octahedron with one cap -/

variable {x : Fin 7 → ℝ³}

/-- The orientation of the solid. -/
theorem exists_sign (H : ∀ f ∈ TypeOfFaces.capFaces, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ f ∈ faces 4, TypeOfFaces.Pos ε x f := by
  have P := TypeOfFaces.pos_or H
  rcases P (0, 6, 1) (by decide) with h | h
  · exact ⟨1, Or.inl rfl, TypeOfFaces.pos_all P (Or.inl rfl) h⟩
  · exact ⟨-1, Or.inr rfl, TypeOfFaces.pos_all P (Or.inr rfl) h⟩

theorem cross_shift (a b c : ℝ³) : cross (b - a) (c - a) = cross (c - b) (a - b) := by
  ext i; fin_cases i <;> simp [cross] <;> ring

/-- No three vertices are on a line. -/
theorem not_collinear (H : ∀ f ∈ TypeOfFaces.capFaces, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) :
    ∀ a ∈ Finset.univ.image x, ∀ b ∈ Finset.univ.image x, ∀ c ∈ Finset.univ.image x, a ≠ b → a ≠ c → b ≠ c → cross (b - a) (c - a) ≠ 0 := by
  have key : ∀ i j k : Fin 7, x i ≠ x j → x i ≠ x k → x j ≠ x k → (∃ g ∈ TypeOfFaces.capFaces, i ∉ g ∧ j ∈ g ∧ k ∈ g) →
      cross (x j - x i) (x k - x i) ≠ 0 := by
    rintro i j k - - h ⟨g, hg, h1, h2, h3⟩
    obtain ⟨φ, hφ⟩ := H g hg
    exact TypeOfFaces.cross_ne φ ((hφ i).2 h1) ((hφ j).1 h2) ((hφ k).1 h3) h
  intro a ha b hb c hc hab hac hbc
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
  have D : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k → ∃ g ∈ TypeOfFaces.capFaces, (i ∉ g ∧ j ∈ g ∧ k ∈ g) ∨ (j ∉ g ∧ k ∈ g ∧ i ∈ g) ∨ (k ∉ g ∧ i ∈ g ∧ j ∈ g) := by
    decide +kernel
  obtain ⟨g, hg, h | h | h⟩ := D i j k (fun h => hab (by rw [h])) (fun h => hac (by rw [h])) (fun h => hbc (by rw [h]))
  · exact key i j k hab hac hbc ⟨g, hg, h⟩
  · rw [cross_shift]; exact key j k i hbc hab.symm hac.symm ⟨g, hg, h⟩
  · rw [cross_shift, cross_shift]; exact key k i j hac.symm hbc.symm hab ⟨g, hg, h⟩

theorem det4_eq (a b c d : ℝ³) : det4 a b c d = det3 (b - a) (c - a) (d - a) := rfl

theorem weak_side {ε : ℝ} (hV : V = Finset.univ.image x) {a b c : Fin 7} (h : TypeOfFaces.Pos ε x (a, b, c)) :
    ∀ z ∈ V, 0 ≤ ε * det3 (x b - x a) (x c - x a) (z - x a) := by
  intro z hz
  rw [hV] at hz
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
  by_cases h1 : i = a
  · rw [h1]; simp [det3_expand]
  by_cases h2 : i = b
  · rw [h2]; apply le_of_eq; simp only [det3_expand]; ring
  by_cases h3 : i = c
  · rw [h3]; apply le_of_eq; simp only [det3_expand]; ring
  exact (h i h1 h2 h3).le

/-- A vertex is not an inner point of the solid. -/
theorem view_ne_zero {ε : ℝ} (hV : V = Finset.univ.image x) (hP : ∀ f ∈ faces 4, TypeOfFaces.Pos ε x f)
    (h2 : ∃ t : ℝ, x 2 + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) : u ≠ 0 := by
  intro h
  obtain ⟨t, ht⟩ := h2
  have F2 := hP (0, 2, 6) (by decide)
  obtain ⟨m, hm⟩ : ∃ m, m = -ε • cross (x 2 - x 0) (x 6 - x 0) := ⟨_, rfl⟩
  have e : ∀ y, ⟪m, y⟫ - ⟪m, x 2⟫ = -(ε * det3 (x 2 - x 0) (x 6 - x 0) (y - x 0)) := fun y => by
    rw [hm, det3_expand, inner3, inner3]; simp [cross]; ring
  refine Minimality.WideAngle.not_extreme (m := m) ht (fun h0 => ?_) (by rw [h, inner_zero_right]) fun y hy => ?_
  · have h1 := e (x 1)
    have h3 : 0 < ε * det3 (x 2 - x 0) (x 6 - x 0) (x 1 - x 0) := F2 1 (by decide) (by decide) (by decide)
    rw [h0, inner_zero_left, inner_zero_left] at h1
    linarith
  · linarith [e y, weak_side hV F2 y hy]

set_option maxHeartbeats 1000000 in
/-- **The view in the plane of the face `0 1 6`, perpendicular to the edge `3 4`.** -/
theorem isLocallyRupert_of_face_view (H : ∀ f ∈ TypeOfFaces.capFaces, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0))
    (hu : u = cross (cross (x 0 - x 6) (x 1 - x 6)) (x 3 - x 4))
    (h2 : ∃ t : ℝ, x 2 + t • u ∈ interior (convexHull ℝ (Set.range x))) (h5 : ∃ t : ℝ, x 5 + t • u ∈ interior (convexHull ℝ (Set.range x))) :
    IsLocallyRupert (Finset.univ.image x) := by
  classical
  obtain ⟨ε, hε, hP⟩ := exists_sign H
  have hcol := not_collinear H
  obtain ⟨V, hV⟩ : ∃ V, V = Finset.univ.image x := ⟨_, rfl⟩
  have cV : (V : Set ℝ³) = Set.range x := by rw [hV]; simp
  rw [← hV] at hcol ⊢
  rw [← cV] at h2 h5
  have mem : ∀ i, x i ∈ V := fun i => by rw [hV]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have F1 := hP (0, 6, 1) (by decide)
  have F2 := hP (0, 2, 6) (by decide)
  have F3 := hP (1, 6, 2) (by decide)
  have F4 := hP (0, 1, 5) (by decide)
  obtain ⟨N, hN⟩ : ∃ N, N = cross (x 0 - x 6) (x 1 - x 6) := ⟨_, rfl⟩
  rw [← hN] at hu
  have hNu : ⟪N, u⟫ = 0 := by rw [hu]; simp only [inner3]; simp [cross]; ring
  have hXu : ⟪x 3, u⟫ = ⟪x 4, u⟫ := by
    have : ⟪x 3, u⟫ - ⟪x 4, u⟫ = 0 := by rw [hu]; simp only [inner3]; simp [cross]; ring
    linarith
  -- `N` points to the outer or to the inner side, depending on the orientation
  have hNz : ∀ i, i ≠ 0 → i ≠ 6 → i ≠ 1 → 0 < -ε * ⟪N, x i - x 6⟫ := fun i h0 h6 h1 => by
    have := F1 i h0 h6 h1
    have e : det4 (x 0) (x 6) (x 1) (x i) = -⟪N, x i - x 6⟫ := by rw [det4_eq, hN, ← det3_eq]; simp only [det3_expand, PiLp.sub_apply]; ring
    simp only at this
    rw [e] at this; linarith
  have N0 : N ≠ 0 := fun h => by have := hNz 3 (by decide) (by decide) (by decide); rw [h, inner_zero_left, mul_zero] at this; exact lt_irrefl _ this
  have NN := real_inner_self_pos.2 N0
  have i2 := inner_of_interior h2
  have i5 := inner_of_interior h5
  have u0 : u ≠ 0 := view_ne_zero hV hP h2
  -- the position on the line that is the image of the face
  obtain ⟨L, hL⟩ : ∃ L : ℝ³ → ℝ, ∀ p, L p = -ε * det3 p N u := ⟨_, fun _ => rfl⟩
  have onF : ∀ i, i = 0 ∨ i = 1 ∨ i = 6 → ⟪N, x i - x 6⟫ = 0 := by
    rintro i (rfl | rfl | rfl) <;> rw [hN] <;> simp only [inner3] <;> simp [cross] <;> ring
  have side : ∀ i j, (i = 0 ∨ i = 1 ∨ i = 6) → (j = 0 ∨ j = 1 ∨ j = 6) → ∀ k, k ≠ 0 → k ≠ 6 → k ≠ 1 → L (x i) < L (x j) →
      0 < det3 (x j - x i) (x k - x i) u := by
    intro i j hi hj k k0 k6 k1 h
    have pe : ⟪N, x j - x i⟫ = 0 := by
      have := onF i hi; have := onF j hj
      simp only [inner_sub_right] at *; linarith
    have e1 := congrArg (fun p => ⟪p, x k - x i⟫) (cross_of_perp hNu pe)
    simp only [real_inner_smul_left] at e1
    have e2 : ⟪cross u (x j - x i), x k - x i⟫ = det3 (x j - x i) (x k - x i) u := by rw [← det3_eq]; simp only [det3_expand, PiLp.sub_apply]; ring
    have e3 : ⟪N, cross u (x j - x i)⟫ = det3 (x j) N u - det3 (x i) N u := by simp only [det3_expand, inner3]; simp [cross]; ring
    have e4 : ⟪N, x k - x i⟫ = ⟪N, x k - x 6⟫ := by
      have := onF i hi
      simp only [inner_sub_right] at *; linarith
    rw [e2, e3, e4] at e1
    rw [hL, hL] at h
    have e5 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    refine (pos_iff_pos_of_mul_pos ?_).1 NN
    rw [e1]
    have := mul_pos (sub_pos.2 h) (hNz k k0 k6 k1)
    calc 0 < _ := this
      _ = (ε * ε) * ((det3 (x j) N u - det3 (x i) N u) * ⟪N, x k - x 6⟫) := by ring
      _ = _ := by rw [e5, one_mul]
  have ne : ∀ i j, (i = 0 ∨ i = 1 ∨ i = 6) → (j = 0 ∨ j = 1 ∨ j = 6) → cross (x j - x i) u ≠ 0 → L (x i) ≠ L (x j) := by
    intro i j hi hj hc h
    have pe : ⟪N, x j - x i⟫ = 0 := by
      have := onF i hi; have := onF j hj
      simp only [inner_sub_right] at *; linarith
    have e1 := cross_of_perp pe hNu
    have e3 : ⟪N, cross (x j - x i) u⟫ = -(det3 (x j) N u - det3 (x i) N u) := by simp only [det3_expand, inner3]; simp [cross]; ring
    rw [hL, hL] at h
    have : det3 (x j) N u - det3 (x i) N u = 0 := by rcases hε with rfl | rfl <;> linarith
    rw [e3, this, neg_zero, zero_smul] at e1
    exact hc ((smul_eq_zero.1 e1).resolve_left NN.ne')
  have cyc : ∀ a b c d : ℝ³, det3 (b - a) (c - a) (d - a) = det3 (c - b) (a - b) (d - b) := fun a b c d => by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have n60 : L (x 6) ≠ L (x 0) := ne 6 0 (by simp) (by simp) (side_not_parallel (ε := ε) (k := x 2) (z₀ := x 1) i2 u0
    (fun z hz => by rw [cyc]; exact weak_side hV F2 z hz)
    (by have := F2 1 (by decide) (by decide) (by decide); rw [det4_eq, cyc, cyc] at this; exact this))
  have n16 : L (x 1) ≠ L (x 6) := ne 1 6 (by simp) (by simp) (side_not_parallel (ε := ε) (k := x 2) (z₀ := x 0) i2 u0 (weak_side hV F3)
    (F3 0 (by decide) (by decide) (by decide)))
  have n01 : L (x 0) ≠ L (x 1) := ne 0 1 (by simp) (by simp) (side_not_parallel (ε := ε) (k := x 5) (z₀ := x 2) i5 u0 (weak_side hV F4)
    (F4 2 (by decide) (by decide) (by decide)))
  -- the theorem for the three vertices in order
  have main : ∀ i j k : Fin 7, (i = 0 ∧ j = 1 ∧ k = 6 ∨ i = 0 ∧ j = 6 ∧ k = 1 ∨ i = 1 ∧ j = 0 ∧ k = 6 ∨ i = 1 ∧ j = 6 ∧ k = 0 ∨
      i = 6 ∧ j = 0 ∧ k = 1 ∨ i = 6 ∧ j = 1 ∧ k = 0) → L (x i) < L (x j) → L (x j) < L (x k) → HasInwardMotion V := by
    intro i j k hijk l1 l2
    have fi : i = 0 ∨ i = 1 ∨ i = 6 := by omega
    have fj : j = 0 ∨ j = 1 ∨ j = 6 := by omega
    have fk : k = 0 ∨ k = 1 ∨ k = 6 := by omega
    have a2 : ∀ p, 0 < det3 (x k - x j) (x p - x j) u → 0 < det3 (x p - x k) (x j - x k) u := fun p h => by
      have : det3 (x p - x k) (x j - x k) u = det3 (x k - x j) (x p - x j) u := by simp only [det3_expand, PiLp.sub_apply]; ring
      rwa [this]
    have a3 : ∀ p, 0 < det3 (x j - x i) (x p - x i) u → 0 < det3 (x i - x p) (x j - x p) u := fun p h => by
      have : det3 (x i - x p) (x j - x p) u = det3 (x j - x i) (x p - x i) u := by simp only [det3_expand, PiLp.sub_apply]; ring
      rwa [this]
    refine hasInwardMotion_of_ordered (q := x i) (e := x k) (g := x j) (X := x 3) (Y := x 4) (N := N) hcol (mem i) (mem k) (mem j) (mem 3) (mem 4) ?_ ?_
      (side i k fi fk 3 (by decide) (by decide) (by decide) (l1.trans l2)) (side i k fi fk 4 (by decide) (by decide) (by decide) (l1.trans l2))
      (a2 3 (side j k fj fk 3 (by decide) (by decide) (by decide) l2)) (a3 3 (side i j fi fj 3 (by decide) (by decide) (by decide) l1))
      (a2 4 (side j k fj fk 4 (by decide) (by decide) (by decide) l2)) (a3 4 (side i j fi fj 4 (by decide) (by decide) (by decide) l1))
      ?_ hNu (by rw [← hu]; exact u0) hXu
    · intro z hz
      rw [hV] at hz
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hz
      have hp : p = 2 ∨ p = 5 ∨ p = 3 ∨ p = 4 ∨ p = i ∨ p = j ∨ p = k := by omega
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [i2, i5]
    · intro z hz h1 h2 h3
      rw [hV] at hz
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hz
      have p1 : p ≠ i := fun h => h1 (by rw [h])
      have p2 : p ≠ k := fun h => h2 (by rw [h])
      have p3 : p ≠ j := fun h => h3 (by rw [h])
      exact side i k fi fk p (by omega) (by omega) (by omega) (l1.trans l2)
    · rw [hN]
      rcases hijk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · right; ext l; fin_cases l <;> simp [cross] <;> ring
      · left; ext l; fin_cases l <;> simp [cross] <;> ring
      · left; ext l; fin_cases l <;> simp [cross] <;> ring
      · right; ext l; fin_cases l <;> simp [cross] <;> ring
      · right; ext l; fin_cases l <;> simp [cross] <;> ring
      · left; ext l; fin_cases l <;> simp [cross]
  refine HasInwardMotion.isLocallyRupert ?_
  rcases n60.lt_or_gt with h1 | h1 <;> rcases n16.lt_or_gt with h2 | h2 <;> rcases n01.lt_or_gt with h3 | h3
  · linarith
  · exact main 1 6 0 (by simp) h2 h1
  · exact main 6 0 1 (by simp) h1 h3
  · exact main 6 1 0 (by simp) h2 h3
  · exact main 0 1 6 (by simp) h3 h2
  · exact main 1 0 6 (by simp) h3 h1
  · exact main 0 6 1 (by simp) h1 h2
  · linarith

/-! ## Two edge views -/

/-- **The view along an edge `p₃ p₁`.** Tilt it such that `p₁` is inside the shadow. Around the corner `p₃` the other vertices are in the order `p₂`, `p₆`, `p₀`, `p₅` (`σ` is the
orientation), and `p₂`, `p₆`, `p₀` are higher and higher. The last vertex `p₄` is inside, or it is on the side of `p₅` and higher than `p₀` or `p₅`. If the solid has no inward
motion, then `p₅` is at most as high as `p₃`. -/
theorem le_of_edgeView {p₀ p₁ p₂ p₃ p₄ p₅ p₆ : ℝ³} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hu : u = p₁ - p₃)
    (hcol : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0)
    (m₀ : p₀ ∈ V) (m₁ : p₁ ∈ V) (m₂ : p₂ ∈ V) (m₃ : p₃ ∈ V) (m₄ : p₄ ∈ V) (m₅ : p₅ ∈ V) (m₆ : p₆ ∈ V)
    (hV : ∀ z ∈ V, z = p₀ ∨ z = p₁ ∨ z = p₂ ∨ z = p₃ ∨ z = p₄ ∨ z = p₅ ∨ z = p₆)
    (h20 : 0 < σ * det3 (p₂ - p₃) (p₀ - p₃) u) (h24 : 0 < σ * det3 (p₂ - p₃) (p₄ - p₃) u)
    (h25 : 0 < σ * det3 (p₂ - p₃) (p₅ - p₃) u) (h26 : 0 < σ * det3 (p₂ - p₃) (p₆ - p₃) u)
    (h05 : 0 < σ * det3 (p₀ - p₃) (p₅ - p₃) u) (h45 : 0 < σ * det3 (p₄ - p₃) (p₅ - p₃) u)
    (h65 : 0 < σ * det3 (p₆ - p₃) (p₅ - p₃) u) (h60 : 0 < σ * det3 (p₆ - p₃) (p₀ - p₃) u)
    (l26 : ⟪p₂, u⟫ < ⟪p₆, u⟫) (l60 : ⟪p₆, u⟫ < ⟪p₀, u⟫)
    (h4 : Inner V u p₄ ∨ 0 < σ * det3 (p₀ - p₃) (p₄ - p₃) u ∧ (⟪p₀, u⟫ < ⟪p₄, u⟫ ∨ ⟪p₅, u⟫ < ⟪p₄, u⟫))
    (hN : ¬ HasInwardMotion V) : ⟪p₅, u⟫ ≤ ⟪p₃, u⟫ := by
  by_contra hcon
  push Not at hcon
  have hp1 : p₁ = p₃ + u := by rw [hu]; abel
  obtain ⟨v, hv⟩ : ∃ v, v = -((p₂ - p₃) + (p₅ - p₃)) := ⟨_, rfl⟩
  have d0 : det3 (p₂ - p₃) (p₅ - p₃) u ≠ 0 := fun h => by rw [h, mul_zero] at h25; exact lt_irrefl _ h25
  have huv : cross v u ≠ 0 := fun h => d0 (by
    have : det3 (p₂ - p₃) (p₅ - p₃) u = -det3 v (p₅ - p₃) u := by
      rw [hv]; simp only [det3_expand, PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply]; ring
    rw [this, cross_symm' h, neg_zero])
  obtain ⟨w, hgen, hdep, hd, hh, hI⟩ := exists_tilt hcol huv
  have hd' : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, (0 < σ * det3 (y - x) (z - x) u ∨ det3 (y - x) (z - x) u = 0 ∧ 0 < σ * det3 (y - x) (z - x) v) →
      0 < σ * det3 (y - x) (z - x) w := by
    intro x hx y hy z hz h
    rcases hσ with rfl | rfl
    · simp only [one_mul] at *; exact hd x hx y hy z hz h
    · have := hd x hx z hz y hy (by
        rw [det3_swap (z - x), det3_swap (z - x)]
        rcases h with h | ⟨h, h'⟩
        · left; linarith
        · right; exact ⟨by linarith, by linarith⟩)
      rw [det3_swap] at this; linarith
  have w20 := hd' p₃ m₃ p₂ m₂ p₀ m₀ (Or.inl h20)
  have w24 := hd' p₃ m₃ p₂ m₂ p₄ m₄ (Or.inl h24)
  have w25 := hd' p₃ m₃ p₂ m₂ p₅ m₅ (Or.inl h25)
  have w26 := hd' p₃ m₃ p₂ m₂ p₆ m₆ (Or.inl h26)
  have w05 := hd' p₃ m₃ p₀ m₀ p₅ m₅ (Or.inl h05)
  have w45 := hd' p₃ m₃ p₄ m₄ p₅ m₅ (Or.inl h45)
  have w65 := hd' p₃ m₃ p₆ m₆ p₅ m₅ (Or.inl h65)
  have w60 := hd' p₃ m₃ p₆ m₆ p₀ m₀ (Or.inl h60)
  have b1 : 0 < σ * det3 (p₂ - p₃) (p₁ - p₃) w := hd' p₃ m₃ p₂ m₂ p₁ m₁ (Or.inr ⟨by
    rw [hp1]; simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply]; ring, by
    have : det3 (p₂ - p₃) (p₁ - p₃) v = det3 (p₂ - p₃) (p₅ - p₃) u := by
      rw [hp1, hv]; simp only [det3_expand, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply]; ring
    rwa [this]⟩)
  have b2 : 0 < σ * det3 (p₃ - p₅) (p₁ - p₅) w := hd' p₅ m₅ p₃ m₃ p₁ m₁ (Or.inr ⟨by
    rw [hp1]; simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply]; ring, by
    have : det3 (p₃ - p₅) (p₁ - p₅) v = det3 (p₂ - p₃) (p₅ - p₃) u := by
      rw [hp1, hv]; simp only [det3_expand, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply]; ring
    rwa [this]⟩)
  have b3 : 0 < σ * det3 (p₅ - p₂) (p₁ - p₂) w := hd' p₂ m₂ p₅ m₅ p₁ m₁ (Or.inl (by
    have : det3 (p₅ - p₂) (p₁ - p₂) u = det3 (p₂ - p₃) (p₅ - p₃) u := by
      rw [hp1]; simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply]; ring
    rwa [this]))
  have rev : ∀ a b c : ℝ³, det3 (a - b) (c - b) w = -det3 (b - a) (c - a) w := fun a b c => by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have n1 : ¬ OnRim V w p₁ := by
    rcases hσ with rfl | rfl
    · simp only [one_mul] at b1 b2 b3
      exact not_inside m₃ m₂ m₅ b1 b3 b2
    · refine not_inside m₃ m₅ m₂ ?_ ?_ ?_
      · rw [rev]; linarith
      · rw [rev]; linarith
      · rw [rev]; linarith
  -- the corner
  have h13 : p₁ ≠ p₃ := fun h => by rw [h, sub_self] at b1; simp [det3_expand] at b1
  have h23 : p₂ ≠ p₃ := fun h => by rw [h, sub_self] at b1; simp [det3_expand] at b1
  have pos : ∀ z ∈ V, z ≠ p₃ → 0 < σ * det3 (p₂ - p₅) (z - p₃) w := fun z hz h => by
    have e : det3 (p₂ - p₅) (z - p₃) w = det3 (p₂ - p₃) (z - p₃) w + det3 (z - p₃) (p₅ - p₃) w := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    have z0 : ∀ a : ℝ³, det3 a a w = 0 := fun a => by simp only [det3_expand]; ring
    have b4 : 0 < σ * det3 (p₁ - p₃) (p₅ - p₃) w := by
      have : det3 (p₁ - p₃) (p₅ - p₃) w = det3 (p₃ - p₅) (p₁ - p₅) w := by simp only [det3_expand, PiLp.sub_apply]; ring
      rwa [this]
    rw [e, mul_add]
    rcases hV z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · rw [z0]; linarith
    · exact absurd rfl h
    · linarith
    · rw [z0]; linarith
    · linarith
  have hrim : OnRim V w p₃ := onRim_of_side (d := σ • (p₂ - p₅)) hgen m₃ ⟨p₁, Finset.mem_erase.2 ⟨h13, m₁⟩⟩ fun z hz h => by
    have e : det3 (σ • (p₂ - p₅)) (z - p₃) w = σ * det3 (p₂ - p₅) (z - p₃) w := by
      simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]; exact pos z hz h
  have w0 : w ≠ 0 := fun h => hdep p₁ m₁ p₃ m₃ h13 (by simp [h])
  -- the three vertices around the corner, in the order given by the orientation
  obtain ⟨x, y, z, Rx, Ry, Rz, a1, a2, a3, a4, a5, a6, o1, o2, hk⟩ : ∃ x y z, OnRim V w x ∧ OnRim V w y ∧ OnRim V w z ∧ x ≠ p₃ ∧ y ≠ p₃ ∧ z ≠ p₃ ∧
      x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ 0 < σ * det3 (x - p₃) (y - p₃) w ∧ 0 < σ * det3 (y - p₃) (z - p₃) w ∧
      ((⟪x, w⟫ < ⟪y, w⟫ ∧ ⟪x, w⟫ < ⟪p₃, w⟫ ∧ ⟪z, w⟫ < ⟪y, w⟫ ∧ ⟪z, w⟫ < ⟪p₃, w⟫) ∨
        (⟪y, w⟫ < ⟪x, w⟫ ∧ ⟪p₃, w⟫ < ⟪x, w⟫ ∧ ⟪y, w⟫ < ⟪z, w⟫ ∧ ⟪p₃, w⟫ < ⟪z, w⟫)) := by
    obtain ⟨x, y, z, Rx, Ry, Rz, a1, a2, a3, a4, a5, a6, o1, o2, -, -, hk⟩ := fan_of_generic w0 hgen hdep hrim
      ⟨p₁, m₁, h13, fun y hy h => n1 (h ▸ hy.exists_next hgen)⟩ hN
    rcases hσ with rfl | rfl
    · exact ⟨x, y, z, Rx, Ry, Rz, a1, a2, a3, a4, a5, a6, by linarith, by linarith, hk⟩
    · rw [det3_swap] at o1 o2
      exact ⟨z, y, x, Rz, Ry, Rx, a3, a2, a1, a5.symm, a4.symm, a6.symm, by linarith, by linarith,
        hk.imp (fun ⟨g1, g2, g3, g4⟩ => ⟨g3, g4, g1, g2⟩) fun ⟨g1, g2, g3, g4⟩ => ⟨g3, g4, g1, g2⟩⟩
  have l26' := hh p₂ m₂ p₆ m₆ (Or.inl l26)
  have l60' := hh p₆ m₆ p₀ m₀ (Or.inl l60)
  have l35' := hh p₃ m₃ p₅ m₅ (Or.inl hcon)
  have anti : ∀ {a b : ℝ³}, 0 < σ * det3 (a - p₃) (b - p₃) w → 0 < σ * det3 (b - p₃) (a - p₃) w → False := fun h1 h2 => by
    rw [det3_swap] at h2; linarith
  have cls : ∀ {p}, OnRim V w p → p ≠ p₃ → p = p₂ ∨ p = p₆ ∨ p = p₀ ∨ p = p₄ ∨ p = p₅ := fun {p} hp hp3 => by
    have pV : p ∈ V := by obtain ⟨_, h⟩ := hp; exact h.1
    rcases hV p pV with h | h | h | h | h | h | h
    · simp [h]
    · exact absurd (h ▸ hp) n1
    · simp [h]
    · exact absurd h hp3
    · simp [h]
    · simp [h]
    · simp [h]
  -- `z` is not `p₅` if `y` is high, and so on
  rcases h4 with h4 | ⟨h04, h4⟩
  · have n4 := hI p₄ m₄ h4
    have cls' : ∀ {p}, OnRim V w p → p ≠ p₃ → p = p₂ ∨ p = p₆ ∨ p = p₀ ∨ p = p₅ := fun {p} hp hp3 => by
      rcases cls hp hp3 with h | h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · exact absurd (h ▸ hp) n4
      · simp [h]
    clear cls hV hcol hgen hdep hd hh hd' hI pos hrim
    rcases cls' Rx a1 with rfl | rfl | rfl | rfl <;> rcases cls' Ry a2 with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl a4
      | exact (anti o1 (by assumption)).elim
      | (rcases cls' Rz a3 with rfl | rfl | rfl | rfl <;>
          first
          | exact absurd rfl a5
          | exact absurd rfl a6
          | exact anti o2 (by assumption)
          | (rcases hk with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ <;> linarith only [g1, g2, g3, g4, l26', l60', l35']))
  · have w04 := hd' p₃ m₃ p₀ m₀ p₄ m₄ (Or.inl h04)
    have w64 : 0 < σ * det3 (p₆ - p₃) (p₄ - p₃) w := by
      have e : (σ * det3 (p₂ - p₃) (p₀ - p₃) w) * (σ * det3 (p₆ - p₃) (p₄ - p₃) w) =
          (σ * det3 (p₂ - p₃) (p₆ - p₃) w) * (σ * det3 (p₀ - p₃) (p₄ - p₃) w) + (σ * det3 (p₂ - p₃) (p₄ - p₃) w) * (σ * det3 (p₆ - p₃) (p₀ - p₃) w) := by
        simp only [det3_expand]; ring
      exact pos_of_mul_pos_right (e ▸ add_pos (mul_pos w26 w04) (mul_pos w24 w60)) w20.le
    have l4 : ⟪p₀, w⟫ < ⟪p₄, w⟫ ∨ ⟪p₅, w⟫ < ⟪p₄, w⟫ := h4.imp (fun h => hh p₀ m₀ p₄ m₄ (Or.inl h)) fun h => hh p₅ m₅ p₄ m₄ (Or.inl h)
    clear hV hcol hgen hdep hd hh hd' hI pos hrim h4
    rcases cls Rx a1 with rfl | rfl | rfl | rfl | rfl <;> rcases cls Ry a2 with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl a4
      | exact (anti o1 (by assumption)).elim
      | (rcases cls Rz a3 with rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact absurd rfl a5
          | exact absurd rfl a6
          | exact anti o2 (by assumption)
          | (rcases hk with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ <;> rcases l4 with l4 | l4 <;> linarith only [g1, g2, g3, g4, l26', l60', l35', l4]))

/-- Two points on the same side of a plane through three vertices, as a product of determinants. -/
theorem same_side {a b c p q : ℝ³} (φ : ℝ³ →ᵃ[ℝ] ℝ) (ha : φ a = 0) (hb : φ b = 0) (hc : φ c = 0) (hp : 0 < φ p) (hq : 0 < φ q)
    (h : cross (b - a) (c - a) ≠ 0) : 0 < det4 a b c p * det4 a b c q := by
  obtain ⟨κ, M, hM, e⟩ := TypeOfFaces.exists_factor φ ha hb hc h
  have h1 := mul_pos (mul_pos hp hM) (mul_pos hq hM)
  rw [e, e] at h1
  have h2 : 0 < (det4 a b c p * det4 a b c q) * (κ * κ) := by linarith
  exact (pos_iff_pos_of_mul_pos h2).2 (mul_self_pos.2 fun h0 => by rw [h0] at h2; simp at h2)

/-- **The two edges `1 3` and `1 5`.** -/
theorem isLocallyRupert_of_two_edges (H : ∀ f ∈ TypeOfFaces.capFaces, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0))
    (hA : ⟪x 3 - x 1, x 0 - x 6⟫ < 0) (hB : 0 < ⟪x 3 - x 1, x 2 - x 6⟫) (hC : ⟪x 5 - x 1, x 2 - x 6⟫ < 0) (hD : 0 < ⟪x 5 - x 1, x 0 - x 6⟫)
    (h3 : (∃ t : ℝ, x 4 + t • (x 1 - x 3) ∈ interior (convexHull ℝ (Set.range x))) ∨
      (∃ φ : ℝ³ →ᵃ[ℝ] ℝ, φ (x 0) = 0 ∧ φ (x 1) = 0 ∧ φ (x 3) = 0 ∧ 0 < φ (x 4) ∧ 0 < φ (x 5)) ∧
        min ⟪x 0, x 1 - x 3⟫ ⟪x 5, x 1 - x 3⟫ < ⟪x 4, x 1 - x 3⟫)
    (h5 : (∃ t : ℝ, x 4 + t • (x 1 - x 5) ∈ interior (convexHull ℝ (Set.range x))) ∨
      (∃ φ : ℝ³ →ᵃ[ℝ] ℝ, φ (x 2) = 0 ∧ φ (x 1) = 0 ∧ φ (x 5) = 0 ∧ 0 < φ (x 4) ∧ 0 < φ (x 3)) ∧
        min ⟪x 2, x 1 - x 5⟫ ⟪x 3, x 1 - x 5⟫ < ⟪x 4, x 1 - x 5⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  classical
  obtain ⟨ε, hε, hP⟩ := exists_sign H
  have hcol := not_collinear H
  have inj := TypeOfFaces.injective_of_faces H
  obtain ⟨V, hV⟩ : ∃ V, V = Finset.univ.image x := ⟨_, rfl⟩
  have cV : (V : Set ℝ³) = Set.range x := by rw [hV]; simp
  rw [← hV] at hcol ⊢
  rw [← cV] at h3 h5
  have mem : ∀ i, x i ∈ V := fun i => by rw [hV]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have F1 := hP (0, 6, 1) (by decide)
  have F2 := hP (1, 6, 2) (by decide)
  have F3 := hP (1, 2, 3) (by decide)
  have F4 := hP (1, 3, 5) (by decide)
  have F5 := hP (0, 1, 5) (by decide)
  refine HasInwardMotion.isLocallyRupert ?_
  by_contra hN
  have ee : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have all : ∀ z ∈ V, ∃ i, z = x i := fun z hz => by
    rw [hV] at hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨i, rfl⟩
  have nc : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k → cross (x j - x i) (x k - x i) ≠ 0 := fun i j k h1 h2 h3 =>
    hcol _ (mem i) _ (mem j) _ (mem k) (inj.ne h1) (inj.ne h2) (inj.ne h3)
  -- the signs around the vertices `3` and `5`
  have s1 : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 3 → 0 < ε * det3 (x 2 - x 3) (x i - x 3) (x 1 - x 3) := fun i a b c => by
    have := F3 i a b c
    have e : det4 (x 1) (x 2) (x 3) (x i) = det3 (x 2 - x 3) (x i - x 3) (x 1 - x 3) := by
      rw [det4_eq]; simp only [det3_expand, PiLp.sub_apply]; ring
    rwa [← e]
  have s2 : ∀ i, i ≠ 1 → i ≠ 3 → i ≠ 5 → 0 < ε * det3 (x i - x 3) (x 5 - x 3) (x 1 - x 3) := fun i a b c => by
    have := F4 i a b c
    have e : det4 (x 1) (x 3) (x 5) (x i) = det3 (x i - x 3) (x 5 - x 3) (x 1 - x 3) := by
      rw [det4_eq]; simp only [det3_expand, PiLp.sub_apply]; ring
    rwa [← e]
  have s3 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 5 → 0 < -ε * det3 (x 0 - x 5) (x i - x 5) (x 1 - x 5) := fun i a b c => by
    have := F5 i a b c
    have e : det4 (x 0) (x 1) (x 5) (x i) = -det3 (x 0 - x 5) (x i - x 5) (x 1 - x 5) := by
      rw [det4_eq]; simp only [det3_expand, PiLp.sub_apply]; ring
    simp only at this
    rw [e] at this; linarith
  have s4 : ∀ i, i ≠ 1 → i ≠ 3 → i ≠ 5 → 0 < -ε * det3 (x i - x 5) (x 3 - x 5) (x 1 - x 5) := fun i a b c => by
    have := F4 i a b c
    have e : det4 (x 1) (x 3) (x 5) (x i) = -det3 (x i - x 5) (x 3 - x 5) (x 1 - x 5) := by
      rw [det4_eq]; simp only [det3_expand, PiLp.sub_apply]; ring
    simp only at this
    rw [e] at this; linarith
  have s5 : 0 < ε * det3 (x 6 - x 3) (x 0 - x 3) (x 1 - x 3) := by
    have := F1 3 (by decide) (by decide) (by decide)
    have e : det4 (x 0) (x 6) (x 1) (x 3) = det3 (x 6 - x 3) (x 0 - x 3) (x 1 - x 3) := by
      rw [det4_eq]; simp only [det3_expand, PiLp.sub_apply]; ring
    rwa [← e]
  have s6 : 0 < -ε * det3 (x 6 - x 5) (x 2 - x 5) (x 1 - x 5) := by
    have := F2 5 (by decide) (by decide) (by decide)
    have e : det4 (x 1) (x 6) (x 2) (x 5) = -det3 (x 6 - x 5) (x 2 - x 5) (x 1 - x 5) := by
      rw [det4_eq]; simp only [det3_expand, PiLp.sub_apply]; ring
    simp only at this
    rw [e] at this; linarith
  have r1 : ⟪x 5, x 1 - x 3⟫ ≤ ⟪x 3, x 1 - x 3⟫ := by
    refine le_of_edgeView (V := V) (p₀ := x 0) (p₁ := x 1) (p₂ := x 2) (p₄ := x 4) (p₆ := x 6) hε rfl hcol (mem 0) (mem 1) (mem 2) (mem 3) (mem 4) (mem 5) (mem 6)
      (fun z hz => ?_) (s1 0 (by decide) (by decide) (by decide)) (s1 4 (by decide) (by decide) (by decide)) (s1 5 (by decide) (by decide) (by decide))
      (s1 6 (by decide) (by decide) (by decide)) (s2 0 (by decide) (by decide) (by decide)) (s2 4 (by decide) (by decide) (by decide))
      (s2 6 (by decide) (by decide) (by decide)) s5 ?_ ?_ ?_ hN
    · obtain ⟨i, rfl⟩ := all z hz
      fin_cases i <;> simp
    · simp only [inner_sub_left, inner_sub_right, real_inner_comm] at *; linarith
    · simp only [inner_sub_left, inner_sub_right, real_inner_comm] at *; linarith
    · rcases h3 with h | ⟨⟨φ, f0, f1, f3, f4, f5⟩, h⟩
      · exact Or.inl (inner_of_interior h)
      · refine Or.inr ⟨?_, min_lt_iff.1 h⟩
        have g := same_side φ f0 f1 f3 f4 f5 (nc 0 1 3 (by decide) (by decide) (by decide))
        have e : ∀ i, det4 (x 0) (x 1) (x 3) (x i) = det3 (x 0 - x 3) (x i - x 3) (x 1 - x 3) * -1 := fun i => by
          rw [det4_eq]; simp only [det3_expand, PiLp.sub_apply]; ring
        rw [e, e] at g
        refine (pos_iff_pos_of_mul_pos (?_ : 0 < _ * (ε * det3 (x 0 - x 3) (x 5 - x 3) (x 1 - x 3)))).2 (s2 0 (by decide) (by decide) (by decide))
        calc 0 < _ := g
          _ = (ε * ε) * (det3 (x 0 - x 3) (x 4 - x 3) (x 1 - x 3) * det3 (x 0 - x 3) (x 5 - x 3) (x 1 - x 3)) := by rw [ee]; ring
          _ = _ := by ring
  have r2 : ⟪x 3, x 1 - x 5⟫ ≤ ⟪x 5, x 1 - x 5⟫ := by
    refine le_of_edgeView (V := V) (σ := -ε) (p₀ := x 2) (p₁ := x 1) (p₂ := x 0) (p₄ := x 4) (p₆ := x 6) (by rcases hε with rfl | rfl <;> simp) rfl hcol
      (mem 2) (mem 1) (mem 0) (mem 5) (mem 4) (mem 3) (mem 6)
      (fun z hz => ?_) (s3 2 (by decide) (by decide) (by decide)) (s3 4 (by decide) (by decide) (by decide)) (s3 3 (by decide) (by decide) (by decide))
      (s3 6 (by decide) (by decide) (by decide)) (s4 2 (by decide) (by decide) (by decide)) (s4 4 (by decide) (by decide) (by decide))
      (s4 6 (by decide) (by decide) (by decide)) s6 ?_ ?_ ?_ hN
    · obtain ⟨i, rfl⟩ := all z hz
      fin_cases i <;> simp
    · simp only [inner_sub_left, inner_sub_right, real_inner_comm] at *; linarith
    · simp only [inner_sub_left, inner_sub_right, real_inner_comm] at *; linarith
    · rcases h5 with h | ⟨⟨φ, f0, f1, f3, f4, f5⟩, h⟩
      · exact Or.inl (inner_of_interior h)
      · refine Or.inr ⟨?_, min_lt_iff.1 h⟩
        have g := same_side φ f0 f1 f3 f4 f5 (nc 2 1 5 (by decide) (by decide) (by decide))
        have e : ∀ i, det4 (x 2) (x 1) (x 5) (x i) = det3 (x 2 - x 5) (x i - x 5) (x 1 - x 5) * -1 := fun i => by
          rw [det4_eq]; simp only [det3_expand, PiLp.sub_apply]; ring
        rw [e, e] at g
        refine (pos_iff_pos_of_mul_pos (?_ : 0 < _ * (-ε * det3 (x 2 - x 5) (x 3 - x 5) (x 1 - x 5)))).2 (s4 2 (by decide) (by decide) (by decide))
        calc 0 < _ := g
          _ = (ε * ε) * (det3 (x 2 - x 5) (x 4 - x 5) (x 1 - x 5) * det3 (x 2 - x 5) (x 3 - x 5) (x 1 - x 5)) := by rw [ee]; ring
          _ = _ := by ring
  have h35 : x 3 - x 5 ≠ 0 := sub_ne_zero.2 (inj.ne (by decide))
  have p := real_inner_self_pos.2 h35
  have e : ⟪x 3 - x 5, x 3 - x 5⟫ = (⟪x 5, x 1 - x 3⟫ - ⟪x 3, x 1 - x 3⟫) + (⟪x 3, x 1 - x 5⟫ - ⟪x 5, x 1 - x 5⟫) := by
    simp only [inner3, PiLp.sub_apply]; ring
  linarith

/-! ## Examples in integers -/

/-- `MinimalityExtra.cross` and `Minimality.cross` are the same. -/
theorem cross_eq (a b : ℝ³) : MinimalityExtra.cross a b = cross a b := by
  ext i; fin_cases i <;> simp [MinimalityExtra.cross, cross]

set_option maxRecDepth 100000 in
theorem faces_of_int {p : Fin 7 → Fin 3 → ℤ}
    (h : ∀ f ∈ faces 4, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 → 0 < det4Z (p f.1) (p f.2.1) (p f.2.2) (p l)) :
    ∀ f ∈ TypeOfFaces.capFaces, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (ofInt p i) = 0) ∧ (i ∉ f → φ (ofInt p i) < 0) := by
  intro f hf
  have hx : OrientedFaces 4 (ofInt p) := fun f hf l h1 h2 h3 => by rw [det4_ofInt]; exact_mod_cast h f hf l h1 h2 h3
  obtain ⟨g, hg, rfl⟩ := (by decide : ∀ f ∈ TypeOfFaces.capFaces, ∃ g ∈ faces 4, ({g.1, g.2.1, g.2.2} : Finset (Fin 7)) = f) f hf
  obtain ⟨φ, hφ⟩ := hx.exists_affine hg
  exact ⟨φ, fun i => by simpa only [Finset.mem_insert, Finset.mem_singleton] using hφ i⟩

/-- A point with positive weights at four vertices is an inner point. -/
theorem interior_of_weights {i j k l : Fin 7} {p : ℝ³} (a b c d : ℝ) (h : det4 (x i) (x j) (x k) (x l) ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : a + b + c + d = 1) (e : p = a • x i + b • x j + c • x k + d • x l) :
    p ∈ interior (convexHull ℝ (Set.range x)) := by
  refine interior_mono (convexHull_mono ?_) ((SameShadow.mem_interior_tetra (affineIndependent_of_det3 h) p).2 ⟨a, b, c, d, ha, hb, hc, hd, hs, e⟩)
  rintro y (rfl | rfl | rfl | rfl) <;> exact Set.mem_range_self _

/-- An example for `isLocallyRupert_of_face_view`. The view is `(17, -4, -8)`. -/
def sampleFace : Fin 7 → Fin 3 → ℤ := ![![-4, 2, 1], ![1, -2, 1], ![1, 0, -2], ![-1, -2, -1], ![-1, 0, -2], ![-3, 0, 0], ![0, 0, 0]]

example : IsLocallyRupert (Finset.univ.image (ofInt sampleFace)) := by
  refine isLocallyRupert_of_face_view (u := !₂[17, -4, -8]) (faces_of_int (by decide +kernel)) ?_ ⟨-1 / 5, ?_⟩ ⟨1 / 6, ?_⟩
  · ext i; fin_cases i <;> simp [ofInt, sampleFace, cross] <;> norm_num
  · refine interior_of_weights (i := 0) (j := 1) (k := 3) (l := 4) (17 / 35) (1 / 35) (2 / 35) (3 / 7) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_
    · rw [det4_ofInt]; exact_mod_cast (by decide +kernel : det4Z (sampleFace 0) (sampleFace 1) (sampleFace 3) (sampleFace 4) ≠ 0)
    · ext i; fin_cases i <;> simp [ofInt, sampleFace] <;> norm_num
  · refine interior_of_weights (i := 0) (j := 1) (k := 2) (l := 3) (5 / 66) (1 / 66) (17 / 33) (13 / 33) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_
    · rw [det4_ofInt]; exact_mod_cast (by decide +kernel : det4Z (sampleFace 0) (sampleFace 1) (sampleFace 2) (sampleFace 3) ≠ 0)
    · ext i; fin_cases i <;> simp [ofInt, sampleFace] <;> norm_num

/-- An example for `isLocallyRupert_of_two_edges`. The vertex `4` is on the outline in the first view, and strictly inside the shadow in the second view. -/
def sampleEdges : Fin 7 → Fin 3 → ℤ := ![![-3, 1, 0], ![2, -5, 1], ![3, -1, -8], ![2, -7, 0], ![-5, -2, -2], ![-4, -4, 0], ![0, 0, 0]]

example : IsLocallyRupert (Finset.univ.image (ofInt sampleEdges)) := by
  refine isLocallyRupert_of_two_edges (faces_of_int (by decide +kernel)) ?_ ?_ ?_ ?_ (Or.inr ⟨⟨(innerSL ℝ (!₂[-8, -5, 10] : ℝ³)).toLinearMap.toAffineMap +
      AffineMap.const ℝ ℝ³ (-19), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩) (Or.inl ⟨1, ?_⟩)
  · simp [inner3, ofInt, sampleEdges]; norm_num
  · simp [inner3, ofInt, sampleEdges]; norm_num
  · simp [inner3, ofInt, sampleEdges]; norm_num
  · simp [inner3, ofInt, sampleEdges]; norm_num
  · simp [inner3, ofInt, sampleEdges]; norm_num
  · simp [inner3, ofInt, sampleEdges]; norm_num
  · simp [inner3, ofInt, sampleEdges]; norm_num
  · simp [inner3, ofInt, sampleEdges]; norm_num
  · simp [inner3, ofInt, sampleEdges]; norm_num
  · simp [inner3, ofInt, sampleEdges]; norm_num
  · refine interior_of_weights (i := 0) (j := 1) (k := 2) (l := 3) (14 / 59) (29 / 59) (11 / 59) (5 / 59) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_
    · rw [det4_ofInt]; exact_mod_cast (by decide +kernel : det4Z (sampleEdges 0) (sampleEdges 1) (sampleEdges 2) (sampleEdges 3) ≠ 0)
    · ext i; fin_cases i <;> simp [ofInt, sampleEdges] <;> norm_num

end Minimality.TipFaceView
