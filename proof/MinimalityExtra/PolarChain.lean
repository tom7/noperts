module

public import MinimalityExtra.TetrahedronChain
public import MinimalityExtra.EdgeShadowLevel
import Mathlib.Analysis.Convex.Join

@[expose] public section

/-!
# The polar of a chain of tetrahedra is locally Rupert

Let `x 0, …, x (n - 1)`, `T` be a chain of tetrahedra (`IsTetrahedronChain`) and `c` a point inside the solid.
The polar solid about `c` is `{y | ⟪x i - c, y⟫ ≤ 1 for all i < n}`. It is locally Rupert.

The center lies in one of the tetrahedra. If it is strictly inside, two faces of this tetrahedron are faces of
the solid. They give a plane section of the solid through the center that is a triangle, so the polar has a
triangular shadow, and `triangularEdgeShadowIsLocallyRupert` applies (`isLocallyRupert_of_mem_tetrahedron`).
If the center is in a triangle shared by two tetrahedra, this triangle is the section, and the faces on its
two sides decide which way to look.
-/

open scoped RealInnerProductSpace
open Finset
open MinimalityExtra (IsTetrahedronChain)
open Minimality.TriangularShadow (IsFaceNormal)

namespace Minimality.PolarChain

/-! ### A triangular shadow of the polar -/

/-- One clean side of the triangular shadow. Either the edge theorem applies, or two heights coincide. -/
private theorem one_side {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) {e1 e2 e3 u x p q E F : ℝ³}
    {α β κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hκ : 0 < κ) (rel : α • e1 + β • e2 + κ • e3 = 0)
    (span : ∀ w, ⟪e1, w⟫ = 0 → ⟪e2, w⟫ = 0 → ∃ t : ℝ, w = t • u) (u1 : ⟪e1, u⟫ = 0) (u2 : ⟪e2, u⟫ = 0)
    (h : ∀ v ∈ V, ⟪e1, v⟫ ≤ 1 ∧ ⟪e2, v⟫ ≤ 1 ∧ ⟪e3, v⟫ ≤ 1 ∧ ⟪x, v⟫ ≤ 1)
    (hp : p ∈ V) (hq : q ∈ V) (p1 : ⟪e1, p⟫ = 1) (p2 : ⟪e2, p⟫ = 1) (q1 : ⟪e1, q⟫ = 1) (q2 : ⟪e2, q⟫ = 1)
    (pq : ⟪u, p⟫ < ⟪u, q⟫)
    (hE : E ∈ V) (E2 : ⟪e2, E⟫ = 1) (E3 : ⟪e3, E⟫ = 1) (Ex : ⟪x, E⟫ = 1)
    (hF : F ∈ V) (F1 : ⟪e1, F⟫ = 1) (F3 : ⟪e3, F⟫ = 1) (Fx : ⟪x, F⟫ = 1) (hx : ⟪x, u⟫ < 0) :
    IsLocallyRupert V ∨ (⟪u, E⟫ = ⟪u, F⟫ ∧ ⟪u, q⟫ ≤ ⟪u, E⟫) := by
  by_cases bad : ⟪u, E⟫ = ⟪u, F⟫ ∧ ⟪u, q⟫ ≤ ⟪u, E⟫
  · exact Or.inr bad
  refine Or.inl ?_
  have relv : ∀ v, α * ⟪e1, v⟫ + β * ⟪e2, v⟫ + κ * ⟪e3, v⟫ = 0 := fun v => by
    have := congrArg (fun w => ⟪w, v⟫) rel
    simpa only [inner_add_left, real_inner_smul_left, inner_zero_left] using this
  have u3 : ⟪e3, u⟫ = 0 := by
    have := relv u
    rw [u1, u2, mul_zero, mul_zero, zero_add, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left hκ.ne'
  obtain ⟨L, hL⟩ := span (q - p) (by rw [inner_sub_right, p1, q1, sub_self])
    (by rw [inner_sub_right, p2, q2, sub_self])
  have uu : 0 ≤ ⟪u, u⟫ := real_inner_self_nonneg
  have Lpos : 0 < L := by
    have : 0 < L * ⟪u, u⟫ := by
      rw [← real_inner_smul_right, ← hL, inner_sub_right]; linarith
    exact pos_of_mul_pos_left this uu
  set S : ℝ := α + β + κ with hS
  have Spos : 0 < S := by positivity
  have E1 : ⟪e1, E⟫ = 1 - S / α := by
    have := relv E
    rw [E2, E3] at this
    field_simp
    linear_combination this - hS
  have F2 : ⟪e2, F⟫ = 1 - S / β := by
    have := relv F
    rw [F1, F3] at this
    field_simp
    linear_combination this - hS
  refine MinimalityExtra.triangularEdgeShadowIsLocallyRupert V p q E F hp hq hE hF hV ?_ ?_ ?_
  · rw [affineIndependent_iff_of_fintype]
    intro w hw hsum
    rw [univ.weightedVSub_eq_linear_combination hw] at hsum
    simp only [Fin.sum_univ_four, Matrix.cons_val] at hsum hw
    have h0 : w 0 = -(w 1 + w 2 + w 3) := by linarith
    have k1 := congrArg (fun v => ⟪e1, v⟫) hsum
    have k2 := congrArg (fun v => ⟪e2, v⟫) hsum
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, p1, p2, q1, q2, E1, E2, F1, F2] at k1 k2
    rw [h0] at k1 k2 hsum
    have w1 : w 1 = 0 := by
      have : w 1 * (S / α) = 0 := by linear_combination -k1
      exact (mul_eq_zero.1 this).resolve_right (div_pos Spos hα).ne'
    have w2 : w 2 = 0 := by
      have : w 2 * (S / β) = 0 := by linear_combination -k2
      exact (mul_eq_zero.1 this).resolve_right (div_pos Spos hβ).ne'
    have w3 : w 3 = 0 := by
      rw [w1, w2] at hsum
      have : w 3 • (q - p) = 0 := by
        rw [← hsum]; module
      refine (smul_eq_zero.1 this).resolve_right fun e => ?_
      rw [sub_eq_zero] at e; rw [e] at pq; exact lt_irrefl _ pq
    intro i
    fin_cases i
    · change w 0 = 0; rw [h0, w1, w2, w3]; ring
    · exact w1
    · exact w2
    · exact w3
  · intro v hv
    obtain ⟨v1, v2, v3, vx⟩ := h v hv
    set l : ℝ := κ * (1 - ⟪e3, v⟫) / S with hl
    set m : ℝ := α * (1 - ⟪e1, v⟫) / S with hm
    set k : ℝ := β * (1 - ⟪e2, v⟫) / S with hk
    have l0 : 0 ≤ l := div_nonneg (mul_nonneg hκ.le (by linarith)) Spos.le
    have m0 : 0 ≤ m := div_nonneg (mul_nonneg hα.le (by linarith)) Spos.le
    have k0 : 0 ≤ k := div_nonneg (mul_nonneg hβ.le (by linarith)) Spos.le
    have sum : l + m + k = 1 := by
      rw [hl, hm, hk, ← add_div, ← add_div, div_eq_one_iff_eq Spos.ne']
      linear_combination -(relv v) - hS
    set y : ℝ³ := l • p + m • E + k • F with hy
    have y1 : ⟪e1, v - y⟫ = 0 := by
      have mS : m * (S / α) = 1 - ⟪e1, v⟫ := by rw [hm]; field_simp
      rw [hy]
      simp only [inner_sub_right, inner_add_right, real_inner_smul_right, p1, E1, F1]
      linear_combination mS - sum
    have y2 : ⟪e2, v - y⟫ = 0 := by
      have kS : k * (S / β) = 1 - ⟪e2, v⟫ := by rw [hk]; field_simp
      rw [hy]
      simp only [inner_sub_right, inner_add_right, real_inner_smul_right, p2, E2, F2]
      linear_combination kS - sum
    obtain ⟨t, ht⟩ := span _ y1 y2
    refine ⟨y, ?_, t / L, ?_, fun hseg => ?_⟩
    · have mem : ∀ i : Fin 3, ![p, E, F] i ∈ convexHull ℝ ({p, E, F} : Set ℝ³) := fun i =>
        subset_convexHull ℝ _ (by fin_cases i <;> simp)
      have := (convex_convexHull ℝ ({p, E, F} : Set ℝ³)).sum_mem (t := univ) (w := ![l, m, k]) (z := ![p, E, F])
        (fun i _ => by fin_cases i <;> assumption) (by simpa [Fin.sum_univ_three] using sum) (fun i _ => mem i)
      simpa [Fin.sum_univ_three, hy] using this
    · rw [hL, smul_smul, div_mul_cancel₀ _ Lpos.ne', ← ht]; module
    · refine div_nonneg ?_ Lpos.le
      obtain ⟨s, r, -, -, sr, e⟩ := hseg
      have y3 : ⟪e3, y⟫ = 1 := by
        rw [← e, inner_add_right, real_inner_smul_right, real_inner_smul_right, E3, F3, mul_one, mul_one, sr]
      have v31 : ⟪e3, v⟫ = 1 := by
        have : ⟪e3, v - y⟫ = 0 := by rw [ht, real_inner_smul_right, u3, mul_zero]
        rw [inner_sub_right, y3] at this; linarith
      have lz : l = 0 := by rw [hl, v31, sub_self, mul_zero, zero_div]
      have : ⟪x, v⟫ = 1 + t * ⟪x, u⟫ := by
        have e' : v = y + t • u := by rw [← ht]; module
        rw [e', inner_add_right, real_inner_smul_right, hy]
        simp only [inner_add_right, real_inner_smul_right, Ex, Fx]
        rw [lz] at sum ⊢
        linear_combination sum
      exact nonneg_of_mul_nonpos_left (by linarith) hx
  · intro level
    have key : ∀ w : ℝ³, ⟪w, q - p⟫ = L * ⟪u, w⟫ := fun w => by
      rw [hL, real_inner_smul_right, real_inner_comm]
    rw [key] at level ⊢
    have eq : ⟪u, E⟫ = ⟪u, F⟫ := by
      have := (mul_eq_zero.1 level).resolve_left Lpos.ne'
      rw [inner_sub_right] at this; linarith
    refine mul_pos Lpos ?_
    rw [inner_sub_right]
    exact sub_pos.2 (not_le.1 fun c => bad ⟨eq, c⟩)

/-- Two vertices of the polar on the line where the constraints of `a` and `b` are tight. -/
def Edge (V : Finset ℝ³) (a b : ℝ³) : Prop :=
  ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ ⟪a, p⟫ = 1 ∧ ⟪b, p⟫ = 1 ∧ ⟪a, q⟫ = 1 ∧ ⟪b, q⟫ = 1

/-- A vertex of the polar where the constraints of `a`, `b`, `c` are tight. -/
def Face (V : Finset ℝ³) (a b c : ℝ³) : Prop :=
  ∃ v ∈ V, ⟪a, v⟫ = 1 ∧ ⟪b, v⟫ = 1 ∧ ⟪c, v⟫ = 1

private theorem span_rot {e1 e2 e3 u : ℝ³} {α β κ : ℝ} (hβ : β ≠ 0) (rel : α • e1 + β • e2 + κ • e3 = 0)
    (span : ∀ w, ⟪e1, w⟫ = 0 → ⟪e2, w⟫ = 0 → ∃ t : ℝ, w = t • u) :
    ∀ w, ⟪e1, w⟫ = 0 → ⟪e3, w⟫ = 0 → ∃ t : ℝ, w = t • u := fun w h1 h3 => by
  refine span w h1 ?_
  have := congrArg (fun v => ⟪v, w⟫) rel
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left, h1, h3, mul_zero, zero_add,
    add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left hβ

/-- On a fiber, the point on a face with `x` below is the lowest one. -/
private theorem le_height {e1 e2 u x Z W : ℝ³}
    (span : ∀ w, ⟪e1, w⟫ = 0 → ⟪e2, w⟫ = 0 → ∃ t : ℝ, w = t • u)
    (Z1 : ⟪e1, Z⟫ = 1) (Z2 : ⟪e2, Z⟫ = 1) (W1 : ⟪e1, W⟫ = 1) (W2 : ⟪e2, W⟫ = 1)
    (Zx : ⟪x, Z⟫ = 1) (Wx : ⟪x, W⟫ ≤ 1) (hx : ⟪x, u⟫ < 0) : ⟪u, Z⟫ ≤ ⟪u, W⟫ := by
  obtain ⟨t, ht⟩ := span (W - Z) (by rw [inner_sub_right, W1, Z1, sub_self])
    (by rw [inner_sub_right, W2, Z2, sub_self])
  have h1 : t * ⟪x, u⟫ ≤ 0 := by
    rw [← real_inner_smul_right, ← ht, inner_sub_right]; linarith
  have t0 : 0 ≤ t := nonneg_of_mul_nonpos_left h1 hx
  have : ⟪u, W - Z⟫ = t * ⟪u, u⟫ := by rw [ht, real_inner_smul_right]
  rw [inner_sub_right] at this
  have := mul_nonneg t0 (real_inner_self_nonneg (x := u))
  linarith

/-- The two ends of an edge of the polar, the lower one first. -/
private theorem edge_sorted {V : Finset ℝ³} {e1 e2 u : ℝ³} (hu : u ≠ 0)
    (span : ∀ w, ⟪e1, w⟫ = 0 → ⟪e2, w⟫ = 0 → ∃ t : ℝ, w = t • u) (h : Edge V e1 e2) :
    ∃ p ∈ V, ∃ q ∈ V, ⟪u, p⟫ < ⟪u, q⟫ ∧ ⟪e1, p⟫ = 1 ∧ ⟪e2, p⟫ = 1 ∧ ⟪e1, q⟫ = 1 ∧ ⟪e2, q⟫ = 1 := by
  obtain ⟨p, hp, q, hq, pq, p1, p2, q1, q2⟩ := h
  have ne : ⟪u, p⟫ ≠ ⟪u, q⟫ := by
    intro e
    obtain ⟨t, ht⟩ := span (q - p) (by rw [inner_sub_right, q1, p1, sub_self])
      (by rw [inner_sub_right, q2, p2, sub_self])
    have : t * ⟪u, u⟫ = 0 := by
      rw [← real_inner_smul_right, ← ht, inner_sub_right, e, sub_self]
    have t0 := (mul_eq_zero.1 this).resolve_right (inner_self_ne_zero.2 hu)
    rw [t0, zero_smul, sub_eq_zero] at ht
    exact pq ht.symm
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact ⟨p, hp, q, hq, lt, p1, p2, q1, q2⟩
  · exact ⟨q, hq, p, hp, lt, q1, q2, p1, p2⟩

/-- The same side of the triangle is clean from below (with `x`) and from above (with `y`). -/
private theorem same_side {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) {e1 e2 e3 u x y : ℝ³}
    {α β κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hκ : 0 < κ) (rel : α • e1 + β • e2 + κ • e3 = 0)
    (span : ∀ w, ⟪e1, w⟫ = 0 → ⟪e2, w⟫ = 0 → ∃ t : ℝ, w = t • u) (u1 : ⟪e1, u⟫ = 0) (u2 : ⟪e2, u⟫ = 0)
    (h : ∀ v ∈ V, ⟪e1, v⟫ ≤ 1 ∧ ⟪e2, v⟫ ≤ 1 ∧ ⟪e3, v⟫ ≤ 1 ∧ ⟪x, v⟫ ≤ 1 ∧ ⟪y, v⟫ ≤ 1)
    (hx : ⟪x, u⟫ < 0) (hy : 0 < ⟪y, u⟫) (edge : Edge V e1 e2)
    (Ex : Face V e2 e3 x) (Fx : Face V e1 e3 x) (Ey : Face V e2 e3 y) (Fy : Face V e1 e3 y) :
    IsLocallyRupert V := by
  have hu : u ≠ 0 := by rintro rfl; rw [inner_zero_right] at hy; exact lt_irrefl _ hy
  obtain ⟨p, hp, q, hq, pq, p1, p2, q1, q2⟩ := edge_sorted hu span edge
  obtain ⟨E, hE, E2, E3, Ex⟩ := Ex
  obtain ⟨F, hF, F1, F3, Fx⟩ := Fx
  obtain ⟨E', hE', E'2, E'3, E'y⟩ := Ey
  obtain ⟨F', hF', F'1, F'3, F'y⟩ := Fy
  have rel' : β • e2 + α • e1 + κ • e3 = 0 := by rw [← rel]; module
  have span23 := span_rot (e1 := e2) hα.ne' rel' (fun w a b => span w b a)
  obtain l | ⟨-, l⟩ := one_side hV hα hβ hκ rel span u1 u2
    (fun v hv => ⟨(h v hv).1, (h v hv).2.1, (h v hv).2.2.1, (h v hv).2.2.2.1⟩) hp hq p1 p2 q1 q2 pq
    hE E2 E3 Ex hF F1 F3 Fx hx
  · exact l
  obtain r | ⟨-, r⟩ := one_side (u := -u) (x := y) hV hα hβ hκ rel
    (fun w a b => by
      obtain ⟨t, ht⟩ := span w a b
      exact ⟨-t, by rw [ht, neg_smul_neg]⟩)
    (by rw [inner_neg_right, u1, neg_zero]) (by rw [inner_neg_right, u2, neg_zero])
    (fun v hv => ⟨(h v hv).1, (h v hv).2.1, (h v hv).2.2.1, (h v hv).2.2.2.2⟩) hq hp q1 q2 p1 p2
    (by rw [inner_neg_left, inner_neg_left]; exact neg_lt_neg pq)
    hE' E'2 E'3 E'y hF' F'1 F'3 F'y (by rw [inner_neg_right]; exact neg_neg_of_pos hy)
  · exact r
  rw [inner_neg_left, inner_neg_left, neg_le_neg_iff] at r
  have := le_height span23 E2 E3 E'2 E'3 Ex (h E' hE').2.2.2.1 hx
  linarith

/-- The side `e3` is clean from below and the side `e2` from above. -/
private theorem two_sides {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) {e1 e2 e3 u x y : ℝ³}
    {α β κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hκ : 0 < κ) (rel : α • e1 + β • e2 + κ • e3 = 0)
    (span : ∀ w, ⟪e1, w⟫ = 0 → ⟪e2, w⟫ = 0 → ∃ t : ℝ, w = t • u) (u1 : ⟪e1, u⟫ = 0) (u2 : ⟪e2, u⟫ = 0)
    (h : ∀ v ∈ V, ⟪e1, v⟫ ≤ 1 ∧ ⟪e2, v⟫ ≤ 1 ∧ ⟪e3, v⟫ ≤ 1 ∧ ⟪x, v⟫ ≤ 1 ∧ ⟪y, v⟫ ≤ 1)
    (hx : ⟪x, u⟫ < 0) (hy : 0 < ⟪y, u⟫) (edge12 : Edge V e1 e2) (edge13 : Edge V e1 e3)
    (edge23 : Edge V e2 e3)
    (Ex : Face V e2 e3 x) (Fx : Face V e1 e3 x) (Ey : Face V e2 e3 y) (Gy : Face V e1 e2 y) :
    IsLocallyRupert V := by
  have hu : u ≠ 0 := by rintro rfl; rw [inner_zero_right] at hy; exact lt_irrefl _ hy
  have rel' : β • e2 + α • e1 + κ • e3 = 0 := by rw [← rel]; module
  have rel13 : α • e1 + κ • e3 + β • e2 = 0 := by rw [← rel]; module
  have span13 := span_rot hβ.ne' rel span
  have span23 := span_rot (e1 := e2) hα.ne' rel' (fun w a b => span w b a)
  have u3 : ⟪e3, u⟫ = 0 := by
    have := congrArg (fun w => ⟪w, u⟫) rel
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, u1, u2, mul_zero, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left hκ.ne'
  -- heights along `-u`
  have neg : ∀ v : ℝ³, ⟪-u, v⟫ = -⟪u, v⟫ := fun v => inner_neg_left _ _
  have up : ∀ {a b : ℝ³}, (∀ w, ⟪a, w⟫ = 0 → ⟪b, w⟫ = 0 → ∃ t : ℝ, w = t • u) →
      ∀ Z W : ℝ³, ⟪a, Z⟫ = 1 → ⟪b, Z⟫ = 1 → ⟪a, W⟫ = 1 → ⟪b, W⟫ = 1 → ⟪y, Z⟫ = 1 → ⟪y, W⟫ ≤ 1 →
      ⟪u, W⟫ ≤ ⟪u, Z⟫ := fun {a b} sp Z W Z1 Z2 W1 W2 Zy Wy => by
    have := le_height (u := -u) (x := y) (fun w a b => by
      obtain ⟨t, ht⟩ := sp w a b
      exact ⟨-t, by rw [ht, neg_smul_neg]⟩) Z1 Z2 W1 W2 Zy Wy
      (by rw [inner_neg_right]; exact neg_neg_of_pos hy)
    rw [neg, neg] at this
    linarith
  obtain ⟨p, hp, q, hq, pq, p1, p2, q1, q2⟩ := edge_sorted hu span edge12
  obtain ⟨p', hp', q', hq', pq', p'1, p'3, q'1, q'3⟩ := edge_sorted hu span13 edge13
  obtain ⟨r, hr, s, hs, rs, r2, r3, s2, s3⟩ := edge_sorted hu span23 edge23
  obtain ⟨E, hE, E2, E3, Ex⟩ := Ex
  obtain ⟨F, hF, F1, F3, Fx⟩ := Fx
  obtain ⟨E', hE', E'2, E'3, E'y⟩ := Ey
  obtain ⟨G, hG, G1, G2, Gy⟩ := Gy
  have qG := up span G q G1 G2 q1 q2 Gy (h q hq).2.2.2.2
  have Fp := le_height span13 F1 F3 p'1 p'3 Fx (h p' hp').2.2.2.1 hx
  have Er := le_height span23 E2 E3 r2 r3 Ex (h r hr).2.2.2.1 hx
  have sE := up span23 E' s E'2 E'3 s2 s3 E'y (h s hs).2.2.2.2
  obtain l | ⟨l1, l2⟩ := one_side hV hα hβ hκ rel span u1 u2
    (fun v hv => ⟨(h v hv).1, (h v hv).2.1, (h v hv).2.2.1, (h v hv).2.2.2.1⟩) hp hG p1 p2 G1 G2
    (by linarith) hE E2 E3 Ex hF F1 F3 Fx hx
  · exact l
  obtain k | ⟨k1, k2⟩ := one_side (u := -u) (x := y) (p := q') (q := F) (E := E') (F := G) hV hα hκ hβ rel13
    (fun w a b => by
      obtain ⟨t, ht⟩ := span13 w a b
      exact ⟨-t, by rw [ht, neg_smul_neg]⟩)
    (by rw [inner_neg_right, u1, neg_zero]) (by rw [inner_neg_right, u3, neg_zero])
    (fun v hv => ⟨(h v hv).1, (h v hv).2.2.1, (h v hv).2.1, (h v hv).2.2.2.2⟩) hq' hF q'1 q'3 F1 F3
    (by rw [neg, neg]; linarith) hE' E'3 E'2 E'y hG G1 G2 Gy (by rw [inner_neg_right]; exact neg_neg_of_pos hy)
  · exact k
  rw [neg, neg] at k1 k2
  linarith

/-- Two of the three faces of the tetrahedron `a b c x` that contain `x` are faces of the solid. -/
def TwoFaces (V : Finset ℝ³) (a b c x : ℝ³) : Prop :=
  (Face V a c x ∧ Face V b c x) ∨ (Face V a b x ∧ Face V a c x) ∨ (Face V a b x ∧ Face V b c x)

/-- **The center in a shared triangle.** The center is inside the triangle `a b c` of edges. On each side
there is a tetrahedron (`x` below, `y` above) with two faces that are faces of the solid. -/
theorem isLocallyRupert_of_mem_triangle {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³))
    {a b c u x y : ℝ³} {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (rel : α • a + β • b + γ • c = 0)
    (span : ∀ w, ⟪a, w⟫ = 0 → ⟪b, w⟫ = 0 → ∃ t : ℝ, w = t • u) (ua : ⟪a, u⟫ = 0) (ub : ⟪b, u⟫ = 0)
    (h : ∀ v ∈ V, ⟪a, v⟫ ≤ 1 ∧ ⟪b, v⟫ ≤ 1 ∧ ⟪c, v⟫ ≤ 1 ∧ ⟪x, v⟫ ≤ 1 ∧ ⟪y, v⟫ ≤ 1)
    (hx : ⟪x, u⟫ < 0) (hy : 0 < ⟪y, u⟫) (ab : Edge V a b) (ac : Edge V a c) (bc : Edge V b c)
    (below : TwoFaces V a b c x) (above : TwoFaces V a b c y) : IsLocallyRupert V := by
  have swapF : ∀ {p q r : ℝ³}, Face V p q r → Face V q p r := fun ⟨v, hv, h1, h2, h3⟩ => ⟨v, hv, h2, h1, h3⟩
  have swapE : ∀ {p q : ℝ³}, Edge V p q → Edge V q p := fun ⟨p, hp, q, hq, ne, a, b, c, d⟩ =>
    ⟨p, hp, q, hq, ne, b, a, d, c⟩
  have uc : ⟪c, u⟫ = 0 := by
    have := congrArg (fun w => ⟪w, u⟫) rel
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, ua, ub, mul_zero, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left hγ.ne'
  have rel_bac : β • b + α • a + γ • c = 0 := by rw [← rel]; module
  have rel_acb : α • a + γ • c + β • b = 0 := by rw [← rel]; module
  have rel_bca : β • b + γ • c + α • a = 0 := by rw [← rel]; module
  have rel_cab : γ • c + α • a + β • b = 0 := by rw [← rel]; module
  have rel_cba : γ • c + β • b + α • a = 0 := by rw [← rel]; module
  have spanac := span_rot hβ.ne' rel span
  have spanbc := span_rot (e1 := b) hα.ne' rel_bac (fun w p q => span w q p)
  have spanca : ∀ w, ⟪c, w⟫ = 0 → ⟪a, w⟫ = 0 → ∃ t : ℝ, w = t • u := fun w p q => spanac w q p
  have spancb : ∀ w, ⟪c, w⟫ = 0 → ⟪b, w⟫ = 0 → ∃ t : ℝ, w = t • u := fun w p q => spanbc w q p
  have spanba : ∀ w, ⟪b, w⟫ = 0 → ⟪a, w⟫ = 0 → ∃ t : ℝ, w = t • u := fun w p q => span w q p
  have perm : ∀ v ∈ V, ∀ {p q r : ℝ³}, (p = a ∨ p = b ∨ p = c) → (q = a ∨ q = b ∨ q = c) →
      (r = a ∨ r = b ∨ r = c) →
      ⟪p, v⟫ ≤ 1 ∧ ⟪q, v⟫ ≤ 1 ∧ ⟪r, v⟫ ≤ 1 ∧ ⟪x, v⟫ ≤ 1 ∧ ⟪y, v⟫ ≤ 1 := by
    intro v hv p q r hp hq hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := h v hv
    have m : ∀ {p : ℝ³}, (p = a ∨ p = b ∨ p = c) → ⟪p, v⟫ ≤ 1 := by rintro p (rfl | rfl | rfl) <;> assumption
    exact ⟨m hp, m hq, m hr, h4, h5⟩
  rcases below with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rcases above with ⟨t1, t2⟩ | ⟨t1, t2⟩ | ⟨t1, t2⟩
  -- below: side `c`
  · exact same_side hV hα hβ hγ rel span ua ub h hx hy ab b2 b1 t2 t1
  · exact two_sides hV (e1 := b) (e2 := a) (e3 := c) hβ hα hγ rel_bac spanba ub ua
      (fun v hv => perm v hv (by tauto) (by tauto) (by tauto)) hx hy (swapE ab) bc ac
      b1 b2 (swapF (swapF t2)) (swapF t1)
  · exact two_sides hV (e1 := a) (e2 := b) (e3 := c) hα hβ hγ rel span ua ub h hx hy ab ac bc
      b2 b1 t2 t1
  -- below: side `a`
  · exact two_sides hV (e1 := b) (e2 := c) (e3 := a) hβ hγ hα rel_bca spanbc ub uc
      (fun v hv => perm v hv (by tauto) (by tauto) (by tauto)) hx hy bc (swapE ab) (swapE ac)
      (let ⟨v, hv, p, q, r⟩ := b2; ⟨v, hv, q, p, r⟩) (let ⟨v, hv, p, q, r⟩ := b1; ⟨v, hv, q, p, r⟩)
      (let ⟨v, hv, p, q, r⟩ := t1; ⟨v, hv, q, p, r⟩) t2
  · exact same_side hV (e1 := b) (e2 := c) (e3 := a) hβ hγ hα rel_bca spanbc ub uc
      (fun v hv => perm v hv (by tauto) (by tauto) (by tauto)) hx hy bc
      (swapF b2) (swapF b1) (swapF t2) (swapF t1)
  · exact two_sides hV (e1 := c) (e2 := b) (e3 := a) hγ hβ hα rel_cba spancb uc ub
      (fun v hv => perm v hv (by tauto) (by tauto) (by tauto)) hx hy (swapE bc) (swapE ac) (swapE ab)
      (swapF b1) (swapF b2) (swapF t1) (swapF t2)
  -- below: side `b`
  · exact two_sides hV (e1 := a) (e2 := c) (e3 := b) hα hγ hβ rel_acb spanac ua uc
      (fun v hv => perm v hv (by tauto) (by tauto) (by tauto)) hx hy ac ab (swapE bc)
      (swapF b2) b1 (swapF t2) t1
  · exact two_sides hV (e1 := c) (e2 := a) (e3 := b) hγ hα hβ rel_cab spanca uc ua
      (fun v hv => perm v hv (by tauto) (by tauto) (by tauto)) hx hy (swapE ac) (swapE bc) ab
      b1 (swapF b2) t1 (swapF t2)
  · exact same_side hV (e1 := a) (e2 := c) (e3 := b) hα hγ hβ rel_acb spanac ua uc
      (fun v hv => perm v hv (by tauto) (by tauto) (by tauto)) hx hy ac
      (swapF b2) b1 (swapF t2) t1

/-- **The center inside a tetrahedron.** Let `0` be strictly inside the tetrahedron `a b r s` of the solid,
let `ab` be an edge of the solid and `ars`, `brs` faces of it. (All in terms of the vertices `V` of the
polar.) Then the polar is locally Rupert. -/
theorem isLocallyRupert_of_mem_tetrahedron {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³))
    {a b r s : ℝ³} {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (rel : α • a + β • b + γ • r + δ • s = 0)
    (indep : ∀ w, ⟪a, w⟫ = 0 → ⟪b, w⟫ = 0 → ⟪r, w⟫ = 0 → w = 0)
    (h : ∀ v ∈ V, ⟪a, v⟫ ≤ 1 ∧ ⟪b, v⟫ ≤ 1 ∧ ⟪r, v⟫ ≤ 1 ∧ ⟪s, v⟫ ≤ 1)
    (ab : Edge V a b) (ars : Face V a r s) (brs : Face V b r s) : IsLocallyRupert V := by
  obtain ⟨u, hu, ua, ub⟩ : ∃ u : ℝ³, ⟪r, u⟫ < 0 ∧ ⟪a, u⟫ = 0 ∧ ⟪b, u⟫ = 0 := by
    obtain ⟨p, -, q, -, pq, p1, p2, q1, q2⟩ := ab
    have a0 : ⟪a, q - p⟫ = 0 := by rw [inner_sub_right, p1, q1, sub_self]
    have b0 : ⟪b, q - p⟫ = 0 := by rw [inner_sub_right, p2, q2, sub_self]
    have r0 : ⟪r, q - p⟫ ≠ 0 := fun c => pq (sub_eq_zero.1 (indep _ a0 b0 c)).symm
    rcases lt_or_gt_of_ne r0 with lt | lt
    · exact ⟨q - p, lt, a0, b0⟩
    · exact ⟨-(q - p), by rw [inner_neg_right]; exact neg_neg_of_pos lt,
        by rw [inner_neg_right, a0, neg_zero], by rw [inner_neg_right, b0, neg_zero]⟩
  have span : ∀ w, ⟪a, w⟫ = 0 → ⟪b, w⟫ = 0 → ∃ t : ℝ, w = t • u := by
    intro w h1 h2
    refine ⟨⟪r, w⟫ / ⟪r, u⟫, sub_eq_zero.1 (indep _ ?_ ?_ ?_)⟩
    · rw [inner_sub_right, real_inner_smul_right, h1, ua, mul_zero, sub_zero]
    · rw [inner_sub_right, real_inner_smul_right, h2, ub, mul_zero, sub_zero]
    · rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hu.ne, sub_self]
  have hs : 0 < ⟪s, u⟫ := by
    have := congrArg (fun w => ⟪w, u⟫) rel
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, ua, ub, mul_zero, zero_add] at this
    have := mul_neg_of_pos_of_neg hγ hu
    exact pos_of_mul_pos_right (by linarith : 0 < δ * ⟪s, u⟫) hδ.le
  have gd : γ + δ ≠ 0 := (add_pos hγ hδ).ne'
  set z : ℝ³ := (γ + δ)⁻¹ • (γ • r + δ • s) with hz
  have relz : α • a + β • b + (γ + δ) • z = 0 := by
    rw [hz, smul_inv_smul₀ gd, ← rel]; module
  have zv : ∀ v : ℝ³, ⟪z, v⟫ = (γ + δ)⁻¹ * (γ * ⟪r, v⟫ + δ * ⟪s, v⟫) := fun v => by
    rw [hz, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have z1 : ∀ v : ℝ³, ⟪r, v⟫ = 1 → ⟪s, v⟫ = 1 → ⟪z, v⟫ = 1 := fun v h1 h2 => by
    rw [zv, h1, h2, mul_one, mul_one, inv_mul_cancel₀ gd]
  obtain ⟨A, hA, A1, A2, A3⟩ := ars
  obtain ⟨B, hB, B1, B2, B3⟩ := brs
  refine same_side hV (e1 := a) (e2 := b) (e3 := z) (x := r) (y := s) hα hβ (add_pos hγ hδ) relz span ua ub
    (fun v hv => ⟨(h v hv).1, (h v hv).2.1, ?_, (h v hv).2.2.1, (h v hv).2.2.2⟩) hu hs ab
    ⟨B, hB, B1, z1 B B2 B3, B2⟩ ⟨A, hA, A1, z1 A A2 A3, A2⟩
    ⟨B, hB, B1, z1 B B2 B3, B3⟩ ⟨A, hA, A1, z1 A A2 A3, A3⟩
  rw [zv, inv_mul_le_iff₀ (add_pos hγ hδ), mul_one]
  have h1 := mul_le_mul_of_nonneg_left (h v hv).2.2.1 hγ.le
  have h2 := mul_le_mul_of_nonneg_left (h v hv).2.2.2 hδ.le
  linarith

/-! ### The tetrahedra of a chain -/

section
variable {n : ℕ} {x : ℕ → ℝ³} {T : ℕ → Finset ℕ}

private theorem newest (h : IsTetrahedronChain n x T) {k : ℕ} (hk : k + 4 ≤ n) : k + 3 ∈ T k := by
  cases k with
  | zero => rw [h.2.1]; simp
  | succ k =>
    obtain ⟨d, -, -, e⟩ := h.2.2.1 k (by omega)
    rw [e]; exact mem_insert_self _ _

private theorem card_four (h : IsTetrahedronChain n x T) : ∀ k, k + 4 ≤ n → (T k).card = 4 := by
  intro k
  induction k with
  | zero => intro _; rw [h.2.1]; rfl
  | succ k ih =>
    intro hk
    obtain ⟨d, hd, -, e⟩ := h.2.2.1 k (by omega)
    have new : k + 4 ∉ (T k).erase d := fun c => by
      have := h.lt k (by omega) _ (mem_of_mem_erase c); omega
    rw [e, card_insert_of_notMem new, card_erase_of_mem hd, ih (by omega)]

/-- The tetrahedra that contain a vertex are consecutive. -/
private theorem between (h : IsTetrahedronChain n x T) {i l m k : ℕ} (hl : i ∈ T l) (hk : i ∈ T k)
    (lm : l ≤ m) (mk : m ≤ k) (kn : k + 4 ≤ n) : i ∈ T m := by
  induction m, lm using Nat.le_induction with
  | base => exact hl
  | succ m lm ih =>
    by_contra c
    rcases mk.eq_or_lt with e | e
    · exact c (e ▸ hk)
    · exact h.gone (j := m) (by omega) (ih (by omega)) c k (by omega) kn hk

private theorem mem_some (h : IsTetrahedronChain n x T) {i k : ℕ} (hi : i < k + 4) (hk : k + 4 ≤ n) :
    ∃ m ≤ k, i ∈ T m := by
  by_cases h4 : i < 4
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [h.2.1]; simp only [mem_insert, mem_singleton]; omega
  · refine ⟨i - 3, by omega, ?_⟩
    have := newest h (k := i - 3) (by omega)
    rwa [show i - 3 + 3 = i by omega] at this

/-- Every tetrahedron has two faces of the solid. -/
private theorem two_faces (h : IsTetrahedronChain n x T) {k : ℕ} (hk : k + 4 ≤ n) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ T k = {a, b, c, d} ∧
      (∃ ν, IsFaceNormal n x {a, b, c} ν) ∧ ∃ ν, IsFaceNormal n x {a, b, d} ν := by
  have c4 := card_four h k hk
  have hm := newest h hk
  obtain ⟨e, he, em, hlast⟩ : ∃ e ∈ T k, e ≠ k + 3 ∧ (k + 4 = n ∨ e ∉ T (k + 1)) := by
    by_cases last : k + 4 = n
    · obtain ⟨e, he, em⟩ := exists_mem_ne (s := T k) (by omega) (k + 3)
      exact ⟨e, he, em, Or.inl last⟩
    · obtain ⟨d, hd, dm, eq⟩ := h.2.2.1 k (by omega)
      refine ⟨d, hd, dm, Or.inr fun c => ?_⟩
      rw [eq, mem_insert, mem_erase] at c
      have := h.lt k hk d hd
      rcases c with c | ⟨c, -⟩
      · omega
      · exact c rfl
  have e2 : (((T k).erase (k + 3)).erase e).card = 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨em, he⟩), card_erase_of_mem hm, c4]
  obtain ⟨c, d, cd, hcd⟩ := card_eq_two.1 e2
  have mc : c ∈ ((T k).erase (k + 3)).erase e := by rw [hcd]; simp
  have md : d ∈ ((T k).erase (k + 3)).erase e := by rw [hcd]; simp
  simp only [mem_erase] at mc md
  have face : ∀ w ∈ T k, w ≠ k + 3 → w ≠ e → ∃ ν, IsFaceNormal n x {k + 3, e, w} ν := by
    intro w hw wm we
    refine h.exists_normal hk (card_eq_three.2 ⟨_, _, _, em.symm, wm.symm, we.symm, rfl⟩) ?_
      (Or.inr (by simp)) (hlast.imp_right fun c => ⟨e, by simp, c⟩)
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  refine ⟨k + 3, e, c, d, em.symm, mc.2.1.symm, md.2.1.symm, mc.1.symm, md.1.symm, cd, ?_,
    face c mc.2.2 mc.2.1 mc.1, face d md.2.2 md.2.1 md.1⟩
  rw [← insert_erase hm, ← insert_erase (mem_erase.2 ⟨em, he⟩), hcd]

/-- Every edge of a tetrahedron is an edge of the solid: It has two faces of the solid. If the edge is in
a shared triangle, their third corners are outside of the triangle. -/
private theorem edge_faces (h : IsTetrahedronChain n x T) {k i j : ℕ} (hk : k + 4 ≤ n) (hi : i ∈ T k)
    (hj : j ∈ T k) (ij : i ≠ j) :
    ∃ m m', m ≠ m' ∧ m ≠ i ∧ m ≠ j ∧ m' ≠ i ∧ m' ≠ j ∧
      (∃ ν, IsFaceNormal n x {i, j, m} ν) ∧ (∃ ν, IsFaceNormal n x {i, j, m'} ν) ∧
      (k + 5 ≤ n → i ∈ T (k + 1) → j ∈ T (k + 1) → ∀ v ∈ T k, v ∈ T (k + 1) → v ≠ m ∧ v ≠ m') := by
  classical
  have ex : ∃ l, l + 4 ≤ n ∧ i ∈ T l ∧ j ∈ T l := ⟨k, hk, hi, hj⟩
  obtain ⟨l, ⟨ln, il, jl⟩, lmin⟩ : ∃ l, (l + 4 ≤ n ∧ i ∈ T l ∧ j ∈ T l) ∧
      ∀ m < l, ¬(m + 4 ≤ n ∧ i ∈ T m ∧ j ∈ T m) :=
    ⟨Nat.find ex, Nat.find_spec ex, fun m hm => Nat.find_min ex hm⟩
  have lk : l ≤ k := not_lt.1 fun c => lmin k c ⟨hk, hi, hj⟩
  obtain ⟨r, kr, rn, ir, jr, rmax⟩ : ∃ r, k ≤ r ∧ r + 4 ≤ n ∧ i ∈ T r ∧ j ∈ T r ∧
      (r + 4 = n ∨ i ∉ T (r + 1) ∨ j ∉ T (r + 1)) := by
    have sp := Nat.findGreatest_spec (P := fun m => m + 4 ≤ n ∧ i ∈ T m ∧ j ∈ T m) (m := k) (n := n - 4)
      (by omega) ⟨hk, hi, hj⟩
    refine ⟨_, Nat.le_findGreatest (by omega) ⟨hk, hi, hj⟩, sp.1, sp.2.1, sp.2.2, ?_⟩
    set r := Nat.findGreatest (fun m => m + 4 ≤ n ∧ i ∈ T m ∧ j ∈ T m) (n - 4) with hr
    by_cases last : r + 4 = n
    · exact Or.inl last
    have := sp.1
    have g := Nat.findGreatest_is_greatest (P := fun m => m + 4 ≤ n ∧ i ∈ T m ∧ j ∈ T m) (n := n - 4)
      (k := r + 1) (by omega) (by omega)
    refine Or.inr ?_
    by_contra c
    push Not at c
    exact g ⟨by omega, c.1, c.2⟩
  have first : l = 0 ∨ l + 3 = i ∨ l + 3 = j := by
    cases l with
    | zero => exact Or.inl rfl
    | succ l =>
      obtain ⟨d, -, -, e⟩ := h.2.2.1 l (by omega)
      by_contra c
      push Not at c
      rw [e, mem_insert, mem_erase] at il jl
      exact lmin l (by omega) ⟨by omega, (il.resolve_left (by omega)).2, (jl.resolve_left (by omega)).2⟩
  have face : ∀ s, s + 4 ≤ n → i ∈ T s → j ∈ T s → ∀ w ∈ T s, w ≠ i → w ≠ j → (s = 0 ∨ s + 3 ∈ ({i, j, w} : Finset ℕ)) →
      (s + 4 = n ∨ ∃ e ∈ ({i, j, w} : Finset ℕ), e ∉ T (s + 1)) → ∃ ν, IsFaceNormal n x {i, j, w} ν := by
    intro s sn si sj w hw wi wj h0 h1
    refine h.exists_normal sn (card_eq_three.2 ⟨_, _, _, ij, wi.symm, wj.symm, rfl⟩) ?_ h0 h1
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have drop : r + 4 = n ∨ ∀ w : ℕ, ∃ e ∈ ({i, j, w} : Finset ℕ), e ∉ T (r + 1) := by
    refine rmax.imp_right fun c w => ?_
    rcases c with c | c
    · exact ⟨i, by simp, c⟩
    · exact ⟨j, by simp, c⟩
  rcases (lk.trans kr).eq_or_lt with lr | lr
  · subst lr
    have e2 : (((T l).erase i).erase j).card = 2 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨ij.symm, jl⟩), card_erase_of_mem il, card_four h l ln]
    obtain ⟨c, d, cd, hcd⟩ := card_eq_two.1 e2
    have mc : c ∈ ((T l).erase i).erase j := by rw [hcd]; simp
    have md : d ∈ ((T l).erase i).erase j := by rw [hcd]; simp
    simp only [mem_erase] at mc md
    have f : ∀ w ∈ T l, w ≠ i → w ≠ j → ∃ ν, IsFaceNormal n x {i, j, w} ν := fun w hw wi wj =>
      face l ln il jl w hw wi wj
        (first.imp_right fun c => by simp only [mem_insert, mem_singleton]; tauto)
        (drop.imp_right fun c => c w)
    refine ⟨c, d, cd, mc.2.1, mc.1, md.2.1, md.1, f c mc.2.2 mc.2.1 mc.1, f d md.2.2 md.2.1 md.1,
      fun k5 i1 j1 => ?_⟩
    obtain rfl : k = l := by omega
    rcases rmax with c | c | c
    · omega
    · exact absurd i1 c
    · exact absurd j1 c
  · obtain ⟨d, hd, dl, e⟩ := h.2.2.1 l (by omega)
    have dn : d ∉ T (l + 1) := fun c => by
      rw [e, mem_insert, mem_erase] at c
      have := h.lt l ln d hd
      rcases c with c | ⟨c, -⟩
      · omega
      · exact c rfl
    have i1 := between h il ir (Nat.le_succ l) lr rn
    have j1 := between h jl jr (Nat.le_succ l) lr rn
    have di : d ≠ i := fun c => dn (c ▸ i1)
    have dj : d ≠ j := fun c => dn (c ▸ j1)
    have il4 := h.lt l ln i il
    have jl4 := h.lt l ln j jl
    refine ⟨d, r + 3, ?_, di, dj, by omega, by omega, ?_, ?_, fun k5 i1' j1' v hv hv1 => ⟨?_, ?_⟩⟩
    · have := h.lt l ln d hd; omega
    · exact face l ln il jl d hd di dj
        (first.imp_right fun c => by simp only [mem_insert, mem_singleton]; tauto)
        (Or.inr ⟨d, by simp, dn⟩)
    · exact face r rn ir jr _ (newest h rn) (by omega) (by omega) (Or.inr (by simp)) (drop.imp_right fun c => c _)
    · rintro rfl
      exact dn (between h hd hv1 (Nat.le_succ l) (by omega) k5)
    · have := h.lt k hk v hv
      have : k < r := by
        refine lt_of_le_of_ne kr fun e => ?_
        subst e
        rcases rmax with c | c | c
        · omega
        · exact c i1'
        · exact c j1'
      omega

end

/-! ### The center -/

/-- `y` supports the solid with vertices `z 0, …, z (n - 1)` exactly along the face `t`. -/
private def Exposes (n : ℕ) (z : ℕ → ℝ³) (t : Finset ℕ) (y : ℝ³) : Prop :=
  ∀ i < n, (i ∈ t → ⟪z i, y⟫ = 1) ∧ (i ∉ t → ⟪z i, y⟫ < 1)

private theorem exposes_le {n : ℕ} {z : ℕ → ℝ³} {t : Finset ℕ} {y : ℝ³} (h : Exposes n z t y) {i : ℕ} (hi : i < n) :
    ⟪z i, y⟫ ≤ 1 := by
  by_cases c : i ∈ t
  · exact ((h i hi).1 c).le
  · exact ((h i hi).2 c).le

/-- A linear bound on the vertices holds on the solid. -/
private theorem inner_le_of_hull {S : Set ℝ³} {y q : ℝ³} {m : ℝ} (h : ∀ v ∈ S, ⟪v, y⟫ ≤ m) (hq : q ∈ convexHull ℝ S) :
    ⟪q, y⟫ ≤ m := by
  have : convexHull ℝ S ⊆ {q | ⟪y, q⟫ ≤ m} :=
    convexHull_min (fun v hv => by change ⟪y, v⟫ ≤ m; rw [real_inner_comm]; exact h v hv)
      (convex_halfSpace_le (innerₛₗ ℝ y).isLinear m)
  rw [real_inner_comm]; exact this hq

/-- An interior point is strictly below a supporting plane. -/
private theorem inner_lt_of_interior {S : Set ℝ³} {y q : ℝ³} {m : ℝ} (h : ∀ v ∈ S, ⟪v, y⟫ ≤ m) (hy : y ≠ 0)
    (hq : q ∈ interior (convexHull ℝ S)) : ⟪q, y⟫ < m := by
  obtain ⟨ε, ε0, ball⟩ := Metric.isOpen_iff.1 isOpen_interior q hq
  have n0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  set s : ℝ := ε / (2 * ‖y‖) with hs
  have s0 : 0 < s := by positivity
  have mem : q + s • y ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg s0.le, hs]
    rw [show ε / (2 * ‖y‖) * ‖y‖ = ε / 2 by field_simp]
    linarith
  have := inner_le_of_hull h (interior_subset (ball mem))
  rw [inner_add_left, real_inner_smul_left] at this
  have := mul_pos s0 (real_inner_self_pos.2 hy)
  linarith

/-- A point of the polar with some tight constraints is a combination of vertices with the same ones. -/
private theorem exists_tight_vertex {V : Finset ℝ³} {y : ℝ³} (hy : y ∈ convexHull ℝ (V : Set ℝ³)) (s : Finset ℝ³)
    (hs : ∀ a ∈ s, ∀ v ∈ V, ⟪a, v⟫ ≤ 1) (ht : ∀ a ∈ s, ⟪a, y⟫ = 1) : ∃ v ∈ V, ∀ a ∈ s, ⟪a, v⟫ = 1 := by
  have : ∃ v ∈ V, (s.card : ℝ) ≤ ⟪∑ a ∈ s, a, v⟫ := by
    by_contra c
    push Not at c
    have sub : convexHull ℝ (V : Set ℝ³) ⊆ {q | ⟪∑ a ∈ s, a, q⟫ < s.card} :=
      convexHull_min (fun v hv => c v hv) (convex_halfSpace_lt (innerₛₗ ℝ (∑ a ∈ s, a)).isLinear _)
    have := sub hy
    change ⟪∑ a ∈ s, a, y⟫ < s.card at this
    rw [sum_inner, sum_congr rfl ht] at this
    simp at this
  obtain ⟨v, hv, le⟩ := this
  refine ⟨v, hv, fun a ha => le_antisymm (hs a ha v hv) (not_lt.1 fun lt => ?_)⟩
  have := sum_lt_sum (s := s) (f := fun a => ⟪a, v⟫) (g := fun _ => (1 : ℝ)) (fun b hb => hs b hb v hv) ⟨a, ha, lt⟩
  rw [sum_inner] at le
  simp at this
  linarith

private theorem two_tight_vertices {V : Finset ℝ³} {a b y y' : ℝ³} (hy : y ∈ convexHull ℝ (V : Set ℝ³))
    (hy' : y' ∈ convexHull ℝ (V : Set ℝ³)) (ne : y ≠ y') (hab : ∀ v ∈ V, ⟪a, v⟫ ≤ 1 ∧ ⟪b, v⟫ ≤ 1)
    (ya : ⟪a, y⟫ = 1) (yb : ⟪b, y⟫ = 1) (ya' : ⟪a, y'⟫ = 1) (yb' : ⟪b, y'⟫ = 1) : Edge V a b := by
  classical
  set S := V.filter fun v => ⟪a, v⟫ = 1 ∧ ⟪b, v⟫ = 1 with hS
  have mem : ∀ q ∈ convexHull ℝ (V : Set ℝ³), ⟪a, q⟫ = 1 → ⟪b, q⟫ = 1 → q ∈ convexHull ℝ (S : Set ℝ³) := by
    intro q hq qa qb
    obtain ⟨w, w0, w1, wq⟩ := Finset.mem_convexHull'.1 hq
    have zero : ∀ v ∈ V, w v * (2 - ⟪a, v⟫ - ⟪b, v⟫) = 0 := by
      refine (sum_eq_zero_iff_of_nonneg fun v hv => mul_nonneg (w0 v hv) (by linarith [hab v hv])).1 ?_
      have e : ∑ v ∈ V, w v * (2 - ⟪a, v⟫ - ⟪b, v⟫) = 2 * ∑ v ∈ V, w v - ⟪a, ∑ v ∈ V, w v • v⟫
          - ⟪b, ∑ v ∈ V, w v • v⟫ := by
        rw [inner_sum, inner_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun v _ => ?_
        rw [real_inner_smul_right, real_inner_smul_right]; ring
      rw [e, w1, wq, qa, qb]; ring
    have out : ∀ v ∈ V, v ∉ S → w v = 0 := by
      intro v hv hn
      refine (mul_eq_zero.1 (zero v hv)).resolve_right fun c => hn ?_
      have := hab v hv
      exact mem_filter.2 ⟨hv, by linarith, by linarith⟩
    have sub : S ⊆ V := filter_subset _ _
    refine Finset.mem_convexHull'.2 ⟨w, fun v hv => w0 v (sub hv), ?_, ?_⟩
    · rw [sum_subset sub out, w1]
    · rw [sum_subset sub fun v hv hn => by rw [out v hv hn, zero_smul], wq]
  have : 1 < S.card := by
    by_contra c
    have sub : (S : Set ℝ³).Subsingleton := fun p hp q hq => card_le_one.1 (not_lt.1 c) p hp q hq
    have m := mem y hy ya yb
    have m' := mem y' hy' ya' yb'
    rw [sub.convex.convexHull_eq] at m m'
    exact ne (sub m m')
  obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.1 this
  rw [hS, mem_filter] at hp hq
  exact ⟨p, hp.1, q, hq.1, pq, hp.2.1, hp.2.2, hq.2.1, hq.2.2⟩

section
variable {n : ℕ} {x : ℕ → ℝ³} {T : ℕ → Finset ℕ} {c : ℝ³} {V : Finset ℝ³}

/-- The hypotheses of the theorem. -/
private structure Polar (n : ℕ) (x : ℕ → ℝ³) (T : ℕ → Finset ℕ) (c : ℝ³) (V : Finset ℝ³) : Prop where
  chain : IsTetrahedronChain n x T
  center : (0 : ℝ³) ∈ interior (convexHull ℝ ((fun i => x i - c) '' Set.Iio n))
  indep : ConvexIndependent ℝ ((↑) : V → ℝ³)
  polar : convexHull ℝ (V : Set ℝ³) = {y | ∀ i < n, ⟪x i - c, y⟫ ≤ 1}

private theorem Polar.lt (P : Polar n x T c V) {k i : ℕ} (hk : k + 4 ≤ n) (hi : i ∈ T k) : i < n :=
  (P.chain.lt k hk i hi).trans_le hk

private theorem Polar.le (P : Polar n x T c V) {v : ℝ³} (hv : v ∈ V) {i : ℕ} (hi : i < n) : ⟪x i - c, v⟫ ≤ 1 := by
  have : v ∈ convexHull ℝ (V : Set ℝ³) := subset_convexHull ℝ _ hv
  rw [P.polar] at this
  exact this i hi

private theorem Polar.mem (P : Polar n x T c V) {t : Finset ℕ} {y : ℝ³} (h : Exposes n (fun i => x i - c) t y) :
    y ∈ convexHull ℝ (V : Set ℝ³) := by
  rw [P.polar]
  exact fun i hi => exposes_le h hi

/-- A face of the solid gives a point of the polar. -/
private theorem Polar.exposes (P : Polar n x T c V) {t : Finset ℕ} (ht : t.card = 3)
    (h : ∃ ν, IsFaceNormal n x t ν) : ∃ y, Exposes n (fun i => x i - c) t y := by
  obtain ⟨ν, hν⟩ := h
  obtain ⟨j, hj⟩ : t.Nonempty := card_pos.1 (by omega)
  obtain ⟨i, hi, it⟩ : ∃ i < n, i ∉ t := by
    by_contra h'
    push Not at h'
    have := card_le_card (s := range n) (t := t) fun i hi => h' i (mem_range.1 hi)
    have := P.chain.1
    rw [card_range] at *
    omega
  have ν0 : -ν ≠ 0 := by
    intro e
    rw [neg_eq_zero] at e
    have := hν.pos hj it hi
    rw [e, inner_zero_left] at this
    exact this.false
  have m : 0 < ⟪ν, c - x j⟫ := by
    have := inner_lt_of_interior (S := (fun i => x i - c) '' Set.Iio n) (y := -ν) (m := ⟪ν, c - x j⟫) (by
      rintro v ⟨l, hl, rfl⟩
      have := hν.nonneg hj hl
      change ⟪x l - c, -ν⟫ ≤ _
      rw [inner_neg_right, real_inner_comm]
      have e : ⟪ν, x l - c⟫ = ⟪ν, x l - x j⟫ - ⟪ν, c - x j⟫ := by
        rw [← inner_sub_right]; congr 1; abel
      linarith) ν0 P.center
    simpa using this
  refine ⟨-(⟪ν, c - x j⟫)⁻¹ • ν, fun l hl => ?_⟩
  have e : ⟪x l - c, -(⟪ν, c - x j⟫)⁻¹ • ν⟫ = 1 - ⟪ν, x l - x j⟫ / ⟪ν, c - x j⟫ := by
    have e : ⟪ν, x l - c⟫ = ⟪ν, x l - x j⟫ - ⟪ν, c - x j⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    rw [real_inner_smul_right, real_inner_comm ν (x l - c), e]
    field_simp
    ring
  constructor
  · intro hlt
    change ⟪x l - c, _⟫ = 1
    rw [e, hν.zero hj hlt, zero_div, sub_zero]
  · intro hlt
    change ⟪x l - c, _⟫ < 1
    rw [e]
    have := div_pos (hν.pos hj hlt hl) m
    linarith

private theorem card3 {a b d : ℕ} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) : ({a, b, d} : Finset ℕ).card = 3 :=
  card_eq_three.2 ⟨a, b, d, ab, ad, bd, rfl⟩

/-- The two points of the polar at an edge of a tetrahedron. -/
private theorem Polar.edge_points (P : Polar n x T c V) {k i j : ℕ} (hk : k + 4 ≤ n) (hi : i ∈ T k) (hj : j ∈ T k)
    (ij : i ≠ j) : ∃ m m' y y', m ≠ m' ∧ m ≠ i ∧ m ≠ j ∧ m' ≠ i ∧ m' ≠ j ∧ m < n ∧ m' < n ∧
      Exposes n (fun i => x i - c) {i, j, m} y ∧ Exposes n (fun i => x i - c) {i, j, m'} y' ∧
      (k + 5 ≤ n → i ∈ T (k + 1) → j ∈ T (k + 1) → ∀ v ∈ T k, v ∈ T (k + 1) → v ≠ m ∧ v ≠ m') := by
  obtain ⟨m, m', mm, mi, mj, m'i, m'j, ⟨ν, f⟩, ⟨ν', f'⟩, last⟩ := edge_faces P.chain hk hi hj ij
  have lt : ∀ {w : ℕ} {ν : ℝ³}, IsFaceNormal n x {i, j, w} ν → ∀ a ∈ ({i, j, w} : Finset ℕ), a < n :=
    fun f a ha => (f a ha).1
  obtain ⟨y, hy⟩ := P.exposes (card3 ij mi.symm mj.symm) ⟨ν, f⟩
  obtain ⟨y', hy'⟩ := P.exposes (card3 ij m'i.symm m'j.symm) ⟨ν', f'⟩
  exact ⟨m, m', y, y', mm, mi, mj, m'i, m'j, lt f m (by simp), lt f' m' (by simp), hy, hy', last⟩

private theorem Polar.edge (P : Polar n x T c V) {k i j : ℕ} (hk : k + 4 ≤ n) (hi : i ∈ T k) (hj : j ∈ T k)
    (ij : i ≠ j) : Edge V (x i - c) (x j - c) := by
  obtain ⟨m, m', y, y', mm, mi, mj, m'i, m'j, mn, m'n, hy, hy', -⟩ := P.edge_points hk hi hj ij
  have i_n := P.lt hk hi
  have j_n := P.lt hk hj
  refine two_tight_vertices (P.mem hy) (P.mem hy') ?_ (fun v hv => ⟨P.le hv i_n, P.le hv j_n⟩)
    ((hy i i_n).1 (by simp)) ((hy j j_n).1 (by simp)) ((hy' i i_n).1 (by simp)) ((hy' j j_n).1 (by simp))
  intro e
  have h1 := (hy m mn).1 (by simp)
  have h2 := (hy' m mn).2 (by simp [mi, mj, mm])
  rw [e] at h1; linarith

private theorem Polar.face (P : Polar n x T c V) {a b d : ℕ} {y : ℝ³} (h : Exposes n (fun i => x i - c) {a, b, d} y)
    (ha : a < n) (hb : b < n) (hd : d < n) : Face V (x a - c) (x b - c) (x d - c) := by
  classical
  obtain ⟨v, hv, t⟩ := exists_tight_vertex (P.mem h) {x a - c, x b - c, x d - c}
    (fun q hq v hv => by
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> exact P.le hv ‹_›)
    (fun q hq => by
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact (h a ha).1 (by simp)
      · exact (h b hb).1 (by simp)
      · exact (h d hd).1 (by simp))
  exact ⟨v, hv, t _ (by simp), t _ (by simp), t _ (by simp)⟩

private theorem Polar.ne (P : Polar n x T c V) {k i j : ℕ} (hk : k + 4 ≤ n) (hi : i ∈ T k) (hj : j ∈ T k) (ij : i ≠ j) :
    x i - c ≠ x j - c := by
  obtain ⟨m, m', y, y', mm, mi, mj, m'i, m'j, mn, m'n, hy, hy', -⟩ := P.edge_points hk hi hj ij
  -- an edge from `i` to another corner has a face without `j`
  obtain ⟨w, hw, wi, wj⟩ : ∃ w ∈ T k, w ≠ i ∧ w ≠ j := by
    have : (((T k).erase i).erase j).card = 2 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨ij.symm, hj⟩), card_erase_of_mem hi, card_four P.chain k hk]
    obtain ⟨w, hw⟩ := card_pos.1 (by omega : 0 < (((T k).erase i).erase j).card)
    simp only [mem_erase] at hw
    exact ⟨w, hw.2.2, hw.2.1, hw.1⟩
  obtain ⟨l, l', z, z', ll, li, lw, l'i, l'w, -, -, hz, hz', -⟩ := P.edge_points hk hi hw wi.symm
  obtain ⟨s, q, hq, sj⟩ : ∃ s q, Exposes n (fun i => x i - c) {i, w, s} q ∧ s ≠ j := by
    by_cases e : l = j
    · exact ⟨l', z', hz', fun c => ll (e.trans c.symm)⟩
    · exact ⟨l, z, hz, e⟩
  intro e
  have h1 := (hq i (P.lt hk hi)).1 (by simp)
  have h2 := (hq j (P.lt hk hj)).2 (by simp [ij.symm, wj.symm, sj.symm])
  change x i - c = x j - c at e
  change ⟪x i - c, q⟫ = 1 at h1
  change ⟪x j - c, q⟫ < 1 at h2
  rw [e] at h1; linarith

/-- The four corners of a tetrahedron are affinely independent. -/
private theorem Polar.affine (P : Polar n x T c V) {k : ℕ} (hk : k + 4 ≤ n) (μ : ℕ → ℝ) (h0 : ∑ i ∈ T k, μ i = 0)
    (h1 : ∑ i ∈ T k, μ i • (x i - c) = 0) : ∀ i ∈ T k, μ i = 0 := by
  obtain ⟨a, b, d, e, ab, ad, ae, bd, be, de, hT, fd, fe⟩ := two_faces P.chain hk
  have mem : a ∈ T k ∧ b ∈ T k ∧ d ∈ T k ∧ e ∈ T k := by rw [hT]; simp
  have la := P.lt hk mem.1
  have lb := P.lt hk mem.2.1
  have ld := P.lt hk mem.2.2.1
  have le := P.lt hk mem.2.2.2
  obtain ⟨y, hy⟩ := P.exposes (card3 ab ad bd) fd
  obtain ⟨y', hy'⟩ := P.exposes (card3 ab ae be) fe
  have sum4 : ∀ {M : Type} [AddCommMonoid M] (f : ℕ → M), ∑ i ∈ T k, f i = f a + f b + f d + f e := by
    intro M _ f
    rw [hT, sum_insert (by simp [ab, ad, ae]), sum_insert (by simp [bd, be]), sum_pair de]
    abel
  rw [sum4] at h0 h1
  have one : ∀ {t : Finset ℕ} {y : ℝ³}, Exposes n (fun i => x i - c) t y →
      μ a * ⟪x a - c, y⟫ + μ b * ⟪x b - c, y⟫ + μ d * ⟪x d - c, y⟫ + μ e * ⟪x e - c, y⟫ = 0 := by
    intro t y _
    have := congrArg (fun q => ⟪q, y⟫) h1
    simpa only [inner_add_left, real_inner_smul_left, inner_zero_left] using this
  have val : ∀ {t : Finset ℕ} {y : ℝ³}, Exposes n (fun i => x i - c) t y → ∀ i < n, i ∈ t → ⟪x i - c, y⟫ = 1 :=
    fun h i hi it => (h i hi).1 it
  have e0 : μ e = 0 := by
    have g := one hy
    rw [val hy a la (by simp), val hy b lb (by simp), val hy d ld (by simp)] at g
    have s : ⟪x e - c, y⟫ < 1 := (hy e le).2 (by simp [ae.symm, be.symm, de.symm])
    have : μ e * (⟪x e - c, y⟫ - 1) = 0 := by linear_combination g - h0
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  have d0 : μ d = 0 := by
    have g := one hy'
    rw [val hy' a la (by simp), val hy' b lb (by simp), val hy' e le (by simp)] at g
    have s : ⟪x d - c, y'⟫ < 1 := (hy' d ld).2 (by simp [ad.symm, bd.symm, de])
    have : μ d * (⟪x d - c, y'⟫ - 1) = 0 := by linear_combination g - h0
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  have b' : μ b = -μ a := by rw [d0, e0] at h0; linarith
  have a0 : μ a = 0 := by
    have : μ a • ((x a - c) - (x b - c)) = 0 := by
      rw [← h1, d0, e0, b']; module
    exact (smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (P.ne hk mem.1 mem.2.1 ab))
  intro i hi
  rw [hT] at hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact a0
  · rw [b', a0, neg_zero]
  · exact d0
  · exact e0

/-- Barycentric coordinates in the tetrahedron `T k`. -/
private structure Coords (z : ℕ → ℝ³) (t : Finset ℕ) (φ : ℕ → ℝ³ →ᵃ[ℝ] ℝ) : Prop where
  sum : ∀ q, ∑ i ∈ t, φ i q = 1
  comb : ∀ q, ∑ i ∈ t, φ i q • z i = q
  uniq : ∀ w : ℕ → ℝ, ∑ i ∈ t, w i = 1 → ∀ i ∈ t, φ i (∑ j ∈ t, w j • z j) = w i

private theorem Polar.coords (P : Polar n x T c V) {k : ℕ} (hk : k + 4 ≤ n) :
    ∃ φ, Coords (fun i => x i - c) (T k) φ := by
  classical
  have ind : AffineIndependent ℝ (fun i : T k => x i - c) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hsum i
    rw [univ.weightedVSub_eq_linear_combination hw] at hsum
    set μ : ℕ → ℝ := fun j => if h : j ∈ T k then w ⟨j, h⟩ else 0 with hμ
    have e : ∀ j : T k, μ j = w j := fun j => by simp only [hμ, dite_eq_left j.2, Subtype.coe_eta]
    have := P.affine hk μ (by rw [← sum_coe_sort]; simpa only [e] using hw)
      (by rw [← sum_coe_sort]; simpa only [e] using hsum) i i.2
    rwa [e] at this
  have card : Fintype.card (T k) = Module.finrank ℝ ℝ³ + 1 := by
    rw [Fintype.card_coe, card_four P.chain k hk, finrank_euclideanSpace_fin]
  let B : AffineBasis (T k) ℝ ℝ³ := ⟨_, ind, ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 card⟩
  have Bv : ∀ i : T k, B i = x i - c := fun _ => rfl
  refine ⟨fun i => if h : i ∈ T k then B.coord ⟨i, h⟩ else 0, ?_⟩
  have e : ∀ (j : T k), (if h : (j : ℕ) ∈ T k then B.coord ⟨j, h⟩ else 0) = B.coord j := fun j => by
    rw [dite_eq_left j.2]
  refine ⟨fun q => ?_, fun q => ?_, fun w hw i hi => ?_⟩
  · rw [← sum_coe_sort]; simp only [e]; exact B.sum_coord_apply_eq_one q
  · rw [← sum_coe_sort]; simp only [e]; exact B.linear_combination_coord_eq_self q
  · have hw' : ∑ j : T k, w j = 1 := by rw [sum_coe_sort]; exact hw
    change (if h : i ∈ T k then B.coord ⟨i, h⟩ else 0) (∑ j ∈ T k, w j • (x j - c)) = w i
    rw [dite_eq_left hi, ← sum_coe_sort (T k) fun j => w j • (x j - c)]
    have := B.coord_apply_combination_of_mem (mem_univ (⟨i, hi⟩ : T k)) (w := fun j : T k => w j) hw'
    rwa [univ.affineCombination_eq_linear_combination _ _ hw'] at this

end

section
variable {z : ℕ → ℝ³} {t : Finset ℕ} {φ : ℕ → ℝ³ →ᵃ[ℝ] ℝ}

private theorem Coords.vertex (C : Coords z t φ) {i j : ℕ} (hi : i ∈ t) (hj : j ∈ t) :
    φ i (z j) = if j = i then 1 else 0 := by
  have := C.uniq (fun l => if j = l then 1 else 0) (by simp [hj]) i hi
  simpa [ite_smul, hj] using this

private theorem Coords.hull (C : Coords z t φ) {q : ℝ³} : q ∈ convexHull ℝ (z '' t) ↔ ∀ i ∈ t, 0 ≤ φ i q := by
  constructor
  · intro hq i hi
    have : convexHull ℝ (z '' t) ⊆ {q | 0 ≤ φ i q} := by
      refine convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage (φ i))
      rintro v ⟨j, hj, rfl⟩
      change 0 ≤ φ i (z j)
      rw [C.vertex hi hj]; split <;> norm_num
    exact this hq
  · intro h
    have := (convex_convexHull ℝ (z '' t)).sum_mem (t := t) (w := fun i => φ i q) (z := z) h (C.sum q)
      (fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
    rwa [C.comb] at this

/-- An affine function in barycentric coordinates. -/
private theorem Coords.affine (C : Coords z t φ) (f : ℝ³ →ᵃ[ℝ] ℝ) (q : ℝ³) : f q = ∑ i ∈ t, φ i q * f (z i) := by
  have e : ∀ v, f v = f.linear v + f 0 := fun v => by
    have := f.decomp; exact congrFun this v
  conv_lhs => rw [← C.comb q, e, map_sum]
  simp only [map_smul, smul_eq_mul]
  have : ∀ i, φ i q * f (z i) = φ i q * f.linear (z i) + φ i q * f 0 := fun i => by rw [e (z i)]; ring
  simp only [this, sum_add_distrib, ← sum_mul, C.sum q, one_mul]

end

section
variable {n : ℕ} {x : ℕ → ℝ³} {T : ℕ → Finset ℕ} {c : ℝ³} {V : Finset ℝ³}

/-- **Neighbors are on opposite sides.** The next tetrahedron lies beyond the shared triangle. -/
private theorem Polar.opposite (P : Polar n x T c V) {k d : ℕ} (hk : k + 5 ≤ n) (hd : d ∈ T k)
    (hT : T (k + 1) = insert (k + 4) ((T k).erase d)) {φ : ℕ → ℝ³ →ᵃ[ℝ] ℝ}
    (C : Coords (fun i => x i - c) (T k) φ) : φ d (x (k + 4) - c) < 0 := by
  classical
  set F := (T k).erase d with hF
  set f := φ d with hf
  have F3 : F.card = 3 := by rw [hF, card_erase_of_mem hd, card_four P.chain k (by omega)]
  have Fsub : F ⊆ T k := erase_subset _ _
  have F1 : F ⊆ T (k + 1) := by rw [hT]; exact subset_insert _ _
  have Flt : ∀ i ∈ F, i < k + 4 := fun i hi => P.chain.lt k (by omega) i (Fsub hi)
  have Fn : ∀ i ∈ F, i < n := fun i hi => (Flt i hi).trans_le (by omega)
  have eF : k + 4 ∉ F := fun h => (Flt _ h).false
  have e1 : k + 4 ∈ T (k + 1) := by rw [hT]; exact mem_insert_self _ _
  have f0 : ∀ i ∈ F, f (x i - c) = 0 := fun i hi => by
    rw [hf, C.vertex hd (Fsub hi), ite_eq_right (ne_of_mem_erase hi)]
  have fd : f (x d - c) = 1 := by rw [hf, C.vertex hd hd, ite_eq_left rfl]
  have dF : d ∉ F := notMem_erase _ _
  -- the points of the plane are combinations of the shared corners
  have plane : ∀ q, f q = 0 → ∑ i ∈ F, φ i q = 1 ∧ ∑ i ∈ F, φ i q • (x i - c) = q := by
    intro q hq
    constructor
    · rw [hF, sum_erase (f := fun i => φ i q) _ hq]; exact C.sum q
    · have : φ d q • (x d - c) = 0 := by
        change f q • (x d - c) = 0
        rw [hq, zero_smul]
      rw [hF, sum_erase (f := fun i => φ i q • (x i - c)) _ this]; exact C.comb q
  have pair : ∀ t ∈ F, ∃ i ∈ F, ∃ j ∈ F, i ≠ j ∧ i ≠ t ∧ j ≠ t := by
    intro t ht
    have : 1 < (F.erase t).card := by rw [card_erase_of_mem ht, F3]; omega
    obtain ⟨i, hi, j, hj, ij⟩ := one_lt_card.1 this
    exact ⟨i, mem_of_mem_erase hi, j, mem_of_mem_erase hj, ij, ne_of_mem_erase hi, ne_of_mem_erase hj⟩
  -- a segment between two other corners of a tetrahedron does not meet the plane
  have miss : ∀ m v w, m + 4 ≤ n → v ∈ T m → w ∈ T m → v ≠ w → v ∉ F → w ∉ F → v < n → w < n →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → f ((1 - s) • (x v - c) + s • (x w - c)) ≠ 0 := by
    intro m v w hm hv hw vw vF wF vn wn s s0 s1 hq
    set q := (1 - s) • (x v - c) + s • (x w - c) with hqd
    obtain ⟨q1, q2⟩ := plane q hq
    have val : ∀ y : ℝ³, ⟪q, y⟫ = ∑ i ∈ F, φ i q * ⟪x i - c, y⟫ := fun y => by
      conv_lhs => rw [← q2, sum_inner]
      exact sum_congr rfl fun i _ => real_inner_smul_left _ _ _
    have dif : ∀ y : ℝ³, ∑ i ∈ F, φ i q * (1 - ⟪x i - c, y⟫) = 1 - ⟪q, y⟫ := fun y => by
      simp only [mul_sub, mul_one, sum_sub_distrib, q1, val]
    have qle : ∀ y : ℝ³, ⟪x v - c, y⟫ ≤ 1 → ⟪x w - c, y⟫ ≤ 1 → ⟪q, y⟫ ≤ 1 := fun y a b => by
      rw [hqd, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h1 := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 1 - s)
      have h2 := mul_le_mul_of_nonneg_left b s0
      linarith
    have nonneg : ∀ t ∈ F, 0 ≤ φ t q := by
      intro t ht
      obtain ⟨i, hi, j, hj, ij, it, jt⟩ := pair t ht
      obtain ⟨g, g', y, y', -, gi, gj, -, -, gn, -, hy, -, hlast⟩ :=
        P.edge_points (k := k) (i := i) (j := j) (by omega) (Fsub hi) (Fsub hj) ij
      have gt : t ≠ g := (hlast hk (F1 hi) (F1 hj) t (Fsub ht) (F1 ht)).1
      have g1 : ⟪q, y⟫ ≤ 1 := by
        rw [val]
        have : ∑ i ∈ F, φ i q * ⟪x i - c, y⟫ = φ t q * ⟪x t - c, y⟫ + ∑ i ∈ F.erase t, φ i q := by
          rw [← add_sum_erase F _ ht]
          congr 1
          refine sum_congr rfl fun a ha => ?_
          have aF := mem_of_mem_erase ha
          have at_ := ne_of_mem_erase ha
          have : a = i ∨ a = j := by
            by_contra cn
            push Not at cn
            have : ({t, i, j, a} : Finset ℕ) ⊆ F := by
              intro b hb
              simp only [mem_insert, mem_singleton] at hb
              rcases hb with rfl | rfl | rfl | rfl <;> assumption
            have := card_le_card this
            rw [F3, card_insert_of_notMem (by simp [it.symm, jt.symm, at_.symm]),
              card_insert_of_notMem (by simp [ij, cn.1.symm]),
              card_pair cn.2.symm] at this
            omega
          have : ⟪x a - c, y⟫ = 1 := (hy a (Fn a aF)).1 (by
            simp only [mem_insert, mem_singleton]; tauto)
          rw [this, mul_one]
        have s1' : φ t q + ∑ i ∈ F.erase t, φ i q = 1 := by rw [add_sum_erase F (fun i => φ i q) ht]; exact q1
        have vv : ⟪x v - c, y⟫ ≤ 1 := exposes_le hy vn
        have ww : ⟪x w - c, y⟫ ≤ 1 := exposes_le hy wn
        have := qle y vv ww
        rw [val] at this
        exact this
      have lt : ⟪x t - c, y⟫ < 1 := (hy t (Fn t ht)).2 (by simp [it.symm, jt.symm, gt])
      have : ∑ a ∈ F, φ a q * (1 - ⟪x a - c, y⟫) = φ t q * (1 - ⟪x t - c, y⟫) := by
        refine sum_eq_single_of_mem t ht fun a ha at_ => ?_
        have : a = i ∨ a = j := by
          by_contra cn
          push Not at cn
          have : ({t, i, j, a} : Finset ℕ) ⊆ F := by
            intro b hb
            simp only [mem_insert, mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl <;> assumption
          have := card_le_card this
          rw [F3, card_insert_of_notMem (by simp [it.symm, jt.symm, at_.symm]),
            card_insert_of_notMem (by simp [ij, cn.1.symm]), card_pair cn.2.symm] at this
          omega
        have : ⟪x a - c, y⟫ = 1 := (hy a (Fn a ha)).1 (by simp only [mem_insert, mem_singleton]; tauto)
        rw [this, sub_self, mul_zero]
      rw [dif] at this
      exact nonneg_of_mul_nonneg_left (this ▸ sub_nonneg.2 g1) (sub_pos.2 lt)
    obtain ⟨g, g', y, y', gg, gv, gw, g'v, g'w, gn, g'n, hy, hy', -⟩ := P.edge_points hm hv hw vw
    have only : ∀ (g : ℕ) (y : ℝ³), Exposes n (fun i => x i - c) {v, w, g} y → ∀ t ∈ F, t ≠ g → φ t q = 0 := by
      intro g y hy t ht tg
      have q1' : ⟪q, y⟫ = 1 := by
        have a : ⟪x v - c, y⟫ = 1 := (hy v vn).1 (by simp)
        have b : ⟪x w - c, y⟫ = 1 := (hy w wn).1 (by simp)
        rw [hqd, inner_add_left, real_inner_smul_left, real_inner_smul_left, a, b]; ring
      have z := dif y
      rw [q1', sub_self] at z
      have := (sum_eq_zero_iff_of_nonneg fun a ha =>
        mul_nonneg (nonneg a ha) (sub_nonneg.2 (exposes_le hy (Fn a ha)))).1 z t ht
      have lt : ⟪x t - c, y⟫ < 1 := (hy t (Fn t ht)).2 (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun e => vF (e ▸ ht), fun e => wF (e ▸ ht), tg⟩)
      exact (mul_eq_zero.1 this).resolve_right (sub_pos.2 lt).ne'
    have : ∑ i ∈ F, φ i q = 0 := by
      refine sum_eq_zero fun t ht => ?_
      by_cases tg : t = g
      · exact only g' y' hy' t ht (tg ▸ gg)
      · exact only g y hy t ht tg
    rw [q1] at this
    exact one_ne_zero this
  -- so the sign passes along the edges
  have pass : ∀ m v w, m + 4 ≤ n → v ∈ T m → w ∈ T m → v ≠ w → v ∉ F → w ∉ F → v < n → w < n →
      0 < f (x v - c) → 0 < f (x w - c) := by
    intro m v w hm hv hw vw vF wF vn wn pos
    by_contra neg
    rw [not_lt] at neg
    have den : 0 < f (x v - c) - f (x w - c) := by linarith
    refine miss m v w hm hv hw vw vF wF vn wn (f (x v - c) / (f (x v - c) - f (x w - c)))
      (div_nonneg pos.le den.le) ((div_le_one den).2 (by linarith)) ?_
    have := Convex.combo_affine_apply (𝕜 := ℝ) (f := f) (x := x v - c) (y := x w - c)
      (a := 1 - f (x v - c) / (f (x v - c) - f (x w - c))) (b := f (x v - c) / (f (x v - c) - f (x w - c)))
      (by ring)
    rw [this, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  obtain ⟨φ1, C1⟩ := P.coords (k := k + 1) (by omega)
  have ne0 : f (x (k + 4) - c) ≠ 0 := by
    intro h0
    obtain ⟨h1, h2⟩ := plane _ h0
    set μ : ℕ → ℝ := fun i => if i = k + 4 then -1 else φ i (x (k + 4) - c) with hμ
    have μF : ∀ i ∈ F, μ i = φ i (x (k + 4) - c) := fun i hi => ite_eq_right fun e => eF (by rw [← e]; exact hi)
    have μe : μ (k + 4) = -1 := ite_eq_left rfl
    have := P.affine (k := k + 1) (by omega) μ (by
        rw [hT, sum_insert eF, sum_congr rfl μF, h1, μe]; ring) (by
        rw [hT, sum_insert eF, μe, sum_congr rfl fun i hi => by rw [μF i hi], h2]; module) _ e1
    rw [μe] at this
    norm_num at this
  refine lt_of_le_of_ne (not_lt.1 fun pos => ?_) ne0
  -- if the new vertex is on the same side as `d`, all vertices are
  have newer : ∀ v, k + 4 ≤ v → v < n → 0 < f (x v - c) := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => pos
    | succ v hv ih =>
      intro vn
      have a : v ∈ T (v - 2) := by
        obtain ⟨d', -, d'm, e⟩ := P.chain.2.2.1 (v - 3) (by omega)
        have := newest P.chain (k := v - 3) (by omega)
        rw [show v - 2 = v - 3 + 1 by omega, e, mem_insert, mem_erase]
        rw [show v - 3 + 3 = v by omega] at this d'm
        exact Or.inr ⟨d'm.symm, this⟩
      have b : v + 1 ∈ T (v - 2) := by
        have := newest P.chain (k := v - 2) (by omega)
        rwa [show v - 2 + 3 = v + 1 by omega] at this
      exact pass (v - 2) v (v + 1) (by omega) a b (by omega) (fun h => by have := Flt _ h; omega)
        (fun h => by have := Flt _ h; omega) (by omega) vn (ih (by omega))
  have older : ∀ s m, m + s = k → ∀ v ∈ T m, v ∉ F → 0 < f (x v - c) := by
    intro s
    induction s with
    | zero =>
      intro m hm v hv vF
      obtain rfl : m = k := by omega
      have : v = d := by
        by_contra c
        exact vF (mem_erase.2 ⟨c, hv⟩)
      rw [this, fd]; exact one_pos
    | succ s ih =>
      intro m hm v hv vF
      by_cases v1 : v ∈ T (m + 1)
      · exact ih (m + 1) (by omega) v v1 vF
      obtain ⟨d0, hd0, -, e⟩ := P.chain.2.2.1 m (by omega)
      have vd : v = d0 := by
        by_contra c
        exact v1 (by rw [e]; exact mem_insert_of_mem (mem_erase.2 ⟨c, hv⟩))
      obtain ⟨w, hw, wF⟩ : ∃ w ∈ (T m).erase d0, w ∉ F := by
        by_contra cn
        push Not at cn
        have eq : (T m).erase d0 = F := eq_of_subset_of_card_le cn (by
          rw [F3, card_erase_of_mem hd0, card_four P.chain m (by omega)])
        have F1m : F ⊆ T (m + 1) := by rw [e, eq]; exact subset_insert _ _
        have Fm : F ⊆ T m := by rw [← eq]; exact erase_subset _ _
        have F2m : F ⊆ T (m + 2) := fun i hi =>
          between P.chain (Fm hi) (F1 hi) (by omega : m ≤ m + 2) (by omega) (by omega)
        obtain ⟨d', hd', d'm, e'⟩ := P.chain.2.2.1 (m + 1) (by omega)
        have new : m + 4 ∉ F := fun h => by
          have := P.chain.lt m (by omega) _ (Fm h); omega
        have eq1 : insert (m + 4) F = T (m + 1) := by rw [e, eq]
        have d'F : d' ∉ F := fun h => by
          have := F2m h
          rw [e', mem_insert, mem_erase] at this
          rcases this with c | ⟨c, -⟩
          · have := P.chain.lt m (by omega) _ (Fm h); omega
          · exact c rfl
        rw [← eq1, mem_insert] at hd'
        rcases hd' with c | c
        · exact d'm (by omega)
        · exact d'F c
      have wm := mem_of_mem_erase hw
      have w1 : w ∈ T (m + 1) := by rw [e]; exact mem_insert_of_mem hw
      have wv : w ≠ v := vd ▸ ne_of_mem_erase hw
      exact pass m w v (by omega) wm hv wv wF vF (P.lt (by omega) wm) (P.lt (by omega) hv)
        (ih (m + 1) (by omega) w w1 wF)
  have all : ∀ v < n, v ∉ F → 0 < f (x v - c) := by
    intro v vn vF
    by_cases old : v < k + 4
    · obtain ⟨m, mk, vm⟩ := mem_some P.chain old (by omega)
      exact older (k - m) m (by omega) v vm vF
    · exact newer v (by omega) vn
  -- so the shared triangle is a face
  set u : ℝ³ := (InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap f.linear) with hu
  have fu : ∀ q, f q = ⟪u, q⟫ + f 0 := fun q => by
    rw [hu, InnerProductSpace.toDual_symm_apply]
    exact congrFun f.decomp q
  have u0 : u ≠ 0 := by
    intro e
    obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < F.card)
    have a := fu (x i - c)
    have b := fu (x d - c)
    rw [f0 i hi, e, inner_zero_left] at a
    rw [fd, e, inner_zero_left] at b
    linarith
  have f00 : 0 < f 0 := by
    have := inner_lt_of_interior (S := (fun i => x i - c) '' Set.Iio n) (y := -u) (m := f 0) (by
      rintro v ⟨l, hl, rfl⟩
      have : 0 ≤ f (x l - c) := by
        by_cases lF : l ∈ F
        · exact (f0 l lF).ge
        · exact (all l hl lF).le
      rw [fu] at this
      change ⟪x l - c, -u⟫ ≤ _
      rw [inner_neg_right, real_inner_comm]; linarith) (neg_ne_zero.2 u0) P.center
    simpa using this
  obtain ⟨yF, hyF⟩ : ∃ y, Exposes n (fun i => x i - c) F y := by
    refine ⟨-(f 0)⁻¹ • u, fun l hl => ?_⟩
    have e : ⟪x l - c, -(f 0)⁻¹ • u⟫ = 1 - f (x l - c) / f 0 := by
      rw [real_inner_smul_right, real_inner_comm, show ⟪u, x l - c⟫ = f (x l - c) - f 0 by rw [fu (x l - c)]; ring]
      field_simp
      ring
    constructor
    · intro lF
      change ⟪x l - c, _⟫ = 1
      rw [e, f0 l lF, zero_div, sub_zero]
    · intro lF
      change ⟪x l - c, _⟫ < 1
      rw [e]
      have := div_pos (all l hl lF) f00
      linarith
  -- three faces of the solid at one edge are impossible
  obtain ⟨t, ht⟩ := card_pos.1 (by omega : 0 < F.card)
  obtain ⟨i, hi, j, hj, ij, it, jt⟩ := pair t ht
  obtain ⟨g, g', y, y', gg, gi, gj, g'i, g'j, gn, g'n, hy, hy', hlast⟩ :=
    P.edge_points (k := k) (i := i) (j := j) (by omega) (Fsub hi) (Fsub hj) ij
  have gF : g ∉ F := fun h => (hlast hk (F1 hi) (F1 hj) g (Fsub h) (F1 h)).1 rfl
  have g'F : g' ∉ F := fun h => (hlast hk (F1 hi) (F1 hj) g' (Fsub h) (F1 h)).2 rfl
  have Feq : F = {i, j, t} := by
    refine (eq_of_subset_of_card_le ?_ (by rw [F3, card3 ij it jt])).symm
    intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> assumption
  have vF : ∀ a ∈ F, ⟪x a - c, yF⟫ = 1 := fun a ha => (hyF a (Fn a ha)).1 ha
  have indep : ∀ w : ℝ³, ⟪x i - c, w⟫ = 0 → ⟪x j - c, w⟫ = 0 → ⟪x t - c, w⟫ = 0 → w = 0 := by
    intro w wi wj wt
    have li : LinearIndependent ℝ (fun a : F => x a - c) := by
      rw [Fintype.linearIndependent_iff]
      intro μ hμ a
      set ν : ℕ → ℝ := fun b => if h : b ∈ F then μ ⟨b, h⟩ else 0 with hν
      have νF : ∀ b : F, ν b = μ b := fun b => by simp only [hν, dite_eq_left b.2, Subtype.coe_eta]
      have s1 : ∑ b ∈ F, ν b • (x b - c) = 0 := by
        rw [← sum_coe_sort]; simpa only [νF] using hμ
      have s0 : ∑ b ∈ F, ν b = 0 := by
        have := congrArg (fun q => ⟪q, yF⟫) s1
        simp only [sum_inner, real_inner_smul_left, inner_zero_left] at this
        rw [← this]
        exact sum_congr rfl fun b hb => by rw [vF b hb, mul_one]
      have νd : ν d = 0 := dite_eq_right dF
      have := P.affine (k := k) (by omega) ν
        (by rw [← sum_erase (T k) νd, ← hF]; exact s0)
        (by rw [← sum_erase (T k) (show ν d • (x d - c) = 0 by rw [νd, zero_smul]), ← hF]; exact s1)
        a (Fsub a.2)
      rwa [νF] at this
    have top := li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, F3, finrank_euclideanSpace_fin])
    have : (innerₛₗ ℝ w) = 0 := by
      refine LinearMap.ext_on_range top fun a => ?_
      have ha : (a : ℕ) ∈ ({i, j, t} : Finset ℕ) := Feq ▸ a.2
      simp only [mem_insert, mem_singleton] at ha
      change ⟪w, x a - c⟫ = 0
      rw [real_inner_comm]
      rcases ha with e | e | e <;> rw [e] <;> assumption
    exact inner_self_eq_zero.1 (LinearMap.congr_fun this w)
  have line : ∀ (g : ℕ) (y : ℝ³), Exposes n (fun i => x i - c) {i, j, g} y → g ∉ F →
      ⟪x i - c, y - yF⟫ = 0 ∧ ⟪x j - c, y - yF⟫ = 0 ∧ ⟪x t - c, y - yF⟫ < 0 := by
    intro g y hy gF
    have a : ⟪x i - c, y⟫ = 1 := (hy i (Fn i hi)).1 (by simp)
    have b : ⟪x j - c, y⟫ = 1 := (hy j (Fn j hj)).1 (by simp)
    have d' : ⟪x t - c, y⟫ < 1 := (hy t (Fn t ht)).2 (by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨it.symm, jt.symm, fun e => gF (e ▸ ht)⟩)
    simp only [inner_sub_right, vF i hi, vF j hj, vF t ht, a, b]
    exact ⟨sub_self _, sub_self _, by linarith⟩
  obtain ⟨a1, a2, a3⟩ := line g y hy gF
  obtain ⟨b1, b2, b3⟩ := line g' y' hy' g'F
  set s : ℝ := ⟪x t - c, y' - yF⟫ / ⟪x t - c, y - yF⟫ with hs
  have s0 : 0 < s := div_pos_of_neg_of_neg b3 a3
  have prop : y' - yF = s • (y - yF) := by
    refine sub_eq_zero.1 (indep _ ?_ ?_ ?_)
    · rw [inner_sub_right, real_inner_smul_right, a1, b1, mul_zero, sub_zero]
    · rw [inner_sub_right, real_inner_smul_right, a2, b2, mul_zero, sub_zero]
    · rw [inner_sub_right, real_inner_smul_right, hs, div_mul_cancel₀ _ a3.ne, sub_self]
  have gFs : ⟪x g - c, yF⟫ < 1 := (hyF g gn).2 gF
  have g'Fs : ⟪x g' - c, yF⟫ < 1 := (hyF g' g'n).2 g'F
  have gy : ⟪x g - c, y⟫ = 1 := (hy g gn).1 (by simp)
  have g'y' : ⟪x g' - c, y'⟫ = 1 := (hy' g' g'n).1 (by simp)
  have gy' : ⟪x g - c, y'⟫ < 1 := (hy' g gn).2 (by simp [gi, gj, gg])
  have g'y : ⟪x g' - c, y⟫ < 1 := (hy g' g'n).2 (by simp [g'i, g'j, gg.symm])
  have ev : ∀ q : ℝ³, ⟪q, y'⟫ - ⟪q, yF⟫ = s * (⟪q, y⟫ - ⟪q, yF⟫) := fun q => by
    rw [← inner_sub_right, ← inner_sub_right, prop, real_inner_smul_right]
  rcases le_or_gt s 1 with le | gt
  · have := ev (x g' - c)
    rw [g'y'] at this
    have := mul_le_mul_of_nonneg_right le (sub_pos.2 g'Fs).le
    have := mul_lt_mul_of_pos_left (show ⟪x g' - c, y⟫ - ⟪x g' - c, yF⟫ < 1 - ⟪x g' - c, yF⟫ by linarith) s0
    linarith
  · have := ev (x g - c)
    rw [gy] at this
    have := mul_lt_mul_of_pos_right gt (sub_pos.2 gFs)
    linarith

/-- A point inside the solid does not lie on a face. -/
private theorem not_on_face {t : Finset ℕ} {y q : ℝ³}
    (h : Exposes n (fun i => x i - c) t y)
    (hq : q ∈ interior (convexHull ℝ ((fun i => x i - c) '' Set.Iio n))) : ⟪q, y⟫ ≠ 1 := by
  intro e
  have y0 : y ≠ 0 := by rintro rfl; simp at e
  have := inner_lt_of_interior (S := (fun i => x i - c) '' Set.Iio n) (y := y) (m := 1)
    (by rintro v ⟨l, hl, rfl⟩; exact exposes_le h hl) y0 hq
  exact this.ne e

/-- A point inside the solid that lies in a tetrahedron is on at most one of its face planes. -/
private theorem Polar.one_zero (P : Polar n x T c V) {k : ℕ} (hk : k + 4 ≤ n) {φ : ℕ → ℝ³ →ᵃ[ℝ] ℝ}
    (C : Coords (fun i => x i - c) (T k) φ) {q : ℝ³}
    (hq : q ∈ interior (convexHull ℝ ((fun i => x i - c) '' Set.Iio n))) {d w : ℕ} (hd : d ∈ T k) (hw : w ∈ T k)
    (dw : d ≠ w) (d0 : φ d q = 0) : φ w q ≠ 0 := by
  intro w0
  have : (((T k).erase d).erase w).card = 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨dw.symm, hw⟩), card_erase_of_mem hd, card_four P.chain k hk]
  obtain ⟨i, j, ij, e⟩ := card_eq_two.1 this
  have mi : i ∈ ((T k).erase d).erase w := by rw [e]; simp
  have mj : j ∈ ((T k).erase d).erase w := by rw [e]; simp
  simp only [mem_erase] at mi mj
  obtain ⟨m, -, y, -, -, -, -, -, -, -, -, hy, -, -⟩ := P.edge_points hk mi.2.2 mj.2.2 ij
  refine not_on_face hy hq ?_
  have red : ∀ {M : Type} [AddCommMonoid M] (f : ℕ → M), f d = 0 → f w = 0 → ∑ a ∈ T k, f a = f i + f j := by
    intro M _ f fd fw
    rw [← sum_erase (T k) fd, ← sum_erase ((T k).erase d) fw, e, sum_pair ij]
  have s := C.sum q
  rw [red (fun a => φ a q) d0 w0] at s
  have cm := C.comb q
  rw [red (fun a => φ a q • (x a - c)) (by rw [d0, zero_smul]) (by rw [w0, zero_smul])] at cm
  have a : ⟪x i - c, y⟫ = 1 := (hy i (P.lt hk mi.2.2)).1 (by simp)
  have b : ⟪x j - c, y⟫ = 1 := (hy j (P.lt hk mj.2.2)).1 (by simp)
  conv_lhs => rw [← cm]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, a, b, mul_one, mul_one, s]

/-- A face plane of a tetrahedron through a point inside the solid is a shared triangle. -/
private theorem Polar.glued (P : Polar n x T c V) {k d : ℕ} (hk : k + 4 ≤ n) (hd : d ∈ T k) {φ : ℕ → ℝ³ →ᵃ[ℝ] ℝ}
    (C : Coords (fun i => x i - c) (T k) φ) {q : ℝ³}
    (hq : q ∈ interior (convexHull ℝ ((fun i => x i - c) '' Set.Iio n))) (d0 : φ d q = 0) :
    ∃ m d0, m + 5 ≤ n ∧ d0 ∈ T m ∧ T (m + 1) = insert (m + 4) ((T m).erase d0) ∧
      ((k = m ∧ d = d0) ∨ (k = m + 1 ∧ d = m + 4)) := by
  set F := (T k).erase d with hF
  have F3 : F.card = 3 := by rw [hF, card_erase_of_mem hd, card_four P.chain k hk]
  have other : ∃ j, j ≠ k ∧ j + 4 ≤ n ∧ F ⊆ T j := by
    by_contra cn
    have uniq : ∃! j, j + 4 ≤ n ∧ F ⊆ T j := by
      refine ⟨k, ⟨hk, erase_subset _ _⟩, fun j hj => ?_⟩
      by_contra c
      exact cn ⟨j, c, hj⟩
    obtain ⟨ψ, hψ⟩ := P.chain.2.2.2 F F3 uniq
    have Fn : ∀ i ∈ F, i < n := fun i hi => P.lt hk (mem_of_mem_erase hi)
    obtain ⟨y, hy⟩ := P.exposes F3 (Minimality.TriangularShadow.exists_isFaceNormal Fn ⟨ψ, hψ⟩)
    refine not_on_face hy hq ?_
    have s := C.sum q
    rw [← sum_erase (T k) (f := fun a => φ a q) d0, ← hF] at s
    have cm := C.comb q
    rw [← sum_erase (T k) (f := fun a => φ a q • (x a - c)) (a := d) (by rw [d0, zero_smul]), ← hF] at cm
    conv_lhs => rw [← cm, sum_inner]
    rw [← s]
    refine sum_congr rfl fun a ha => ?_
    have : ⟪x a - c, y⟫ = 1 := (hy a (Fn a ha)).1 ha
    rw [real_inner_smul_left, this, mul_one]
  obtain ⟨j, jk, jn, Fj⟩ := other
  have Fk : F ⊆ T k := erase_subset _ _
  have mid : ∀ m, (k ≤ m ∧ m ≤ j) → F ⊆ T m := fun m hm i hi =>
    between P.chain (Fk hi) (Fj hi) hm.1 hm.2 jn
  have mid' : ∀ m, (j ≤ m ∧ m ≤ k) → F ⊆ T m := fun m hm i hi =>
    between P.chain (Fj hi) (Fk hi) hm.1 hm.2 hk
  rcases lt_or_gt_of_ne jk with lt | gt
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨d', hd', -, e⟩ := P.chain.2.2.1 m (by omega)
    have Fm : F ⊆ T m := mid' m ⟨by omega, by omega⟩
    have old : ∀ a ∈ F, a ≠ m + 4 := fun a ha h => by
      have := P.chain.lt m (by omega) a (Fm ha); omega
    have Fsub : F ⊆ (T m).erase d' := fun a ha => by
      have := Fk ha
      rw [e, mem_insert] at this
      exact this.resolve_left (old a ha)
    have eq : F = (T m).erase d' := eq_of_subset_of_card_le Fsub (by
      rw [F3, card_erase_of_mem hd', card_four P.chain m (by omega)])
    refine ⟨m, d', by omega, hd', e, Or.inr ⟨rfl, ?_⟩⟩
    have : m + 4 ∈ T (m + 1) := by rw [e]; exact mem_insert_self _ _
    by_contra c
    exact old _ (mem_erase.2 ⟨Ne.symm c, this⟩) rfl
  · obtain ⟨d', hd', -, e⟩ := P.chain.2.2.1 k (by omega)
    have F1 : F ⊆ T (k + 1) := mid (k + 1) ⟨by omega, by omega⟩
    have old : ∀ a ∈ F, a ≠ k + 4 := fun a ha h => by
      have := P.chain.lt k hk a (Fk ha); omega
    have Fsub : F ⊆ (T k).erase d' := fun a ha => by
      have := F1 ha
      rw [e, mem_insert] at this
      exact this.resolve_left (old a ha)
    have eq : F = (T k).erase d' := eq_of_subset_of_card_le Fsub (by
      rw [F3, card_erase_of_mem hd', card_four P.chain k hk])
    refine ⟨k, d', by omega, hd', e, Or.inl ⟨rfl, ?_⟩⟩
    by_contra c
    have : d ∈ F := by rw [eq]; exact mem_erase.2 ⟨c, hd⟩
    exact notMem_erase d (T k) this

/-- **The tetrahedra cover the solid.** -/
private theorem Polar.cover (P : Polar n x T c V) :
    ∃ k, k + 4 ≤ n ∧ (0 : ℝ³) ∈ convexHull ℝ ((fun i => x i - c) '' (T k)) := by
  set z : ℕ → ℝ³ := fun i => x i - c with hz
  set I := interior (convexHull ℝ (z '' Set.Iio n)) with hI
  set U : Set ℝ³ := ⋃ k ∈ range (n - 3), convexHull ℝ (z '' (T k)) with hU
  have n4 := P.chain.1
  have memU : ∀ {k q}, k + 4 ≤ n → q ∈ convexHull ℝ (z '' (T k)) → q ∈ U := fun {k q} hk hq =>
    Set.mem_biUnion (x := k) (mem_coe.2 (mem_range.2 (by omega))) hq
  have subU : ∀ {k}, k + 4 ≤ n → convexHull ℝ (z '' (T k)) ⊆ U := fun hk q hq => memU hk hq
  have closed : IsClosed U :=
    (range (n - 3)).finite_toSet.isClosed_biUnion fun k _ =>
      ((T k).finite_toSet.image z).isClosed_convexHull ℝ
  have subI : ∀ {k}, k + 4 ≤ n → convexHull ℝ (z '' (T k)) ⊆ convexHull ℝ (z '' Set.Iio n) := fun hk =>
    convexHull_mono (Set.image_mono fun i hi => P.lt hk hi)
  have openU : I ⊆ interior U ∪ Uᶜ := by
    intro q hq
    by_cases qU : q ∈ U
    swap
    · exact Or.inr qU
    refine Or.inl ?_
    rw [hU] at qU
    obtain ⟨k, hk, qk⟩ := Set.mem_iUnion₂.1 qU
    have kn : k + 4 ≤ n := by have := mem_range.1 hk; omega
    obtain ⟨φ, C⟩ := P.coords kn
    have nonneg := C.hull.1 qk
    by_cases pos : ∀ i ∈ T k, 0 < φ i q
    · have op : IsOpen {p : ℝ³ | ∀ i ∈ T k, 0 < φ i p} := by
        simp only [Set.ofPred_forall]
        exact isOpen_biInter_finset fun i _ =>
          isOpen_lt continuous_const (φ i).continuous_of_finiteDimensional
      exact interior_maximal (fun p hp => memU kn (C.hull.2 fun i hi => (hp i hi).le)) op pos
    push Not at pos
    obtain ⟨d, hd, d0⟩ := pos
    have d0 : φ d q = 0 := le_antisymm d0 (nonneg d hd)
    have others : ∀ w ∈ T k, w ≠ d → 0 < φ w q := fun w hw wd =>
      lt_of_le_of_ne (nonneg w hw) (P.one_zero kn C hq hd hw wd.symm d0).symm
    obtain ⟨m, e, mn, he, hT, which⟩ := P.glued kn hd C hq d0
    obtain ⟨φ0, C0⟩ := P.coords (k := m) (by omega)
    obtain ⟨φ1, C1⟩ := P.coords (k := m + 1) (by omega)
    have opp := P.opposite mn he hT C0
    set F := (T m).erase e with hF
    have eF : m + 4 ∉ F := fun h => by
      have := P.chain.lt m (by omega) _ (mem_of_mem_erase h); omega
    have e1 : m + 4 ∈ T (m + 1) := by rw [hT]; exact mem_insert_self _ _
    have F1 : ∀ i ∈ F, i ∈ T (m + 1) := fun i hi => by rw [hT]; exact mem_insert_of_mem hi
    have Fsub : ∀ i ∈ F, i ∈ T m := fun i hi => mem_of_mem_erase hi
    -- the two coordinates across the triangle are proportional
    have prop : ∀ p, φ0 e p = φ1 (m + 4) p * φ0 e (z (m + 4)) := by
      intro p
      rw [C1.affine (φ0 e) p, hT, sum_insert eF]
      rw [sum_eq_zero fun i hi => by
        rw [C0.vertex he (Fsub i hi), ite_eq_right (ne_of_mem_erase hi), mul_zero], add_zero]
    have same : ∀ p, φ0 e p = 0 → ∀ i ∈ F, φ1 i p = φ0 i p := by
      intro p p0 i hi
      have p1 : φ1 (m + 4) p = 0 := by
        have := prop p
        rw [p0] at this
        exact (mul_eq_zero.1 this.symm).resolve_right opp.ne
      have s : ∑ a ∈ F, φ0 a p = 1 := by rw [hF, sum_erase (f := fun a => φ0 a p) _ p0]; exact C0.sum p
      have cm : ∑ a ∈ F, φ0 a p • z a = p := by
        rw [hF, sum_erase (f := fun a => φ0 a p • z a) _ (by rw [p0, zero_smul])]; exact C0.comb p
      set w : ℕ → ℝ := fun a => if a = m + 4 then 0 else φ0 a p with hw
      have wF : ∀ a ∈ F, w a = φ0 a p := fun a ha => ite_eq_right fun h => eF (by rw [← h]; exact ha)
      have we : w (m + 4) = 0 := ite_eq_left rfl
      have := C1.uniq w (by rw [hT, sum_insert eF, we, zero_add, sum_congr rfl wF, s]) i (F1 i hi)
      rw [hT, sum_insert eF, we, zero_smul, zero_add, sum_congr rfl fun a ha => by rw [wF a ha], cm, wF i hi] at this
      exact this
    have both : φ0 e q = 0 ∧ ∀ i ∈ F, 0 < φ0 i q ∧ 0 < φ1 i q := by
      rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have eqφ : ∀ i ∈ T k, φ i q = φ0 i q := fun i hi => by
          have := C0.uniq (fun a => φ a q) (C.sum q) i hi
          rw [C.comb q] at this
          exact this.symm
        have q0 : φ0 d q = 0 := by rw [← eqφ d hd]; exact d0
        refine ⟨q0, fun i hi => ?_⟩
        have p := others i (Fsub i hi) (ne_of_mem_erase hi)
        rw [eqφ i (Fsub i hi)] at p
        exact ⟨p, by rw [same q q0 i hi]; exact p⟩
      · have eqφ : ∀ i ∈ T (m + 1), φ i q = φ1 i q := fun i hi => by
          have := C1.uniq (fun a => φ a q) (C.sum q) i hi
          rw [C.comb q] at this
          exact this.symm
        have q1 : φ1 (m + 4) q = 0 := by rw [← eqφ _ e1]; exact d0
        have q0 : φ0 e q = 0 := by rw [prop, q1, zero_mul]
        refine ⟨q0, fun i hi => ?_⟩
        have p := others i (F1 i hi) (fun c => eF (c ▸ hi))
        rw [eqφ i (F1 i hi), same q q0 i hi] at p
        exact ⟨p, by rw [same q q0 i hi]; exact p⟩
    have op : IsOpen {p : ℝ³ | ∀ i ∈ F, 0 < φ0 i p ∧ 0 < φ1 i p} := by
      simp only [Set.ofPred_forall, Set.ofPred_and]
      exact isOpen_biInter_finset fun i _ =>
        (isOpen_lt continuous_const (φ0 i).continuous_of_finiteDimensional).inter
          (isOpen_lt continuous_const (φ1 i).continuous_of_finiteDimensional)
    refine interior_maximal (fun p hp => ?_) op both.2
    rcases le_total 0 (φ0 e p) with s | s
    · refine subU (k := m) (by omega) (C0.hull.2 fun i hi => ?_)
      by_cases c : i = e
      · rw [c]; exact s
      · exact (hp i (mem_erase.2 ⟨c, hi⟩)).1.le
    · refine subU (k := m + 1) (by omega) (C1.hull.2 fun i hi => ?_)
      rw [hT, mem_insert] at hi
      rcases hi with rfl | hi
      · rw [prop] at s
        exact nonneg_of_mul_nonpos_left s opp
      · exact (hp i hi).2.le
  have some : (I ∩ interior U).Nonempty := by
    obtain ⟨φ, C⟩ := P.coords (k := 0) n4
    set q : ℝ³ := ∑ i ∈ T 0, (1 / 4 : ℝ) • z i with hq
    have c4 := card_four P.chain 0 n4
    have s : ∑ i ∈ T 0, (1 / 4 : ℝ) = 1 := by rw [sum_const, c4]; norm_num
    have pos : ∀ i ∈ T 0, 0 < φ i q := fun i hi => by
      rw [hq, C.uniq (fun _ => 1 / 4) s i hi]; norm_num
    have op : IsOpen {p : ℝ³ | ∀ i ∈ T 0, 0 < φ i p} := by
      simp only [Set.ofPred_forall]
      exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (φ i).continuous_of_finiteDimensional
    have sub : {p : ℝ³ | ∀ i ∈ T 0, 0 < φ i p} ⊆ convexHull ℝ (z '' (T 0)) := fun p hp =>
      C.hull.2 fun i hi => (hp i hi).le
    exact ⟨q, interior_maximal (sub.trans (subI n4)) op pos, interior_maximal (sub.trans (subU n4)) op pos⟩
  have all : I ⊆ interior U :=
    (convex_convexHull ℝ (z '' Set.Iio n)).interior.isPreconnected.subset_left_of_subset_union isOpen_interior
      closed.isOpen_compl (Set.disjoint_compl_right_iff_subset.2 interior_subset) openU some
  have : (0 : ℝ³) ∈ U := interior_subset (all P.center)
  rw [hU] at this
  obtain ⟨k, hk, h0⟩ := Set.mem_iUnion₂.1 this
  exact ⟨k, by have := mem_range.1 hk; omega, h0⟩

/-- The faces of a tetrahedron next to a shared triangle through the center. -/
private theorem Polar.twoFaces (P : Polar n x T c V) {k e i j l : ℕ} (hk : k + 4 ≤ n) (he : e ∈ T k)
    (hF : (T k).erase e = {i, j, l}) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (no : ∀ y, ¬Exposes n (fun i => x i - c) {i, j, l} y) :
    TwoFaces V (x i - c) (x j - c) (x l - c) (x e - c) := by
  obtain ⟨a, b, d, g, ab, ad, ag, bd, bg, dg, hT, fd, fg⟩ := two_faces P.chain hk
  have mem : a ∈ T k ∧ b ∈ T k ∧ d ∈ T k ∧ g ∈ T k := by rw [hT]; simp
  have lt : ∀ w ∈ T k, w < n := fun w hw => P.lt hk hw
  have lt3 : ∀ w ∈ T k, ∀ i ∈ ({a, b, w} : Finset ℕ), i < n := fun w hw i hi => by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [lt _ mem.1, lt _ mem.2.1, lt _ hw]
  obtain ⟨y, hy⟩ := P.exposes (card3 ab ad bd) fd
  obtain ⟨y', hy'⟩ := P.exposes (card3 ab ag bg) fg
  have em : i ∈ (T k).erase e ∧ j ∈ (T k).erase e ∧ l ∈ (T k).erase e := by rw [hF]; simp
  have ei : i ≠ e ∧ i ∈ T k := mem_erase.1 em.1
  have ej : j ≠ e ∧ j ∈ T k := mem_erase.1 em.2.1
  have el : l ≠ e ∧ l ∈ T k := mem_erase.1 em.2.2
  have eab : e = a ∨ e = b := by
    have bad : ∀ (w w' : ℕ) (y : ℝ³), e = w → T k = {a, b, w', w} → a ≠ w → b ≠ w → w' ≠ w →
        Exposes n (fun i => x i - c) {a, b, w'} y → False := by
      intro w w' y ew eT aw bw w'w hy
      have : ({a, b, w'} : Finset ℕ) = {i, j, l} := by
        rw [← hF, ew, eT]
        ext v
        simp only [mem_insert, mem_singleton, mem_erase]
        constructor
        · rintro (rfl | rfl | rfl)
          exacts [⟨aw, Or.inl rfl⟩, ⟨bw, Or.inr (Or.inl rfl)⟩, ⟨w'w, Or.inr (Or.inr (Or.inl rfl))⟩]
        · rintro ⟨h, rfl | rfl | rfl | rfl⟩
          exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), absurd rfl h]
      exact no y (this ▸ hy)
    have := he
    rw [hT] at this
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (bad d g y' h (by rw [hT, pair_comm]) ad bd dg.symm hy').elim
    · exact (bad g d y h hT ag bg dg hy).elim
  -- both faces contain `e`: each is `e` with two corners of the triangle
  have face : ∀ (w : ℕ) (y : ℝ³), w ∈ T k → a ≠ w → b ≠ w → Exposes n (fun i => x i - c) {a, b, w} y →
      ∃ p q, e ∈ ({a, b} : Finset ℕ) ∧ ({p, q} : Finset ℕ) = ({a, b, w} : Finset ℕ).erase e ∧
        Face V (x p - c) (x q - c) (x e - c) := by
    intro w y hw aw bw hy
    have ew : e ≠ w := by rcases eab with h | h <;> rw [h] <;> assumption
    have mem_e : e ∈ ({a, b, w} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]; tauto
    have : (({a, b, w} : Finset ℕ).erase e).card = 2 := by
      rw [card_erase_of_mem mem_e, card3 ab aw bw]
    obtain ⟨p, q, -, epq⟩ := card_eq_two.1 this
    have mp : p ∈ ({a, b, w} : Finset ℕ).erase e := by rw [epq]; simp
    have mq : q ∈ ({a, b, w} : Finset ℕ).erase e := by rw [epq]; simp
    have eq : ({p, q, e} : Finset ℕ) = {a, b, w} := by
      rw [← insert_erase mem_e, epq]
      ext v; simp only [mem_insert, mem_singleton]; tauto
    refine ⟨p, q, by simpa using eab, epq.symm, ?_⟩
    exact P.face (a := p) (b := q) (d := e) (eq ▸ hy) (lt3 w hw _ (mem_of_mem_erase mp))
      (lt3 w hw _ (mem_of_mem_erase mq)) (lt e he)
  obtain ⟨p, q, -, pq, f⟩ := face d y mem.2.2.1 ad bd hy
  obtain ⟨p', q', -, pq', f'⟩ := face g y' mem.2.2.2 ag bg hy'
  have sub : ∀ w ∈ T k, a ≠ w → b ≠ w → ({a, b, w} : Finset ℕ).erase e ⊆ {i, j, l} := by
    intro w hw aw bw v hv
    rw [← hF]
    rw [mem_erase] at hv ⊢
    refine ⟨hv.1, ?_⟩
    have := hv.2
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl
    exacts [mem.1, mem.2.1, hw]
  have ne : ({p, q} : Finset ℕ) ≠ {p', q'} := by
    rw [pq, pq']
    intro h
    have ew : e ≠ d := by rcases eab with h | h <;> rw [h] <;> assumption
    have : d ∈ ({a, b, d} : Finset ℕ).erase e := mem_erase.2 ⟨ew.symm, by simp⟩
    rw [h, mem_erase] at this
    have := this.2
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    exacts [ad h.symm, bd h.symm, dg h]
  -- the pairs of corners of the triangle
  have pairs : ∀ p q : ℕ, p ≠ q → ({p, q} : Finset ℕ) ⊆ {i, j, l} → Face V (x p - c) (x q - c) (x e - c) →
      (({p, q} : Finset ℕ) = {i, l} ∧ Face V (x i - c) (x l - c) (x e - c)) ∨
      (({p, q} : Finset ℕ) = {j, l} ∧ Face V (x j - c) (x l - c) (x e - c)) ∨
      (({p, q} : Finset ℕ) = {i, j} ∧ Face V (x i - c) (x j - c) (x e - c)) := by
    intro p q npq s f
    have mp : p ∈ ({i, j, l} : Finset ℕ) := s (by simp)
    have mq : q ∈ ({i, j, l} : Finset ℕ) := s (by simp)
    have sw : ∀ {u v w : ℝ³}, Face V u v w → Face V v u w := fun ⟨v, hv, h1, h2, h3⟩ => ⟨v, hv, h2, h1, h3⟩
    simp only [mem_insert, mem_singleton] at mp mq
    rcases mp with rfl | rfl | rfl <;> rcases mq with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl npq
      | exact Or.inl ⟨rfl, f⟩
      | exact Or.inr (Or.inl ⟨rfl, f⟩)
      | exact Or.inr (Or.inr ⟨rfl, f⟩)
      | exact Or.inl ⟨pair_comm _ _, sw f⟩
      | exact Or.inr (Or.inl ⟨pair_comm _ _, sw f⟩)
      | exact Or.inr (Or.inr ⟨pair_comm _ _, sw f⟩)
  have two : ∀ w ∈ T k, a ≠ w → b ≠ w → ∀ p q : ℕ, ({p, q} : Finset ℕ) = ({a, b, w} : Finset ℕ).erase e → p ≠ q := by
    intro w hw aw bw p q h e'
    have ew : e ≠ w := by rcases eab with h | h <;> rw [h] <;> assumption
    have mem_e : e ∈ ({a, b, w} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]; tauto
    have := congrArg Finset.card h
    rw [card_erase_of_mem mem_e, card3 ab aw bw, e'] at this
    simp at this
  have A := pairs p q (two d mem.2.2.1 ad bd p q pq) (pq ▸ sub d mem.2.2.1 ad bd) f
  have B := pairs p' q' (two g mem.2.2.2 ag bg p' q' pq') (pq' ▸ sub g mem.2.2.2 ag bg) f'
  unfold TwoFaces
  rcases A with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases B with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
  all_goals first
    | exact absurd (a1.trans b1.symm) ne
    | tauto

private theorem Polar.locallyRupert (P : Polar n x T c V) : IsLocallyRupert V := by
  obtain ⟨k, kn, h0⟩ := P.cover
  obtain ⟨φ, C⟩ := P.coords kn
  have nonneg := C.hull.1 h0
  by_cases pos : ∀ i ∈ T k, 0 < φ i 0
  · -- the center is inside the tetrahedron
    obtain ⟨a, b, d, g, ab, ad, ag, bd, bg, dg, hT, fd, fg⟩ := two_faces P.chain kn
    have mem : a ∈ T k ∧ b ∈ T k ∧ d ∈ T k ∧ g ∈ T k := by rw [hT]; simp
    have la := P.lt kn mem.1
    have lb := P.lt kn mem.2.1
    have ld := P.lt kn mem.2.2.1
    have lg := P.lt kn mem.2.2.2
    have sum4 : ∀ {M : Type} [AddCommMonoid M] (f : ℕ → M), ∑ i ∈ T k, f i = f d + f g + f a + f b := by
      intro M _ f
      rw [hT, sum_insert (by simp [ab, ad, ag]), sum_insert (by simp [bd, bg]), sum_pair dg]
      abel
    have rel := C.comb 0
    rw [sum4] at rel
    obtain ⟨y, hy⟩ := P.exposes (card3 ab ad bd) fd
    obtain ⟨y', hy'⟩ := P.exposes (card3 ab ag bg) fg
    have e1 : ({d, a, b} : Finset ℕ) = {a, b, d} := by
      ext; simp only [mem_insert, mem_singleton]; tauto
    have e2 : ({g, a, b} : Finset ℕ) = {a, b, g} := by
      ext; simp only [mem_insert, mem_singleton]; tauto
    refine isLocallyRupert_of_mem_tetrahedron P.indep (a := x d - c) (b := x g - c) (r := x a - c) (s := x b - c)
      (pos d mem.2.2.1) (pos g mem.2.2.2) (pos a mem.1) (pos b mem.2.1) rel ?_
      (fun v hv => ⟨P.le hv ld, P.le hv lg, P.le hv la, P.le hv lb⟩)
      (P.edge kn mem.2.2.1 mem.2.2.2 dg) (P.face (e1 ▸ hy) ld la lb) (P.face (e2 ▸ hy') lg la lb)
    intro w wd wg wa
    have zero : ∀ i ∈ T k, ⟪x i - c, w⟫ = 0 := by
      have wb : ⟪x b - c, w⟫ = 0 := by
        have := congrArg (fun q => ⟪q, w⟫) rel
        simp only [inner_add_left, real_inner_smul_left, inner_zero_left, wd, wg, wa, mul_zero, zero_add] at this
        exact (mul_eq_zero.1 this).resolve_left (pos b mem.2.1).ne'
      intro i hi
      rw [hT] at hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> assumption
    refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
    conv_lhs => arg 2; rw [← C.comb w]
    rw [sum_inner]
    exact sum_eq_zero fun i hi => by rw [real_inner_smul_left, zero i hi, mul_zero]
  · -- the center is in a shared triangle
    push Not at pos
    obtain ⟨d, hd, d0⟩ := pos
    have d0 : φ d 0 = 0 := le_antisymm d0 (nonneg d hd)
    have others : ∀ w ∈ T k, w ≠ d → 0 < φ w 0 := fun w hw wd =>
      lt_of_le_of_ne (nonneg w hw) (P.one_zero kn C P.center hd hw wd.symm d0).symm
    obtain ⟨m, e, mn, he, hT, which⟩ := P.glued kn hd C P.center d0
    obtain ⟨φ0, C0⟩ := P.coords (k := m) (by omega)
    have opp := P.opposite mn he hT C0
    set F := (T m).erase e with hF
    have F3 : F.card = 3 := by rw [hF, card_erase_of_mem he, card_four P.chain m (by omega)]
    have eF : m + 4 ∉ F := fun h => by
      have := P.chain.lt m (by omega) _ (mem_of_mem_erase h); omega
    have e1 : m + 4 ∈ T (m + 1) := by rw [hT]; exact mem_insert_self _ _
    have F1 : ∀ i ∈ F, i ∈ T (m + 1) := fun i hi => by rw [hT]; exact mem_insert_of_mem hi
    have Fsub : ∀ i ∈ F, i ∈ T m := fun i hi => mem_of_mem_erase hi
    have Fn : ∀ i ∈ F, i < n := fun i hi => P.lt (k := m) (by omega) (Fsub i hi)
    -- the weights of the center on the triangle
    obtain ⟨w, wpos, wsum, wcomb, q0⟩ : ∃ w : ℕ → ℝ, (∀ i ∈ F, 0 < w i) ∧ ∑ i ∈ F, w i = 1 ∧
        ∑ i ∈ F, w i • (x i - c) = 0 ∧ φ0 e 0 = 0 := by
      have Fk : F = (T k).erase d := by
        rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [hT, erase_insert eF]
      have s : ∑ i ∈ F, φ i 0 = 1 := by rw [Fk, sum_erase (f := fun a => φ a 0) _ d0]; exact C.sum 0
      have cm : ∑ i ∈ F, φ i 0 • (x i - c) = 0 := by
        rw [Fk, sum_erase (f := fun a => φ a 0 • (x a - c)) _ (by rw [d0, zero_smul])]; exact C.comb 0
      refine ⟨fun i => φ i 0, fun i hi => ?_, s, cm, ?_⟩
      · rw [Fk, mem_erase] at hi
        exact others i hi.2 hi.1
      · have := congrArg (φ0 e) cm
        rw [C0.affine (φ0 e) (∑ i ∈ F, φ i 0 • (x i - c))] at this
        rw [← this, sum_eq_zero]
        intro j hj
        by_cases c : j ∈ F
        · rw [C0.vertex he hj, ite_eq_right (ne_of_mem_erase c), mul_zero]
        · have je : j = e := by
            by_contra h
            exact c (mem_erase.2 ⟨h, hj⟩)
          have u := C0.uniq (fun a => if a = e then 0 else φ a 0) (by
            rw [← sum_erase (T m) (a := e) (by simp), ← hF,
              sum_congr rfl fun a ha => ite_eq_right (ne_of_mem_erase ha), s])
            e he
          rw [← sum_erase (T m) (a := e) (by simp), ← hF,
            sum_congr rfl fun a ha => by rw [ite_eq_right (ne_of_mem_erase ha)], cm, ite_eq_left rfl] at u
          rw [cm, je, u, zero_mul]
    obtain ⟨i, j, l, ij, il, jl, Fe⟩ := card_eq_three.1 F3
    have mi : i ∈ F := by rw [Fe]; simp
    have mj : j ∈ F := by rw [Fe]; simp
    have ml : l ∈ F := by rw [Fe]; simp
    have sum3 : ∀ {M : Type} [AddCommMonoid M] (f : ℕ → M), ∑ a ∈ F, f a = f i + f j + f l := by
      intro M _ f
      rw [Fe, sum_insert (by simp [ij, il]), sum_pair jl, add_assoc]
    rw [sum3] at wsum wcomb
    have no : ∀ y, ¬Exposes n (fun i => x i - c) {i, j, l} y := by
      intro y hy
      refine not_on_face hy P.center ?_
      exfalso
      have := congrArg (fun q => ⟪q, y⟫) wcomb
      have a : ⟪x i - c, y⟫ = 1 := (hy i (Fn i mi)).1 (by simp)
      have b : ⟪x j - c, y⟫ = 1 := (hy j (Fn j mj)).1 (by simp)
      have d' : ⟪x l - c, y⟫ = 1 := (hy l (Fn l ml)).1 (by simp)
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left, a, b, d', mul_one] at this
      linarith
    -- the normal of the triangle
    set u : ℝ³ := (InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap (φ0 e).linear) with hu
    have fu : ∀ q, ⟪q, u⟫ = φ0 e q := fun q => by
      rw [real_inner_comm, hu, InnerProductSpace.toDual_symm_apply]
      have := congrFun (φ0 e).decomp q
      rw [this, Pi.add_apply, q0, add_zero]
      rfl
    have uF : ∀ a ∈ F, ⟪x a - c, u⟫ = 0 := fun a ha => by
      rw [fu, C0.vertex he (Fsub a ha), ite_eq_right (ne_of_mem_erase ha)]
    have ue : ⟪x e - c, u⟫ = 1 := by rw [fu, C0.vertex he he, ite_eq_left rfl]
    have span : ∀ q, ⟪x i - c, q⟫ = 0 → ⟪x j - c, q⟫ = 0 → ∃ t : ℝ, q = t • u := by
      intro q qi qj
      have ql : ⟪x l - c, q⟫ = 0 := by
        have := congrArg (fun v => ⟪v, q⟫) wcomb
        simp only [inner_add_left, real_inner_smul_left, inner_zero_left, qi, qj, mul_zero, zero_add] at this
        exact (mul_eq_zero.1 this).resolve_left (wpos l ml).ne'
      refine ⟨⟪x e - c, q⟫, sub_eq_zero.1 ?_⟩
      set r := q - ⟪x e - c, q⟫ • u with hr
      have zero : ∀ a ∈ T m, ⟪x a - c, r⟫ = 0 := by
        intro a ha
        by_cases ae : a = e
        · rw [ae, hr, inner_sub_right, real_inner_smul_right, ue, mul_one, sub_self]
        · have aF : a ∈ F := mem_erase.2 ⟨ae, ha⟩
          have : ⟪x a - c, q⟫ = 0 := by
            have h := aF
            rw [Fe] at h
            simp only [mem_insert, mem_singleton] at h
            rcases h with h | h | h <;> rw [h] <;> assumption
          rw [hr, inner_sub_right, real_inner_smul_right, this, uF a aF, mul_zero, sub_zero]
      refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
      conv_lhs => arg 2; rw [← C0.comb r]
      rw [sum_inner]
      exact sum_eq_zero fun a ha => by rw [real_inner_smul_left, zero a ha, mul_zero]
    have en := P.lt (k := m) (by omega) he
    have newn := P.lt (k := m + 1) (by omega) e1
    have below : TwoFaces V (x i - c) (x j - c) (x l - c) (x (m + 4) - c) :=
      P.twoFaces (k := m + 1) (by omega) e1 (by rw [hT, erase_insert eF, Fe]) ij il jl no
    have above : TwoFaces V (x i - c) (x j - c) (x l - c) (x e - c) :=
      P.twoFaces (k := m) (by omega) he (by rw [← hF, Fe]) ij il jl no
    exact isLocallyRupert_of_mem_triangle P.indep (a := x i - c) (b := x j - c) (c := x l - c) (u := u)
      (x := x (m + 4) - c) (y := x e - c) (wpos i mi) (wpos j mj) (wpos l ml) wcomb span (uF i mi) (uF j mj)
      (fun v hv => ⟨P.le hv (Fn i mi), P.le hv (Fn j mj), P.le hv (Fn l ml), P.le hv newn, P.le hv en⟩)
      (by rw [fu]; exact opp) (by rw [ue]; exact one_pos)
      (P.edge (k := m) (by omega) (Fsub i mi) (Fsub j mj) ij)
      (P.edge (k := m) (by omega) (Fsub i mi) (Fsub l ml) il)
      (P.edge (k := m) (by omega) (Fsub j mj) (Fsub l ml) jl) below above

end

/-- **The polar of a chain of tetrahedra is locally Rupert**, for every center inside the chain. -/
theorem polarOfATetrahedronChain_isLocallyRupert (n : ℕ) (x : ℕ → ℝ³) (T : ℕ → Finset ℕ)
    (h : IsTetrahedronChain n x T) (c : ℝ³) (hc : c ∈ interior (convexHull ℝ (x '' Set.Iio n))) (V : Finset ℝ³)
    (hV : ConvexIndependent ℝ ((↑) : V → ℝ³))
    (hD : convexHull ℝ (V : Set ℝ³) = {y | ∀ i < n, ⟪x i - c, y⟫ ≤ 1}) : IsLocallyRupert V := by
  refine Polar.locallyRupert (n := n) (x := x) (T := T) (c := c) ⟨h, ?_, hV, hD⟩
  have e : (fun i => x i - c) '' Set.Iio n = (Homeomorph.addLeft (-c)) '' (x '' Set.Iio n) := by
    rw [Set.image_image]
    exact Set.image_congr fun i _ => (neg_add_eq_sub _ _).symm
  have e2 : convexHull ℝ ((Homeomorph.addLeft (-c)) '' (x '' Set.Iio n))
      = (Homeomorph.addLeft (-c)) '' convexHull ℝ (x '' Set.Iio n) :=
    ((AffineEquiv.constVAdd ℝ ℝ³ (-c)).toAffineMap.image_convexHull (x '' Set.Iio n)).symm
  rw [e, e2, ← Homeomorph.image_interior]
  exact ⟨c, hc, by simp⟩

end Minimality.PolarChain
