module

public import MinimalityExtra.TricappedWideAngle
public import MinimalityExtra.HubRim

/-!
# A turn about a side of the base of a tetrahedron with three caps

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023`, `6` on `013`. `side12` gives conditions at the side `12` of the base such that the solid is locally Rupert.

* `higher`: If `1` and `2` are level, and `3` is lower than they are and not higher than the hub, then `5` or `6` is higher than `3`.
* `tilted`: The outlines of a generic view in which the hub follows after `1` or `4`. The path from `2` to the hub goes through some of the vertices `5`, `3`, `6`, in seven possible ways.
  Each vertex on it has a higher neighbor (for `3` between `5` and `6` this is `higher`), so there is only one peak.
* `View.opens`: At a view perpendicular to `12`, there is such an outline next to the view, or all corners have their feet between `1` and `2`. Then the solid can turn about `12`.
* `side12`: The view is perpendicular to the plane `012`, with a small tilt.
* `perpendicular12`: If the three outer faces at the base are perpendicular to it, the conditions hold at each side with two acute angles.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra

namespace Minimality.SideWall

open TricappedViews (inner3 eventually_pos gram det3_eq_zero on off off' le Side side triangular Solid outer_perm s12 s23)
open WideAngle (expand quadrants cap_hidden heights acute rot)

/-! ### Linear algebra -/

/-- Coordinates in an orthogonal basis. -/
theorem basis {d u w : ℝ³} (d0 : d ≠ 0) (u0 : u ≠ 0) (w0 : w ≠ 0) (du : ⟪d, u⟫ = 0) (dw : ⟪d, w⟫ = 0) (uw : ⟪u, w⟫ = 0) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ ∀ m y : ℝ³, ⟪m, y⟫ = a * (⟪m, d⟫ * ⟪d, y⟫) + b * (⟪m, u⟫ * ⟪u, y⟫) + c * (⟪m, w⟫ * ⟪w, y⟫) := by
  have dd := real_inner_self_pos.2 d0
  have uu := real_inner_self_pos.2 u0
  have ww := real_inner_self_pos.2 w0
  refine ⟨⟪d, d⟫⁻¹, ⟪u, u⟫⁻¹, ⟪w, w⟫⁻¹, inv_pos.2 dd, inv_pos.2 uu, inv_pos.2 ww, fun m y => ?_⟩
  have wd : ⟪w, d⟫ = 0 := by rw [real_inner_comm]; exact dw
  have wu : ⟪w, u⟫ = 0 := by rw [real_inner_comm]; exact uw
  set c := cross d u
  have e1 := expand d u m y du
  have e2 : ∀ y, ⟪d, d⟫ * ⟪u, u⟫ * ⟪w, y⟫ = ⟪c, w⟫ * ⟪c, y⟫ := fun y => by rw [expand d u w y du, wd, wu]; ring
  have ew := e2 w
  have em := e2 m
  have ey := e2 y
  have k : ⟪w, w⟫ * (⟪c, m⟫ * ⟪c, y⟫) = ⟪d, d⟫ * ⟪u, u⟫ * (⟪w, m⟫ * ⟪w, y⟫) := by
    have h0 : (⟪d, d⟫ * ⟪u, u⟫) * (⟪w, w⟫ * (⟪c, m⟫ * ⟪c, y⟫) - ⟪d, d⟫ * ⟪u, u⟫ * (⟪w, m⟫ * ⟪w, y⟫)) = 0 := by
      linear_combination (⟪c, m⟫ * ⟪c, y⟫) * ew - (⟪d, d⟫ * ⟪u, u⟫ * ⟪w, y⟫) * em - (⟪c, w⟫ * ⟪c, m⟫) * ey
    linarith only [(mul_eq_zero.1 h0).resolve_left (mul_pos dd uu).ne']
  rw [real_inner_comm m w] at k
  field_simp
  linear_combination ⟪w, w⟫ * e1 + k

/-- Three linear functions in the plane, and three points. Each function is zero at one point and negative at the two others. -/
theorem three {u m₁ m₂ m₃ p₁ p₂ p₃ : ℝ³} (hu : u ≠ 0) (h1 : ⟪m₁, u⟫ = 0) (h2 : ⟪m₂, u⟫ = 0) (h3 : ⟪m₃, u⟫ = 0) (a1 : ⟪m₁, p₁⟫ = 0) (a2 : ⟪m₁, p₂⟫ < 0)
    (a3 : ⟪m₁, p₃⟫ < 0) (b1 : ⟪m₂, p₁⟫ < 0) (b2 : ⟪m₂, p₂⟫ = 0) (b3 : ⟪m₂, p₃⟫ < 0) (c1 : ⟪m₃, p₁⟫ < 0) (c2 : ⟪m₃, p₂⟫ < 0) (c3 : ⟪m₃, p₃⟫ = 0) : False := by
  have g := gram m₁ m₂ m₃ p₁ p₂ p₃
  rw [det3_eq_zero hu h1 h2 h3, a1, b2, c3] at g
  linarith [mul_neg_of_neg_of_pos a2 (mul_pos_of_neg_of_neg b3 c1), mul_neg_of_neg_of_pos a3 (mul_pos_of_neg_of_neg b1 c2)]

/-- A vertex of the shadow has at most two sides. -/
theorem three_sides {x : Fin 7 → ℝ³} {u : ℝ³} (hu : u ≠ 0) {a b c d : Fin 7} (h1 : Side x u a b) (h2 : Side x u a c) (h3 : Side x u a d)
    (hn : [a, b, c, d].Nodup := by decide) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd, -⟩ := hn
  obtain ⟨m₁, p1, q1, r1⟩ := h1
  obtain ⟨m₂, p2, q2, r2⟩ := h2
  obtain ⟨m₃, p3, q3, r3⟩ := h3
  exact three hu p1 p2 p3 q1 (r1 c (Ne.symm ac) (Ne.symm bc)) (r1 d (Ne.symm ad) (Ne.symm bd)) (r2 b (Ne.symm ab) bc) q2 (r2 d (Ne.symm ad) (Ne.symm cd))
    (r3 b (Ne.symm ab) bd) (r3 c (Ne.symm ac) cd) q3

/-- A view next to `u₀`, tilted toward `u₁`, that is not perpendicular to any of finitely many vectors. -/
theorem exists_tilt (S : Finset ℝ³) (u₀ u₁ : ℝ³) :
    ∃ u : ℝ³, ∀ y ∈ S, (y ≠ 0 → ⟪y, u⟫ ≠ 0) ∧ (0 < ⟪y, u₀⟫ ∨ ⟪y, u₀⟫ = 0 ∧ 0 < ⟪y, u₁⟫ → 0 < ⟪y, u⟫) := by
  obtain ⟨u, hu⟩ := HubRim.exists_generic (fun y : S => (y : ℝ³)) u₀ u₁ 0
  refine ⟨u, fun y hy => ⟨(hu ⟨y, hy⟩).1, fun h => (hu ⟨y, hy⟩).2 ?_⟩⟩
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, Or.inl h'⟩

/-! ### The depth of the corner `3` -/

theorem higher {x : Fin 7 → ℝ³} (h : Solid x) {u : ℝ³} (h12 : ⟪x 1, u⟫ = ⟪x 2, u⟫) (h31 : ⟪x 3, u⟫ < ⟪x 1, u⟫) (h30 : ⟪x 3, u⟫ ≤ ⟪x 0, u⟫) :
    ⟪x 3, u⟫ < ⟪x 5, u⟫ ∨ ⟪x 3, u⟫ < ⟪x 6, u⟫ := by
  obtain ⟨n035, h035⟩ := h {0, 3, 5} (by decide)
  obtain ⟨n036, h036⟩ := h {0, 3, 6} (by decide)
  obtain ⟨n123, h123⟩ := h {1, 2, 3} (by decide)
  obtain ⟨n136, h136⟩ := h {1, 3, 6} (by decide)
  obtain ⟨n235, h235⟩ := h {2, 3, 5} (by decide)
  set D := det3 (x 0 - x 3) (x 1 - x 3) (x 2 - x 3) with hD
  have D0 : D ≠ 0 := fun h0 => by
    have g := gram n123 n235 n136 (x 0 - x 3) (x 1 - x 3) (x 2 - x 3)
    rw [← hD, h0, on h123 1 3, on h123 2 3, on h235 2 3, on h136 1 3] at g
    linarith [mul_neg_of_neg_of_pos (off h123 0 3) (mul_pos_of_neg_of_neg (off h235 1 3) (off h136 2 3))]
  -- coordinates with respect to the edges at `3`
  have co : ∀ y : ℝ³, ∃ a b c : ℝ, ∀ m : ℝ³, ⟪m, y⟫ = a * ⟪m, x 0 - x 3⟫ + b * ⟪m, x 1 - x 3⟫ + c * ⟪m, x 2 - x 3⟫ := fun y => by
    refine ⟨det3 y (x 1 - x 3) (x 2 - x 3) / D, det3 (x 0 - x 3) y (x 2 - x 3) / D, det3 (x 0 - x 3) (x 1 - x 3) y / D, fun m => ?_⟩
    field_simp
    rw [hD]; simp only [det3_expand, inner3]; ring
  obtain ⟨A, D₁, B, c5⟩ := co (x 5 - x 3)
  obtain ⟨A', B', D₂, c6⟩ := co (x 6 - x 3)
  have k1 := c5 n123
  have k2 := c5 n235
  have k3 := c5 n035
  have l1 := c6 n123
  have l2 := c6 n136
  have l3 := c6 n036
  have l4 := c6 n035
  rw [on h123 1 3, on h123 2 3, mul_zero, mul_zero, add_zero, add_zero] at k1 l1
  rw [on h235 5 3, on h235 2 3, mul_zero, add_zero] at k2
  rw [on h035 5 3, on h035 0 3, mul_zero, zero_add] at k3
  rw [on h136 6 3, on h136 1 3, mul_zero, add_zero] at l2
  rw [on h036 6 3, on h036 0 3, mul_zero, zero_add] at l3
  rw [on h035 0 3, mul_zero, zero_add] at l4
  have hA : 0 < A := by by_contra hn; push Not at hn; linarith [mul_nonneg_of_nonpos_of_nonpos hn (off h123 0 3).le, off h123 5 3]
  have hA' : 0 < A' := by by_contra hn; push Not at hn; linarith [mul_nonneg_of_nonpos_of_nonpos hn (off h123 0 3).le, off h123 6 3]
  have hD1 : D₁ < 0 := by
    by_contra hn; push Not at hn
    linarith [mul_neg_of_pos_of_neg hA (off h235 0 3), mul_nonpos_of_nonneg_of_nonpos hn (off h235 1 3).le]
  have hD2 : D₂ < 0 := by
    by_contra hn; push Not at hn
    linarith [mul_neg_of_pos_of_neg hA' (off h136 0 3), mul_nonpos_of_nonneg_of_nonpos hn (off h136 2 3).le]
  have p1 := off h035 1 3
  have p2 := off h035 2 3
  have p6 := off h035 6 3
  have key : 0 < B + D₁ ∨ 0 < B' + D₂ := by
    by_contra hn
    push Not at hn
    obtain ⟨n1, n2⟩ := hn
    -- `f 2 ≤ f 1` from the first row, `f 1 < f 2` from the second row, for `f = n035`
    have q1 : ⟪n035, x 2 - x 3⟫ ≤ ⟪n035, x 1 - x 3⟫ := by
      by_contra hq; push Not at hq
      linarith only [k3, mul_pos (neg_pos.2 hD1) (sub_pos.2 hq), mul_nonneg (neg_nonneg.2 n1) (neg_pos.2 p2).le]
    linarith only [l4, p6, mul_nonneg (neg_pos.2 hD2).le (sub_nonneg.2 q1), mul_nonneg (neg_nonneg.2 n2) (neg_pos.2 p1).le]
  have c5' := c5 u
  have c6' := c6 u
  have iu : ∀ i, ⟪u, x i - x 3⟫ = ⟪x i, u⟫ - ⟪x 3, u⟫ := fun i => by rw [real_inner_comm, inner_sub_left]
  rw [iu, iu, iu, iu] at c5' c6'
  have t1 : 0 < ⟪x 1, u⟫ - ⟪x 3, u⟫ := sub_pos.2 h31
  rw [← h12] at c5' c6'
  rcases key with h0 | h0
  · left; linarith only [c5', mul_pos h0 t1, mul_nonneg hA.le (sub_nonneg.2 h30)]
  · right; linarith only [c6', mul_pos h0 t1, mul_nonneg hA'.le (sub_nonneg.2 h30)]

/-! ### Outlines with one hill -/

/-- The edge from `a` to `b`, between a visible face and a hidden face. The sign of `s` tells on which side the visible face is. -/
def Edge (x : Fin 7 → ℝ³) (s : ℝ) (u : ℝ³) (a b : Fin 7) : Prop :=
  ∃ (F G : ℝ³) (t t' : Finset (Fin 7)), IsOuterNormal x t F ∧ IsOuterNormal x t' G ∧ (a ∈ t ∧ b ∈ t ∧ a ∈ t' ∧ b ∈ t' ∧ ∀ j ∈ t, j ∈ t' → j = a ∨ j = b) ∧
    0 < ⟪F, u⟫ ∧ ⟪G, u⟫ < 0 ∧ 0 < s * MinimalityExtra.det3 F G (x b - x a)

theorem Edge.side {x : Fin 7 → ℝ³} {s : ℝ} {u : ℝ³} {a b : Fin 7} (h : Edge x s u a b) : Side x u a b := by
  obtain ⟨F, G, t, t', hF, hG, ht, h1, h2, -⟩ := h
  exact TricappedViews.side hF hG h1 h2 a b ht

theorem Edge.symm {x : Fin 7 → ℝ³} {s : ℝ} {u : ℝ³} {a b : Fin 7} (h : Edge x s u a b) : Edge x (-s) u b a := by
  obtain ⟨F, G, t, t', hF, hG, ⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩ := h
  refine ⟨F, G, t, t', hF, hG, ⟨h2, h1, h4, h3, fun j j1 j2 => (h5 j j1 j2).symm⟩, h6, h7, lt_of_lt_of_eq h8 ?_⟩
  simp only [MinimalityExtra.det3, PiLp.sub_apply]; ring

theorem cycle_pos {x : Fin 7 → ℝ³} (hx : Function.Injective x) {s : ℝ} (hs : 0 < s) {u : ℝ³} (hu : u ≠ 0) {k : ℕ} (hk : 4 ≤ k) {r : ZMod k → Fin 7}
    (hr : Function.Injective r) (hE : ∀ i, Edge x s u (r i) (r (i + 1))) (p : ZMod k)
    (hp : ∀ i, i ≠ p → ⟪x (r i), u⟫ < ⟪x (r (i - 1)), u⟫ ∨ ⟪x (r i), u⟫ < ⟪x (r (i + 1)), u⟫) : IsLocallyRupert (univ.image x) := by
  choose F G t t' hF hG ht h1 h2 h3 using hE
  refine oneHillNextToAViewIsLocallyRupert (univ.image x) u 0 k (fun i => x (r i)) F G hu hk (hx.comp hr) (fun i => ?_) (fun i w hw => ?_)
    (fun i => Or.inl (h1 i)) (fun i => Or.inl (h2 i)) fun i j ji _ _ a b c d => ?_
  · obtain ⟨a1, a2, a3, a4, -⟩ := ht i
    exact ⟨mem_image_of_mem _ (mem_univ _), on (hF i) _ _ a2 a1, on (hG i) _ _ a4 a3, (pos_iff_pos_of_mul_pos (h3 i)).1 hs⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := ht i
    obtain ⟨j, -, rfl⟩ := mem_image.1 hw
    refine ⟨le (hF i) j _ a1, le (hG i) j _ a3, fun e1 e2 => ?_⟩
    have j1 : j ∈ t i := by by_contra hj; exact (off (hF i) j _ hj a1).ne e1
    have j2 : j ∈ t' i := by by_contra hj; exact (off (hG i) j _ hj a3).ne e2
    exact (a5 j j1 j2).imp (congrArg x) (congrArg x)
  · by_cases ip : i = p
    · rcases hp j (fun e => ji (e.trans ip.symm)) with h | h
      · exact absurd c (not_le.2 h)
      · exact absurd d (not_le.2 h)
    · rcases hp i ip with h | h
      · exact absurd a (not_le.2 h)
      · exact absurd b (not_le.2 h)

/-- A closed path of sides with only one peak. -/
theorem cycle {x : Fin 7 → ℝ³} (hx : Function.Injective x) {s : ℝ} (hs : s ≠ 0) {u : ℝ³} (hu : u ≠ 0) {k : ℕ} (hk : 4 ≤ k) {r : ZMod k → Fin 7}
    (hr : Function.Injective r) (hE : ∀ i, Edge x s u (r i) (r (i + 1))) (p : ZMod k)
    (hp : ∀ i, i ≠ p → ⟪x (r i), u⟫ < ⟪x (r (i - 1)), u⟫ ∨ ⟪x (r i), u⟫ < ⟪x (r (i + 1)), u⟫) : IsLocallyRupert (univ.image x) := by
  rcases lt_or_gt_of_ne hs with h | h
  · refine cycle_pos hx (neg_pos.2 h) hu hk (r := fun i => r (-i)) (hr.comp neg_injective) (fun i => ?_) (-p) fun i hi => ?_
    · have := (hE (-(i + 1))).symm
      rwa [show -(i + 1) + 1 = -i by ring] at this
    · have := hp (-i) (fun e => hi (by rw [← e, neg_neg]))
      rw [show -(i - 1) = -i + 1 by ring, show -(i + 1) = -i - 1 by ring]
      exact this.symm
  · exact cycle_pos hx h hu hk hr hE p hp

section
variable {x : Fin 7 → ℝ³} (hx : Function.Injective x) {s : ℝ} (hs : s ≠ 0) {u : ℝ³} (hu : u ≠ 0)

/-- `b` has a higher neighbor. -/
abbrev Low (x : Fin 7 → ℝ³) (u : ℝ³) (a b c : Fin 7) : Prop := ⟪x b, u⟫ < ⟪x a, u⟫ ∨ ⟪x b, u⟫ < ⟪x c, u⟫

include hx hs hu

theorem cycle4 {a b c d : Fin 7} (e1 : Edge x s u a b) (e2 : Edge x s u b c) (e3 : Edge x s u c d) (e4 : Edge x s u d a)
    (l1 : Low x u a b c) (l2 : Low x u b c d) (l3 : Low x u c d a) (hn : Function.Injective ![a, b, c, d] := by decide) : IsLocallyRupert (univ.image x) := by
  refine cycle hx hs hu (k := 4) le_rfl (r := (![a, b, c, d] : Fin 4 → Fin 7)) hn ?_ (0 : Fin 4) ?_
  · intro i; fin_cases i
    exacts [e1, e2, e3, e4]
  · intro i; fin_cases i
    exacts [fun h => absurd rfl h, fun _ => l1, fun _ => l2, fun _ => l3]

theorem cycle5 {a b c d e : Fin 7} (e1 : Edge x s u a b) (e2 : Edge x s u b c) (e3 : Edge x s u c d) (e4 : Edge x s u d e) (e5 : Edge x s u e a)
    (l1 : Low x u a b c) (l2 : Low x u b c d) (l3 : Low x u c d e) (l4 : Low x u d e a) (hn : Function.Injective ![a, b, c, d, e] := by decide) :
    IsLocallyRupert (univ.image x) := by
  refine cycle hx hs hu (k := 5) (by decide) (r := (![a, b, c, d, e] : Fin 5 → Fin 7)) hn ?_ (0 : Fin 5) ?_
  · intro i; fin_cases i
    exacts [e1, e2, e3, e4, e5]
  · intro i; fin_cases i
    exacts [fun h => absurd rfl h, fun _ => l1, fun _ => l2, fun _ => l3, fun _ => l4]

theorem cycle6 {a b c d e f : Fin 7} (e1 : Edge x s u a b) (e2 : Edge x s u b c) (e3 : Edge x s u c d) (e4 : Edge x s u d e) (e5 : Edge x s u e f)
    (e6 : Edge x s u f a) (l1 : Low x u a b c) (l2 : Low x u b c d) (l3 : Low x u c d e) (l4 : Low x u d e f) (l5 : Low x u e f a)
    (hn : Function.Injective ![a, b, c, d, e, f] := by decide) : IsLocallyRupert (univ.image x) := by
  refine cycle hx hs hu (k := 6) (by decide) (r := (![a, b, c, d, e, f] : Fin 6 → Fin 7)) hn ?_ (0 : Fin 6) ?_
  · intro i; fin_cases i
    exacts [e1, e2, e3, e4, e5, e6]
  · intro i; fin_cases i
    exacts [fun h => absurd rfl h, fun _ => l1, fun _ => l2, fun _ => l3, fun _ => l4, fun _ => l5]

theorem cycle7 {a b c d e f g : Fin 7} (e1 : Edge x s u a b) (e2 : Edge x s u b c) (e3 : Edge x s u c d) (e4 : Edge x s u d e) (e5 : Edge x s u e f)
    (e6 : Edge x s u f g) (e7 : Edge x s u g a) (l1 : Low x u a b c) (l2 : Low x u b c d) (l3 : Low x u c d e) (l4 : Low x u d e f) (l5 : Low x u e f g)
    (l6 : Low x u f g a) (hn : Function.Injective ![a, b, c, d, e, f, g] := by decide) : IsLocallyRupert (univ.image x) := by
  refine cycle hx hs hu (k := 7) (by decide) (r := (![a, b, c, d, e, f, g] : Fin 7 → Fin 7)) hn ?_ (0 : Fin 7) ?_
  · intro i; fin_cases i
    exacts [e1, e2, e3, e4, e5, e6, e7]
  · intro i; fin_cases i
    exacts [fun h => absurd rfl h, fun _ => l1, fun _ => l2, fun _ => l3, fun _ => l4, fun _ => l5, fun _ => l6]

end

/-! ### Orientation of the faces -/

/-- The face `abc` with a sense of rotation. -/
def Turn (x : Fin 7 → ℝ³) (s : ℝ) (a b c : Fin 7) : Prop :=
  ∀ d, d ∉ ({a, b, c} : Finset (Fin 7)) → 0 < s * -det3 (x b - x a) (x c - x a) (x d - x a)

theorem Turn.rot {x : Fin 7 → ℝ³} {s : ℝ} {a b c : Fin 7} (h : Turn x s a b c) : Turn x s b c a := fun d hd => by
  have := h d (by simp only [mem_insert, mem_singleton] at hd ⊢; tauto)
  refine lt_of_lt_of_eq this ?_
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem same_sign {F p q w w' : ℝ³} {s : ℝ} (hp : ⟪F, p⟫ = 0) (hq : ⟪F, q⟫ = 0) (hw : ⟪F, w⟫ < 0) (hw' : ⟪F, w'⟫ < 0) (h : 0 < s * -det3 p q w) :
    0 < s * -det3 p q w' := by
  have e : det3 p q w * ⟪F, w'⟫ = ⟪F, p⟫ * det3 w' q w + ⟪F, q⟫ * det3 p w' w + ⟪F, w⟫ * det3 p q w' := by
    simp only [det3_expand, inner3]; ring
  rw [hp, hq] at e
  have : 0 < (s * -det3 p q w') * -⟪F, w⟫ := by
    have := mul_pos h (neg_pos.2 hw')
    refine lt_of_lt_of_eq this ?_
    linear_combination s * e
  exact (pos_iff_pos_of_mul_pos this).2 (neg_pos.2 hw)

/-- The orientation of the face on the other side of the edge `ab`. -/
theorem Turn.next {x : Fin 7 → ℝ³} {s : ℝ} {a b c : Fin 7} (h : Turn x s a b c) (d : Fin 7) {G : ℝ³} {t : Finset (Fin 7)} (hG : IsOuterNormal x t G)
    (hd : t = {b, a, d} ∧ d ∉ ({a, b, c} : Finset (Fin 7)) ∧ c ∉ t := by decide) : Turn x s b a d := by
  obtain ⟨rfl, h1, h2⟩ := hd
  intro j hj
  refine same_sign (w := x c - x b) (on hG a b (by simp) (by simp)) (on hG d b (by simp) (by simp)) (off hG c b h2 (by simp)) (off hG j b hj (by simp)) ?_
  refine lt_of_lt_of_eq (h d h1) ?_
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem Turn.edge {x : Fin 7 → ℝ³} (hx : Function.Injective x) {s : ℝ} {a b c : Fin 7} (h : Turn x s a b c) (d : Fin 7) {F G u : ℝ³} {t t' : Finset (Fin 7)}
    (hF : IsOuterNormal x t F) (hG : IsOuterNormal x t' G) (hu : 0 < ⟪F, u⟫) (hu' : ⟪G, u⟫ < 0)
    (ht : a ≠ b ∧ c ∈ t ∧ d ∉ t ∧ d ∈ t' ∧ c ∉ t' ∧ d ∉ ({a, b, c} : Finset (Fin 7)) ∧ a ∈ t ∧ b ∈ t ∧ a ∈ t' ∧ b ∈ t' ∧ ∀ j ∈ t, j ∈ t' → j = a ∨ j = b := by decide) :
    Edge x s u a b := by
  obtain ⟨ab, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ht
  refine ⟨F, G, t, t', hF, hG, ⟨h6, h7, h8, h9, h10⟩, hu, hu', ?_⟩
  have g := gram F G (x b - x a) (x b - x a) (x c - x a) (x d - x a)
  rw [on hF b a h7 h6, on hF c a h1 h6, on hG b a h9 h8, on hG d a h3 h8] at g
  have k := mul_pos (real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne ab.symm))) (mul_pos_of_neg_of_neg (off hF d a h2 h6) (off hG c a h4 h8))
  have k1 := h d h5
  have e : MinimalityExtra.det3 F G (x b - x a) = det3 F G (x b - x a) := by simp only [MinimalityExtra.det3, det3_expand]
  rw [e]
  set P := det3 F G (x b - x a)
  set Q := det3 (x b - x a) (x c - x a) (x d - x a)
  have k2 : 0 < P * -Q := by linarith
  have k3 : 0 < (s * P) * (Q * Q) := by
    have := mul_pos k1 k2
    linarith
  refine (pos_iff_pos_of_mul_pos k3).2 (mul_self_pos.2 ?_)
  rintro h0; rw [h0] at k2; simp at k2

/-! ### The outline of a generic view -/

section
variable {x : Fin 7 → ℝ³} {n014 n016 n024 n025 n035 n036 n123 n124 n136 n235 : ℝ³}

/-- All outlines in which one of the vertices `1`, `4` comes after the hub. The path from `2` to the hub goes through some of the vertices `5`, `3`, `6`. -/
theorem tilted (h : Solid x) (h014 : IsOuterNormal x {0, 1, 4} n014) (h016 : IsOuterNormal x {0, 1, 6} n016) (h024 : IsOuterNormal x {0, 2, 4} n024)
    (h025 : IsOuterNormal x {0, 2, 5} n025) (h035 : IsOuterNormal x {0, 3, 5} n035) (h036 : IsOuterNormal x {0, 3, 6} n036)
    (h123 : IsOuterNormal x {1, 2, 3} n123) (h124 : IsOuterNormal x {1, 2, 4} n124) (h136 : IsOuterNormal x {1, 3, 6} n136) (h235 : IsOuterNormal x {2, 3, 5} n235)
    {u z : ℝ³} (g014 : ⟪n014, u⟫ ≠ 0) (g016 : ⟪n016, u⟫ ≠ 0) (g024 : ⟪n024, u⟫ ≠ 0) (g025 : ⟪n025, u⟫ ≠ 0) (g035 : ⟪n035, u⟫ ≠ 0) (g036 : ⟪n036, u⟫ ≠ 0)
    (g136 : ⟪n136, u⟫ ≠ 0) (g235 : ⟪n235, u⟫ ≠ 0) (u123 : ⟪n123, u⟫ < 0)
    (zu : ⟪z, u⟫ = 0) (zd : ⟪z, x 2 - x 1⟫ = 0) (z0 : 0 < ⟪z, x 0 - x 1⟫) (z3 : 0 < ⟪z, x 3 - x 1⟫) (z6 : 0 < ⟪z, x 6 - x 1⟫)
    (k14 : ⟪x 1, u⟫ < ⟪x 4, u⟫) (k24 : ⟪x 2, u⟫ < ⟪x 4, u⟫) (k01 : ⟪x 0, u⟫ < ⟪x 1, u⟫) (k02 : ⟪x 0, u⟫ < ⟪x 2, u⟫) (k30 : ⟪x 3, u⟫ < ⟪x 0, u⟫)
    (k50 : ⟪x 5, u⟫ < ⟪x 0, u⟫) (k60 : ⟪x 6, u⟫ < ⟪x 0, u⟫) (k3 : ⟪x 3, u⟫ < ⟪x 5, u⟫ ∨ ⟪x 3, u⟫ < ⟪x 6, u⟫)
    (hc : (0 < ⟪n124, u⟫ ∧ ⟪x 2, u⟫ < ⟪x 1, u⟫ ∧ (⟪n014, u⟫ < 0 ∨ 0 < ⟪n024, u⟫ ∧ ⟪n016, u⟫ < 0)) ∨
      ⟪n124, u⟫ < 0 ∧ ⟪n016, u⟫ < 0 ∧ ⟪z, x 4 - x 1⟫ < 0) : IsLocallyRupert (univ.image x) := by
  have hx := h.injective
  have hu : u ≠ 0 := by rintro rfl; simp at u123
  have k32 := k30.trans k02
  have k52 := k50.trans k02
  -- the orientation of all faces
  set s := -det3 (x 3 - x 1) (x 2 - x 1) (x 0 - x 1) with hs
  have s0 : s ≠ 0 := neg_ne_zero.2 (TricappedViews.base_det h)
  have o132 : Turn x s 1 3 2 := fun d hd =>
    same_sign (on h123 3 1) (on h123 2 1) (off h123 0 1) (off h123 d 1 (by revert d; decide)) (mul_self_pos.2 s0)
  have o124 := o132.rot.rot.next 4 h124
  have o316 := o132.next 6 h136
  have o235 := o132.rot.next 5 h235
  have o140 := o124.rot.rot.next 0 h014
  have o420 := o124.rot.next 0 h024
  have o250 := o235.rot.rot.next 0 h025
  have o530 := o235.rot.next 0 h035
  have o360 := o316.rot.rot.next 0 h036
  have T : ∀ {a b c : Fin 7}, a ≠ b → b ≠ c → c ≠ a → Edge x s u a b → Edge x s u b c → Edge x s u c a → IsLocallyRupert (univ.image x) :=
    fun ab bc ca e1 e2 e3 => triangularShadowIsLocallyRupert _ (triangular hu hx ab bc ca e1.side e2.side e3.side)
  -- the path from `2` to the hub
  have path : 0 < ⟪n024, u⟫ → ⟪n016, u⟫ < 0 → Edge x s u 2 0 ∨ (Edge x s u 2 5 ∧ Edge x s u 5 0) ∨ (Edge x s u 2 3 ∧ Edge x s u 3 5 ∧ Edge x s u 5 0) ∨
      (Edge x s u 2 3 ∧ Edge x s u 3 0) ∨ (Edge x s u 2 5 ∧ Edge x s u 5 3 ∧ Edge x s u 3 0) ∨ (Edge x s u 2 3 ∧ Edge x s u 3 6 ∧ Edge x s u 6 0) ∨
      (Edge x s u 2 5 ∧ Edge x s u 5 3 ∧ Edge x s u 3 6 ∧ Edge x s u 6 0) := by
    intro v024 v016
    rcases lt_or_gt_of_ne g025 with v025 | v025
    · exact Or.inl (o420.rot.edge hx 5 h024 h025 v024 v025)
    right
    rcases lt_or_gt_of_ne g035 with v035 | v035
    · have e50 := o250.rot.edge hx 3 h025 h035 v025 v035
      rcases lt_or_gt_of_ne g235 with v235 | v235
      · exact Or.inl ⟨o250.edge hx 3 h025 h235 v025 v235, e50⟩
      · exact Or.inr (Or.inl ⟨o235.edge hx 1 h235 h123 v235 u123, o235.rot.edge hx 0 h235 h035 v235 v035, e50⟩)
    right; right
    have e23 : Edge x s u 2 3 ∨ Edge x s u 2 5 ∧ Edge x s u 5 3 := by
      rcases lt_or_gt_of_ne g235 with v235 | v235
      · exact Or.inr ⟨o250.edge hx 3 h025 h235 v025 v235, o530.edge hx 2 h035 h235 v035 v235⟩
      · exact Or.inl (o235.edge hx 1 h235 h123 v235 u123)
    rcases lt_or_gt_of_ne g036 with v036 | v036
    · have e30 := o530.rot.edge hx 6 h035 h036 v035 v036
      rcases e23 with e | ⟨e, e'⟩
      · exact Or.inl ⟨e, e30⟩
      · exact Or.inr (Or.inl ⟨e, e', e30⟩)
    right; right
    have e60 := o360.rot.edge hx 1 h036 h016 v036 v016
    have v136 : ⟪n136, u⟫ < 0 := by
      by_contra hn
      have v136 := lt_of_le_of_ne (not_lt.1 hn) g136.symm
      -- otherwise `1` is a corner with the neighbors `3` and `6`, both above the line `12`
      obtain ⟨m, p1, q1, r1⟩ := side h136 h123 v136 u123 1 3
      obtain ⟨m', p2, q2, r2⟩ := side h136 h016 v136 v016 1 6
      exact three (m₃ := -z) hu p1 p2 (by rw [inner_neg_left, zu, neg_zero]) q1 (r1 6 (by decide) (by decide)) (r1 2 (by decide) (by decide)) (r2 3 (by decide) (by decide)) q2
        (r2 2 (by decide) (by decide)) (by rw [inner_neg_left]; linarith) (by rw [inner_neg_left]; linarith) (by rw [inner_neg_left, zd, neg_zero])
    have e36 := o360.edge hx 1 h036 h136 v036 v136
    rcases e23 with e | ⟨e, e'⟩
    · exact Or.inl ⟨e, e36, e60⟩
    · exact Or.inr ⟨e, e', e36, e60⟩
  -- the rest of the outline
  rcases hc with ⟨v124, k21, hc⟩ | ⟨v124, v016, z4⟩
  · have e12 := o124.edge hx 3 h124 h123 v124 u123
    rcases lt_or_gt_of_ne g014 with v014 | v014
    · have e41 := o124.rot.rot.edge hx 0 h124 h014 v124 v014
      rcases lt_or_gt_of_ne g024 with v024 | v024
      · exact T (by decide) (by decide) (by decide) e12 (o124.rot.edge hx 0 h124 h024 v124 v024) e41
      have v016 : ⟪n016, u⟫ < 0 := by
        by_contra hn
        have v016 := lt_of_le_of_ne (not_lt.1 hn) g016.symm
        exact three_sides hu e12.side e41.side.symm (side h016 h014 v016 v014 1 0)
      have e04 := o420.rot.rot.edge hx 1 h024 h014 v024 v014
      rcases path v024 v016 with a | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c, d⟩
      · exact cycle4 hx s0 hu e41 e12 a e04 (Or.inl k14) (Or.inl k21) (Or.inl k02)
      · exact cycle5 hx s0 hu e41 e12 a b e04 (Or.inl k14) (Or.inl k21) (Or.inl k52) (Or.inr (k01.trans k14))
      · exact cycle6 hx s0 hu e41 e12 a b c e04 (Or.inl k14) (Or.inl k21) (Or.inl k32) (Or.inr k50) (Or.inr (k01.trans k14))
      · exact cycle5 hx s0 hu e41 e12 a b e04 (Or.inl k14) (Or.inl k21) (Or.inl k32) (Or.inr (k01.trans k14))
      · exact cycle6 hx s0 hu e41 e12 a b c e04 (Or.inl k14) (Or.inl k21) (Or.inl k52) (Or.inr k30) (Or.inr (k01.trans k14))
      · exact cycle6 hx s0 hu e41 e12 a b c e04 (Or.inl k14) (Or.inl k21) (Or.inl k32) (Or.inr k60) (Or.inr (k01.trans k14))
      · exact cycle7 hx s0 hu e41 e12 a b c d e04 (Or.inl k14) (Or.inl k21) (Or.inl k52) k3 (Or.inr k60) (Or.inr (k01.trans k14))
    · obtain ⟨v024, v016⟩ := hc.resolve_left (not_lt.2 v014.le)
      have e01 := o140.rot.rot.edge hx 6 h014 h016 v014 v016
      rcases path v024 v016 with a | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c, d⟩
      · exact T (by decide) (by decide) (by decide) e12 a e01
      · exact cycle4 hx s0 hu e12 a b e01 (Or.inl k21) (Or.inl k52) (Or.inr k01)
      · exact cycle5 hx s0 hu e12 a b c e01 (Or.inl k21) (Or.inl k32) (Or.inr k50) (Or.inr k01)
      · exact cycle4 hx s0 hu e12 a b e01 (Or.inl k21) (Or.inl k32) (Or.inr k01)
      · exact cycle5 hx s0 hu e12 a b c e01 (Or.inl k21) (Or.inl k52) (Or.inr k30) (Or.inr k01)
      · exact cycle5 hx s0 hu e12 a b c e01 (Or.inl k21) (Or.inl k32) (Or.inr k60) (Or.inr k01)
      · exact cycle6 hx s0 hu e12 a b c d e01 (Or.inl k21) (Or.inl k52) k3 (Or.inr k60) (Or.inr k01)
  · rcases lt_or_gt_of_ne g014 with v014 | v014
    · rcases lt_or_gt_of_ne g024 with v024 | v024
      · -- `4` is the lowest corner, so one of its faces is visible
        exfalso
        have e : ∀ i j : Fin 7, ⟪-z, x i - x j⟫ = ⟪z, x j - x 1⟫ - ⟪z, x i - x 1⟫ := fun i j => by
          simp only [inner_neg_left, inner_sub_right]; ring
        exact cap_hidden (E := n124) (F := n024) (G := n014) (v := -u) (m := -z) (p := x 2 - x 4) (q := x 1 - x 4) (r := x 0 - x 4) (on h124 2 4) (on h124 1 4) (off h124 0 4)
          (on h024 2 4) (off h024 1 4) (on h024 0 4) (off h014 2 4) (on h014 1 4) (on h014 0 4) (by rw [inner_neg_right]; linarith) (by rw [inner_neg_right]; linarith)
          (by rw [inner_neg_right]; linarith) (by intro h0; rw [neg_eq_zero.1 h0] at z0; simp at z0) (by rw [inner_neg_neg, zu]) (by rw [e, zd]; linarith)
          (by rw [e, sub_self, inner_zero_right]; linarith) (by rw [e]; linarith)
      have e42 := o420.edge hx 1 h024 h124 v024 v124
      have e04 := o420.rot.rot.edge hx 1 h024 h014 v024 v014
      rcases path v024 v016 with a | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c, d⟩
      · exact T (by decide) (by decide) (by decide) e42 a e04
      · exact cycle4 hx s0 hu e42 a b e04 (Or.inl k24) (Or.inl k52) (Or.inr (k01.trans k14))
      · exact cycle5 hx s0 hu e42 a b c e04 (Or.inl k24) (Or.inl k32) (Or.inr k50) (Or.inr (k01.trans k14))
      · exact cycle4 hx s0 hu e42 a b e04 (Or.inl k24) (Or.inl k32) (Or.inr (k01.trans k14))
      · exact cycle5 hx s0 hu e42 a b c e04 (Or.inl k24) (Or.inl k52) (Or.inr k30) (Or.inr (k01.trans k14))
      · exact cycle5 hx s0 hu e42 a b c e04 (Or.inl k24) (Or.inl k32) (Or.inr k60) (Or.inr (k01.trans k14))
      · exact cycle6 hx s0 hu e42 a b c d e04 (Or.inl k24) (Or.inl k52) k3 (Or.inr k60) (Or.inr (k01.trans k14))
    · have e01 := o140.rot.rot.edge hx 6 h014 h016 v014 v016
      have e14 := o140.edge hx 2 h014 h124 v014 v124
      rcases lt_or_gt_of_ne g024 with v024 | v024
      · exact T (by decide) (by decide) (by decide) e01 e14 (o140.rot.edge hx 2 h014 h024 v014 v024)
      have e42 := o420.edge hx 1 h024 h124 v024 v124
      rcases path v024 v016 with a | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c, d⟩
      · exact cycle4 hx s0 hu e42 a e01 e14 (Or.inl k24) (Or.inr k01) (Or.inr k14)
      · exact cycle5 hx s0 hu e42 a b e01 e14 (Or.inl k24) (Or.inl k52) (Or.inr k01) (Or.inr k14)
      · exact cycle6 hx s0 hu e42 a b c e01 e14 (Or.inl k24) (Or.inl k32) (Or.inr k50) (Or.inr k01) (Or.inr k14)
      · exact cycle5 hx s0 hu e42 a b e01 e14 (Or.inl k24) (Or.inl k32) (Or.inr k01) (Or.inr k14)
      · exact cycle6 hx s0 hu e42 a b c e01 e14 (Or.inl k24) (Or.inl k52) (Or.inr k30) (Or.inr k01) (Or.inr k14)
      · exact cycle6 hx s0 hu e42 a b c e01 e14 (Or.inl k24) (Or.inl k32) (Or.inr k60) (Or.inr k01) (Or.inr k14)
      · exact cycle7 hx s0 hu e42 a b c d e01 e14 (Or.inl k24) (Or.inl k52) k3 (Or.inr k60) (Or.inr k01) (Or.inr k14)

end

/-! ### A view perpendicular to the side `12` -/

/-- A view `v` perpendicular to `12`. The height of `12` is 0, the cap `4` is higher, the hub is lower, and `3`, `5`, `6` are lower than the hub. The base is hidden. The direction `z` on the
screen is perpendicular to `12`, and all vertices but `4` are above `12` on the screen. -/
structure View (x : Fin 7 → ℝ³) (v z : ℝ³) : Prop where
  vd : ⟪v, x 2 - x 1⟫ = 0
  zd : ⟪z, x 2 - x 1⟫ = 0
  zv : ⟪z, v⟫ = 0
  h4 : 0 < ⟪v, x 4 - x 1⟫
  h0 : ⟪v, x 0 - x 1⟫ < 0
  h3 : ⟪v, x 3 - x 1⟫ < ⟪v, x 0 - x 1⟫
  h5 : ⟪v, x 5 - x 1⟫ < ⟪v, x 0 - x 1⟫
  h6 : ⟪v, x 6 - x 1⟫ < ⟪v, x 0 - x 1⟫
  z0 : 0 < ⟪z, x 0 - x 1⟫
  z3 : 0 < ⟪z, x 3 - x 1⟫
  z5 : 0 < ⟪z, x 5 - x 1⟫
  z6 : 0 < ⟪z, x 6 - x 1⟫
  back : ∃ m, IsOuterNormal x {1, 2, 3} m ∧ ⟪m, v⟫ < 0
  cap : ∃ m, IsOuterNormal x {1, 2, 4} m ∧ (0 < ⟪m, v⟫ ∨ ⟪m, v⟫ < 0 ∧ ⟪z, x 4 - x 1⟫ < 0)

theorem View.mirror {x : Fin 7 → ℝ³} {v z : ℝ³} (V : View x v z) : View (x ∘ s12) v z := by
  have e : ∀ {m : ℝ³}, ⟪m, x 2 - x 1⟫ = 0 → ∀ i, ⟪m, x i - x 2⟫ = ⟪m, x i - x 1⟫ := fun hm i => by simp only [inner_sub_right] at hm ⊢; linarith
  have ev := e V.vd
  have ez := e V.zd
  constructor
  · change ⟪v, x 1 - x 2⟫ = 0; rw [ev]; simp
  · change ⟪z, x 1 - x 2⟫ = 0; rw [ez]; simp
  · exact V.zv
  · change 0 < ⟪v, x 4 - x 2⟫; rw [ev]; exact V.h4
  · change ⟪v, x 0 - x 2⟫ < 0; rw [ev]; exact V.h0
  · change ⟪v, x 3 - x 2⟫ < ⟪v, x 0 - x 2⟫; rw [ev, ev]; exact V.h3
  · change ⟪v, x 6 - x 2⟫ < ⟪v, x 0 - x 2⟫; rw [ev, ev]; exact V.h6
  · change ⟪v, x 5 - x 2⟫ < ⟪v, x 0 - x 2⟫; rw [ev, ev]; exact V.h5
  · change 0 < ⟪z, x 0 - x 2⟫; rw [ez]; exact V.z0
  · change 0 < ⟪z, x 3 - x 2⟫; rw [ez]; exact V.z3
  · change 0 < ⟪z, x 6 - x 2⟫; rw [ez]; exact V.z6
  · change 0 < ⟪z, x 5 - x 2⟫; rw [ez]; exact V.z5
  · obtain ⟨m, hm, h⟩ := V.back
    exact ⟨m, outer_perm s12 hm, h⟩
  · obtain ⟨m, hm, h⟩ := V.cap
    refine ⟨m, outer_perm s12 hm, h.imp_right fun ⟨h, h'⟩ => ⟨h, ?_⟩⟩
    change ⟪z, x 4 - x 2⟫ < 0; rw [ez]; exact h'

section
variable {x : Fin 7 → ℝ³} {v z : ℝ³} {n014 n016 n024 n025 n123 n124 n136 : ℝ³}

/-- If the next corner after `1` is the hub or the cap `4`, there is a view with one hill or a triangular shadow next to `v`. -/
theorem View.next (V : View x v z) (h : Solid x) (h014 : IsOuterNormal x {0, 1, 4} n014) (h016 : IsOuterNormal x {0, 1, 6} n016)
    (h024 : IsOuterNormal x {0, 2, 4} n024) (h124 : IsOuterNormal x {1, 2, 4} n124)
    (hc : (0 < ⟪n124, v⟫ ∧ (⟪n014, v⟫ < 0 ∨ 0 < ⟪n024, v⟫ ∧ ⟪n016, v⟫ < 0)) ∨ ⟪n124, v⟫ < 0 ∧ ⟪z, x 4 - x 1⟫ < 0 ∧ ⟪n016, v⟫ < 0) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨n025, h025⟩ := h {0, 2, 5} (by decide)
  obtain ⟨n035, h035⟩ := h {0, 3, 5} (by decide)
  obtain ⟨n036, h036⟩ := h {0, 3, 6} (by decide)
  obtain ⟨n123, h123, hb⟩ := V.back
  obtain ⟨n136, h136⟩ := h {1, 3, 6} (by decide)
  obtain ⟨n235, h235⟩ := h {2, 3, 5} (by decide)
  have v0 : v ≠ 0 := by rintro rfl; simpa using V.h4
  have nz : ∀ {t : Finset (Fin 7)} {m : ℝ³}, IsOuterNormal x t m → ∀ i j : Fin 7, i ∉ t → j ∈ t → m ≠ 0 := by
    rintro t m hm i j hi hj rfl; simpa using off hm i j hi hj
  set d := x 2 - x 1 with hd
  have d0 : d ≠ 0 := sub_ne_zero.2 (h.injective.ne (by decide))
  have dv : ⟪d, v⟫ = 0 := by rw [real_inner_comm]; exact V.vd
  -- the direction `z`, as a linear function of the view
  set c := cross d v
  set σ := ⟪c, z⟫ with hσ
  have Z : ∀ y, ⟪d, d⟫ * ⟪v, v⟫ * ⟪z, y⟫ = σ * ⟪c, y⟫ := fun y => by rw [expand d v z y dv, V.zd, V.zv]; ring
  have K := mul_pos (real_inner_self_pos.2 d0) (real_inner_self_pos.2 v0)
  have cy : ∀ y w : ℝ³, ⟪σ • cross y d, w⟫ = ⟪σ • cross d w, y⟫ := fun y w => by
    rw [real_inner_smul_left, real_inner_smul_left]; congr 1
    simp only [inner3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring
  have Zv : ∀ y, ⟪σ • cross y d, v⟫ = ⟪d, d⟫ * ⟪v, v⟫ * ⟪z, y⟫ := fun y => by rw [cy, real_inner_smul_left, Z]
  have fl : ∀ y : ℝ³, ⟪x 1 - x 2, y⟫ = -⟪d, y⟫ := fun y => by rw [hd, ← inner_neg_left, neg_sub]
  have hv : ∀ i j, ⟪x i - x j, v⟫ = ⟪v, x i - x 1⟫ - ⟪v, x j - x 1⟫ := fun i j => by
    rw [real_inner_comm]; simp only [inner_sub_right]; ring
  have ht : ⟪x 3 - x 5, v⟫ < 0 ∨ ⟪x 3 - x 6, v⟫ < 0 := by
    have := higher h (u := v) (by have := hv 2 1; rw [V.vd, sub_self, inner_zero_right, sub_zero, inner_sub_left] at this; linarith)
      (by have := hv 3 1; rw [sub_self, inner_zero_right, sub_zero, inner_sub_left] at this; linarith [V.h3, V.h0])
      (by have := hv 3 0; rw [inner_sub_left] at this; linarith [V.h3])
    refine this.imp ?_ ?_ <;> intro h <;> rw [inner_sub_left] <;> linarith
  classical
  obtain ⟨u, hu⟩ := exists_tilt ({n014, -n014, n016, -n016, n024, -n024, n025, n035, n036, -n123, n124, -n124, n136, n235, x 4 - x 1, x 4 - x 2, x 1 - x 0, x 2 - x 0, x 0 - x 3,
    x 0 - x 5, x 0 - x 6, x 5 - x 3, x 6 - x 3, x 1 - x 2, σ • cross (x 0 - x 1) d, σ • cross (x 3 - x 1) d, σ • cross (x 6 - x 1) d, σ • cross (x 1 - x 4) d} : Finset ℝ³) v (x 1 - x 2)
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hu
  obtain ⟨a014, b014, a016, b016, a024, b024, a025, a035, a036, b123, a124, b124, a136, a235, k41, k42, k10, k20, k03, k05, k06, k53, k63, k12, w0, w3, w6, w4⟩ := hu
  have lt : ∀ {i j : Fin 7}, 0 < ⟪x i - x j, u⟫ → ⟪x j, u⟫ < ⟪x i, u⟫ := fun hij => by rw [inner_sub_left] at hij; linarith
  have neg : ∀ {m : ℝ³}, (0 < ⟪-m, v⟫ ∨ ⟪-m, v⟫ = 0 ∧ 0 < ⟪-m, x 1 - x 2⟫ → 0 < ⟪-m, u⟫) → ⟪m, v⟫ < 0 → ⟪m, u⟫ < 0 := fun hm h0 => by
    have := hm (Or.inl (by rw [inner_neg_left]; linarith)); rw [inner_neg_left] at this; linarith
  have s0 : ⟪v, x 1 - x 1⟫ = 0 := by rw [sub_self, inner_zero_right]
  have K' : ∀ {y : ℝ³}, 0 < ⟪z, y⟫ → 0 < ⟪σ • cross y d, v⟫ := fun hy => by rw [Zv]; exact mul_pos K hy
  have h12 : 0 < ⟪x 1 - x 2, u⟫ := k12.2 (Or.inr ⟨by rw [hv, s0, V.vd, sub_zero], real_inner_self_pos.2 (sub_ne_zero.2 (h.injective.ne (by decide)))⟩)
  refine tilted h h014 h016 h024 h025 h035 h036 h123 h124 h136 h235 (u := u) (z := σ • cross d u) (a014.1 (nz h014 2 0 (by decide) (by decide)))
    (a016.1 (nz h016 2 0 (by decide) (by decide))) (a024.1 (nz h024 1 0 (by decide) (by decide))) (a025.1 (nz h025 1 0 (by decide) (by decide)))
    (a035.1 (nz h035 1 0 (by decide) (by decide))) (a036.1 (nz h036 1 0 (by decide) (by decide))) (a136.1 (nz h136 0 1 (by decide) (by decide)))
    (a235.1 (nz h235 0 2 (by decide) (by decide))) (neg b123.2 hb) ?_ ?_ ?_ ?_ ?_ (lt (k41.2 (Or.inl ?_))) (lt (k42.2 (Or.inl ?_))) (lt (k10.2 (Or.inl ?_)))
    (lt (k20.2 (Or.inl ?_))) (lt (k03.2 (Or.inl ?_))) (lt (k05.2 (Or.inl ?_))) (lt (k06.2 (Or.inl ?_))) ?_ ?_
  · rw [real_inner_smul_left, inner_cross_right, mul_zero]
  · rw [real_inner_smul_left, inner_cross_left, mul_zero]
  · rw [← cy]; exact w0.2 (Or.inl (K' V.z0))
  · rw [← cy]; exact w3.2 (Or.inl (K' V.z3))
  · rw [← cy]; exact w6.2 (Or.inl (K' V.z6))
  · rw [hv, s0]; linarith [V.h4]
  · rw [hv, V.vd]; linarith [V.h4]
  · rw [hv, s0]; linarith [V.h0]
  · rw [hv, V.vd]; linarith [V.h0]
  · rw [hv]; linarith [V.h3]
  · rw [hv]; linarith [V.h5]
  · rw [hv]; linarith [V.h6]
  · refine ht.imp (fun h0 => lt (k53.2 (Or.inl ?_))) (fun h0 => lt (k63.2 (Or.inl ?_)))
    · rw [← neg_sub, inner_neg_left]; linarith
    · rw [← neg_sub, inner_neg_left]; linarith
  · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · refine Or.inl ⟨a124.2 (Or.inl h1), lt h12, h2.imp (neg b014.2) fun ⟨h3, h4⟩ => ⟨a024.2 (Or.inl h3), neg b016.2 h4⟩⟩
    · refine Or.inr ⟨neg b124.2 h1, neg b016.2 h3, ?_⟩
      have := w4.2 (Or.inl (K' (by rw [← neg_sub, inner_neg_right]; linarith)))
      rw [cy, ← neg_sub, inner_neg_right] at this
      linarith

/-- If the face `016` is visible, then the next corner after `1` is `6` or `3`, and all vertices above the line `12` are on the inner side of the end `1`. -/
theorem View.inner (V : View x v z) (hx : Function.Injective x) (h016 : IsOuterNormal x {0, 1, 6} n016) (h123 : IsOuterNormal x {1, 2, 3} n123)
    (h136 : IsOuterNormal x {1, 3, 6} n136) (X3 : 0 < ⟪x 2 - x 1, x 3 - x 1⟫) (X6 : 0 < ⟪x 2 - x 1, x 6 - x 1⟫) (b : ⟪n123, v⟫ < 0) (hv : 0 < ⟪n016, v⟫) (j : Fin 7)
    (hj : 0 < ⟪z, x j - x 1⟫) :
    0 < ⟪x 2 - x 1, x j - x 1⟫ := by
  have v0 : v ≠ 0 := by rintro rfl; simpa using V.h4
  have dd : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have key : ∀ (m : ℝ³) (p : Fin 7), ⟪m, v⟫ = 0 → ⟪m, x p - x 1⟫ = 0 → ⟪m, x j - x 1⟫ ≤ 0 → ⟪m, x 2 - x 1⟫ < 0 → 0 < ⟪x 2 - x 1, x p - x 1⟫ → 0 < ⟪z, x p - x 1⟫ →
      0 < ⟪x 2 - x 1, x j - x 1⟫ := by
    intro m p mv mp mj m2 Xp Yp
    have g := gram m (x 2 - x 1) z (x 2 - x 1) (x p - x 1) (x j - x 1)
    rw [det3_eq_zero v0 mv (by rw [real_inner_comm]; exact V.vd) V.zv, mp, V.zd] at g
    by_contra hn; push Not at hn
    have t1 : 0 < ⟪x 2 - x 1, x p - x 1⟫ * ⟪z, x j - x 1⟫ - ⟪x 2 - x 1, x j - x 1⟫ * ⟪z, x p - x 1⟫ := by
      linarith [mul_pos Xp hj, mul_nonneg (neg_nonneg.2 hn) Yp.le]
    linarith [mul_neg_of_neg_of_pos m2 t1, mul_nonneg (neg_nonneg.2 mj) (mul_pos dd Yp).le]
  rcases le_total ⟪n136, v⟫ 0 with h0 | h0
  · refine key ((-⟪n136, v⟫) • n016 + ⟪n016, v⟫ • n136) 6 ?_ ?_ ?_ ?_ X6 V.z6 <;> simp only [inner_add_left, real_inner_smul_left]
    · ring
    · rw [on h016 6 1, on h136 6 1]; ring
    · linarith [mul_nonneg (neg_nonneg.2 h0) (neg_nonneg.2 (le h016 j 1 (by decide))), mul_nonneg hv.le (neg_nonneg.2 (le h136 j 1 (by decide)))]
    · linarith [mul_nonneg (neg_nonneg.2 h0) (neg_nonneg.2 (le h016 2 1 (by decide))), mul_pos hv (neg_pos.2 (off h136 2 1))]
  · refine key ((-⟪n123, v⟫) • n136 + ⟪n136, v⟫ • n123) 3 ?_ ?_ ?_ ?_ X3 V.z3 <;> simp only [inner_add_left, real_inner_smul_left]
    · ring
    · rw [on h136 3 1, on h123 3 1]; ring
    · linarith [mul_nonneg (neg_pos.2 b).le (neg_nonneg.2 (le h136 j 1 (by decide))), mul_nonneg h0 (neg_nonneg.2 (le h123 j 1 (by decide)))]
    · rw [on h123 2 1]; linarith [mul_pos (neg_pos.2 b) (neg_pos.2 (off h136 2 1))]

/-- The turn about `12`, or a view with one hill. -/
theorem View.opens (V : View x v z) (h : Solid x) (h014 : IsOuterNormal x {0, 1, 4} n014) (h016 : IsOuterNormal x {0, 1, 6} n016)
    (h024 : IsOuterNormal x {0, 2, 4} n024) (h025 : IsOuterNormal x {0, 2, 5} n025) (X3 : 0 < ⟪x 2 - x 1, x 3 - x 1⟫) (X3' : ⟪x 2 - x 1, x 3 - x 2⟫ < 0)
    (X6 : 0 < ⟪x 2 - x 1, x 6 - x 1⟫) (X5 : ⟪x 2 - x 1, x 5 - x 2⟫ < 0)
    (X4 : ⟪z, x 4 - x 1⟫ < 0 → 0 < ⟪x 2 - x 1, x 4 - x 1⟫ ∧ ⟪x 2 - x 1, x 4 - x 2⟫ < 0)
    (g016 : ⟪n016, v⟫ ≠ 0) (g025 : ⟪n025, v⟫ ≠ 0) (g014 : ⟪n014, v⟫ ≠ 0 ∨ ⟪x 2 - x 1, x 0 - x 1⟫ = 0) (g024 : ⟪n024, v⟫ ≠ 0 ∨ ⟪x 2 - x 1, x 0 - x 2⟫ = 0) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  have hL' : ¬ IsLocallyRupert (univ.image (x ∘ s12)) := by rwa [← image_image, image_univ_equiv]
  obtain ⟨n123, h123, hb⟩ := V.back
  obtain ⟨n124, h124, hcap⟩ := V.cap
  obtain ⟨n136, h136⟩ := h {1, 3, 6} (by decide)
  obtain ⟨n235, h235⟩ := h {2, 3, 5} (by decide)
  have N1 := mt (V.next h h014 h016 h024 h124) hL
  have N2 := mt (V.mirror.next (n014 := n024) (n016 := n025) (n024 := n014) (n124 := n124) h.s12 (outer_perm _ h024) (outer_perm _ h025) (outer_perm _ h014) (outer_perm _ h124)) hL'
  have s2 : ∀ i, ⟪z, x i - x 2⟫ = ⟪z, x i - x 1⟫ := fun i => by have := V.zd; simp only [inner_sub_right] at this ⊢; linarith
  change ¬ ((0 < ⟪n124, v⟫ ∧ (⟪n024, v⟫ < 0 ∨ 0 < ⟪n014, v⟫ ∧ ⟪n025, v⟫ < 0)) ∨ ⟪n124, v⟫ < 0 ∧ ⟪z, x 4 - x 2⟫ < 0 ∧ ⟪n025, v⟫ < 0) at N2
  rw [s2] at N2
  have f : ∀ i, ⟪x 1 - x 2, x i - x 2⟫ = -⟪x 2 - x 1, x i - x 2⟫ := fun i => by rw [← inner_neg_left, neg_sub]
  have I1 := V.inner h.injective h016 h123 h136 X3 X6 hb
  have I2 : 0 < ⟪n025, v⟫ → ⟪x 2 - x 1, x 0 - x 2⟫ < 0 := fun hv => by
    have := V.mirror.inner (n016 := n025) (n123 := n123) (n136 := n235) h.s12.injective (outer_perm _ h025) (outer_perm _ h123) (outer_perm _ h235)
      (by change 0 < ⟪x 1 - x 2, x 3 - x 2⟫; rw [f]; linarith) (by change 0 < ⟪x 1 - x 2, x 5 - x 2⟫; rw [f]; linarith) hb hv 0
      (by change 0 < ⟪z, x 0 - x 2⟫; rw [s2]; exact V.z0)
    change 0 < ⟪x 1 - x 2, x 0 - x 2⟫ at this; rw [f] at this; linarith
  have I6 : 0 < ⟪n025, v⟫ → ⟪x 2 - x 1, x 6 - x 2⟫ < 0 := fun hv => by
    have := V.mirror.inner (n016 := n025) (n123 := n123) (n136 := n235) h.s12.injective (outer_perm _ h025) (outer_perm _ h123) (outer_perm _ h235)
      (by change 0 < ⟪x 1 - x 2, x 3 - x 2⟫; rw [f]; linarith) (by change 0 < ⟪x 1 - x 2, x 5 - x 2⟫; rw [f]; linarith) hb hv 5
      (by change 0 < ⟪z, x 6 - x 2⟫; rw [s2]; exact V.z6)
    change 0 < ⟪x 1 - x 2, x 6 - x 2⟫ at this; rw [f] at this; linarith
  -- the turn about `12`
  have turn : 0 < ⟪n016, v⟫ → 0 < ⟪n025, v⟫ → (0 < ⟪n124, v⟫ ∧ 0 < ⟪n014, v⟫ ∧ 0 < ⟪n024, v⟫) ∨ ⟪z, x 4 - x 1⟫ < 0 → False := by
    intro v016 v025 hc
    have mem : ∀ i, x i ∈ univ.image x := fun i => mem_image_of_mem _ (mem_univ i)
    have good : ∀ i, ⟪v, x i - x 1⟫ < 0 → 0 < ⟪z, x i - x 1⟫ → 0 < ⟪v, x i - x 1⟫ * ⟪-z, x i - x 1⟫ := fun i a b => by
      rw [inner_neg_left]; exact mul_pos_of_neg_of_neg a (by linarith)
    refine hL (quadrants (a := x 1) (b := x 2) (u := v) (w := -z) (mem 1) (mem 2) (by rintro rfl; simpa using V.h4) (by rw [real_inner_comm]; exact V.vd)
      (by rw [real_inner_comm, inner_neg_left, V.zd, neg_zero]) (by rw [inner_neg_left, V.zv, neg_zero]) ⟨x 0, mem 0, by rw [inner_neg_left]; exact (neg_neg_of_pos V.z0).ne⟩ ?_)
    intro y hy ya yb hmax
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    fin_cases i
    · exact ⟨I1 v016 0 V.z0, I2 v025, good 0 V.h0 V.z0⟩
    · exact absurd rfl ya
    · exact absurd rfl yb
    · exact ⟨X3, X3', good 3 (V.h3.trans V.h0) V.z3⟩
    · rcases hc with ⟨a1, a2, a3⟩ | hc
      · exfalso
        obtain ⟨q, q0, qv, hq⟩ := hmax
        have hq' : ∀ j, ⟪q, x j - x 4⟫ ≤ 0 := fun j => by rw [inner_sub_right]; exact sub_nonpos.2 (hq _ (mem j))
        exact cap_hidden (E := n124) (F := n024) (G := n014) (p := x 2 - x 4) (q := x 1 - x 4) (r := x 0 - x 4) (on h124 2 4) (on h124 1 4) (off h124 0 4) (on h024 2 4) (off h024 1 4)
          (on h024 0 4) (off h014 2 4) (on h014 1 4) (on h014 0 4) a1 a3 a2 q0 qv (hq' 2) (hq' 1) (hq' 0)
      · exact ⟨(X4 hc).1, (X4 hc).2, mul_pos V.h4 (by change 0 < ⟪-z, x 4 - x 1⟫; rw [inner_neg_left]; linarith)⟩
    · exact ⟨I1 v016 5 V.z5, X5, good 5 (V.h5.trans V.h0) V.z5⟩
    · exact ⟨X6, I6 v025, good 6 (V.h6.trans V.h0) V.z6⟩
  have dd : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (h.injective.ne (by decide)))
  have e0 : ⟪x 2 - x 1, x 0 - x 1⟫ = ⟪x 2 - x 1, x 0 - x 2⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by simp only [inner_sub_right]; ring
  rcases hcap with v124 | ⟨v124, z4⟩
  · have a1 : 0 ≤ ⟪n014, v⟫ := by by_contra hn; exact N1 (Or.inl ⟨v124, Or.inl (not_le.1 hn)⟩)
    have a2 : 0 ≤ ⟪n024, v⟫ := by by_contra hn; exact N2 (Or.inl ⟨v124, Or.inl (not_le.1 hn)⟩)
    have b1 : 0 < ⟪n024, v⟫ → 0 < ⟪n016, v⟫ := fun h0 => lt_of_le_of_ne (by by_contra hn; exact N1 (Or.inl ⟨v124, Or.inr ⟨h0, not_le.1 hn⟩⟩)) g016.symm
    have b2 : 0 < ⟪n014, v⟫ → 0 < ⟪n025, v⟫ := fun h0 => lt_of_le_of_ne (by by_contra hn; exact N2 (Or.inl ⟨v124, Or.inr ⟨h0, not_le.1 hn⟩⟩)) g025.symm
    rcases a1.lt_or_eq with c1 | c1
    · rcases a2.lt_or_eq with c2 | c2
      · exact turn (b1 c2) (b2 c1) (Or.inl ⟨v124, c1, c2⟩)
      · exact (I2 (b2 c1)).ne (g024.resolve_left (not_not.2 c2.symm))
    · have X0 := g014.resolve_left (not_not.2 c1.symm)
      rcases a2.lt_or_eq with c2 | c2
      · exact (I1 (b1 c2) 0 V.z0).ne' X0
      · have := g024.resolve_left (not_not.2 c2.symm); linarith
  · refine turn (lt_of_le_of_ne ?_ g016.symm) (lt_of_le_of_ne ?_ g025.symm) (Or.inr z4)
    · by_contra hn; exact N1 (Or.inr ⟨v124, z4, not_le.1 hn⟩)
    · by_contra hn; exact N2 (Or.inr ⟨v124, z4, not_le.1 hn⟩)

end

/-! ### The turn about the side `12` -/

theorem eventually_ne {A B : ℝ} (h : A ≠ 0 ∨ B ≠ 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A + ε * B ≠ 0 := by
  by_cases hA : A = 0
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hA, zero_add]; exact mul_ne_zero (ne_of_gt hε) (h.resolve_left (not_not.2 hA))
  · rcases lt_or_gt_of_ne hA with h0 | h0
    · exact (eventually_pos (-B) (neg_pos.2 h0)).mono fun ε hε => by linarith
    · exact (eventually_pos B h0).mono fun ε hε => hε.ne'

/-- `⟪w, _⟫` is the scalar product of the parts perpendicular to `12` with the part of `x 0 - x 1`. -/
theorem side12 {x : Fin 7 → ℝ³} (h : Solid x) {w : ℝ³} (hw : w = ⟪x 2 - x 1, x 2 - x 1⟫ • (x 0 - x 1) - ⟪x 2 - x 1, x 0 - x 1⟫ • (x 2 - x 1))
    (Y3 : 0 < ⟪w, x 3 - x 1⟫) (X3 : 0 < ⟪x 2 - x 1, x 3 - x 1⟫) (X3' : ⟪x 2 - x 1, x 3 - x 2⟫ < 0) (X6 : 0 < ⟪x 2 - x 1, x 6 - x 1⟫) (X5 : ⟪x 2 - x 1, x 5 - x 2⟫ < 0)
    (X4 : 0 ≤ ⟪w, x 4 - x 1⟫ ∨ 0 < ⟪x 2 - x 1, x 4 - x 1⟫ ∧ ⟪x 2 - x 1, x 4 - x 2⟫ < 0) : IsLocallyRupert (univ.image x) := by
  obtain ⟨n014, h014⟩ := h {0, 1, 4} (by decide)
  obtain ⟨n016, h016⟩ := h {0, 1, 6} (by decide)
  obtain ⟨n024, h024⟩ := h {0, 2, 4} (by decide)
  obtain ⟨n025, h025⟩ := h {0, 2, 5} (by decide)
  obtain ⟨n123, h123⟩ := h {1, 2, 3} (by decide)
  obtain ⟨n124, h124⟩ := h {1, 2, 4} (by decide)
  set d := x 2 - x 1 with hd
  have d0 : d ≠ 0 := sub_ne_zero.2 (h.injective.ne (by decide))
  have w0 : w ≠ 0 := by rintro h0; rw [h0] at Y3; simp at Y3
  have dw : ⟪d, w⟫ = 0 := by rw [hw, inner_sub_right, inner_smul_right, inner_smul_right]; ring
  have dd := real_inner_self_pos.2 d0
  have ww := real_inner_self_pos.2 w0
  have Y0 : 0 < ⟪w, x 0 - x 1⟫ := by
    have : ⟪w, w⟫ = ⟪d, d⟫ * ⟪w, x 0 - x 1⟫ := by
      nth_rw 2 [hw]; rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm d w, dw]; ring
    rw [this] at ww; exact (pos_iff_pos_of_mul_pos ww).1 dd
  -- the direction perpendicular to `012`, on the side of `4`
  obtain ⟨u, u0, ud, uw, u4⟩ : ∃ u : ℝ³, u ≠ 0 ∧ ⟪u, d⟫ = 0 ∧ ⟪u, w⟫ = 0 ∧ 0 < ⟪u, x 4 - x 1⟫ := by
    have c0 : cross d w ≠ 0 := fun h0 => by
      have e : ⟪cross d w, cross d w⟫ = ⟪d, d⟫ * ⟪w, w⟫ - ⟪d, w⟫ * ⟪d, w⟫ := by
        simp only [inner3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring
      rw [h0, inner_zero_left, dw] at e
      linarith [mul_pos dd ww]
    have a1 : ⟪cross d w, d⟫ = 0 := inner_cross_left _ _
    have a2 : ⟪cross d w, w⟫ = 0 := inner_cross_right _ _
    have a3 : ⟪cross d w, x 0 - x 1⟫ = 0 := by
      have := a2; rw [hw, inner_sub_right, inner_smul_right, inner_smul_right, ← hw, a1, mul_zero, sub_zero] at this
      exact (mul_eq_zero.1 this).resolve_left dd.ne'
    have a4 := (heights h c0 (by rw [← neg_sub, inner_neg_right, a3, neg_zero])
      (by rw [show x 2 - x 0 = d - (x 0 - x 1) by rw [hd]; abel, inner_sub_right, a1, a3, sub_zero])).2.2
    have a5 : ⟪cross d w, x 4 - x 0⟫ = ⟪cross d w, x 4 - x 1⟫ := by
      rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_right, a3, sub_zero]
    rw [a5] at a4
    rcases lt_or_gt_of_ne (show ⟪cross d w, x 4 - x 1⟫ ≠ 0 by intro h0; rw [h0, zero_mul] at a4; exact lt_irrefl _ a4) with h0 | h0
    · exact ⟨-cross d w, neg_ne_zero.2 c0, by rw [inner_neg_left, a1, neg_zero], by rw [inner_neg_left, a2, neg_zero], by rw [inner_neg_left]; linarith⟩
    · exact ⟨_, c0, a1, a2, h0⟩
  have uu := real_inner_self_pos.2 u0
  have H0 : ⟪u, x 0 - x 1⟫ = 0 := by
    have := uw; rw [hw, inner_sub_right, inner_smul_right, inner_smul_right, ud, mul_zero, sub_zero] at this
    exact (mul_eq_zero.1 this).resolve_left dd.ne'
  have s : ∀ i : Fin 7, ⟪u, x i - x 0⟫ = ⟪u, x i - x 1⟫ := fun i => by simp only [inner_sub_right] at H0 ⊢; linarith
  obtain ⟨k6, k5, k3⟩ := heights h u0 (by rw [s]; simp) (by rw [s]; exact ud)
  simp only [s] at k6 k5 k3
  have low : ∀ {y : ℝ}, ⟪u, x 4 - x 1⟫ * y < 0 → y < 0 := fun hy => by by_contra hn; push Not at hn; linarith [mul_nonneg u4.le hn]
  replace k6 := low k6
  replace k5 := low k5
  replace k3 := low k3
  obtain ⟨a, b, c, a0, b0, c0, E⟩ := basis d0 u0 w0 (by rw [real_inner_comm]; exact ud) dw uw
  have E' : ∀ {m : ℝ³}, ⟪m, d⟫ = 0 → ∀ y, ⟪m, y⟫ = b * (⟪m, u⟫ * ⟪u, y⟫) + c * (⟪m, w⟫ * ⟪w, y⟫) := fun hm y => by rw [E, hm]; ring
  -- the base is hidden
  have m1 := E' (on h123 2 1)
  have mw : ⟪n123, w⟫ < 0 := by
    have := off h123 0 1
    rw [m1, H0, mul_zero, mul_zero, zero_add] at this
    by_contra hn; push Not at hn
    linarith [mul_nonneg c0.le (mul_nonneg hn Y0.le)]
  have mu : ⟪n123, u⟫ < 0 := by
    have := on h123 3 1
    rw [m1] at this
    by_contra hn; push Not at hn
    linarith [mul_nonneg b0.le (mul_nonneg hn (neg_pos.2 k3).le), mul_pos c0 (mul_pos (neg_pos.2 mw) Y3)]
  have Yp : ∀ i : Fin 7, ⟪n123, x i - x 1⟫ < 0 → ⟪u, x i - x 1⟫ < 0 → 0 < ⟪w, x i - x 1⟫ := fun i a1 a2 => by
    rw [m1] at a1
    by_contra hn; push Not at hn
    linarith [mul_pos b0 (mul_pos_of_neg_of_neg mu a2), mul_nonneg c0.le (mul_nonneg (neg_pos.2 mw).le (neg_nonneg.2 hn))]
  have Y5 := Yp 5 (off h123 5 1) k5
  have Y6 := Yp 6 (off h123 6 1) k6
  -- no face at the hub is seen from the side for all small tilts, except for `014` or `024` perpendicular to `12`
  have gen : ∀ {n : ℝ³} {i : Fin 7}, ⟪n, x i - x 1⟫ = 0 → ⟪n, d⟫ < 0 → ⟪d, x i - x 1⟫ ≠ 0 → ⟪n, u⟫ ≠ 0 ∨ -⟪n, w⟫ ≠ 0 := by
    intro n i a1 a2 a3
    by_contra hn; push Not at hn
    rw [E, hn.1, neg_eq_zero.1 hn.2] at a1
    simp only [zero_mul, mul_zero, add_zero] at a1
    exact (mul_ne_zero a0.ne' (mul_ne_zero a2.ne a3)) a1
  have gen' : ∀ {n : ℝ³} {i : Fin 7}, ⟪n, x i - x 2⟫ = 0 → ⟪n, x 1 - x 2⟫ < 0 → ⟪d, x i - x 2⟫ ≠ 0 → ⟪n, u⟫ ≠ 0 ∨ -⟪n, w⟫ ≠ 0 := by
    intro n i a1 a2 a3
    by_contra hn; push Not at hn
    rw [E, hn.1, neg_eq_zero.1 hn.2] at a1
    simp only [zero_mul, mul_zero, add_zero] at a1
    rw [← neg_sub, inner_neg_right, ← hd] at a2
    exact (mul_ne_zero a0.ne' (mul_ne_zero (by linarith) a3)) a1
  have G : ∀ {P : Prop} {n : ℝ³}, (¬ P → ⟪n, u⟫ ≠ 0 ∨ -⟪n, w⟫ ≠ 0) → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪n, u⟫ + ε * -⟪n, w⟫ ≠ 0 ∨ P := by
    intro P n hn
    by_cases hP : P
    · exact Eventually.of_forall fun _ => Or.inr hP
    · exact (eventually_ne (hn hP)).mono fun _ => Or.inl
  have e016 := eventually_ne (gen (on h016 6 1) (off h016 2 1) X6.ne')
  have e025 := eventually_ne (gen' (on h025 5 2) (off h025 1 2) X5.ne)
  have e014 := G (n := n014) (P := ⟪d, x 0 - x 1⟫ = 0) fun h0 => gen (on h014 0 1) (off h014 2 1) h0
  have e024 := G (n := n024) (P := ⟪d, x 0 - x 2⟫ = 0) fun h0 => gen' (on h024 0 2) (off h024 1 2) h0
  have low' : ∀ i : Fin 7, ⟪u, x i - x 1⟫ < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -⟪u, x i - x 1⟫ + ε * (⟪w, x i - x 1⟫ - ⟪w, x 0 - x 1⟫) := fun i hi =>
    eventually_pos _ (neg_pos.2 hi)
  have up : ∀ i : Fin 7, 0 < ⟪w, x i - x 1⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪u, u⟫ * ⟪w, x i - x 1⟫ + ε * (⟪w, w⟫ * ⟪u, x i - x 1⟫) := fun i hi =>
    eventually_pos _ (mul_pos uu hi)
  -- the cap `4`
  have e4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪u, u⟫ * ⟪w, x 4 - x 1⟫ + ε * (⟪w, w⟫ * ⟪u, x 4 - x 1⟫) ∨
      (0 < -(⟪u, u⟫ * ⟪w, x 4 - x 1⟫) + ε * -(⟪w, w⟫ * ⟪u, x 4 - x 1⟫) ∧ ⟪w, x 4 - x 1⟫ < 0 ∧ 0 < -⟪n124, u⟫ + ε * ⟪n124, w⟫) := by
    rcases le_or_gt 0 ⟪w, x 4 - x 1⟫ with h0 | h0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Or.inl (add_pos_of_nonneg_of_pos (mul_nonneg uu.le h0) (mul_pos hε (mul_pos ww u4)))
    · have l1 := E' (on h124 2 1)
      have lw : ⟪n124, w⟫ < 0 := by
        have := off h124 0 1
        rw [l1, H0, mul_zero, mul_zero, zero_add] at this
        by_contra hn; push Not at hn
        linarith [mul_nonneg c0.le (mul_nonneg hn Y0.le)]
      have lu : ⟪n124, u⟫ < 0 := by
        have := on h124 4 1
        rw [l1] at this
        by_contra hn; push Not at hn
        linarith [mul_nonneg b0.le (mul_nonneg hn u4.le), mul_pos c0 (mul_pos_of_neg_of_neg lw h0)]
      filter_upwards [eventually_pos (-(⟪w, w⟫ * ⟪u, x 4 - x 1⟫)) (neg_pos.2 (mul_neg_of_pos_of_neg uu h0)), eventually_pos ⟪n124, w⟫ (neg_pos.2 lu)] with ε p q
      exact Or.inr ⟨p, h0, q⟩
  obtain ⟨ε, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q016, q025⟩, q014⟩, q024⟩, q4⟩, l3⟩, l5⟩, l6⟩, p3⟩, p5⟩, p6⟩, pm⟩, ph⟩, ε0⟩⟩ := (((((((((((((e016.and e025).and e014).and e024).and e4).and
    (low' 3 k3)).and (low' 5 k5)).and (low' 6 k6)).and (up 3 Y3)).and (up 5 Y5)).and (up 6 Y6)).and (eventually_pos ⟪n123, w⟫ (neg_pos.2 mu))).and
    (eventually_pos (-⟪w, x 4 - x 1⟫) u4)).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  set v := u - ε • w with hv
  set z := ⟪u, u⟫ • w + (ε * ⟪w, w⟫) • u with hz
  have wu : ⟪w, u⟫ = 0 := by rw [real_inner_comm]; exact uw
  have iv : ∀ y : ℝ³, ⟪v, y⟫ = ⟪u, y⟫ - ε * ⟪w, y⟫ := fun y => by rw [hv, inner_sub_left, real_inner_smul_left]
  have iv' : ∀ y : ℝ³, ⟪y, v⟫ = ⟪y, u⟫ + ε * -⟪y, w⟫ := fun y => by rw [hv, inner_sub_right, inner_smul_right]; ring
  have iz : ∀ y : ℝ³, ⟪z, y⟫ = ⟪u, u⟫ * ⟪w, y⟫ + ε * (⟪w, w⟫ * ⟪u, y⟫) := fun y => by
    rw [hz, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have wd : ⟪w, d⟫ = 0 := by rw [real_inner_comm]; exact dw
  have vd : ⟪v, d⟫ = 0 := by rw [iv, ud, wd]; ring
  have zd : ⟪z, d⟫ = 0 := by rw [iz, ud, wd]; ring
  have zv : ⟪z, v⟫ = 0 := by rw [iv', iz, iz, wu, uw]; ring
  have v4 : 0 < ⟪v, x 4 - x 1⟫ := by rw [iv]; linarith
  have v0 : ⟪v, x 0 - x 1⟫ < 0 := by rw [iv, H0]; linarith [mul_pos ε0 Y0]
  have z0 : 0 < ⟪z, x 0 - x 1⟫ := by rw [iz, H0]; linarith [mul_pos uu Y0]
  have k4 : 0 < ⟪n124, v⟫ ∨ ⟪n124, v⟫ < 0 ∧ ⟪z, x 4 - x 1⟫ < 0 := by
    rcases q4 with q4 | ⟨q4, -, q5⟩
    · -- both `4` and the hub are above `12` on the screen, and `4` is higher
      left
      have vne : v ≠ 0 := by intro h0; rw [h0] at v4; simp at v4
      have zne : z ≠ 0 := by intro h0; rw [h0] at z0; simp at z0
      obtain ⟨a', b', c', -, b1, c1, F⟩ := basis d0 vne zne (by rw [real_inner_comm]; exact vd) (by rw [real_inner_comm]; exact zd) (by rw [real_inner_comm]; exact zv)
      have F0 := off h124 0 1
      have F4 := on h124 4 1
      rw [F, on h124 2 1] at F0 F4
      have z4 : 0 < ⟪z, x 4 - x 1⟫ := by rw [iz]; exact q4
      by_contra hn; push Not at hn
      have mz : 0 ≤ ⟪n124, z⟫ := by
        by_contra hq; push Not at hq
        linarith [mul_nonneg b1.le (mul_nonneg (neg_nonneg.2 hn) v4.le), mul_pos c1 (mul_pos (neg_pos.2 hq) z4)]
      linarith [mul_nonneg b1.le (mul_nonneg_of_nonpos_of_nonpos hn v0.le), mul_nonneg c1.le (mul_nonneg mz z0.le)]
    · exact Or.inr ⟨by rw [iv']; linarith, by rw [iz]; linarith⟩
  have V : View x v z := by
    refine ⟨vd, zd, zv, v4, v0, ?_, ?_, ?_, z0, by rw [iz]; exact p3, by rw [iz]; exact p5, by rw [iz]; exact p6, ⟨n123, h123, by rw [iv']; linarith⟩, n124, h124, k4⟩ <;>
      rw [iv, iv, H0] <;> linarith
  refine V.opens h h014 h016 h024 h025 X3 X3' X6 X5 (fun h0 => ?_) (by rw [iv']; exact q016) (by rw [iv']; exact q025) (by rw [iv']; exact q014) (by rw [iv']; exact q024)
  refine X4.resolve_left (not_le.2 ?_)
  rw [iz] at h0
  by_contra hn; push Not at hn
  linarith [mul_nonneg uu.le hn, mul_pos ε0 (mul_pos ww u4)]

/-! ### Three faces perpendicular to the base -/

/-- The feet of `6` and of the corner `3` on `12` are on the same side of the end `1`. -/
theorem foot6 {x : Fin 7 → ℝ³} {m l q d : ℝ³} (hm : IsOuterNormal x {1, 2, 3} m) (hl : IsOuterNormal x {1, 2, 4} l) (hq : IsOuterNormal x {1, 3, 6} q)
    (ml : ⟪m, l⟫ = 0) (mq : ⟪m, q⟫ = 0) (md : ⟪m, d⟫ = 0) (X3 : 0 < ⟪d, x 3 - x 1⟫) : 0 < ⟪d, x 6 - x 1⟫ := by
  have e0 : x 3 - x 1 ≠ 0 := by intro h0; rw [h0] at X3; simp at X3
  have m0 : m ≠ 0 := by rintro rfl; simpa using off hm 0 1
  have q0 : q ≠ 0 := by rintro rfl; simpa using off hq 0 1
  obtain ⟨a, b, c, a0, -, -, E⟩ := basis e0 m0 q0 (by rw [real_inner_comm]; exact on hm 3 1) (by rw [real_inner_comm]; exact on hq 3 1) mq
  have h1 := off hl 6 1
  rw [E, on hq 6 1, real_inner_comm m l, ml, zero_mul, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at h1
  rw [E, on hq 6 1, real_inner_comm m d, md, zero_mul, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
  have h2 := off hl 3 1
  have h3 : 0 < ⟪x 3 - x 1, x 6 - x 1⟫ := by
    by_contra hn; push Not at hn
    linarith [mul_nonneg a0.le (mul_nonneg_of_nonpos_of_nonpos h2.le hn)]
  exact mul_pos a0 (mul_pos X3 h3)

theorem perpendicular12 {x : Fin 7 → ℝ³} (h : Solid x) (hp : ∀ t ∈ ({{1, 2, 4}, {2, 3, 5}, {1, 3, 6}} : Finset (Finset (Fin 7))), ∀ m m', IsOuterNormal x {1, 2, 3} m →
    IsOuterNormal x t m' → ⟪m, m'⟫ = 0) (X3 : 0 < ⟪x 2 - x 1, x 3 - x 1⟫) (X3' : ⟪x 2 - x 1, x 3 - x 2⟫ < 0) : IsLocallyRupert (univ.image x) := by
  obtain ⟨m, hm⟩ := h {1, 2, 3} (by decide)
  obtain ⟨l, hl⟩ := h {1, 2, 4} (by decide)
  obtain ⟨q, hq⟩ := h {1, 3, 6} (by decide)
  obtain ⟨q', hq'⟩ := h {2, 3, 5} (by decide)
  have ml := hp _ (by decide) m l hm hl
  have X6 := foot6 (d := x 2 - x 1) hm hl hq ml (hp _ (by decide) m q hm hq) (on hm 2 1) X3
  have X5 : 0 < ⟪x 1 - x 2, x 5 - x 2⟫ := foot6 (x := x ∘ s12) (d := x 1 - x 2) (outer_perm _ hm) (outer_perm _ hl) (outer_perm _ hq') ml (hp _ (by decide) m q' hm hq')
    (on hm 1 2) (by change 0 < ⟪x 1 - x 2, x 3 - x 2⟫; rw [← neg_sub, inner_neg_left]; linarith)
  rw [← neg_sub, inner_neg_left] at X5
  set d := x 2 - x 1 with hd
  have d0 : d ≠ 0 := by intro h0; rw [h0] at X3; simp at X3
  have m0 : m ≠ 0 := by rintro rfl; simpa using off hm 0 1
  have l0 : l ≠ 0 := by rintro rfl; simpa using off hl 0 1
  have dd := real_inner_self_pos.2 d0
  have md := on hm 2 1
  have ld := on hl 2 1
  obtain ⟨a, b, c, a0, b0, c0, E⟩ := basis d0 m0 l0 (by rw [real_inner_comm]; exact md) (by rw [real_inner_comm]; exact ld) ml
  set w := ⟪d, d⟫ • (x 0 - x 1) - ⟪d, x 0 - x 1⟫ • d with hw
  have wd : ⟪w, d⟫ = 0 := by
    rw [hw, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm d (x 0 - x 1)]; ring
  have wm : ⟪w, m⟫ < 0 := by
    rw [hw, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm m d, md, mul_zero, sub_zero, real_inner_comm m (x 0 - x 1)]
    exact mul_neg_of_pos_of_neg dd (off hm 0 1)
  have wl : ⟪w, l⟫ < 0 := by
    rw [hw, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm l d, ld, mul_zero, sub_zero, real_inner_comm l (x 0 - x 1)]
    exact mul_neg_of_pos_of_neg dd (off hl 0 1)
  refine side12 h hw ?_ X3 X3' X6 (by linarith) (Or.inl ?_)
  · rw [E, wd, on hm 3 1]
    linarith [mul_pos c0 (mul_pos_of_neg_of_neg wl (off hl 3 1))]
  · rw [E, wd, on hl 4 1]
    linarith [mul_pos b0 (mul_pos_of_neg_of_neg wm (off hm 4 1))]

/-! ### The statements -/

theorem rotSolid {x : Fin 7 → ℝ³} (h : Solid x) : Solid (x ∘ rot) := h.comp rot (by decide +kernel)

theorem outer_push {x : Fin 7 → ℝ³} (π : Equiv.Perm (Fin 7)) {t t' : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal (x ∘ π) t m)
    (e : t.map π.toEmbedding = t') : IsOuterNormal x t' m := by
  subst e
  intro i hi j
  obtain ⟨k, hk, rfl⟩ := mem_map.1 hi
  have := h k hk (π.symm j)
  simpa [mem_map_equiv] using this

theorem im {x : Fin 7 → ℝ³} (π : Equiv.Perm (Fin 7)) (h : IsLocallyRupert (univ.image (x ∘ π))) : IsLocallyRupert (univ.image x) := by
  rwa [← image_image, image_univ_equiv] at h

/-- `side12` with angles. -/
theorem side12_angles {x : Fin 7 → ℝ³} (h : Solid x) {f : ℝ³} (hf : f ∈ line[ℝ, x 1, x 2]) (f0 : ⟪x 2 - x 1, x 0 - f⟫ = 0)
    (h0 : EuclideanGeometry.angle (x 0) f (x 3) < Real.pi / 2)
    (h1 : EuclideanGeometry.angle (x 2) (x 1) (x 3) < Real.pi / 2) (h2 : EuclideanGeometry.angle (x 1) (x 2) (x 3) < Real.pi / 2)
    (h3 : EuclideanGeometry.angle (x 2) (x 1) (x 6) < Real.pi / 2) (h4 : EuclideanGeometry.angle (x 1) (x 2) (x 5) < Real.pi / 2)
    (h5 : EuclideanGeometry.angle (x 0) f (x 4) ≤ Real.pi / 2 ∨
      EuclideanGeometry.angle (x 2) (x 1) (x 4) < Real.pi / 2 ∧ EuclideanGeometry.angle (x 1) (x 2) (x 4) < Real.pi / 2) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hf
  replace ht : f = x 1 + t • (x 2 - x 1) := by rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have dd := real_inner_self_pos.2 (sub_ne_zero.2 (h.injective.ne (show (2 : Fin 7) ≠ 1 by decide)))
  have ac : ∀ {i : Fin 7}, EuclideanGeometry.angle (x 1) (x 2) (x i) < Real.pi / 2 → ⟪x 2 - x 1, x i - x 2⟫ < 0 := fun hi => by
    have := acute hi; rw [← neg_sub, inner_neg_left] at this; linarith
  set d := x 2 - x 1
  have ht' : ⟪d, x 0 - x 1⟫ = t * ⟪d, d⟫ := by
    rw [ht, ← sub_sub, inner_sub_right, inner_smul_right] at f0; linarith
  have e1 : ∀ i : Fin 7, ⟪⟪d, d⟫ • (x 0 - x 1) - ⟪d, x 0 - x 1⟫ • d, x i - x 1⟫ = ⟪d, d⟫ * ⟪x 0 - f, x i - f⟫ := fun i => by
    have f1 : ⟪x 0 - f, d⟫ = 0 := by rw [real_inner_comm]; exact f0
    have a1 : ⟪x 0 - f, x i - f⟫ = ⟪x 0 - f, x i - x 1⟫ := by
      rw [show x i - f = (x i - x 1) - t • d by rw [ht]; abel, inner_sub_right, inner_smul_right, f1, mul_zero, sub_zero]
    have a2 : ⟪d, d⟫ • (x 0 - x 1) - ⟪d, x 0 - x 1⟫ • d = ⟪d, d⟫ • (x 0 - f) := by rw [ht', ht]; module
    rw [a1, a2, real_inner_smul_left]
  refine side12 h rfl ?_ (acute h1) (ac h2) (acute h3) (ac h4) (h5.imp (fun h6 => ?_) fun h6 => ⟨acute h6.1, ac h6.2⟩)
  · rw [e1]; exact mul_pos dd (acute h0)
  · rw [e1]; refine mul_nonneg dd.le ?_
    by_contra hn; push Not at hn
    exact absurd h6 (not_le.2 (InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.1 hn))

end Minimality.SideWall

namespace MinimalityExtra

open Minimality.SideWall Minimality.TricappedViews

theorem oneOfTwoCapsIsHigher : OneOfTwoCapsIsHigher := fun _ h _ h12 h31 h30 => higher h h12 h31 h30

theorem tricappedWithAcuteAnglesAtASideIsLocallyRupert : TricappedWithAcuteAnglesAtASideIsLocallyRupert := by
  intro x h s hs
  replace h : Solid x := h
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · intro f hf f0 h0 h1 h2 h3 h4 h5
    exact side12_angles h hf f0 h0 h1 h2 h3 h4 h5
  · intro f hf f0 h0 h1 h2 h3 h4 h5
    exact im Minimality.WideAngle.rot (side12_angles (rotSolid h) hf f0 h0 h1 h2 h3 h4 h5)
  · intro f hf f0 h0 h1 h2 h3 h4 h5
    exact im Minimality.TricappedViews.s23 (side12_angles h.s23 hf f0 h0 h1 h2 h3 h4 h5)

theorem tricappedWithPerpendicularFacesIsLocallyRupert : TricappedWithPerpendicularFacesIsLocallyRupert := by
  intro x h hp
  replace h : Solid x := h
  have hπ : ∀ π : Equiv.Perm (Fin 7), ({1, 2, 3} : Finset (Fin 7)).map π.toEmbedding = {1, 2, 3} →
      (∀ t ∈ ({{1, 2, 4}, {2, 3, 5}, {1, 3, 6}} : Finset (Finset (Fin 7))), t.map π.toEmbedding ∈ ({{1, 2, 4}, {2, 3, 5}, {1, 3, 6}} : Finset (Finset (Fin 7)))) →
      ∀ t ∈ ({{1, 2, 4}, {2, 3, 5}, {1, 3, 6}} : Finset (Finset (Fin 7))), ∀ m m', IsOuterNormal (x ∘ π) {1, 2, 3} m → IsOuterNormal (x ∘ π) t m' → ⟪m, m'⟫ = 0 :=
    fun π e1 e2 t ht m m' hm hm' => hp _ (e2 t ht) m m' (outer_push π hm e1) (outer_push π hm' rfl)
  have p : ∀ i j : Fin 7, i ≠ j → 0 < ⟪x i - x j, x i - x j⟫ := fun i j hij => real_inner_self_pos.2 (sub_ne_zero.2 (h.injective.ne hij))
  have p1 := p 2 1 (by decide)
  have p2 := p 3 1 (by decide)
  have e23 : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
  have e13 : x 1 - x 3 = -(x 3 - x 1) := by abel
  have e12 : x 1 - x 2 = -(x 2 - x 1) := by abel
  -- the base has acute angles at both ends of one of its sides
  by_cases a1 : 0 < ⟪x 2 - x 1, x 3 - x 1⟫
  · by_cases a2 : ⟪x 2 - x 1, x 3 - x 2⟫ < 0
    · exact perpendicular12 h hp a1 a2
    · refine im Minimality.TricappedViews.s23 (perpendicular12 h.s23 (hπ _ (by decide +kernel) (by decide +kernel)) ?_ ?_)
      · change 0 < ⟪x 3 - x 1, x 2 - x 1⟫; rw [real_inner_comm]; exact a1
      · change ⟪x 3 - x 1, x 2 - x 3⟫ < 0
        rw [e23, inner_sub_right] at a2
        rw [show x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) by abel, inner_sub_right, real_inner_comm]
        -- the angles at `2` and `3` are not both obtuse
        have := p 3 2 (by decide)
        rw [e23, real_inner_sub_sub_self, real_inner_comm (x 2 - x 1) (x 3 - x 1)] at this
        linarith
  · refine im Minimality.WideAngle.rot (perpendicular12 (rotSolid h) (hπ _ (by decide +kernel) (by decide +kernel)) ?_ ?_)
    · change 0 < ⟪x 3 - x 2, x 1 - x 2⟫
      rw [e23, e12, inner_neg_right, inner_sub_left, real_inner_comm]; linarith
    · change ⟪x 3 - x 2, x 1 - x 3⟫ < 0
      rw [e23, e13, inner_neg_right, inner_sub_left]; linarith

theorem allOutlinesOfTricappedNoperts : AllOutlinesOfTricappedNoperts := by
  intro x h hL
  obtain ⟨h1, h2, h3, h4⟩ := outlinesOfTricappedNoperts x h hL
  exact ⟨h1, h2, h3, h4.resolve_right fun h5 => hL (tricappedWithPerpendicularFacesIsLocallyRupert x h h5.1)⟩

end MinimalityExtra
