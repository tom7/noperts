module

public import MinimalityExtra.UnimodalOutline
public import MinimalityExtra.TricappedViews
public import MinimalityExtra.PentagonalBipyramid.Statements1

/-!
# Quadrilateral shadows of a bipyramid over a pentagon

The solid has the ring `0 1 2 3 4` and the apexes `5` and `6`. For at least two vertices `k` of the ring, the four neighbors of `k` are the outline of a view
(`exists_two`). For the proof take the affine relation between the five vertices of the ring. Two neighbors `1`, `3` of a vertex `2` are on one side of it, and
`2`, `4`, `0` on the other. The coefficients give an explicit view.

If the shadow is a quadrilateral and the solid is not locally Rupert, then two opposite corners are not lower than the two others (`alternates`).
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.QuadOutline

/-! ### Alternating heights -/

/-- A side of the shadow is the common edge of two planes, one visible and one hidden. -/
theorem planes {x : Fin 7 → ℝ³} {u m : ℝ³} {a b : Fin 7} (hm : ⟪m, u⟫ = 0) (hab : ⟪m, x b - x a⟫ = 0)
    (hj : ∀ j, j ≠ a → j ≠ b → ⟪m, x j - x a⟫ < 0) (hd : MinimalityExtra.det3 m u (x b - x a) < 0) :
    ∃ F G : ℝ³, ⟪F, x b - x a⟫ = 0 ∧ ⟪G, x b - x a⟫ = 0 ∧ 0 < MinimalityExtra.det3 F G (x b - x a) ∧
      (∀ j, ⟪F, x j - x a⟫ ≤ 0 ∧ ⟪G, x j - x a⟫ ≤ 0 ∧ (⟪F, x j - x a⟫ = 0 → ⟪G, x j - x a⟫ = 0 → j = a ∨ j = b)) ∧
      0 < ⟪F, u⟫ ∧ ⟪G, u⟫ < 0 := by
  set e := x b - x a with he
  set w := ⟪e, e⟫ • u - ⟪u, e⟫ • e with hw
  have we : ⟪w, e⟫ = 0 := by rw [hw, inner_sub_left, real_inner_smul_left, real_inner_smul_left]; ring
  have e0 : 0 < ⟪e, e⟫ := by
    rw [real_inner_self_pos]; rintro h0; rw [h0] at hd; simp [MinimalityExtra.det3] at hd
  have wu : 0 < ⟪w, u⟫ := by
    have h1 : ⟪w, w⟫ = ⟪e, e⟫ * ⟪w, u⟫ := by
      conv_lhs => rw [show ⟪w, w⟫ = ⟪w, ⟪e, e⟫ • u - ⟪u, e⟫ • e⟫ from rfl]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, we]; ring
    have h2 : w ≠ 0 := by
      intro h0
      have : MinimalityExtra.det3 m w e = ⟪e, e⟫ * MinimalityExtra.det3 m u e := by
        rw [hw]; simp only [MinimalityExtra.det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h0] at this
      have h3 : MinimalityExtra.det3 m 0 e = 0 := by simp [MinimalityExtra.det3]
      rw [h3] at this
      exact absurd this (mul_neg_of_pos_of_neg e0 hd).ne'
    have h3 := real_inner_self_pos.2 h2
    rw [h1] at h3
    exact (mul_pos_iff_of_pos_left e0).1 h3
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, j ≠ a → j ≠ b → 0 < -⟪m, x j - x a⟫ + ε * -⟪w, x j - x a⟫ ∧ 0 < -⟪m, x j - x a⟫ + ε * ⟪w, x j - x a⟫ := by
    refine eventually_all.2 fun j => ?_
    by_cases ja : j = a
    · exact .of_forall fun ε h => absurd ja h
    by_cases jb : j = b
    · exact .of_forall fun ε _ h => absurd jb h
    filter_upwards [eventually_pos (-⟪w, x j - x a⟫) (neg_pos.2 (hj j ja jb)), eventually_pos (⟪w, x j - x a⟫) (neg_pos.2 (hj j ja jb))] with ε h1 h2 _ _
    exact ⟨h1, h2⟩
  obtain ⟨ε, h, hε⟩ := (ev.and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have iF : ∀ z, ⟪m + ε • w, z⟫ = ⟪m, z⟫ + ε * ⟪w, z⟫ := fun z => by rw [inner_add_left, real_inner_smul_left]
  have iG : ∀ z, ⟪m - ε • w, z⟫ = ⟪m, z⟫ - ε * ⟪w, z⟫ := fun z => by rw [inner_sub_left, real_inner_smul_left]
  refine ⟨m + ε • w, m - ε • w, by rw [iF, hab, we]; ring, by rw [iG, hab, we]; ring, ?_, fun j => ?_, by rw [iF, hm]; linarith [mul_pos hε wu],
    by rw [iG, hm]; linarith [mul_pos hε wu]⟩
  · have : MinimalityExtra.det3 (m + ε • w) (m - ε • w) e = 2 * ε * ⟪e, e⟫ * -MinimalityExtra.det3 m u e := by
      rw [hw]; simp only [MinimalityExtra.det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; have := neg_pos.2 hd; positivity
  · rw [iF, iG]
    by_cases ja : j = a
    · subst ja; simp
    by_cases jb : j = b
    · subst jb; rw [← he, hab, we]; simp
    obtain ⟨h1, h2⟩ := h j ja jb
    exact ⟨by linarith, by linarith, fun h3 => by linarith⟩

/-- The sign of the turn from the normal of a side to the side is the opposite of the sign of the area. -/
theorem turn {m u e w : ℝ³} (hm : ⟪m, u⟫ = 0) (he : ⟪m, e⟫ = 0) (hw : ⟪m, w⟫ < 0) (hA : 0 < MinimalityExtra.det3 e w u) :
    MinimalityExtra.det3 m u e < 0 := by
  have h : MinimalityExtra.det3 m u e * MinimalityExtra.det3 e w u = ⟪m, w⟫ * (⟪u, u⟫ * ⟪e, e⟫ - ⟪u, e⟫ * ⟪u, e⟫) := by
    have : MinimalityExtra.det3 m u e * MinimalityExtra.det3 e w u = ⟪m, w⟫ * (⟪u, u⟫ * ⟪e, e⟫ - ⟪u, e⟫ * ⟪u, e⟫) +
        ⟪m, e⟫ * (⟪u, w⟫ * ⟪e, u⟫ - ⟪u, u⟫ * ⟪e, w⟫) + ⟪m, u⟫ * (⟪u, e⟫ * ⟪e, w⟫ - ⟪u, w⟫ * ⟪e, e⟫) := by
      simp only [MinimalityExtra.det3, inner3]; ring
    rw [this, hm, he]; ring
  have g : 0 ≤ ⟪u, u⟫ * ⟪e, e⟫ - ⟪u, e⟫ * ⟪u, e⟫ := by linarith [real_inner_mul_inner_self_le u e]
  by_contra h0
  push Not at h0
  have h1 : 0 ≤ ⟪m, w⟫ * (⟪u, u⟫ * ⟪e, e⟫ - ⟪u, e⟫ * ⟪u, e⟫) := h ▸ mul_nonneg h0 hA.le
  have g0 : ⟪u, u⟫ * ⟪e, e⟫ - ⟪u, e⟫ * ⟪u, e⟫ = 0 := le_antisymm (by by_contra h2; push Not at h2; linarith [mul_neg_of_neg_of_pos hw h2]) g
  -- `u` and `e` are parallel, so the area is zero
  have k : MinimalityExtra.det3 e w u * MinimalityExtra.det3 e w u = ⟪w, w⟫ * (⟪u, u⟫ * ⟪e, e⟫ - ⟪u, e⟫ * ⟪u, e⟫) -
      ⟪⟪w, e⟫ • u - ⟪w, u⟫ • e, ⟪w, e⟫ • u - ⟪w, u⟫ • e⟫ := by
    simp only [MinimalityExtra.det3, inner3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [g0] at k
  linarith [mul_pos hA hA, real_inner_self_nonneg (x := ⟪w, e⟫ • u - ⟪w, u⟫ • e)]

/-- The converse of `turn`. -/
theorem flip {m u e w : ℝ³} (hm : ⟪m, u⟫ = 0) (he : ⟪m, e⟫ = 0) (hw : ⟪m, w⟫ < 0) (hd : MinimalityExtra.det3 m u e < 0) :
    0 < MinimalityExtra.det3 e w u := by
  have h : MinimalityExtra.det3 m u e * MinimalityExtra.det3 e w u = ⟪m, w⟫ * (⟪u, u⟫ * ⟪e, e⟫ - ⟪u, e⟫ * ⟪u, e⟫) := by
    have : MinimalityExtra.det3 m u e * MinimalityExtra.det3 e w u = ⟪m, w⟫ * (⟪u, u⟫ * ⟪e, e⟫ - ⟪u, e⟫ * ⟪u, e⟫) +
        ⟪m, e⟫ * (⟪u, w⟫ * ⟪e, u⟫ - ⟪u, u⟫ * ⟪e, w⟫) + ⟪m, u⟫ * (⟪u, e⟫ * ⟪e, w⟫ - ⟪u, w⟫ * ⟪e, e⟫) := by
      simp only [MinimalityExtra.det3, inner3]; ring
    rw [this, hm, he]; ring
  have k : MinimalityExtra.det3 m u e * MinimalityExtra.det3 m u e = ⟪m, m⟫ * (⟪u, u⟫ * ⟪e, e⟫ - ⟪u, e⟫ * ⟪u, e⟫) := by
    have : MinimalityExtra.det3 m u e * MinimalityExtra.det3 m u e = ⟪m, m⟫ * (⟪u, u⟫ * ⟪e, e⟫ - ⟪u, e⟫ * ⟪u, e⟫) -
        ⟪m, u⟫ * (⟪m, u⟫ * ⟪e, e⟫ - ⟪u, e⟫ * ⟪m, e⟫) + ⟪m, e⟫ * (⟪m, u⟫ * ⟪u, e⟫ - ⟪u, u⟫ * ⟪m, e⟫) := by
      simp only [MinimalityExtra.det3, inner3]; ring
    rw [this, hm, he]; ring
  have g : 0 < ⟪u, u⟫ * ⟪e, e⟫ - ⟪u, e⟫ * ⟪u, e⟫ := by
    have := mul_pos_of_neg_of_neg hd hd
    rw [k] at this
    exact (pos_iff_pos_of_mul_pos this).1 (lt_of_le_of_ne real_inner_self_nonneg fun h0 => by rw [← h0] at this; simp at this)
  by_contra h1
  linarith [mul_neg_of_neg_of_pos hw g, mul_nonneg_of_nonpos_of_nonpos hd.le (not_lt.1 h1)]

/-- The triangle of three corners in a row is not flat. -/
theorem area_ne {m m' u e w : ℝ³} (hu : u ≠ 0) (hm : ⟪m, u⟫ = 0) (he : ⟪m, e⟫ = 0) (hw : ⟪m, w⟫ < 0) (hm' : ⟪m', u⟫ = 0) (he' : ⟪m', e⟫ ≠ 0) :
    MinimalityExtra.det3 e w u ≠ 0 := by
  intro h0
  have c : ∀ i j k : Fin 3, (i, j, k) ∈ ({(0, 1, 2), (1, 2, 0), (2, 0, 1)} : Finset (Fin 3 × Fin 3 × Fin 3)) → u j * e k - u k * e j = 0 := by
    intro i j k h
    have : MinimalityExtra.det3 e w u * m i = ⟪m, e⟫ * (w j * u k - w k * u j) + ⟪m, w⟫ * (u j * e k - u k * e j) + ⟪m, u⟫ * (e j * w k - e k * w j) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp only [MinimalityExtra.det3, inner3] <;> ring
    rw [h0, he, hm] at this
    exact (mul_eq_zero.1 (by linarith : ⟪m, w⟫ * (u j * e k - u k * e j) = 0)).resolve_left hw.ne
  have c0 := c 0 1 2 (by decide)
  have c1 := c 1 2 0 (by decide)
  have c2 := c 2 0 1 (by decide)
  have : ⟪u, u⟫ * ⟪m', e⟫ = ⟪u, e⟫ * ⟪m', u⟫ := by
    simp only [inner3]
    linear_combination (u 1 * m' 2 - u 2 * m' 1) * c0 + (u 2 * m' 0 - u 0 * m' 2) * c1 + (u 0 * m' 1 - u 1 * m' 0) * c2
  rw [hm', mul_zero] at this
  exact (mul_eq_zero.1 this).elim (real_inner_self_pos.2 hu).ne' he'

theorem area_cycle (a b c u : ℝ³) : MinimalityExtra.det3 (c - b) (a - b) u = MinimalityExtra.det3 (b - a) (c - a) u := by
  simp only [MinimalityExtra.det3, PiLp.sub_apply]; ring

theorem zmod4 {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2, h3]

/-- The two pairs of opposite corners, if the corners are in counterclockwise order. -/
theorem alternates_pos {x : Fin 7 → ℝ³} {u : ℝ³} {a b c d : Fin 7} (hx : Function.Injective x) (hn : [a, b, c, d].Nodup) (hu : u ≠ 0)
    (h1 : Side x u a b) (h2 : Side x u b c) (h3 : Side x u c d) (h4 : Side x u d a) (hA : 0 < MinimalityExtra.det3 (x b - x a) (x c - x a) u)
    (hL : ¬ IsLocallyRupert (univ.image x)) :
    (⟪x b, u⟫ ≤ ⟪x a, u⟫ ∧ ⟪x d, u⟫ ≤ ⟪x a, u⟫ ∧ ⟪x b, u⟫ ≤ ⟪x c, u⟫ ∧ ⟪x d, u⟫ ≤ ⟪x c, u⟫) ∨
      (⟪x a, u⟫ ≤ ⟪x b, u⟫ ∧ ⟪x a, u⟫ ≤ ⟪x d, u⟫ ∧ ⟪x c, u⟫ ≤ ⟪x b, u⟫ ∧ ⟪x c, u⟫ ≤ ⟪x d, u⟫) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := hn
  obtain ⟨m1, p1, q1, s1⟩ := h1
  obtain ⟨m2, p2, q2, s2⟩ := h2
  obtain ⟨m3, p3, q3, s3⟩ := h3
  obtain ⟨m4, p4, q4, s4⟩ := h4
  have d1 := turn p1 q1 (s1 c (Ne.symm ac) (Ne.symm bc)) hA
  have d2 := turn p2 q2 (s2 a ab ac) (by rw [area_cycle]; exact hA)
  have A2 := flip p2 q2 (s2 d (Ne.symm bd) (Ne.symm cd)) d2
  have d3 := turn p3 q3 (s3 b bc bd) (by rw [area_cycle]; exact A2)
  have A3 := flip p3 q3 (s3 a ac ad) d3
  have d4 := turn p4 q4 (s4 c cd (Ne.symm ac)) (by rw [area_cycle]; exact A3)
  obtain ⟨F1, G1, e1, f1, g1, k1, v1, w1⟩ := planes p1 q1 s1 d1
  obtain ⟨F2, G2, e2, f2, g2, k2, v2, w2⟩ := planes p2 q2 s2 d2
  obtain ⟨F3, G3, e3, f3, g3, k3, v3, w3⟩ := planes p3 q3 s3 d3
  obtain ⟨F4, G4, e4, f4, g4, k4, v4, w4⟩ := planes p4 q4 s4 d4
  by_contra hno
  have mem : ∀ i, x i ∈ univ.image x := fun i => mem_image_of_mem _ (mem_univ i)
  have hf : ∀ {F G : ℝ³} {i j : Fin 7}, (∀ l, ⟪F, x l - x i⟫ ≤ 0 ∧ ⟪G, x l - x i⟫ ≤ 0 ∧ (⟪F, x l - x i⟫ = 0 → ⟪G, x l - x i⟫ = 0 → l = i ∨ l = j)) →
      ∀ w ∈ univ.image x, ⟪F, w - x i⟫ ≤ 0 ∧ ⟪G, w - x i⟫ ≤ 0 ∧ (⟪F, w - x i⟫ = 0 → ⟪G, w - x i⟫ = 0 → w = x i ∨ w = x j) := by
    intro F G i j h w hw
    obtain ⟨l, -, rfl⟩ := mem_image.1 hw
    exact ⟨(h l).1, (h l).2.1, fun h1 h2 => ((h l).2.2 h1 h2).imp (congrArg x) (congrArg x)⟩
  refine hL (unimodalOutlineNextToViewLocally _ u 0 4 (![x a, x b, x c, x d] : Fin 4 → ℝ³) (![F1, F2, F3, F4] : Fin 4 → ℝ³) (![G1, G2, G3, G4] : Fin 4 → ℝ³)
    hu le_rfl ?_ (zmod4 ⟨mem a, e1, f1, g1⟩ ⟨mem b, e2, f2, g2⟩ ⟨mem c, e3, f3, g3⟩ ⟨mem d, e4, f4, g4⟩) (zmod4 (hf k1) (hf k2) (hf k3) (hf k4))
    (zmod4 (.inl v1) (.inl v2) (.inl v3) (.inl v4)) (zmod4 (.inl w1) (.inl w2) (.inl w3) (.inl w4)) ?_)
  · have : (![x a, x b, x c, x d] : Fin 4 → ℝ³) = x ∘ ![a, b, c, d] := by ext i; fin_cases i <;> rfl
    rw [this]
    refine hx.comp ?_
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h ab
      | exact absurd h ac
      | exact absurd h ad
      | exact absurd h bc
      | exact absurd h bd
      | exact absurd h cd
      | exact absurd h.symm ab
      | exact absurd h.symm ac
      | exact absurd h.symm ad
      | exact absurd h.symm bc
      | exact absurd h.symm bd
      | exact absurd h.symm cd
  · intro i j
    revert i j
    refine zmod4 (zmod4 ?_ ?_ ?_ ?_) (zmod4 ?_ ?_ ?_ ?_) (zmod4 ?_ ?_ ?_ ?_) (zmod4 ?_ ?_ ?_ ?_)
    all_goals first
      | exact fun h => absurd (by decide) h
      | exact fun _ h => absurd (by decide) h
      | exact fun _ _ h => absurd (by decide) h
      | exact fun _ _ _ s1 s2 s3 s4 => hno (.inl ⟨s2, s1, s3, s4⟩)
      | exact fun _ _ _ s1 s2 s3 s4 => hno (.inl ⟨s4, s3, s1, s2⟩)
      | exact fun _ _ _ s1 s2 s3 s4 => hno (.inr ⟨s1, s4, s2, s3⟩)
      | exact fun _ _ _ s1 s2 s3 s4 => hno (.inr ⟨s3, s2, s4, s1⟩)

theorem _root_.MinimalityExtra.quadrilateralOutlineAlternates : QuadrilateralOutlineAlternates := by
  intro x u r hx hr ⟨hu, h⟩ hL
  have h1 : Side x u (r 0) (r 1) := h 0
  have h2 : Side x u (r 1) (r 2) := h 1
  have h3 : Side x u (r 2) (r 3) := h 2
  have h4 : Side x u (r 3) (r 0) := h 3
  have ne : ∀ i j : Fin 4, i ≠ j → r i ≠ r j := fun i j hij e => hij (hr e)
  have n1 : [r 0, r 1, r 2, r 3].Nodup := by simp [hr.eq_iff]
  simp only [max_le_iff, le_min_iff]
  rcases lt_trichotomy (MinimalityExtra.det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) u) 0 with hA | hA | hA
  · -- look from the other side
    have neg : ∀ {i j : Fin 7}, Side x u i j → Side x (-u) i j := fun ⟨m, k1, k2⟩ => ⟨m, by rw [inner_neg_right, k1, neg_zero], k2⟩
    have hB : 0 < MinimalityExtra.det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) (-u) := by
      have : MinimalityExtra.det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) (-u) = -MinimalityExtra.det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) u := by
        simp only [MinimalityExtra.det3, PiLp.neg_apply]; ring
      rw [this]; linarith
    rcases alternates_pos hx n1 (neg_ne_zero.2 hu) (neg h1) (neg h2) (neg h3) (neg h4) hB hL with h | h <;> simp only [inner_neg_right, neg_le_neg_iff] at h <;> (clear * - h; tauto)
  · obtain ⟨m, p1, q1, s1⟩ := h1
    obtain ⟨m', p2, q2, s2⟩ := h2
    have := s2 (r 0) (ne 0 1 (by decide)) (ne 0 2 (by decide))
    refine absurd hA (area_ne hu p1 q1 (s1 (r 2) (ne 2 0 (by decide)) (ne 2 1 (by decide))) p2 fun h0 => ?_)
    rw [inner_sub_right] at h0 this; linarith
  · rcases alternates_pos hx n1 hu h1 h2 h3 h4 hA hL with h | h <;> (clear * - h; tauto)

/-! ### The bipyramid -/

/-- The ten faces. -/
abbrev faces : Finset (Finset (Fin 7)) :=
  {{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}}

def Bipyramid (x : Fin 7 → ℝ³) : Prop := ∀ t ∈ faces, ∃ m, IsOuterNormal x t m

/-- The affine relation of the ring, with `1` and `3` on one side and `2`, `4`, `0` on the other. -/
structure Relation (x : Fin 7 → ℝ³) (p q a b c : ℝ) : Prop where
  hp : 0 < p
  hq : 0 < q
  ha : 0 < a
  hb : 0 ≤ b
  hc : 0 ≤ c
  sum : p + q = a + b + c
  eq : p • x 1 + q • x 3 = a • x 2 + b • x 4 + c • x 0

/-- In terms of the distances from the plane through `x k`. -/
theorem Relation.rel {x : Fin 7 → ℝ³} {p q a b c : ℝ} (h : Relation x p q a b c) (m : ℝ³) (k : Fin 7) :
    p * ⟪m, x 1 - x k⟫ + q * ⟪m, x 3 - x k⟫ = a * ⟪m, x 2 - x k⟫ + b * ⟪m, x 4 - x k⟫ + c * ⟪m, x 0 - x k⟫ := by
  have e := congrArg (fun v => ⟪m, v⟫) h.eq
  simp only [inner_add_right, real_inner_smul_right] at e
  simp only [inner_sub_right]
  linear_combination e - ⟪m, x k⟫ * h.sum

theorem outline4 {x : Fin 7 → ℝ³} {u : ℝ³} {a b c d : Fin 7} (hu : u ≠ 0) (h1 : Side x u a b) (h2 : Side x u b c) (h3 : Side x u c d)
    (h4 : Side x u d a) : HasOutline x u ![a, b, c, d] := by
  refine ⟨hu, fun i => ?_⟩
  fin_cases i
  exacts [h1, h2, h3, h4]

theorem outline_mirror {x : Fin 7 → ℝ³} {u : ℝ³} {a b c d : Fin 7} (h : HasOutline x u ![a, b, c, d]) : HasOutline x u ![c, b, a, d] := by
  obtain ⟨hu, h⟩ := h
  have h1 : Side x u a b := h 0
  have h2 : Side x u b c := h 1
  have h3 : Side x u c d := h 2
  have h4 : Side x u d a := h 3
  exact outline4 hu h2.symm h1.symm h4.symm h3.symm

/-- The view for `a ≤ q`: the four neighbors of `1`. -/
theorem view1 {x : Fin 7 → ℝ³} (h : Bipyramid x) {p q a b c : ℝ} (r : Relation x p q a b c) (haq : a ≤ q) : ∃ u, HasOutline x u ![0, 5, 2, 6] := by
  have hbc : p ≤ b + c := by linarith [r.sum]
  -- the values of the outer normals at the view
  have val : ∀ (m : ℝ³) (k : Fin 7) (ε : ℝ), ⟪m, (b + c) • x 1 - b • x 4 - c • x 0 + ε • (x 1 - x 2)⟫ =
      (b + c) * ⟪m, x 1 - x k⟫ - b * ⟪m, x 4 - x k⟫ - c * ⟪m, x 0 - x k⟫ + ε * (⟪m, x 1 - x k⟫ - ⟪m, x 2 - x k⟫) := fun m k ε => by
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  obtain ⟨m015, n015⟩ := h {0, 1, 5} (by decide)
  obtain ⟨m125, n125⟩ := h {1, 2, 5} (by decide)
  obtain ⟨m235, n235⟩ := h {2, 3, 5} (by decide)
  obtain ⟨m045, n045⟩ := h {0, 4, 5} (by decide)
  obtain ⟨m016, n016⟩ := h {0, 1, 6} (by decide)
  obtain ⟨m126, n126⟩ := h {1, 2, 6} (by decide)
  obtain ⟨m236, n236⟩ := h {2, 3, 6} (by decide)
  obtain ⟨m046, n046⟩ := h {0, 4, 6} (by decide)
  have v01 : ∀ {t : Finset (Fin 7)} {m : ℝ³}, IsOuterNormal x t m → 0 ∈ t ∧ 1 ∈ t ∧ 2 ∉ t ∧ 4 ∉ t → ∀ ε : ℝ, 0 < ε →
      0 < ⟪m, (b + c) • x 1 - b • x 4 - c • x 0 + ε • (x 1 - x 2)⟫ := fun n ht ε hε => by
    rw [val _ 0, on n 1 0 ht.2.1 ht.1, on n 0 0 ht.1 ht.1]
    linarith [mul_neg_of_pos_of_neg hε (off n 2 0 ht.2.2.1 ht.1), mul_nonpos_of_nonneg_of_nonpos r.hb (off n 4 0 ht.2.2.2 ht.1).le]
  have v12 : ∀ {t : Finset (Fin 7)} {m : ℝ³}, IsOuterNormal x t m → 1 ∈ t ∧ 2 ∈ t ∧ 4 ∉ t ∧ 0 ∉ t → ∀ ε : ℝ, 0 < ε →
      0 < ⟪m, (b + c) • x 1 - b • x 4 - c • x 0 + ε • (x 1 - x 2)⟫ := fun n ht ε hε => by
    rw [val _ 1, on n 1 1 ht.1 ht.1, on n 2 1 ht.2.1 ht.1]
    have h4 := off n 4 1 ht.2.2.1 ht.1
    have h0 := off n 0 1 ht.2.2.2 ht.1
    rcases r.hb.eq_or_lt with hb | hb
    · linarith [mul_neg_of_pos_of_neg (show 0 < c by linarith [r.hp]) h0, mul_nonpos_of_nonneg_of_nonpos r.hb h4.le]
    · linarith [mul_neg_of_pos_of_neg hb h4, mul_nonpos_of_nonneg_of_nonpos r.hc h0.le]
  have v23 : ∀ {t : Finset (Fin 7)} {m : ℝ³}, IsOuterNormal x t m → 2 ∈ t ∧ 3 ∈ t ∧ 1 ∉ t → ∀ ε : ℝ, 0 < ε →
      ⟪m, (b + c) • x 1 - b • x 4 - c • x 0 + ε • (x 1 - x 2)⟫ < 0 := fun {t m} n ht ε hε => by
    have e := r.rel m 2
    rw [on n 2 2 ht.1 ht.1, on n 3 2 ht.2.1 ht.1] at e
    have h1 := off n 1 2 ht.2.2 ht.1
    rw [val _ 2, on n 2 2 ht.1 ht.1]
    linarith [mul_neg_of_pos_of_neg hε h1, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hbc) h1.le]
  have v40 : ∀ {t : Finset (Fin 7)} {m : ℝ³}, IsOuterNormal x t m → 4 ∈ t ∧ 0 ∈ t ∧ 1 ∉ t → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ⟪m, (b + c) • x 1 - b • x 4 - c • x 0 + ε • (x 1 - x 2)⟫ < 0 := fun {t m} n ht => by
    have h1 := off n 1 0 ht.2.2 ht.2.1
    filter_upwards [eventually_pos (-(⟪m, x 1 - x 0⟫ - ⟪m, x 2 - x 0⟫)) (neg_pos.2 (mul_neg_of_pos_of_neg (show 0 < b + c by linarith [r.hp]) h1))] with ε hε
    rw [val _ 0, on n 4 0 ht.1 ht.2.1, on n 0 0 ht.2.1 ht.2.1]
    linarith
  obtain ⟨ε, ⟨e5, e6⟩, hε⟩ := (((v40 n045 (by decide)).and (v40 n046 (by decide))).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have p1 := v01 n015 (by decide) ε hε
  exact ⟨_, outline4 (fun h0 => by rw [h0, inner_zero_right] at p1; exact p1.false) (side n015 n045 p1 e5 0 5) (side n125 n235 (v12 n125 (by decide) ε hε) (v23 n235 (by decide) ε hε) 5 2)
    (side n126 n236 (v12 n126 (by decide) ε hε) (v23 n236 (by decide) ε hε) 2 6) (side n016 n046 (v01 n016 (by decide) ε hε) e6 6 0)⟩

/-- The view for `q < a`: the four neighbors of `4`. -/
theorem view4 {x : Fin 7 → ℝ³} (h : Bipyramid x) {p q a b c : ℝ} (r : Relation x p q a b c) (haq : q < a) : ∃ u, HasOutline x u ![3, 5, 0, 6] := by
  have hbc : b + c < p := by linarith [r.sum]
  have hpc : 0 < p - c := by linarith [r.hb]
  have val : ∀ (m : ℝ³) (k : Fin 7), ⟪m, c • x 0 + (p - c) • x 4 - p • x 1⟫ = c * ⟪m, x 0 - x k⟫ + (p - c) * ⟪m, x 4 - x k⟫ - p * ⟪m, x 1 - x k⟫ := fun m k => by
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  obtain ⟨m015, n015⟩ := h {0, 1, 5} (by decide)
  obtain ⟨m235, n235⟩ := h {2, 3, 5} (by decide)
  obtain ⟨m345, n345⟩ := h {3, 4, 5} (by decide)
  obtain ⟨m045, n045⟩ := h {0, 4, 5} (by decide)
  obtain ⟨m016, n016⟩ := h {0, 1, 6} (by decide)
  obtain ⟨m236, n236⟩ := h {2, 3, 6} (by decide)
  obtain ⟨m346, n346⟩ := h {3, 4, 6} (by decide)
  obtain ⟨m046, n046⟩ := h {0, 4, 6} (by decide)
  have v34 : ∀ {t : Finset (Fin 7)} {m : ℝ³}, IsOuterNormal x t m → 3 ∈ t ∧ 4 ∈ t ∧ 2 ∉ t → 0 < ⟪m, c • x 0 + (p - c) • x 4 - p • x 1⟫ := fun {t m} n ht => by
    have e := r.rel m 3
    rw [on n 3 3 ht.1 ht.1, on n 4 3 ht.2.1 ht.1] at e
    rw [val _ 3, on n 4 3 ht.2.1 ht.1]
    linarith [mul_neg_of_pos_of_neg r.ha (off n 2 3 ht.2.2 ht.1)]
  have v40 : ∀ {t : Finset (Fin 7)} {m : ℝ³}, IsOuterNormal x t m → 4 ∈ t ∧ 0 ∈ t ∧ 1 ∉ t → 0 < ⟪m, c • x 0 + (p - c) • x 4 - p • x 1⟫ := fun {t m} n ht => by
    rw [val _ 0, on n 4 0 ht.1 ht.2.1, on n 0 0 ht.2.1 ht.2.1]
    linarith [mul_neg_of_pos_of_neg r.hp (off n 1 0 ht.2.2 ht.2.1)]
  have v01 : ∀ {t : Finset (Fin 7)} {m : ℝ³}, IsOuterNormal x t m → 0 ∈ t ∧ 1 ∈ t ∧ 4 ∉ t → ⟪m, c • x 0 + (p - c) • x 4 - p • x 1⟫ < 0 := fun {t m} n ht => by
    rw [val _ 0, on n 1 0 ht.2.1 ht.1, on n 0 0 ht.1 ht.1]
    linarith [mul_neg_of_pos_of_neg hpc (off n 4 0 ht.2.2 ht.1)]
  have v23 : ∀ {t : Finset (Fin 7)} {m : ℝ³}, IsOuterNormal x t m → 2 ∈ t ∧ 3 ∈ t ∧ 4 ∉ t → ⟪m, c • x 0 + (p - c) • x 4 - p • x 1⟫ < 0 := fun {t m} n ht => by
    have e := r.rel m 2
    rw [on n 2 2 ht.1 ht.1, on n 3 2 ht.2.1 ht.1] at e
    rw [val _ 2]
    linarith [mul_neg_of_pos_of_neg (sub_pos.2 hbc) (off n 4 2 ht.2.2 ht.1)]
  have p1 := v34 n345 (by decide)
  exact ⟨_, outline4 (fun h0 => by rw [h0, inner_zero_right] at p1; exact p1.false) (side n345 n235 p1 (v23 n235 (by decide)) 3 5) (side n045 n015 (v40 n045 (by decide)) (v01 n015 (by decide)) 5 0)
    (side n046 n016 (v40 n046 (by decide)) (v01 n016 (by decide)) 0 6) (side n346 n236 (v34 n346 (by decide)) (v23 n236 (by decide)) 6 3)⟩

/-! ### The relation, up to a rotation -/

/-- A permutation of the ring that fixes the apexes. -/
def ring (e : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 7) := finSumFinEquiv.permCongr (Equiv.sumCongr e (Equiv.refl (Fin 2)))

/-- The rotation that moves `2` to `i`, and the same after the reflection that fixes `2`. -/
def rot (i : Fin 5) : Equiv.Perm (Fin 7) := ring (Equiv.addRight (i - 2))
def rot' (i : Fin 5) : Equiv.Perm (Fin 7) := ring ((Equiv.subLeft 4).trans (Equiv.addRight (i - 2)))

theorem Bipyramid.comp {x : Fin 7 → ℝ³} (h : Bipyramid x) (π : Equiv.Perm (Fin 7)) (hπ : ∀ t ∈ faces, t.map π.toEmbedding ∈ faces) : Bipyramid (x ∘ π) :=
  fun t ht => (h _ (hπ t ht)).imp fun _ => outer_comp π

theorem rot_faces : ∀ i, ∀ t ∈ faces, t.map (rot i).toEmbedding ∈ faces := by decide +kernel
theorem rot'_faces : ∀ i, ∀ t ∈ faces, t.map (rot' i).toEmbedding ∈ faces := by decide +kernel

/-- Signs around the ring: If no three neighbors have the same weak sign, then two neighbors of some vertex are on one side, and the three others are on the other side. -/
theorem signs : ∀ s : Fin 5 → SignType, (∀ k, ¬ (0 ≤ s k ∧ 0 ≤ s (k + 1) ∧ 0 ≤ s (k + 2)) ∧ ¬ (s k ≤ 0 ∧ s (k + 1) ≤ 0 ∧ s (k + 2) ≤ 0)) →
    ∃ i, (s (i - 1) = 1 ∧ s (i + 1) = 1 ∧ s i = -1 ∧ s (i + 2) ≤ 0 ∧ s (i - 2) ≤ 0) ∨ (s (i - 1) = -1 ∧ s (i + 1) = -1 ∧ s i = 1 ∧ 0 ≤ s (i + 2) ∧ 0 ≤ s (i - 2)) := by
  decide +kernel

theorem exists_dependence (x : Fin 7 → ℝ³) : ∃ g : Fin 5 → ℝ, (∑ i, g i = 0) ∧ (∑ i, g i • x (Fin.castAdd 2 i) = 0) ∧ ∃ i, g i ≠ 0 := by
  have h : ¬ LinearIndependent ℝ (fun i : Fin 5 => ((1 : ℝ), x (Fin.castAdd 2 i))) := fun h => by
    have := h.fintype_card_le_finrank
    simp [Module.finrank_prod] at this
  obtain ⟨g, hg, hi⟩ := Fintype.not_linearIndependent_iff.1 h
  refine ⟨g, ?_, ?_, hi⟩
  · simpa [Prod.fst_sum] using congrArg Prod.fst hg
  · simpa [Prod.snd_sum] using congrArg Prod.snd hg

theorem five {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) : ∀ i, ∑ j, f j = f (i - 1) + f (i + 1) + f i + f (i + 2) + f (i - 2) := by
  intro i
  rw [← Equiv.sum_comp (Equiv.addRight i) f, Fin.sum_univ_five]
  have e : ∀ i : Fin 5, (0 : Fin 5) + i = i ∧ 1 + i = i + 1 ∧ 2 + i = i + 2 ∧ 3 + i = i - 2 ∧ 4 + i = i - 1 := by decide
  obtain ⟨e0, e1, e2, e3, e4⟩ := e i
  simp only [Equiv.coe_addRight, e0, e1, e2, e3, e4]
  abel

theorem relation_of {x : Fin 7 → ℝ³} {g : Fin 5 → ℝ} (h0 : ∑ i, g i = 0) (h1 : ∑ i, g i • x (Fin.castAdd 2 i) = 0) {i : Fin 5}
    (hp : 0 < g (i - 1)) (hq : 0 < g (i + 1)) (ha : g i < 0) (hb : g (i + 2) ≤ 0) (hc : g (i - 2) ≤ 0) :
    Relation (x ∘ rot i) (g (i - 1)) (g (i + 1)) (-g i) (-g (i + 2)) (-g (i - 2)) := by
  rw [five _ i] at h0 h1
  have e : ∀ i, rot i 1 = Fin.castAdd 2 (i - 1) ∧ rot i 3 = Fin.castAdd 2 (i + 1) ∧ rot i 2 = Fin.castAdd 2 i ∧ rot i 4 = Fin.castAdd 2 (i + 2) ∧
      rot i 0 = Fin.castAdd 2 (i - 2) := by decide +kernel
  obtain ⟨e1, e3, e2, e4, e0⟩ := e i
  refine ⟨hp, hq, by linarith, by linarith, by linarith, by linarith, ?_⟩
  simp only [Function.comp_apply, e1, e3, e2, e4, e0, neg_smul]
  rw [← sub_eq_zero, ← h1]; abel

/-- The affine relation of the ring. -/
theorem exists_relation {x : Fin 7 → ℝ³} (h : Bipyramid x) : ∃ i p q a b c, Relation (x ∘ rot i) p q a b c := by
  obtain ⟨g, h0, h1, j, hj⟩ := exists_dependence x
  -- a face at the opposite edge gives a positive relation for three neighbors
  have F : ∀ k, ∃ d1 d2 d3 : ℝ, d1 < 0 ∧ d2 < 0 ∧ d3 < 0 ∧ g k * d1 + g (k + 1) * d2 + g (k + 2) * d3 = 0 := by
    intro k
    have ht : ∀ k : Fin 5, ∃ t ∈ faces, Fin.castAdd 2 (k - 1) ∈ t ∧ Fin.castAdd 2 (k - 2) ∈ t ∧ Fin.castAdd 2 k ∉ t ∧ Fin.castAdd 2 (k + 1) ∉ t ∧ Fin.castAdd 2 (k + 2) ∉ t := by
      decide +kernel
    obtain ⟨t, ht, t1, t2, t3, t4, t5⟩ := ht k
    obtain ⟨m, n⟩ := h t ht
    refine ⟨_, _, _, off n _ _ t3 t1, off n _ _ t4 t1, off n _ _ t5 t1, ?_⟩
    have e := congrArg (fun v => ⟪m, v⟫) h1
    simp only [five _ k, inner_add_right, real_inner_smul_right, inner_zero_right] at e
    rw [five _ k] at h0
    have o := on n _ _ t2 t1
    simp only [inner_sub_right] at o ⊢
    linear_combination e - ⟪m, x (Fin.castAdd 2 (k - 1))⟫ * h0 - g (k - 2) * o
  have Z : ∀ k, g k = 0 → g (k + 1) = 0 → False := by
    have step : ∀ k, g k = 0 → g (k + 1) = 0 → g (k + 1 + 1) = 0 := fun k a b => by
      obtain ⟨d1, d2, d3, _, _, n3, e⟩ := F k
      rw [a, b, zero_mul, zero_mul, zero_add, zero_add] at e
      rw [show k + 1 + 1 = k + 2 by rw [add_assoc]; rfl]
      exact (mul_eq_zero.1 e).resolve_right n3.ne
    intro k a b
    have c := step _ a b
    have d := step _ b c
    have e := step _ c d
    have all : ∀ k j : Fin 5, j = k ∨ j = k + 1 ∨ j = k + 1 + 1 ∨ j = k + 1 + 1 + 1 ∨ j = k + 1 + 1 + 1 + 1 := by decide
    rcases all k j with rfl | rfl | rfl | rfl | rfl <;> exact hj (by assumption)
  have S := signs (fun k => SignType.sign (g k)) fun k => by
    obtain ⟨d1, d2, d3, n1, n2, n3, e⟩ := F k
    refine ⟨fun ⟨a, b, c⟩ => ?_, fun ⟨a, b, c⟩ => ?_⟩
    · rw [sign_nonneg_iff] at a b c
      have p1 := mul_nonpos_of_nonneg_of_nonpos a n1.le
      have p2 := mul_nonpos_of_nonneg_of_nonpos b n2.le
      have p3 := mul_nonpos_of_nonneg_of_nonpos c n3.le
      exact Z k ((mul_eq_zero.1 (by linarith : g k * d1 = 0)).resolve_right n1.ne) ((mul_eq_zero.1 (by linarith : g (k + 1) * d2 = 0)).resolve_right n2.ne)
    · rw [sign_nonpos_iff] at a b c
      have p1 := mul_nonneg_of_nonpos_of_nonpos a n1.le
      have p2 := mul_nonneg_of_nonpos_of_nonpos b n2.le
      have p3 := mul_nonneg_of_nonpos_of_nonpos c n3.le
      exact Z k ((mul_eq_zero.1 (by linarith : g k * d1 = 0)).resolve_right n1.ne) ((mul_eq_zero.1 (by linarith : g (k + 1) * d2 = 0)).resolve_right n2.ne)
  obtain ⟨i, ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩⟩ := S
  · exact ⟨i, _, _, _, _, _, relation_of h0 h1 (sign_eq_one_iff.1 a) (sign_eq_one_iff.1 b) (sign_eq_neg_one_iff.1 c) (sign_nonpos_iff.1 d) (sign_nonpos_iff.1 e)⟩
  · refine ⟨i, _, _, _, _, _, relation_of (g := fun k => -g k) (by simp [h0]) (by simp [h1]) (neg_pos.2 (sign_eq_neg_one_iff.1 a)) (neg_pos.2 (sign_eq_neg_one_iff.1 b))
      (neg_neg_iff_pos.2 (sign_eq_one_iff.1 c)) (neg_nonpos.2 (sign_nonneg_iff.1 d)) (neg_nonpos.2 (sign_nonneg_iff.1 e))⟩

/-! ### The statement -/

theorem pull {x : Fin 7 → ℝ³} {π : Equiv.Perm (Fin 7)} {a b c d a' b' c' d' : Fin 7} (h : ∃ u, HasOutline (x ∘ π) u ![a, b, c, d])
    (e : π a = a' ∧ π b = b' ∧ π c = c' ∧ π d = d') : ∃ u, HasOutline x u ![a', b', c', d'] := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨u, hu, h⟩ := h
  have s : ∀ {i j}, Side (x ∘ π) u i j → Side x u (π i) (π j) := fun h => h.pull ⟨rfl, rfl⟩
  exact ⟨u, outline4 hu (s (h 0)) (s (h 1)) (s (h 2)) (s (h 3))⟩

/-- The four neighbors of `k` are an outline. -/
def Around (x : Fin 7 → ℝ³) (k : Fin 5) : Prop := ∃ u, HasOutline x u ![Fin.castAdd 2 (k - 1), 5, Fin.castAdd 2 (k + 1), 6]

theorem exists_two {x : Fin 7 → ℝ³} (h : Bipyramid x) : ∃ i j, i ≠ j ∧ Around x i ∧ Around x j := by
  obtain ⟨i, p, q, a, b, c, r⟩ := exists_relation h
  have er : ∀ i, rot' i 0 = rot i 4 ∧ rot' i 1 = rot i 3 ∧ rot' i 2 = rot i 2 ∧ rot' i 3 = rot i 1 ∧ rot' i 4 = rot i 0 := by decide +kernel
  have r' : Relation (x ∘ rot' i) q p a c b := by
    obtain ⟨e0, e1, e2, e3, e4⟩ := er i
    refine ⟨r.hq, r.hp, r.ha, r.hc, r.hb, by linarith [r.sum], ?_⟩
    have := r.eq
    simp only [Function.comp_apply, e0, e1, e2, e3, e4] at this ⊢
    rw [add_comm, this]; abel
  have A : Around x (i - 1) ∨ Around x (i + 2) := by
    rcases le_or_gt a q with haq | haq
    · refine .inl (pull (view1 (h.comp (rot i) (rot_faces i)) r haq) ?_)
      clear * -; revert i; decide +kernel
    · refine .inr (pull (view4 (h.comp (rot i) (rot_faces i)) r haq) ?_)
      clear * -; revert i; decide +kernel
  have B : Around x (i + 1) ∨ Around x (i - 2) := by
    rcases le_or_gt a p with haq | haq
    · obtain ⟨u, hu⟩ := pull (a' := Fin.castAdd 2 (i + 1 + 1)) (b' := 5) (c' := Fin.castAdd 2 (i + 1 - 1)) (d' := 6)
        (view1 (h.comp (rot' i) (rot'_faces i)) r' haq) (by clear * -; revert i; decide +kernel)
      exact .inl ⟨u, outline_mirror hu⟩
    · obtain ⟨u, hu⟩ := pull (a' := Fin.castAdd 2 (i - 2 + 1)) (b' := 5) (c' := Fin.castAdd 2 (i - 2 - 1)) (d' := 6)
        (view4 (h.comp (rot' i) (rot'_faces i)) r' haq) (by clear * -; revert i; decide +kernel)
      exact .inr ⟨u, outline_mirror hu⟩
  have ne : ∀ i : Fin 5, i - 1 ≠ i + 1 ∧ i - 1 ≠ i - 2 ∧ i + 2 ≠ i + 1 ∧ i + 2 ≠ i - 2 := by decide
  obtain ⟨n1, n2, n3, n4⟩ := ne i
  rcases A with A | A <;> rcases B with B | B
  exacts [⟨_, _, n1, A, B⟩, ⟨_, _, n2, A, B⟩, ⟨_, _, n3, A, B⟩, ⟨_, _, n4, A, B⟩]

theorem _root_.MinimalityExtra.bipyramidHasQuadrilateralShadows : BipyramidHasQuadrilateralShadows := by
  intro x hx h
  obtain ⟨i, j, hij, hi, hj⟩ := exists_two (x := x) h
  refine ⟨i, j, hij, fun k hk => ⟨?_, fun hL u hu => ?_⟩⟩
  · rcases mem_insert.1 hk with rfl | hk
    · exact hi
    · rw [mem_singleton.1 hk]; exact hj
  · have inj : ∀ k : Fin 5, Function.Injective ![Fin.castAdd 2 (k - 1), 5, Fin.castAdd 2 (k + 1), 6] := by decide +kernel
    exact (quadrilateralOutlineAlternates x u _ hx (inj k) hu hL).symm

end Minimality.QuadOutline
