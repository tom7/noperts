module

public import MinimalityExtra.BipyramidWithApexEdgeHeights

/-!
# A bipyramid over a pentagon: the heights at both apex edges of one vertex

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. `p`, `e`, `g` are the vectors from `3` to `5`, `4`, `6`, and `C` is the vector from `3` to `2`.
The two apex edges at `3` are `35` and `36`.

- `products`: from the heights in the views at the edge `36`: `C` makes an acute angle with `p`, and `e·p ≤ S (p·g)` for the height `S < 1` of `4` along `36`.
- `strict`: `c + k < 1`. The heights in the view along the edge `35` give `p·g ≤ e·p`.
- `level`: the outline next to the view along `35` is unimodal when the face `046` contains this view.
- `closed`: `c + k ≤ 1`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.HeightsAtBothApexEdges

open Minimality.TricappedViews (on off off')
open Minimality.SideWall (Edge cycle4 cycle5)
open StoppedWall (Ring)
open PlaneThroughTwoEdges (Bip)
open AnglesOfABipyramid (bip_of)
open FourWalls (not_both_0)
open ThreeWalls (not_both)
open SweepThroughAFace (view small)
open ApexEdgeHeights (Numbers heights setup)

variable {x y : Fin 7 → ℝ³} {s : ℝ} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 : ℝ}

/-- The numbering of the other apex edge: the ring in the other direction, from `4`. -/
def other : Fin 7 → Fin 7 := ![4, 3, 2, 1, 0, 5, 6]

theorem image_other (x : Fin 7 → ℝ³) : univ.image (x ∘ other) = univ.image x := by
  have h : univ.image other = univ := by decide
  rw [← Finset.image_image, h]

theorem normal_other {t t' : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x t n) (e : t'.image other = t) : IsOuterNormal (x ∘ other) t' n := by
  intro j hj l
  have inj : Function.Injective other := by decide
  have mem : ∀ l, other l ∈ t ↔ l ∈ t' := fun l => by rw [← e]; exact inj.mem_finset_image
  have := h _ ((mem j).2 hj) (other l)
  simp only [mem] at this
  exact this

theorem gpos (W : Ring x U V a b m i d f J c k) : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
  refine real_inner_self_pos.2 fun h => W.pos.2.2.2.2.2.2.2 ?_
  rw [h]; simp [det3]

theorem ppos (W : Ring x U V a b m i d f J c k) : 0 < ⟪x 5 - x 3, x 5 - x 3⟫ := by
  refine real_inner_self_pos.2 fun h => W.pos.2.2.2.2.2.2.2 ?_
  rw [h]; simp [det3]

/-- The products at the vertex `3`. -/
theorem products (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1) (hL : ¬ IsLocallyRupert (univ.image x)) (s01 : s0 < 1) :
    0 < ⟪x 2 - x 3, x 5 - x 3⟫ ∧ ∃ X S : ℝ, 0 ≤ X ∧ s1 ≤ S ∧ S < 1 ∧ ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ ∧
      ⟪x 4 - x 3, x 5 - x 3⟫ ≤ S * ⟪x 5 - x 3, x 6 - x 3⟫ := by
  have a0 := W.pos.1
  have b0 := W.pos.2.1
  have G0 := gpos W
  have P0 := ppos W
  obtain ⟨X, hX⟩ : ∃ t, ⟪x 5 - x 3, x 6 - x 3⟫ = t * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨Z, hZ⟩ : ∃ t, ⟪x 2 - x 3, x 6 - x 3⟫ = t * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨S, hS⟩ : ∃ t, ⟪x 4 - x 3, x 6 - x 3⟫ = t * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨X0, aX, -, -, s1S, Ss, ep⟩ := heights W Lb hL hX hZ hS
  refine ⟨?_, X, S, X0, s1S, lt_of_le_of_lt Ss s01, hX, ep⟩
  have h := (W.ev (x 5 - x 3)).1
  rw [real_inner_comm (x 2 - x 3) (x 5 - x 3), real_inner_comm (x 4 - x 3) (x 5 - x 3), hX] at h
  have cs := real_inner_mul_inner_self_le (x 5 - x 3) (x 6 - x 3)
  rw [hX] at cs
  have cs' : X ^ 2 * ⟪x 6 - x 3, x 6 - x 3⟫ ≤ ⟪x 5 - x 3, x 5 - x 3⟫ := by
    refine le_of_mul_le_mul_right ?_ G0
    linear_combination cs
  rw [hX] at ep
  have h1 := mul_le_mul_of_nonneg_left ep b0.le
  have h2 := mul_le_mul_of_nonneg_right aX (mul_nonneg X0 G0.le)
  have low : ⟪x 5 - x 3, x 5 - x 3⟫ + (a - 1) * (X ^ 2 * ⟪x 6 - x 3, x 6 - x 3⟫) ≤ a * ⟪x 2 - x 3, x 5 - x 3⟫ := by
    linear_combination h1 + h2 + h
  have pos : 0 < ⟪x 5 - x 3, x 5 - x 3⟫ + (a - 1) * (X ^ 2 * ⟪x 6 - x 3, x 6 - x 3⟫) := by
    rcases le_or_gt 1 a with h1a | h1a
    · exact add_pos_of_pos_of_nonneg P0 (mul_nonneg (sub_nonneg.2 h1a) (mul_nonneg (sq_nonneg X) G0.le))
    · have := mul_le_mul_of_nonpos_left cs' (sub_nonpos.2 h1a.le)
      linarith [mul_pos a0 P0]
  exact pos_of_mul_pos_right (pos.trans_le low) a0.le

/-- The face `016` is hidden in the view from `5` to `3`. -/
theorem h_pos (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1) (hL : ¬ IsLocallyRupert (univ.image x)) (s01 : s0 < 1)
    (ck : c + k ≤ 1) : 0 < ⟪V 0, x 5 - x 3⟫ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, q0, Q0, hH, -, hq0⟩ := setup W Lb hL
  have J0 : 0 < J := W.pos.2.2.2.2.1.trans W.iJ
  have H0 : 0 < H := by
    have h := mul_lt_mul_of_pos_left s01 W.c0
    have : 0 < J * H := by linarith [Lb.e1]
    exact pos_of_mul_pos_right this J0.le
  rw [hH]; exact mul_pos H0 Q0

/-- The product of the normal of `046` with `p`. -/
theorem i_value (W : Ring x U V a b m i d f J c k) : 0 < ⟪V 4, x 6 - x 3⟫ ∧ ⟪V 4, x 4 - x 3⟫ = ⟪V 4, x 6 - x 3⟫ ∧
    J * ⟪V 4, x 5 - x 3⟫ = (1 - c - k) * ⟪V 4, x 6 - x 3⟫ := by
  have Q : 0 < ⟪V 4, x 6 - x 3⟫ := off' W.b4 6 3
  have e : ⟪V 4, x 4 - x 3⟫ = ⟪V 4, x 6 - x 3⟫ := by
    have := on W.b4 4 6
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3)] at this; linarith
  have e0 : ⟪V 4, x 0 - x 3⟫ = ⟪V 4, x 6 - x 3⟫ := by
    have := on W.b4 0 6
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3)] at this; linarith
  refine ⟨Q, e, ?_⟩
  have := (W.ev (V 4)).2.1
  rw [e0, e] at this
  linear_combination -this

theorem strict (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1) (s01 : s0 < 1) (ck : c + k < 1) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨Cp, X, S, X0, -, S1, hX, ep⟩ := products W Lb hL s01
  have G0 := gpos W
  have J0 : 0 < J := W.pos.2.2.2.2.1.trans W.iJ
  have v0 := h_pos W Lb hL s01 ck.le
  have v4 : 0 < ⟪V 4, x 5 - x 3⟫ := by
    obtain ⟨Q, -, h⟩ := i_value W
    exact pos_of_mul_pos_right (h ▸ mul_pos (by linarith) Q) J0.le
  have neg : ∀ n : ℝ³, 0 < ⟪n, x 5 - x 3⟫ → ⟪n, x 3 - x 5⟫ < 0 := fun n h => by
    rw [← neg_sub, inner_neg_right]; exact neg_neg_of_pos h
  have key := heightsInTheViewAlongAnApexEdge (x ∘ other) ![U 3, U 2, U 1, U 0, U 4] ![V 3, V 2, V 1, V 0, V 4]
    (normal_other W.a3 (by decide)) (normal_other W.a2 (by decide)) (normal_other W.a1 (by decide)) (normal_other W.a0 (by decide))
    (normal_other W.a4 (by decide)) (normal_other W.b3 (by decide)) (normal_other W.b2 (by decide)) (normal_other W.b1 (by decide))
    (normal_other W.b0 (by decide)) (normal_other W.b4 (by decide))
    (neg _ v0) (neg _ v4) (LinearEquiv.refl ℝ ℝ³) (by simpa only [LinearEquiv.refl_apply, image_other] using hL) Cp
  simp only [LinearEquiv.refl_apply] at key
  obtain ⟨k1, k2⟩ := key
  change 0 < ⟪x 4 - x 3, x 5 - x 3⟫ at k1
  change 0 ≤ ⟪x 4 - x 6, x 5 - x 3⟫ at k2
  have e : x 4 - x 6 = (x 4 - x 3) - (x 6 - x 3) := by abel
  rw [e, inner_sub_left, real_inner_comm (x 5 - x 3) (x 6 - x 3)] at k2
  rw [hX] at ep k2
  have XG : 0 < X * ⟪x 6 - x 3, x 6 - x 3⟫ := by
    rcases X0.lt_or_eq with h | h
    · exact mul_pos h G0
    · rw [← h, zero_mul, mul_zero] at ep
      linarith
  linarith [mul_lt_mul_of_pos_right S1 XG]

/-- The outline next to the view along the edge `15` is unimodal if `046` contains this view, `0` is higher than `6` and `1` is higher than `2`.
The view is tilted towards `t`, so that `015`, `125` and `046` are hidden. -/
theorem level (H : Bip x s 5 6 U V) {t : ℝ³} (t0 : ⟪U 0, t⟫ < 0) (t1 : ⟪U 1, t⟫ < 0) (t4 : ⟪V 4, t⟫ < 0) (v3n : ⟪V 3, x 1 - x 5⟫ < 0) (v4z : ⟪V 4, x 1 - x 5⟫ = 0)
    (h12 : 0 < ⟪x 1 - x 2, x 1 - x 5⟫) (h : 0 < ⟪x 0 - x 6, x 1 - x 5⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨w, T⟩ := H.tilt (x 1 - x 5) t
  have u0 := T.An 0 (.inr ⟨on H.a0 1 5, t0⟩)
  have u1 := T.An 1 (.inr ⟨on H.a1 1 5, t1⟩)
  have u2 := T.An 2 (.inl (off H.a2 1 5))
  have v0 := T.Bp 0 (.inl (off' H.b0 1 5))
  have v1 := T.Bp 1 (.inl (off' H.b1 1 5))
  have v3 := T.Bn 3 (.inl v3n)
  have v4 := T.Bn 4 (.inr ⟨v4z, t4⟩)
  have k12 := T.xp 1 2 (.inl h12)
  have k : ⟪x 6, w⟫ < ⟪x 0, w⟫ ∨ ⟪x 1, w⟫ < ⟪x 0, w⟫ := .inl (T.xp 0 6 (.inl h))
  have w0 : w ≠ 0 := by rintro rfl; simp at v0
  have e10 : Edge x s w 1 0 := H.s0q.edge H.hx 5 H.b0 H.a0 v0 u0
  have e06 := H.edge_0q v0 v4
  have e21 := H.edge_ring.1 v1 u1
  rcases lt_or_gt_of_ne (T.x0 0 1 (by decide)) with k10 | k01
  · have k06 := k.resolve_right k10.not_gt
    rcases lt_or_gt_of_ne (T.B0 2) with v2 | v2
    · exact cycle4 H.hx H.s0 w0 e10 e06 (H.edge_q.2.1 v1 v2) e21 (.inl k10) (.inl k06) (.inr k12)
    · refine cycle5 H.hx H.s0 w0 e10 e06 (H.edge_q.2.2.1 v2 v3) (H.edge_ring.2.1 v2 u2) e21 (.inl k10) (.inl k06) ?_ (.inr k12)
      rcases lt_or_gt_of_ne (T.x0 3 6 (by decide)) with h | h
      · exact .inl h
      · rcases lt_or_gt_of_ne (T.x0 3 2 (by decide)) with h' | h'
        · exact .inr h'
        · exact (not_both H v1 v2 u2 v3 k12 (k06.trans k10) h' h).elim
  · rcases lt_or_gt_of_ne (T.x0 6 0 (by decide)) with k06 | k60 <;> rcases lt_or_gt_of_ne (T.B0 2) with v2 | v2
    · exact cycle4 H.hx H.s0 w0 e06 (H.edge_q.2.1 v1 v2) e21 e10 (.inl k06) (.inr k12) (.inr k01)
    · refine cycle5 H.hx H.s0 w0 e06 (H.edge_q.2.2.1 v2 v3) (H.edge_ring.2.1 v2 u2) e21 e10 (.inl k06) ?_ (.inr k12) (.inr k01)
      rcases lt_or_gt_of_ne (T.x0 3 6 (by decide)) with h | h
      · exact .inl h
      · rcases lt_or_gt_of_ne (T.x0 3 2 (by decide)) with h' | h'
        · exact .inr h'
        · exact (not_both_0 H e06 v2 u2 v3 (k12.trans k01) k06 h' h).elim
    · exact cycle4 H.hx H.s0 w0 (H.edge_q.2.1 v1 v2) e21 e10 e06 (.inr k12) (.inr k01) (.inr k60)
    · have e63 := H.edge_q.2.2.1 v2 v3
      have e32 := H.edge_ring.2.1 v2 u2
      rcases lt_or_gt_of_ne (T.x0 3 6 (by decide)) with h | h
      · exact cycle5 H.hx H.s0 w0 e63 e32 e21 e10 e06 (.inl h) (.inr k12) (.inr k01) (.inr k60)
      · exact cycle5 H.hx H.s0 w0 e32 e21 e10 e06 e63 (.inr k12) (.inr k01) (.inr k60) (.inr h)

/-- The height of `5` along the edge `36` is positive: the row of a view `e - t p - (s₁ - R t) g` with a small `t`. -/
theorem p_g (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1) (hL : ¬ IsLocallyRupert (univ.image x))
    (wide : m - b * s1 < a - 1) {S X : ℝ} (hX : ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫)
    (ep : ⟪x 4 - x 3, x 5 - x 3⟫ ≤ S * ⟪x 5 - x 3, x 6 - x 3⟫) : X ≠ 0 := by
  intro X0
  obtain ⟨-, b0, -, -, -, di, L0, -⟩ := W.pos
  obtain ⟨R, G, N, hR, hG, hN⟩ := ApexEdges.letters (s1 := s1) W
  obtain ⟨R1, Vs, H1⟩ := ApexEdges.values W Lb hR hG hN
  have mb := Lb.mb
  have s10 := Lb.s10
  have a1 : 0 < a - 1 := lt_trans (sub_pos.2 mb) wide
  have u0 : (m * G + 1 - a) / b < G * s1 := by
    rw [div_lt_iff₀ b0]
    have h : (a - 1) * (b * f - d * m) - (b * (1 - i) - d * (a - 1)) * (m - b * s1) = b * (1 - i) * ((a - 1) * R - (m - b * s1)) := by
      linear_combination (-(b * (a - 1))) * hR
    have h1 : 0 < (a - 1) * R - (m - b * s1) := by
      have := mul_lt_mul_of_pos_left R1 a1
      linarith
    have i1 : 0 < 1 - i := sub_pos.2 (W.iJ.trans W.J1)
    have h2 := mul_pos (mul_pos b0 i1) h1
    rw [← h, ← hG] at h2
    have h3 : 0 < (a - 1 - G * (m - b * s1)) * (b * f - d * m) := by linear_combination h2
    have h4 := pos_of_mul_pos_left h3 L0.le
    linarith
  have v0 : (N + m - a) / b < s1 := by
    rw [div_lt_iff₀ b0]
    have e : (N + m - a) * (i * b - d) = b * (1 - f - i * (a - m)) := by linear_combination hN
    have h := mul_lt_mul_of_pos_left Lb.v1 b0
    have h1 : (N + m - a) * (i * b - d) < (s1 * b) * (i * b - d) := by rw [e]; linear_combination h
    exact lt_of_mul_lt_mul_right h1 (sub_pos.2 di).le
  have c : ∀ g : ℝ → ℝ, Continuous g → ∀ z, z < g 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), z < g t := fun g hg z h =>
    ((hg.tendsto 0).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have c' : ∀ g : ℝ → ℝ, Continuous g → ∀ z, g 0 < z → ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < z := fun g hg z h =>
    ((hg.tendsto 0).eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have e1 := c' (fun t => b * t) (by fun_prop) 1 (by simp)
  have e2 := c' (fun t => R * t) (by fun_prop) s1 (by simpa using s10)
  have e3 := c (fun t => G * (s1 - R * t) + t) (by fun_prop) ((m * G + 1 - a) / b) (by simpa using u0)
  have e4 := c (fun t => s1 - R * t + N * t) (by fun_prop) ((N + m - a) / b) (by simpa using v0)
  obtain ⟨t, ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, t0⟩ := ((((e1.and e2).and e3).and e4).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have t0' : 0 < t := t0
  have row := ApexEdges.ridge W Lb hL Vs R1 H1 t0' k1.le k2.le u0 (by linarith) v0 (by linarith)
  have e : ⟪view x (-t) 1 (-(s1 - R * t)), view x 1 0 0⟫ =
      ⟪x 4 - x 3, x 5 - x 3⟫ - t * ⟪x 5 - x 3, x 5 - x 3⟫ - (s1 - R * t) * ⟪x 5 - x 3, x 6 - x 3⟫ := by
    simp only [view, inner_add_left, real_inner_smul_left, zero_smul, add_zero, one_smul]
    rw [real_inner_comm (x 5 - x 3) (x 6 - x 3)]; ring
  rw [e] at row
  rw [hX, X0, zero_mul] at ep row
  rw [mul_zero] at ep row
  linarith [mul_pos t0' (ppos W)]

theorem closed (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1) (s01 : s0 < 1) (ck : c + k ≤ 1) (mlt : m < b)
    (wide : m - b * s1 < a - 1) : IsLocallyRupert (univ.image x) := by
  rcases ck.lt_or_eq with ck' | ck'
  · exact strict W Lb s01 ck'
  by_contra hL
  obtain ⟨Cp, X, S, X0, -, S1, hX, ep⟩ := products W Lb hL s01
  have G0 := gpos W
  obtain ⟨-, b0, m0, -, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have XG : 0 < X * ⟪x 6 - x 3, x 6 - x 3⟫ := mul_pos (X0.lt_of_ne' (p_g W Lb hL wide hX ep)) G0
  obtain ⟨Q, eV, hI⟩ := i_value W
  have v0 := h_pos W Lb hL s01 ck
  have v4z : ⟪V 4, x 5 - x 3⟫ = 0 := by
    have : 1 - c - k = 0 := by linarith
    rw [this, zero_mul] at hI
    exact (mul_eq_zero.1 hI).resolve_left J0.ne'
  obtain ⟨l, l1, lm⟩ : ∃ l : ℝ, 1 < l ∧ l * m < b := by
    refine ⟨(1 + b / m) / 2, ?_, ?_⟩
    · have : 1 < b / m := (one_lt_div m0).2 mlt
      linarith
    · have e : (1 + b / m) / 2 * m = (m + b) / 2 := by field_simp
      rw [e]; linarith
  obtain ⟨σ, B⟩ : ∃ s, Bip (x ∘ other) s 5 6 ![U 3, U 2, U 1, U 0, U 4] ![V 3, V 2, V 1, V 0, V 4] :=
    bip_of (normal_other W.a3 (by decide)) (normal_other W.a2 (by decide)) (normal_other W.a1 (by decide)) (normal_other W.a0 (by decide))
      (normal_other W.a4 (by decide)) (normal_other W.b3 (by decide)) (normal_other W.b2 (by decide)) (normal_other W.b1 (by decide))
      (normal_other W.b0 (by decide)) (normal_other W.b4 (by decide))
  have t0 : ⟪U 3, (x 6 - x 3) - l • (x 4 - x 3)⟫ < 0 := by
    have h1 : ⟪U 3, x 4 - x 3⟫ = 0 := on W.a3 4 3
    have h2 : ⟪U 3, x 6 - x 3⟫ < 0 := off W.a3 6 3
    rw [inner_sub_right, real_inner_smul_right, h1, mul_zero, sub_zero]; exact h2
  have t1 : ⟪U 2, (x 6 - x 3) - l • (x 4 - x 3)⟫ < 0 := by
    have h1 : ⟪U 2, x 5 - x 3⟫ = 0 := on W.a2 5 3
    have h2 : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
    have h3 : ⟪U 2, x 4 - x 3⟫ < 0 := off W.a2 4 3
    have h4 := (W.ev (U 2)).1
    rw [h1, h2, mul_zero, zero_add] at h4
    rw [inner_sub_right, real_inner_smul_right]
    have h5 : m * (⟪U 2, x 6 - x 3⟫ - l * ⟪U 2, x 4 - x 3⟫) = (b - l * m) * ⟪U 2, x 4 - x 3⟫ := by linear_combination h4
    exact neg_of_mul_neg_right (h5 ▸ mul_neg_of_pos_of_neg (sub_pos.2 lm) h3) m0.le
  have t4 : ⟪V 4, (x 6 - x 3) - l • (x 4 - x 3)⟫ < 0 := by
    rw [inner_sub_right, real_inner_smul_right, eV]
    linarith [mul_pos (sub_pos.2 l1) Q]
  have v3n : ⟪V 0, x 3 - x 5⟫ < 0 := by
    rw [← neg_sub, inner_neg_right]; exact neg_neg_of_pos v0
  have v4' : ⟪V 4, x 3 - x 5⟫ = 0 := by rw [← neg_sub, inner_neg_right, v4z, neg_zero]
  have h12 : 0 < ⟪x 3 - x 2, x 3 - x 5⟫ := by
    rw [← neg_sub (x 2), ← neg_sub (x 5), inner_neg_neg]; exact Cp
  have h06 : 0 < ⟪x 4 - x 6, x 3 - x 5⟫ := by
    have e : x 4 - x 6 = (x 4 - x 3) - (x 6 - x 3) := by abel
    rw [e, ← neg_sub (x 5), inner_neg_right, inner_sub_left, real_inner_comm (x 5 - x 3) (x 6 - x 3), hX]
    rw [hX] at ep
    linarith [mul_lt_mul_of_pos_right S1 XG]
  have key := level B t0 t1 t4 v3n v4' h12 h06
  rw [image_other] at key
  exact hL key

/-- The inequalities of `strict` can hold together. -/
example : Numbers (11/4) 5 4 (1/2) (1/2) 1 (3/4) (1/4) (1/4) (3/4) (3/4) (1/2) ∧ (3/4 : ℝ) < 1 ∧ (1/4 + 1/4 : ℝ) < 1 :=
  ⟨by constructor <;> norm_num, by norm_num⟩

/-- The inequalities of `closed` can hold together with `c + k = 1`. -/
example : Numbers (3/2) 2 1 (3/8) (1/2) 1 (1/2) (1/2) (1/2) (4/7) (3/7) (1/3) ∧ (3/7 : ℝ) < 1 ∧ (1/2 + 1/2 : ℝ) ≤ 1 ∧ (1 : ℝ) < 2 ∧ (1 - 2 * (1/3) : ℝ) < 3/2 - 1 :=
  ⟨by constructor <;> norm_num, by norm_num⟩

end MinimalityExtra.HeightsAtBothApexEdges

namespace MinimalityExtra

theorem bipyramidWithHeightsAtBothApexEdgesOfAVertexIsLocallyRupert : BipyramidWithHeightsAtBothApexEdgesOfAVertexIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 s1 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 mb v1 K s01 ck A
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact HeightsAtBothApexEdges.strict (W.map A) ⟨e1, e2, es, s10, mb, v1, K⟩ s01 ck

theorem bipyramidWithTheTwoApexEdgeHeightsAndAFaceInTheViewIsLocallyRupert : BipyramidWithTheTwoApexEdgeHeightsAndAFaceInTheViewIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 s1 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 mb v1 K s01 ck mlt wide A
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact HeightsAtBothApexEdges.closed (W.map A) ⟨e1, e2, es, s10, mb, v1, K⟩ s01 ck mlt wide

end MinimalityExtra
