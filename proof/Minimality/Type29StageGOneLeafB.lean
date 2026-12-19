module

public import Minimality.Type29StageGOneLeaf

/-!
# Stage G of type 29: four more one-leaf cells

On each cell one generic leaf closes every obtuse-corner (`OB6`) metric.
* `CellT0`: view `x6 - x5`, rim 1435.
* `CellT1`: view `x5 - x1`, rim 0143.
* `CellT2`: line view of facets 012 and 1456, rim 1235 (the case complementary to `CellIV`).
* `CellT3`: line view of facets 015 and 346, rim 0143.
Each proof is a pure real-algebra lemma (`t0_robUni` .. `t3_robUni`) fed with the facings and depth identities.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

open StageG StageGL5

local macro "ev_simp2" : tactic =>
  `(tactic| (
    try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    try simp only [StageG.d, StageG.f, StageG.S, StageG.M, StageG.P, StageG.Q, StageG.g4,
      StageG.g5, StageG.J4, StageG.J5, StageG.R, StageG.P0, StageG.D2, StageG.r, StageG.Bst,
      gH, M2A, D2A]))

/-! ### Generic helpers -/

theorem fdiffB (N : NF29 x) (t : Fin 9) (i j : Fin 7) :
    (s0x_fac29 N.facets).f t (x i) - (s0x_fac29 N.facets).f t (x j) =
      -(N.D ^ 2) * (slk N t i - slk N t j) := by
  rw [stageG_fval, stageG_fval]; ring

theorem facetN_ne (N : NF29 x) (t : Fin 9) (a b : Fin 7) (ha : a ∈ s0x_S29 t)
    (hb : b ∉ s0x_S29 t) : (s0x_fac29 N.facets).N t ≠ 0 := by
  intro h0
  have h := (s0x_fac29 N.facets).inner_sub t a b
  rw [h0, inner_zero_left, (s0x_fac29 N.facets).zero t a ha] at h
  have := (s0x_fac29 N.facets).neg t b hb
  linarith

theorem cross_ne_zero_of (A B w : ℝ³) (hA : A ≠ 0) (hAw : ⟪A, w⟫ = 0) (hBw : ⟪B, w⟫ ≠ 0) :
    cross A B ≠ 0 := by
  intro h0
  have e := cross_cross_eq A B w
  rw [h0, cross_zero_left29, hAw, zero_smul, zero_sub] at e
  have : ⟪B, w⟫ • A = 0 := by rw [← neg_eq_zero]; exact e.symm
  rcases smul_eq_zero.1 this with h | h
  · exact hBw h
  · exact hA h

theorem inner_comb_sub (u v w z : ℝ³) (a b c : ℝ) (h : a • v = b • w - c • z) :
    a * ⟪u, v⟫ = b * ⟪u, w⟫ - c * ⟪u, z⟫ := by
  have := congrArg (fun y => ⟪u, y⟫) h
  simpa only [real_inner_smul_right, inner_sub_right] using this

theorem inner_self_comb (V Y X : ℝ³) (P Q : ℝ) (h : V = P • Y - Q • X) :
    ⟪V, V⟫ = P * ⟪Y, V⟫ - Q * ⟪X, V⟫ := by
  have := congrArg (fun y => ⟪y, V⟫) h
  simpa only [inner_sub_left, real_inner_smul_left] using this

theorem inner_comb_add (u v w z : ℝ³) (a b c : ℝ) (h : a • v = b • w + c • z) :
    a * ⟪u, v⟫ = b * ⟪u, w⟫ + c * ⟪u, z⟫ := by
  have := congrArg (fun y => ⟪u, y⟫) h
  simpa only [real_inner_smul_right, inner_add_right] using this

/-- Line leaf at a facet pair from facings at a view `V` perpendicular to both normals. -/
theorem lin_leaf_pair (N : NF29 x) (X Y : Fin 9) (pat : Fin 9 → Bool) {k : ℕ}
    (hk : h29g_k pat = k) (c : ZMod k → Fin 7)
    (hc : ∀ a : ZMod k, c a = (h29g_cyc pat).getD a.val 0)
    (V : ℝ³) (hV0 : V ≠ 0)
    (hX : ⟪(s0x_fac29 N.facets).N X, V⟫ = 0) (hY : ⟪(s0x_fac29 N.facets).N Y, V⟫ = 0)
    (hcr : cross ((s0x_fac29 N.facets).N X) ((s0x_fac29 N.facets).N Y) ≠ 0)
    (hgXY : (h29g_lin X Y pat).Good s0x_S29) (hgYX : (h29g_lin Y X pat).Good s0x_S29)
    (hfac : ∀ t : Fin 9, t ≠ X → t ≠ Y →
      (pat t = true → 0 < ⟪(s0x_fac29 N.facets).N t, V⟫) ∧
      (pat t = false → ⟪(s0x_fac29 N.facets).N t, V⟫ < 0))
    (hRob : RobUni (fun i : ZMod k => ⟪x (c i), V⟫)) :
    H29GLinLeaf N.facets X Y pat ∨ H29GLinLeaf N.facets Y X pat := by
  obtain ⟨σ, hσ⟩ := eq_smul_cross_of_perp hcr (by rw [real_inner_comm]; exact hX)
    (by rw [real_inner_comm]; exact hY)
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hσ
    exact hV0 hσ
  have hκ : cross ((s0x_fac29 N.facets).N X) ((s0x_fac29 N.facets).N Y) = σ⁻¹ • V := by
    rw [hσ, smul_smul, inv_mul_cancel₀ hσ0, one_smul]
  rcases lt_or_gt_of_ne (inv_ne_zero hσ0) with hneg | hpos
  · right
    refine lin_view_leaf N Y X pat hk c hc V (-σ⁻¹) (by linarith) ?_ hgYX
      (fun t h1 h2 => hfac t h2 h1) hRob
    rw [cross_swap29, hκ, neg_smul]
  · left
    exact lin_view_leaf N X Y pat hk c hc V σ⁻¹ hpos hκ hgXY hfac hRob

/-! ### T1: seg15, rim 0143 -/

/-- rim 0143 pattern, negated (`facet023Rim0143Pattern` with all bits flipped). -/
def patT1 : Fin 9 → Bool := ![false, true, false, true, false, true, false, true, true]

theorem goodT1 : (h29g_seg 1 5 patT1).Good s0x_S29 := by decide

/-- **Cell T1**: `g5 > 0`, `1 + c - k > 0`, `s < 1`, `h <= 1`. -/
def CellT1 (N : NF29 x) : Prop := 0 < g5 N ∧ 0 < gH N ∧ N.s < 1 ∧ N.h0 ≤ 1

theorem slk15_2 (N : NF29 x) : slk N 2 5 - slk N 2 1 = g5 N := by
  rw [slk_023, slk_023]; ev_simp2; ring
theorem slk15_6 (N : NF29 x) : slk N 6 5 - slk N 6 1 = gH N := by
  rw [slk_234, slk_234]; ev_simp2; ring
theorem slk15_7 (N : NF29 x) : slk N 7 5 - slk N 7 1 = N.s - 1 := by
  rw [slk_346, slk_346]; ev_simp2; ring

theorem seg15_facings (N : NF29 x) (hC : CellT1 N) :
    ∀ t, (1 : Fin 7) ∉ s0x_S29 t → (5 : Fin 7) ∉ s0x_S29 t →
      (patT1 t = true →
        0 < (s0x_fac29 N.facets).f t (x 5) - (s0x_fac29 N.facets).f t (x 1)) ∧
      (patT1 t = false →
        (s0x_fac29 N.facets).f t (x 5) - (s0x_fac29 N.facets).f t (x 1) < 0) := by
  obtain ⟨hg5, hg, hs, hh⟩ := hC
  have hD := stageG_D2pos N
  intro t hi hj
  have ht : t = 2 ∨ t = 6 ∨ t = 7 := by
    have H : ∀ t : Fin 9, (1 : Fin 7) ∉ s0x_S29 t → (5 : Fin 7) ∉ s0x_S29 t →
        t = 2 ∨ t = 6 ∨ t = 7 := by decide
    exact H t hi hj
  rcases ht with rfl | rfl | rfl
  · rw [fdiffB, slk15_2]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD hg5]⟩
  · rw [fdiffB, slk15_6]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD hg]⟩
  · rw [fdiffB, slk15_7]
    exact ⟨fun _ => by nlinarith [mul_pos hD (sub_pos.2 hs)], fun h => absurd h (by decide)⟩

/-- Pure algebra of T1. `a = -a0`, `b = b0`, `h = h0`; `d_i = <x_i - x_1, x_5 - x_1>`. -/
theorem t1_robUni (a b h s t d0 d1 d3 d4 d5 : ℝ) (ha : 0 < a) (hb : 0 < b) (hh0 : 0 < h)
    (hh1 : h ≤ 1) (hs0 : 0 < s) (hs : s < 1)
    (hP0 : 0 < t * (1 + a - h) - b * (1 - s))
    (hd1 : d1 = 0) (hd5 : 0 < d5) (hd0 : d0 = -a * d4 + b * d5 + h * d3)
    (hd3 : s * d4 + t * d5 ≤ d3) : RobUni (tmZ4 d0 d1 d4 d3) := by
  rw [robUni4_iff]
  subst hd1
  have h1h : 0 ≤ 1 - h := by linarith
  have h1s : 0 < 1 - s := by linarith
  constructor
  · rintro ⟨e1, e2, e3, e4⟩
    -- 1,3 below 0,4
    have hA : t * d5 ≤ (1 - s) * d4 := by linarith
    have hB0 : (1 - h) * (s * d4 + t * d5) ≤ (1 - h) * d3 := mul_le_mul_of_nonneg_left hd3 h1h
    have hB : (a + (1 - h) * s) * d4 ≤ (b - (1 - h) * t) * d5 := by
      nlinarith
    have hap : 0 ≤ a + (1 - h) * s := by positivity
    have k1 := mul_le_mul_of_nonneg_left hA hap
    have k2 := mul_le_mul_of_nonneg_left hB h1s.le
    nlinarith [mul_pos hd5 hP0]
  · rintro ⟨e1, e2, e3, e4⟩
    -- 0,4 below 1,3
    nlinarith [mul_nonneg h1h (neg_nonneg.2 e3), mul_nonneg hh0.le (sub_nonneg.2 e4),
      mul_nonneg ha.le (neg_nonneg.2 e1), mul_pos hb hd5]

theorem seg15_rob (N : NF29 x) (hb0 : 0 < N.b0) (hOB : OB6 x) (hC : CellT1 N) :
    RobUni (fun a : ZMod 4 => ⟪x ((![0, 1, 4, 3] : ZMod 4 → Fin 7) a), x 5 - x 1⟫) := by
  obtain ⟨hg5, hg, hs, hh⟩ := hC
  have hS : 0 < S N := by unfold S; linarith [N.hst]
  have hv0 : x 5 - x 1 ≠ 0 := sub_ne_zero.2 (N.inj.ne (by decide))
  have hd5 : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ := real_inner_self_pos.2 hv0
  have hx0 : x 0 - x 1 = N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by
    nf29_vec N
  have hx6 : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by nf29_vec N
  have hSv : S N • (x 5 - x 1) = (N.s - 1) • (x 5 - x 6) - N.s • (x 4 - x 6) := by
    unfold S; nf29_vec N
  have hd0 : ⟪x 0 - x 1, x 5 - x 1⟫ = N.a0 * ⟪x 4 - x 1, x 5 - x 1⟫ +
      N.b0 * ⟪x 5 - x 1, x 5 - x 1⟫ + N.h0 * ⟪x 3 - x 1, x 5 - x 1⟫ := by
    rw [hx0]; simp only [inner_add_left, real_inner_smul_left]
  have e1 : ⟪x 3 - x 6, x 5 - x 1⟫ = ⟪x 3 - x 1, x 5 - x 1⟫ -
      (N.s * ⟪x 4 - x 1, x 5 - x 1⟫ + N.t * ⟪x 5 - x 1, x 5 - x 1⟫) := by
    have : x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
    rw [this, inner_sub_left, hx6]; simp only [inner_add_left, real_inner_smul_left]
  have e2 : S N * ⟪x 3 - x 6, x 5 - x 1⟫ =
      (N.s - 1) * ⟪x 3 - x 6, x 5 - x 6⟫ - N.s * ⟪x 3 - x 6, x 4 - x 6⟫ :=
    inner_comb_sub _ _ _ _ _ _ _ hSv
  have hU : 0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫ := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_pos hS (neg_pos.2 hneg), mul_nonneg (sub_nonneg.2 hs.le) (neg_nonneg.2 hOB.2.1),
      mul_nonneg N.hs.le (neg_nonneg.2 hOB.1)]
  have hP0 : 0 < N.t * (1 + (-N.a0) - N.h0) - N.b0 * (1 - N.s) := by
    have := (stageG_pos N hb0).2.2.2.2.2.2.2.2.2.2
    unfold P0 StageG.d StageG.S at this
    nlinarith [this]
  have hRob0 := t1_robUni (-N.a0) N.b0 N.h0 N.s N.t ⟪x 0 - x 1, x 5 - x 1⟫ ⟪x 1 - x 1, x 5 - x 1⟫
    ⟪x 3 - x 1, x 5 - x 1⟫ ⟪x 4 - x 1, x 5 - x 1⟫ ⟪x 5 - x 1, x 5 - x 1⟫
    (by linarith [N.ha0]) hb0 N.hh0 hh N.hs hs hP0 (by simp) hd5 (by linarith) (by linarith)
  have e : tmZ4 ⟪x 0 - x 1, x 5 - x 1⟫ ⟪x 1 - x 1, x 5 - x 1⟫ ⟪x 4 - x 1, x 5 - x 1⟫
      ⟪x 3 - x 1, x 5 - x 1⟫ =
      fun i : ZMod 4 => ⟪x ((![0, 1, 4, 3] : ZMod 4 → Fin 7) i) - x 1, x 5 - x 1⟫ := by
    funext i; fin_cases i <;> rfl
  rw [e] at hRob0
  exact CornerSnap.robUni_of_sub_eq (fun i j => by simp only [inner_sub_left]; ring) hRob0

theorem cellT1_leaf (N : NF29 x) (hb0 : 0 < N.b0) (hOB : OB6 x) (hC : CellT1 N) :
    H29GSegLeaf N.facets 1 5 patT1 := by
  refine ⟨goodT1, seg15_facings N hC, ?_⟩
  exact h29g_robUni_tr patT1 (k := 4) (by decide) ![0, 1, 4, 3]
    (by intro i; fin_cases i <;> decide) (x 5 - x 1) (seg15_rob N hb0 hOB hC)

theorem not_cellT1_of_genResid (N : NF29 x) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (hres : H29GenResid N.facets) : ¬ CellT1 N := by
  intro hC
  exact hres.1 _ _ _ (cellT1_leaf N hb0 hOB hC)

/-! ### T0: seg56, rim 1435 -/

/-- rim 1435 pattern, negated (`patIII` with all bits flipped). -/
def patT0 : Fin 9 → Bool := ![false, false, false, false, false, true, false, true, true]

theorem goodT0 : (h29g_seg 5 6 patT0).Good s0x_S29 := by decide

/-- **Cell T0**: `t > 1`, `(t-1) Q + s P > 0`, `(t-1) g5 + s g4 > 0`, `(t-1)(1+c-k) > e s`. -/
def CellT0 (N : NF29 x) : Prop :=
  1 < N.t ∧ 0 < (N.t - 1) * Q N + N.s * P N ∧ 0 < (N.t - 1) * g5 N + N.s * g4 N ∧
    N.s * (-N.b2) < (N.t - 1) * gH N

theorem seg56T0_facings (N : NF29 x) (hC : CellT0 N) :
    ∀ t, (5 : Fin 7) ∉ s0x_S29 t → (6 : Fin 7) ∉ s0x_S29 t →
      (patT0 t = true →
        0 < (s0x_fac29 N.facets).f t (x 6) - (s0x_fac29 N.facets).f t (x 5)) ∧
      (patT0 t = false →
        (s0x_fac29 N.facets).f t (x 6) - (s0x_fac29 N.facets).f t (x 5) < 0) := by
  obtain ⟨ht1, h0, h2, h6⟩ := hC
  have hD := stageG_D2pos N
  intro t hi hj
  have ht : t = 0 ∨ t = 2 ∨ t = 4 ∨ t = 6 := by
    have H : ∀ t : Fin 9, (5 : Fin 7) ∉ s0x_S29 t → (6 : Fin 7) ∉ s0x_S29 t →
        t = 0 ∨ t = 2 ∨ t = 4 ∨ t = 6 := by decide
    exact H t hi hj
  rcases ht with rfl | rfl | rfl | rfl
  · rw [fdiffB, slk56_0]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD h0]⟩
  · rw [fdiffB, slk56_2]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD h2]⟩
  · rw [fdiffB, slk56_4]
    exact ⟨fun h => absurd h (by decide),
      fun _ => by nlinarith [mul_pos hD (mul_pos N.hh2 (sub_pos.2 ht1))]⟩
  · rw [fdiffB, slk56_6]
    have hM : 0 < -M2A N := by unfold M2A; linarith
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD hM]⟩

/-- Pure algebra of T0 (the old H2). -/
theorem t0_robUni (s t d1 d3 d4 d5 : ℝ) (hS : 0 < s + t - 1) (ht : 1 < t)
    (hd1 : (s + t - 1) * d1 = s * d4 + t * d5) (hd3 : d3 ≤ 0) (hd4 : d4 ≤ 0) (hd5 : 0 < d5) :
    RobUni (tmZ4 d1 d4 d3 d5) := by
  rw [robUni4_iff]
  constructor
  · rintro ⟨e1, e2, e3, e4⟩
    linarith
  · rintro ⟨e1, e2, e3, e4⟩
    nlinarith [mul_nonneg hS.le (sub_nonneg.2 e3), mul_nonneg (sub_nonneg.2 ht.le) (neg_nonneg.2 hd4),
      mul_pos (by linarith : (0:ℝ) < t) hd5]

theorem seg56T0_rob (N : NF29 x) (hOB : OB6 x) (hC : CellT0 N) :
    RobUni (fun a : ZMod 4 => ⟪x ((![1, 4, 3, 5] : ZMod 4 → Fin 7) a), x 6 - x 5⟫) := by
  obtain ⟨ht1, h0, h2, h6⟩ := hC
  have hS : 0 < S N := by unfold S; linarith [N.hst]
  have hC5 : x 5 - x 6 ≠ 0 := sub_ne_zero.2 (N.inj.ne (by decide))
  have hd5 : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 hC5
  have hv : S N • (x 1 - x 6) = N.s • (x 4 - x 6) + N.t • (x 5 - x 6) := by
    unfold S; nf29_vec N
  have hd1 : S N * ⟪x 1 - x 6, x 5 - x 6⟫ =
      N.s * ⟪x 4 - x 6, x 5 - x 6⟫ + N.t * ⟪x 5 - x 6, x 5 - x 6⟫ := by
    have := congrArg (fun w => ⟪w, x 5 - x 6⟫) hv
    simpa [inner_add_left, real_inner_smul_left] using this
  have hRob0 := t0_robUni N.s N.t ⟪x 1 - x 6, x 5 - x 6⟫ ⟪x 3 - x 6, x 5 - x 6⟫
    ⟪x 4 - x 6, x 5 - x 6⟫ ⟪x 5 - x 6, x 5 - x 6⟫ (by unfold S at hS; exact hS) ht1
    (by unfold S at hd1; exact hd1) hOB.2.1 hOB.2.2 hd5
  have hRob1 := robUni4_neg _ _ _ _ hRob0
  have e : tmZ4 (-⟪x 1 - x 6, x 5 - x 6⟫) (-⟪x 4 - x 6, x 5 - x 6⟫) (-⟪x 3 - x 6, x 5 - x 6⟫)
      (-⟪x 5 - x 6, x 5 - x 6⟫) =
      fun i : ZMod 4 => -⟪x ((![1, 4, 3, 5] : ZMod 4 → Fin 7) i) - x 6, x 5 - x 6⟫ := by
    funext i; fin_cases i <;> rfl
  rw [e] at hRob1
  have hneg : ∀ y : ℝ³, ⟪y, x 6 - x 5⟫ = -⟪y, x 5 - x 6⟫ := by
    intro y; rw [← inner_neg_right]; congr 1; abel
  exact CornerSnap.robUni_of_sub_eq (fun i j => by simp only [inner_sub_left, hneg]; ring) hRob1

theorem cellT0_leaf (N : NF29 x) (hOB : OB6 x) (hC : CellT0 N) :
    H29GSegLeaf N.facets 5 6 patT0 := by
  refine ⟨goodT0, seg56T0_facings N hC, ?_⟩
  exact h29g_robUni_tr patT0 (k := 4) (by decide) ![1, 4, 3, 5]
    (by intro i; fin_cases i <;> decide) (x 6 - x 5) (seg56T0_rob N hOB hC)

theorem not_cellT0_of_genResid (N : NF29 x) (hOB : OB6 x) (hres : H29GenResid N.facets) :
    ¬ CellT0 N := by
  intro hC
  exact hres.1 _ _ _ (cellT0_leaf N hOB hC)

/-! ### T2: linAF (facets 0 and 5), rim 1235 -/

/-- rim 1235 pattern, negated (`capSegment1235Pattern` with all bits flipped). -/
def patNC : Fin 9 → Bool := ![true, true, true, true, false, false, false, false, false]

theorem goodT2_05 : (h29g_lin 0 5 patNC).Good s0x_S29 := by decide
theorem goodT2_50 : (h29g_lin 5 0 patNC).Good s0x_S29 := by decide

/-- **Cell T2** (`c = -a2`, `k = h2`, `h = h0`): `c > 0`, `h < k <= 1`, `(t-1) Q + s P < 0`,
`c < k s`, `c t < e s`, `t Q + (s-1) P > 0`. -/
def CellT2 (N : NF29 x) : Prop :=
  N.a2 < 0 ∧ N.h0 < N.h2 ∧ N.h2 ≤ 1 ∧ (N.t - 1) * Q N + N.s * P N < 0 ∧
    -N.a2 < N.s * N.h2 ∧ -N.a2 * N.t < N.s * (-N.b2) ∧ 0 < N.t * Q N + (N.s - 1) * P N

/-- The view `V = k (x0 - x1) - h (x2 - x1) = P (x5 - x1) - Q (x4 - x1)`. -/
noncomputable def VT2 (N : NF29 x) : ℝ³ := N.h2 • (x 0 - x 1) - N.h0 • (x 2 - x 1)

noncomputable def faceT2 (N : NF29 x) (t : Fin 9) : ℝ :=
  -(N.h2 * (slk N t 0 - slk N t 1) - N.h0 * (slk N t 2 - slk N t 1))

theorem faceT2_0 (N : NF29 x) : faceT2 N 0 = 0 := by
  unfold faceT2; rw [slk_012, slk_012, slk_012]; ev_simp2; ring
theorem faceT2_1 (N : NF29 x) : faceT2 N 1 = N.h0 * Q N := by
  unfold faceT2; rw [slk_015, slk_015, slk_015]; ev_simp2; ring
theorem faceT2_2 (N : NF29 x) : faceT2 N 2 = (N.h2 - N.h0) * M N := by
  unfold faceT2; rw [slk_023, slk_023, slk_023]; ev_simp2; ring
theorem faceT2_3 (N : NF29 x) : faceT2 N 3 = N.h0 * M N + (1 - N.h0) * Q N := by
  unfold faceT2; rw [slk_035, slk_035, slk_035]; ev_simp2; ring
theorem faceT2_4 (N : NF29 x) : faceT2 N 4 = -(N.h2 * P N) := by
  unfold faceT2; rw [slk_124, slk_124, slk_124]; ev_simp2; ring
theorem faceT2_5 (N : NF29 x) : faceT2 N 5 = 0 := by
  unfold faceT2; rw [slk_1456, slk_1456, slk_1456]; ev_simp2; ring
theorem faceT2_6 (N : NF29 x) : faceT2 N 6 = -(N.h2 * M N + (1 - N.h2) * P N) := by
  unfold faceT2; rw [slk_234, slk_234, slk_234]; ev_simp2; ring
theorem faceT2_7 (N : NF29 x) : faceT2 N 7 = -(N.t * Q N + (N.s - 1) * P N) := by
  unfold faceT2; rw [slk_346, slk_346, slk_346]; ev_simp2; ring
theorem faceT2_8 (N : NF29 x) : faceT2 N 8 = (N.t - 1) * Q N + N.s * P N := by
  unfold faceT2; rw [slk_356, slk_356, slk_356]; ev_simp2; ring

theorem inner_V2 (N : NF29 x) (t : Fin 9) :
    ⟪(s0x_fac29 N.facets).N t, VT2 N⟫ = N.D ^ 2 * faceT2 N t := by
  have h1 := (s0x_fac29 N.facets).inner_sub t 0 1
  have h2 := (s0x_fac29 N.facets).inner_sub t 2 1
  simp only [VT2, inner_sub_right, real_inner_smul_right, h1, h2, stageG_fval, faceT2]
  ring

theorem V2_ne (N : NF29 x) : VT2 N ≠ 0 := by
  intro h0
  have := inner_V2 N 1
  rw [h0, inner_zero_right, faceT2_1] at this
  have hQ : 0 < Q N := N.hF5
  have := mul_pos (mul_pos N.hh0 hQ) (stageG_D2pos N)
  nlinarith

theorem V2_facings (N : NF29 x) (hC : CellT2 N) : ∀ t : Fin 9, t ≠ 0 → t ≠ 5 →
    (patNC t = true → 0 < ⟪(s0x_fac29 N.facets).N t, VT2 N⟫) ∧
    (patNC t = false → ⟪(s0x_fac29 N.facets).N t, VT2 N⟫ < 0) := by
  obtain ⟨ha2, hhk, hk1, hA, hcs, hct, hB⟩ := hC
  have hD := stageG_D2pos N
  have hM : 0 < M N := N.hDD
  have hP : 0 < P N := N.hF4
  have hQ : 0 < Q N := N.hF5
  intro t
  fin_cases t <;> intro h0 h5 <;> try simp only [Fin.isValue] at h0 h5 ⊢
  · exact absurd rfl h0
  · rw [inner_V2, show faceT2 N ⟨1, by decide⟩ = _ from faceT2_1 N]
    exact ⟨fun _ => mul_pos hD (mul_pos N.hh0 hQ), fun h => absurd h (by decide)⟩
  · rw [inner_V2, show faceT2 N ⟨2, by decide⟩ = _ from faceT2_2 N]
    exact ⟨fun _ => mul_pos hD (mul_pos (sub_pos.2 hhk) hM), fun h => absurd h (by decide)⟩
  · rw [inner_V2, show faceT2 N ⟨3, by decide⟩ = _ from faceT2_3 N]
    exact ⟨fun _ => mul_pos hD (add_pos (mul_pos N.hh0 hM) (mul_pos (by linarith) hQ)),
      fun h => absurd h (by decide)⟩
  · rw [inner_V2, show faceT2 N ⟨4, by decide⟩ = _ from faceT2_4 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD (mul_pos N.hh2 hP)]⟩
  · exact absurd rfl h5
  · rw [inner_V2, show faceT2 N ⟨6, by decide⟩ = _ from faceT2_6 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by
      nlinarith [mul_pos hD (mul_pos N.hh2 hM), mul_nonneg hD.le (mul_nonneg (sub_nonneg.2 hk1) hP.le)]⟩
  · rw [inner_V2, show faceT2 N ⟨7, by decide⟩ = _ from faceT2_7 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD hB]⟩
  · rw [inner_V2, show faceT2 N ⟨8, by decide⟩ = _ from faceT2_8 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD (neg_pos.2 hA)]⟩

/-- Pure algebra of T2. `c = -a2`, `e = -b2`, `k = h2`; `d_i = <x_i - x_1, V>`. -/
theorem t2_robUni (c e k P Q s t d1 d2 d3 d4 d5 : ℝ) (hc : 0 < c) (he : 0 < e) (hk0 : 0 < k)
    (hk1 : k ≤ 1) (hP : 0 < P) (hQ : 0 < Q) (hcs : c < k * s) (hct : c * t < e * s)
    (hd1 : d1 = 0) (hv : 0 < P * d5 - Q * d4) (hd2 : d2 = -c * d4 - e * d5 + k * d3)
    (hd3 : d3 ≤ s * d4 + t * d5) : RobUni (tmZ4 d1 d2 d3 d5) := by
  rw [robUni4_iff]
  subst hd1
  constructor
  · rintro ⟨e1, e2, e3, e4⟩
    -- 2,5 below 1,3
    have : c * (P * d5 - Q * d4) = c * P * d5 + Q * ((1 - k) * d2 + k * (d2 - d3) + e * d5) := by
      rw [hd2]; ring
    nlinarith [mul_nonneg (mul_nonneg hc.le hP.le) (neg_nonneg.2 e3),
      mul_nonneg hQ.le (mul_nonneg (sub_nonneg.2 hk1) (neg_nonneg.2 e1)),
      mul_nonneg hQ.le (mul_nonneg hk0.le (sub_nonneg.2 e2)),
      mul_nonneg hQ.le (mul_nonneg he.le (neg_nonneg.2 e3)), mul_pos hc hv]
  · rintro ⟨e1, e2, e3, e4⟩
    -- 1,3 below 2,5:  d3 <= d2, d3 <= d5, 0 <= d2, 0 <= d5
    have hX : c * d4 + e * d5 ≤ 0 := by
      nlinarith [mul_nonneg hk0.le (sub_nonneg.2 e1),
      mul_nonneg (sub_nonneg.2 hk1) e3]
    have hY : (k * s - c) * d4 + (k * t - e) * d5 ≥ 0 := by
      nlinarith [mul_nonneg hk0.le (sub_nonneg.2 hd3)]
    have hks : 0 < k * s - c := by linarith
    have hZ : d5 * (k * (e * s - c * t)) ≤ 0 := by
      nlinarith [mul_nonneg hks.le (neg_nonneg.2 hX), mul_nonneg hc.le hY.le]
    have hpos : 0 < k * (e * s - c * t) := mul_pos hk0 (by linarith)
    have hd5 : d5 = 0 := by
      rcases e4.eq_or_lt with h | h
      · exact h.symm
      · nlinarith [mul_pos h hpos]
    have hd4 : d4 = 0 := by
      subst hd5
      nlinarith [mul_pos hc hks]
    rw [hd4, hd5] at hv
    simp at hv

theorem V2_rob (N : NF29 x) (hOB : OB6 x) (hC : CellT2 N) :
    RobUni (fun a : ZMod 4 => ⟪x ((![1, 2, 3, 5] : ZMod 4 → Fin 7) a), VT2 N⟫) := by
  have hC' := hC
  obtain ⟨ha2, hhk, hk1, hA, hcs, hct, hB⟩ := hC
  have hS : 0 < S N := by unfold S; linarith [N.hst]
  have hV0 := V2_ne N
  have hvv : 0 < ⟪VT2 N, VT2 N⟫ := real_inner_self_pos.2 hV0
  have hQ : 0 < Q N := N.hF5
  have hP : 0 < P N := N.hF4
  have hVxy : VT2 N = P N • (x 5 - x 1) - Q N • (x 4 - x 1) := by
    unfold VT2 P Q; nf29_vec N
  have hx2 : x 2 - x 1 = N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by
    nf29_vec N
  have hx6 : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by nf29_vec N
  have hSv : S N • VT2 N = (-((N.t - 1) * Q N + N.s * P N)) • (x 4 - x 6) +
      (N.t * Q N + (N.s - 1) * P N) • (x 5 - x 6) := by
    unfold S VT2 P Q; nf29_vec N
  have hvv' : ⟪VT2 N, VT2 N⟫ = P N * ⟪x 5 - x 1, VT2 N⟫ - Q N * ⟪x 4 - x 1, VT2 N⟫ := by
    exact inner_self_comb _ _ _ _ _ hVxy
  have hd2 : ⟪x 2 - x 1, VT2 N⟫ = N.a2 * ⟪x 4 - x 1, VT2 N⟫ + N.b2 * ⟪x 5 - x 1, VT2 N⟫ +
      N.h2 * ⟪x 3 - x 1, VT2 N⟫ := by
    rw [hx2]; simp only [inner_add_left, real_inner_smul_left]
  have e1 : ⟪x 3 - x 6, VT2 N⟫ = ⟪x 3 - x 1, VT2 N⟫ -
      (N.s * ⟪x 4 - x 1, VT2 N⟫ + N.t * ⟪x 5 - x 1, VT2 N⟫) := by
    have : x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
    rw [this, inner_sub_left, hx6]; simp only [inner_add_left, real_inner_smul_left]
  have e2 : S N * ⟪x 3 - x 6, VT2 N⟫ =
      (-((N.t - 1) * Q N + N.s * P N)) * ⟪x 3 - x 6, x 4 - x 6⟫ +
      (N.t * Q N + (N.s - 1) * P N) * ⟪x 3 - x 6, x 5 - x 6⟫ :=
    inner_comb_add _ _ _ _ _ _ _ hSv
  have hU : ⟪x 3 - x 6, VT2 N⟫ ≤ 0 := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_pos hS hneg, mul_nonneg (neg_nonneg.2 hA.le) (neg_nonneg.2 hOB.1),
      mul_nonneg hB.le (neg_nonneg.2 hOB.2.1)]
  have hRob0 := t2_robUni (-N.a2) (-N.b2) N.h2 (P N) (Q N) N.s N.t ⟪x 1 - x 1, VT2 N⟫
    ⟪x 2 - x 1, VT2 N⟫ ⟪x 3 - x 1, VT2 N⟫ ⟪x 4 - x 1, VT2 N⟫ ⟪x 5 - x 1, VT2 N⟫ (by linarith)
    (by linarith [N.hb2]) N.hh2 hk1 hP hQ (by linarith) (by linarith) (by simp)
    (by linarith) (by linarith) (by linarith)
  have e : tmZ4 ⟪x 1 - x 1, VT2 N⟫ ⟪x 2 - x 1, VT2 N⟫ ⟪x 3 - x 1, VT2 N⟫ ⟪x 5 - x 1, VT2 N⟫ =
      fun i : ZMod 4 => ⟪x ((![1, 2, 3, 5] : ZMod 4 → Fin 7) i) - x 1, VT2 N⟫ := by
    funext i; fin_cases i <;> rfl
  rw [e] at hRob0
  exact CornerSnap.robUni_of_sub_eq (fun i j => by simp only [inner_sub_left]; ring) hRob0

theorem cellT2_leaf (N : NF29 x) (hOB : OB6 x) (hC : CellT2 N) :
    H29GLinLeaf N.facets 0 5 patNC ∨ H29GLinLeaf N.facets 5 0 patNC := by
  have hD := stageG_D2pos N
  have hF := s0x_fac29 N.facets
  refine lin_leaf_pair N 0 5 patNC (k := 4) (by decide) ![1, 2, 3, 5]
    (by intro i; fin_cases i <;> decide) (VT2 N) (V2_ne N) ?_ ?_ ?_ goodT2_05 goodT2_50
    (V2_facings N hC) (V2_rob N hOB hC)
  · rw [inner_V2, faceT2_0, mul_zero]
  · rw [inner_V2, faceT2_5, mul_zero]
  · refine cross_ne_zero_of _ _ (x 2 - x 1) (facetN_ne N 0 0 3 (by decide) (by decide)) ?_ ?_
    · rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).zero 0 2 (by decide),
        (s0x_fac29 N.facets).zero 0 1 (by decide), sub_self]
    · rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).zero 5 1 (by decide)]
      have := (s0x_fac29 N.facets).neg 5 2 (by decide)
      intro h; linarith

theorem not_cellT2_of_genResid (N : NF29 x) (hOB : OB6 x) (hres : H29GenResid N.facets) :
    ¬ CellT2 N := by
  intro hC
  rcases cellT2_leaf N hOB hC with h | h
  · exact hres.2 _ _ _ h
  · exact hres.2 _ _ _ h

/-! ### T3: linBH (facets 1 and 7), rim 0143 -/

/-- raw polynomial `E2` (facing of facet 023, T3). -/
def t3E2r (a0 b0 h0 a2 b2 h2 s t : ℝ) : ℝ :=
  -a0 ^ 2 * h2 * t + a0 ^ 2 * t + a0 * a2 * h0 * t - a0 * a2 * t + a0 * b0 * h2 * s
    - a0 * b0 * h2 - a0 * b0 * s + a0 * b0 + a0 * b2 * s - a0 * b2 - a0 * h0 * h2 * t
    + a0 * h0 * t - a2 * b0 * h0 * s + a2 * b0 * h0 + a2 * h0 ^ 2 * t - a2 * h0 * t
/-- raw polynomial `E3` (facing of facet 035, T3). -/
def t3E3r (a0 b0 h0 s t : ℝ) : ℝ := -a0 * t + b0 * s - b0 - h0 * t - s + 1
/-- raw polynomial `E4` (facing of facet 124, T3). -/
def t3E4r (a0 h0 b2 h2 s t : ℝ) : ℝ := -a0 * h2 * t + b2 * h0 * s - b2 * h0 - h0 * h2 * t

/-- **Cell T3**: `s > 1`, `t > 1`, `h <= 1`, `a > h s` (`a = -a0`), and the facing polynomials of
facets 023, 035, 124 at the view. -/
def CellT3 (N : NF29 x) : Prop :=
  1 < N.s ∧ 1 < N.t ∧ N.h0 ≤ 1 ∧ N.a0 + N.h0 * N.s < 0 ∧
    0 < t3E2r N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s N.t ∧ 0 < t3E3r N.a0 N.b0 N.h0 N.s N.t ∧
    0 < t3E4r N.a0 N.h0 N.b2 N.h2 N.s N.t

/-- The view `(s-1) V`, `V = -(h U + q B)`, `U = x3 - x6`, `B = x4 - x6`, `q = (a - s h)/(s-1)`. -/
noncomputable def VT3 (N : NF29 x) : ℝ³ :=
  -(((N.s - 1) * N.h0) • (x 3 - x 6) + (-N.a0 - N.s * N.h0) • (x 4 - x 6))

noncomputable def faceT3 (N : NF29 x) (t : Fin 9) : ℝ :=
  (N.s - 1) * N.h0 * (slk N t 3 - slk N t 6) + (-N.a0 - N.s * N.h0) * (slk N t 4 - slk N t 6)

theorem faceT3_0 (N : NF29 x) :
    faceT3 N 0 = -(Q N * (t3E3r N.a0 N.b0 N.h0 N.s N.t + (N.s - 1))) := by
  unfold faceT3 t3E3r; rw [slk_012, slk_012, slk_012]; ev_simp2; ring
theorem faceT3_1 (N : NF29 x) : faceT3 N 1 = 0 := by
  unfold faceT3; rw [slk_015, slk_015, slk_015]; ev_simp2; ring
theorem faceT3_2 (N : NF29 x) :
    faceT3 N 2 = -(t3E2r N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s N.t) := by
  unfold faceT3 t3E2r; rw [slk_023, slk_023, slk_023]; ev_simp2; ring
theorem faceT3_3 (N : NF29 x) : faceT3 N 3 = -N.a0 * t3E3r N.a0 N.b0 N.h0 N.s N.t := by
  unfold faceT3 t3E3r; rw [slk_035, slk_035, slk_035]; ev_simp2; ring
theorem faceT3_4 (N : NF29 x) : faceT3 N 4 = -(t3E4r N.a0 N.h0 N.b2 N.h2 N.s N.t) := by
  unfold faceT3 t3E4r; rw [slk_124, slk_124, slk_124]; ev_simp2; ring
theorem faceT3_5 (N : NF29 x) : faceT3 N 5 = N.h0 * (N.s - 1) := by
  unfold faceT3; rw [slk_1456, slk_1456, slk_1456]; ev_simp2; ring
theorem faceT3_6 (N : NF29 x) :
    faceT3 N 6 = (N.a0 + N.h0) * (N.b2 * N.s + (1 - N.h2 - N.a2) * N.t - N.b2) := by
  unfold faceT3; rw [slk_234, slk_234, slk_234]; ev_simp2; ring
theorem faceT3_7 (N : NF29 x) : faceT3 N 7 = 0 := by
  unfold faceT3; rw [slk_346, slk_346, slk_346]; ev_simp2; ring
theorem faceT3_8 (N : NF29 x) : faceT3 N 8 = -((N.a0 + N.h0 * N.s) * S N) := by
  unfold faceT3; rw [slk_356, slk_356, slk_356]; ev_simp2; ring

theorem inner_V3 (N : NF29 x) (t : Fin 9) :
    ⟪(s0x_fac29 N.facets).N t, VT3 N⟫ = N.D ^ 2 * faceT3 N t := by
  have h1 := (s0x_fac29 N.facets).inner_sub t 3 6
  have h2 := (s0x_fac29 N.facets).inner_sub t 4 6
  simp only [VT3, inner_neg_right, inner_add_right, real_inner_smul_right, h1, h2, stageG_fval,
    faceT3]
  ring

theorem V3_ne (N : NF29 x) (hC : CellT3 N) : VT3 N ≠ 0 := by
  intro h0
  have := inner_V3 N 5
  rw [h0, inner_zero_right, faceT3_5] at this
  have := mul_pos (mul_pos N.hh0 (sub_pos.2 hC.1)) (stageG_D2pos N)
  nlinarith

theorem V3_facings (N : NF29 x) (hC : CellT3 N) : ∀ t : Fin 9, t ≠ 1 → t ≠ 7 →
    (patT1 t = true → 0 < ⟪(s0x_fac29 N.facets).N t, VT3 N⟫) ∧
    (patT1 t = false → ⟪(s0x_fac29 N.facets).N t, VT3 N⟫ < 0) := by
  obtain ⟨hs1, ht1, hh1, ha, hE2, hE3, hE4⟩ := hC
  have hD := stageG_D2pos N
  have hQ : 0 < Q N := N.hF5
  have hS : 0 < S N := by unfold S; linarith [N.hst]
  have hd234 := N.d234
  have ha0 : N.a0 + N.h0 < 0 := by nlinarith [N.hh0]
  intro t
  fin_cases t <;> intro h1 h7 <;> try simp only [Fin.isValue] at h1 h7 ⊢
  · rw [inner_V3, show faceT3 N ⟨0, by decide⟩ = _ from faceT3_0 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by
      nlinarith [mul_pos hD (mul_pos hQ (by linarith : 0 < t3E3r N.a0 N.b0 N.h0 N.s N.t + (N.s - 1)))]⟩
  · exact absurd rfl h1
  · rw [inner_V3, show faceT3 N ⟨2, by decide⟩ = _ from faceT3_2 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD hE2]⟩
  · rw [inner_V3, show faceT3 N ⟨3, by decide⟩ = _ from faceT3_3 N]
    exact ⟨fun _ => mul_pos hD (mul_pos (by linarith [N.ha0]) hE3), fun h => absurd h (by decide)⟩
  · rw [inner_V3, show faceT3 N ⟨4, by decide⟩ = _ from faceT3_4 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD hE4]⟩
  · rw [inner_V3, show faceT3 N ⟨5, by decide⟩ = _ from faceT3_5 N]
    exact ⟨fun _ => mul_pos hD (mul_pos N.hh0 (sub_pos.2 hs1)), fun h => absurd h (by decide)⟩
  · rw [inner_V3, show faceT3 N ⟨6, by decide⟩ = _ from faceT3_6 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by
      nlinarith [mul_pos hD (mul_pos (neg_pos.2 ha0) hd234)]⟩
  · exact absurd rfl h7
  · rw [inner_V3, show faceT3 N ⟨8, by decide⟩ = _ from faceT3_8 N]
    exact ⟨fun _ => by nlinarith [mul_pos hD (mul_pos (neg_pos.2 ha) hS)],
      fun h => absurd h (by decide)⟩

/-- Pure algebra of T3. `a = -a0`, `b = b0`, `h = h0`; `ρ = t (a - h)`, `Rb = b (s-1) + ρ`;
`d_i = <x_i - x_1, V>`; `hv`: `b |V|^2 > 0`; `hC`: `<x5 - x6, V> >= 0`. -/
theorem t3_robUni (a b h s t ρ Rb d0 d1 d3 d4 d5 : ℝ) (ha : 0 < a) (hb : 0 < b) (hh0 : 0 < h)
    (hh1 : h ≤ 1) (hha : h ≤ a) (hs : 1 < s) (ht : 1 < t) (hρ : 0 < ρ) (hRb : Rb = b * (s - 1) + ρ)
    (hd1 : d1 = 0) (hd0 : d0 = -a * d4 + b * d5 + h * d3)
    (hv : 0 < ρ * d0 - h * Rb * d3 + a * Rb * d4) (hC : 0 ≤ (1 - t) * d5 - s * d4) :
    RobUni (tmZ4 d0 d1 d4 d3) := by
  rw [robUni4_iff]
  subst hd1
  have hRbp : 0 < Rb := by rw [hRb]; nlinarith
  constructor
  · rintro ⟨e1, e2, e3, e4⟩
    -- 1,3 below 0,4:  0 <= d0, 0 <= d4, d3 <= d0, d3 <= d4
    have hd5 : d5 ≤ 0 := by nlinarith
    have hdd : a * d4 - b * d5 ≤ h * d3 - d0 := by linarith
    have h3 : 0 ≤ d3 := by nlinarith
    have hh : h * d3 ≤ d3 := by nlinarith
    have h4 : a * d4 = 0 := by nlinarith [mul_nonneg ha.le e2, mul_nonneg hb.le (neg_nonneg.2 hd5)]
    have h5 : b * d5 = 0 := by nlinarith [mul_nonneg ha.le e2, mul_nonneg hb.le (neg_nonneg.2 hd5)]
    have h4' : d4 = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd h ha.ne'
      · exact h
    have h5' : d5 = 0 := by
      rcases mul_eq_zero.1 h5 with h | h
      · exact absurd h hb.ne'
      · exact h
    subst h4' h5'
    have hd0' : d0 = h * d3 := by linarith
    have : ρ * d0 - h * Rb * d3 = - (h * d3) * (b * (s - 1)) := by rw [hd0', hRb]; ring
    nlinarith [mul_nonneg (mul_nonneg hh0.le h3) (mul_nonneg hb.le (sub_nonneg.2 hs.le))]
  · rintro ⟨e1, e2, e3, e4⟩
    -- 0,4 below 1,3:  d4 <= 0, d4 <= d3, d0 <= 0, d0 <= d3
    nlinarith [mul_nonneg hρ.le (neg_nonneg.2 e3), mul_nonneg hRbp.le (sub_nonneg.2 e2),
      mul_nonneg (mul_nonneg hRbp.le (sub_nonneg.2 hha)) (neg_nonneg.2 e1),
      mul_nonneg (mul_nonneg hRbp.le hh0.le) (sub_nonneg.2 e2)]

theorem V3_rob (N : NF29 x) (hb0 : 0 < N.b0) (hOB : OB6 x) (hC : CellT3 N) :
    RobUni (fun a : ZMod 4 => ⟪x ((![0, 1, 4, 3] : ZMod 4 → Fin 7) a), VT3 N⟫) := by
  have hC' := hC
  obtain ⟨hs1, ht1, hh1, ha, hE2, hE3, hE4⟩ := hC
  have hV0 := V3_ne N hC'
  have hvv : 0 < ⟪VT3 N, VT3 N⟫ := real_inner_self_pos.2 hV0
  have hah : N.h0 < -N.a0 := by nlinarith [N.hh0]
  set ρ : ℝ := N.t * (-N.a0 - N.h0) with hρdef
  set Rb : ℝ := N.b0 * (N.s - 1) + ρ with hRbdef
  have hρ : 0 < ρ := mul_pos (by linarith) (by linarith)
  have hb : N.b0 • VT3 N = ρ • (x 0 - x 1) - (N.h0 * Rb) • (x 3 - x 1) + (-N.a0 * Rb) • (x 4 - x 1) := by
    simp only [hρdef, hRbdef, VT3]; nf29_vec N
  have hx0 : x 0 - x 1 = N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by
    nf29_vec N
  have hx6 : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by nf29_vec N
  have hCv : x 5 - x 6 = (1 - N.t) • (x 5 - x 1) - N.s • (x 4 - x 1) := by nf29_vec N
  have hvv' : N.b0 * ⟪VT3 N, VT3 N⟫ = ρ * ⟪x 0 - x 1, VT3 N⟫ - N.h0 * Rb * ⟪x 3 - x 1, VT3 N⟫ +
      (-N.a0) * Rb * ⟪x 4 - x 1, VT3 N⟫ := by
    rw [← real_inner_smul_left, hb]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  have hd0 : ⟪x 0 - x 1, VT3 N⟫ = N.a0 * ⟪x 4 - x 1, VT3 N⟫ + N.b0 * ⟪x 5 - x 1, VT3 N⟫ +
      N.h0 * ⟪x 3 - x 1, VT3 N⟫ := by
    rw [hx0]; simp only [inner_add_left, real_inner_smul_left]
  have hC5 : ⟪x 5 - x 6, VT3 N⟫ = (1 - N.t) * ⟪x 5 - x 1, VT3 N⟫ - N.s * ⟪x 4 - x 1, VT3 N⟫ := by
    rw [hCv]; simp only [inner_sub_left, real_inner_smul_left]
  have hC5' : 0 ≤ ⟪x 5 - x 6, VT3 N⟫ := by
    have : ⟪x 5 - x 6, VT3 N⟫ = -(((N.s - 1) * N.h0) * ⟪x 5 - x 6, x 3 - x 6⟫ +
        (-N.a0 - N.s * N.h0) * ⟪x 5 - x 6, x 4 - x 6⟫) := by
      simp only [VT3, inner_neg_right, inner_add_right, real_inner_smul_right]
    rw [this, real_inner_comm (x 3 - x 6), real_inner_comm (x 4 - x 6)]
    have h1 : 0 ≤ ((N.s - 1) * N.h0) * (-⟪x 3 - x 6, x 5 - x 6⟫) :=
      mul_nonneg (mul_nonneg (by linarith) N.hh0.le) (neg_nonneg.2 hOB.2.1)
    have h2 : 0 ≤ (-N.a0 - N.s * N.h0) * (-⟪x 4 - x 6, x 5 - x 6⟫) :=
      mul_nonneg (by linarith) (neg_nonneg.2 hOB.2.2)
    nlinarith
  have hRob0 := t3_robUni (-N.a0) N.b0 N.h0 N.s N.t ρ Rb ⟪x 0 - x 1, VT3 N⟫ ⟪x 1 - x 1, VT3 N⟫
    ⟪x 3 - x 1, VT3 N⟫ ⟪x 4 - x 1, VT3 N⟫ ⟪x 5 - x 1, VT3 N⟫ (by linarith [N.ha0]) hb0 N.hh0 hh1
    hah.le hs1 ht1 hρ rfl (by simp) (by rw [hd0]; ring)
    (by nlinarith [mul_pos hb0 hvv]) (by rw [← hC5]; exact hC5')
  have e : tmZ4 ⟪x 0 - x 1, VT3 N⟫ ⟪x 1 - x 1, VT3 N⟫ ⟪x 4 - x 1, VT3 N⟫ ⟪x 3 - x 1, VT3 N⟫ =
      fun i : ZMod 4 => ⟪x ((![0, 1, 4, 3] : ZMod 4 → Fin 7) i) - x 1, VT3 N⟫ := by
    funext i; fin_cases i <;> rfl
  rw [e] at hRob0
  exact CornerSnap.robUni_of_sub_eq (fun i j => by simp only [inner_sub_left]; ring) hRob0

theorem cellT3_leaf (N : NF29 x) (hb0 : 0 < N.b0) (hOB : OB6 x) (hC : CellT3 N) :
    H29GLinLeaf N.facets 1 7 patT1 ∨ H29GLinLeaf N.facets 7 1 patT1 := by
  have hD := stageG_D2pos N
  have hs1 := hC.1
  refine lin_leaf_pair N 1 7 patT1 (k := 4) (by decide) ![0, 1, 4, 3]
    (by intro i; fin_cases i <;> decide) (VT3 N) (V3_ne N hC) ?_ ?_ ?_ (by decide) (by decide)
    (V3_facings N hC) (V3_rob N hb0 hOB hC)
  · rw [inner_V3, faceT3_1, mul_zero]
  · rw [inner_V3, faceT3_7, mul_zero]
  · refine cross_ne_zero_of _ _ (x 5 - x 1) (facetN_ne N 1 0 2 (by decide) (by decide)) ?_ ?_
    · rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).zero 1 5 (by decide),
        (s0x_fac29 N.facets).zero 1 1 (by decide), sub_self]
    · rw [(s0x_fac29 N.facets).inner_sub, fdiffB, slk15_7]
      intro h
      nlinarith [mul_pos hD (sub_pos.2 hs1)]

theorem not_cellT3_of_genResid (N : NF29 x) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (hres : H29GenResid N.facets) : ¬ CellT3 N := by
  intro hC
  rcases cellT3_leaf N hb0 hOB hC with h | h
  · exact hres.2 _ _ _ h
  · exact hres.2 _ _ _ h

/-! ### Satisfiability (raw shape coordinates `(a0, b0, h0, a2, b2, h2, s, t)`; `NFShape` of the template) -/

theorem sat_cellT0 : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, NFShape h0 h2 a0 b2 a2 b0 s t ∧
    1 < t ∧ 0 < (t - 1) * (h0 * a2 - h2 * a0) + s * (h2 * b0 - h0 * b2) ∧
    0 < (t - 1) * (a2 * (1 - h0) - a0 * (1 - h2)) + s * (b0 * (1 - h2) - b2 * (1 - h0)) ∧
    s * (-b2) < (t - 1) * (1 - a2 - h2) :=
  ⟨-37/256, 785/4096, 299/2048, -5/4096, -1/8, 229/512, 335/512, 11853/4096, by
    unfold NFShape; norm_num⟩

theorem sat_cellT1 : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, NFShape h0 h2 a0 b2 a2 b0 s t ∧ 0 < b0 ∧
    0 < a2 * (1 - h0) - a0 * (1 - h2) ∧ 0 < 1 - a2 - h2 ∧ s < 1 ∧ h0 ≤ 1 :=
  ⟨-37/256, 785/4096, 299/2048, -5/4096, -1/8, 229/512, 335/512, 11853/4096, by
    unfold NFShape; norm_num⟩

theorem sat_cellT2 : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, NFShape h0 h2 a0 b2 a2 b0 s t ∧
    a2 < 0 ∧ h0 < h2 ∧ h2 ≤ 1 ∧ (t - 1) * (h0 * a2 - h2 * a0) + s * (h2 * b0 - h0 * b2) < 0 ∧
    -a2 < s * h2 ∧ -a2 * t < s * (-b2) ∧
    0 < t * (h0 * a2 - h2 * a0) + (s - 1) * (h2 * b0 - h0 * b2) :=
  ⟨-1581/512, 375/512, 75/512, -831/2048, -751/4096, 1513/2048, 3/2, 1141/4096, by
    unfold NFShape; norm_num⟩

theorem sat_cellT3 : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, NFShape h0 h2 a0 b2 a2 b0 s t ∧ 0 < b0 ∧
    1 < s ∧ 1 < t ∧ h0 ≤ 1 ∧ a0 + h0 * s < 0 ∧ 0 < t3E2r a0 b0 h0 a2 b2 h2 s t ∧
    0 < t3E3r a0 b0 h0 s t ∧ 0 < t3E4r a0 h0 b2 h2 s t :=
  ⟨-733/512, 19/32, 57/2048, -343/256, -263/2048, 13/256, 623/256, 2793/2048, by
    unfold NFShape t3E2r t3E3r t3E4r; norm_num⟩

end Minimality.H29
