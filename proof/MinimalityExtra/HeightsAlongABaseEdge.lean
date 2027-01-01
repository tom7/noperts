module

public import MinimalityExtra
public import MinimalityExtra.AcuteBase
public import MinimalityExtra.LargeCoordinates
public import MinimalityExtra.LevelLine
public import MinimalityExtra.CappedOctahedron.Statements4

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter
open Fin.NatCast

namespace MinimalityExtra.BaseEdgeHeights

open TipPiercing Below AcuteBase

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-! ## The heights of two lower vertices and the third corner -/

/-- `x (3 + i)` is higher than `x k` in the direction of the edge from `x i` to `x j`. -/
private theorem above_third (H : Solid x q t f g) (B : ∀ i l, i ≠ l → q i l < 1) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (ten : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⟪![x 0, x 1, x 2] k - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ < ⟪![x 3, x 4, x 5] i - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ := by
  have acute := baseIsAcuteForCoordinatesBelowOne x q ten hq B hN
  have aj := (acute j i k hij.symm hik hjk).2
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ³, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have e' : ∀ l, ![x 0, x 1, x 2] l - x 6 = p l := fun l => by rw [hp]
  have e2 : ∀ l m, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = p l - p m := fun l m => by rw [hp]; exact (sub_sub_sub_cancel_right _ _ _).symm
  have N := H.nums
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, ∀ i, c i = q i i / (∑ l, q i l - 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨c0, -⟩ := piercing H (not_opens hN) hc
  have v := two_general H B (not_opens hN) hik hjk.symm hij hc
  simp only [e'] at v
  simp only [e2] at aj ⊢
  have R := N.height i
  have cR : c i * (∑ l, q i l - 1) = q i i := by rw [hc]; exact div_mul_cancel₀ _ R.ne'
  have X : ∀ w : ℝ³, ⟪![x 3, x 4, x 5] i - x 6, w⟫ = q i i * ⟪p i, w⟫ + q i j * ⟪p j, w⟫ + q i k * ⟪p k, w⟫ := fun w => by
    rw [hq i, sum_inner]
    simp only [e', real_inner_smul_left]
    exact RightAngledTipBounds.sum_three (fun m => q i m * ⟪p m, w⟫) hij hjk hik
  rw [X]
  simp only [e']
  rw [RightAngledTipBounds.sum_three _ hij hjk hik] at cR R
  simp only [inner_add_right, inner_sub_right, inner_sub_left, real_inner_smul_right] at v aj ⊢
  simp only [real_inner_comm (p i) (p j), real_inner_comm (p i) (p k), real_inner_comm (p j) (p k)] at v aj ⊢
  have qik : q i k < 1 := B i k hik
  have D : 0 < ⟪p j, p j⟫ - ⟪p i, p j⟫ - ⟪p j, p k⟫ + ⟪p i, p k⟫ := by linear_combination aj
  generalize ⟪p i, p i⟫ = A at *
  generalize ⟪p j, p j⟫ = Bj at *
  generalize ⟪p k, p k⟫ = Ck at *
  generalize ⟪p i, p j⟫ = Gij at *
  generalize ⟪p i, p k⟫ = Gik at *
  generalize ⟪p j, p k⟫ = Gjk at *
  have M : 0 ≤ -(q i i) * (A - Gij) + c k * (q i i + q i j + q i k - 1) * (Gjk - Gik) + (q i i + q i j + q i k - 1 - q i i - c k * (q i i + q i j + q i k - 1)) * (Bj - Gij) := by
    have := mul_le_mul_of_nonneg_left v R.le
    rw [← sub_nonneg] at this
    refine le_trans this (le_of_eq ?_)
    linear_combination (Gij - A - Bj + Gij) * cR
  have pos : 0 < (1 - q i k + c k * (q i i + q i j + q i k - 1)) * (Bj - Gij - Gjk + Gik) :=
    mul_pos (add_pos (sub_pos.2 qik) (mul_pos (c0 k) R)) D
  nlinarith only [M, pos]

theorem heights_along : HeightsAlongBaseEdgeBelowOne := by
  intro x q ten hq B hN i j k hij hjk hik E rfl
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten ten) hq
  refine ⟨?_, above_third H B hN ten hq hij hjk hik⟩
  have := above_third H B hN ten hq hij.symm hik hjk
  rw [← neg_sub (![x 0, x 1, x 2] j), inner_neg_right, inner_neg_right] at this
  exact neg_lt_neg_iff.1 this

/-! ## The sides of the two tilted views -/

/-- The sides that the two views next to the edge have in common. -/
private theorem common_sides (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {u v : ℝ³}
    (hu : 0 < ⟪h, u⟫ ∨ ⟪h, u⟫ = 0 ∧ 0 < ⟪h, v⟫) (gu : 0 < ⟪g 2, u⟫ ∨ ⟪g 2, u⟫ = 0 ∧ 0 < ⟪g 2, v⟫)
    (g1 : ⟪g 1, u⟫ < 0) (f0 : ⟪f 0, u⟫ < 0) (t1 : 0 < ⟪t 1, u⟫) (t0 : ⟪t 0, u⟫ < 0) :
    Side x u v 5 3 ∧ Side x u v 3 2 ∧ Side x u v 2 6 := by
  obtain ⟨-, -, s32, -, -, -, -, s26⟩ := H.sides hD u v
  obtain ⟨-, s53, -⟩ := H.top_sides hD hh u v
  exact ⟨s53 hu (.inl g1), s32 gu (.inl f0), s26 (.inl t1) (.inl t0)⟩

private theorem side60 (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {u v : ℝ³} (t1 : 0 < ⟪t 1, u⟫) (t2 : ⟪t 2, u⟫ = 0) (t2v : ⟪t 2, v⟫ < 0) : Side x u v 6 0 := by
  refine ⟨t 1, t 2, {0, 2, 6}, {0, 1, 6}, H.t1, H.t2, by decide, ?_, .inl t1, .inr ⟨t2, t2v⟩⟩
  refine orient (p := x 1 - x 6) (q := x 2 - x 6) (inner_eq H.t1 (by decide) (by decide)) (inner_eq H.t2 (by decide) (by decide)) ?_
  obtain ⟨-, ⟨-, e4⟩, -, e6⟩ := H.tip
  have d : det3 (x 1 - x 6) (x 2 - x 6) (x 0 - x 6) = det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
    simp only [det3]; ring
  rw [H.nt1, H.nt2, e4, e6, d]
  linarith

private theorem side05 (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {u v : ℝ³} (g0 : 0 < ⟪g 0, u⟫) (f2 : ⟪f 2, u⟫ = 0) (f2v : ⟪f 2, v⟫ < 0) : Side x u v 0 5 := by
  refine ⟨g 0, f 2, {0, 4, 5}, {0, 1, 5}, H.g0, H.f2, by decide, ?_, .inl g0, .inr ⟨f2, f2v⟩⟩
  refine orient (p := x 0 - x 6) (q := x 1 - x 6) (inner_eq H.g0 (by decide) (by decide)) (inner_eq H.f2 (by decide) (by decide)) ?_
  have b := (less H.g0 (i := 0) (j := 1) (by decide) (by decide)).trans_eq H.ng0
  have d : det3 (x 0 - x 6) (x 1 - x 6) (x 5 - x 0) = q 2 2 * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
    rw [show x 5 - x 0 = (x 5 - x 6) - (x 0 - x 6) by abel, H.a2]
    simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [H.ng0, H.nf2, H.next.1.2.2, d]
  exact mul_pos (by linarith) (mul_pos H.pos.2.2.2.2 hD)

/-! ## The level line -/

/-- Five sides of a view next to `u`, and a level line at the corner `l 0`. -/
private theorem level (hx : Function.Injective x) (u v : ℝ³) (σ : ℝ) (a : ℕ) (a1 : 1 ≤ a) (a5 : a + 1 < 5) (l : Fin 5 → Fin 7) (hl : Function.Injective l) (hs : ∀ i, Side x u v (l i) (l (i + 1)))
    (ev : ∀ᶠ s : ℝ in 𝓝[>] 0, (∀ i : ℕ, 1 ≤ i → i ≤ a → σ * ⟪u + s • v, x (l (Nat.cast i : Fin 5)) - x (l 0)⟫ < 0) ∧
      (∀ i : ℕ, a < i → i < 5 → 0 < σ * ⟪u + s • v, x (l (Nat.cast i : Fin 5)) - x (l 0)⟫) ∧
      det3 (x (l (Nat.cast (a + 1) : Fin 5)) - x (l (Nat.cast a : Fin 5))) (x (l 1) - x (l 0)) (u + s • v) ≤ 0 ∧
      det3 (x (l (Nat.cast (a + 1) : Fin 5)) - x (l (Nat.cast a : Fin 5))) (x (l 4) - x (l 0)) (u + s • v) ≤ 0) :
    IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨s, hs', up, down, d1, d2⟩ := ((eventually_all.2 fun i => LargeCoordinates.side_near (hs i)).and ev).exists
  have val : ∀ i < 5, (Nat.cast i : Fin 5).val = i := fun i hi => by rw [Fin.val_natCast, Nat.mod_eq_of_lt hi]
  refine levelLineOfRimLocally _ (u + s • v) σ 5 a (fun i => x (l (Nat.cast i : Fin 5))) a1 a5 ?_ (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)) (fun i hi j hj e => ?_) (fun i _ y hy h1 h2 => ?_)
    (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) ?_ ?_
  · simp only [Fin.natCast_self, Nat.cast_zero]
  · have := congrArg Fin.val (hl (hx e))
    rwa [val i hi, val j hj] at this
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
    simp only [Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
    have e : ∀ p q r w : ℝ³, det3 (q - p) (r - p) w = det3 (q - p) (r - q) w := fun p q r w => by simp only [det3, PiLp.sub_apply]; ring
    rw [e]
    exact LargeCoordinates.turn_pos (hs' _) (fun e => h1 (by rw [e])) fun e => h2 (by rw [e])
  · simpa only [Nat.cast_zero] using up i h1 h2
  · simpa only [Nat.cast_zero] using down i h1 h2
  · simpa only [Nat.cast_zero, Nat.cast_one] using d1
  · have e4 : (Nat.cast (5 - 1) : Fin 5) = 4 := rfl
    simpa only [Nat.cast_zero, e4] using d2

private theorem near_neg {F : ℝ → ℝ} (c : Continuous F) (h : F 0 < 0) : ∀ᶠ s in 𝓝[>] (0 : ℝ), F s < 0 :=
  (c.continuousAt.eventually_lt_const h).filter_mono nhdsWithin_le_nhds

private theorem near_pos {F : ℝ → ℝ} (c : Continuous F) (h : 0 < F 0) : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < F s :=
  (c.continuousAt.eventually_const_lt h).filter_mono nhdsWithin_le_nhds

/-! ## The three heights, in the order `0`, `1`, `2` -/

private theorem three_first (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (B : ∀ i l, i ≠ l → q i l < 1) (G02 : ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0)
    (up : ⟪x 2 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ < ⟪x 3 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫)
    (L0 : ⟪x 0 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ < 0) (M0 : 0 < ⟪x 1 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫)
    (gE : ⟪g 2, (x 1 - x 6) - (x 0 - x 6)⟫ ≤ 0) (hE : ⟪h, (x 1 - x 6) - (x 0 - x 6)⟫ ≤ 0) :
    ⟪x 2 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ ≤ 0 ∧ ⟪x 5 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ ≤ 0 ∧ ⟪x 5 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ ≤ ⟪x 3 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ := by
  -- the values of the normals
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := H.tip
  obtain ⟨⟨e02, e10, e21⟩, ⟨d0, d1, d2⟩, ⟨c0, c1, c2⟩, -⟩ := H.next
  obtain ⟨⟨p00, p01, p02⟩, ⟨p10, p11, p12⟩, p20, p21, p22⟩ := H.pos
  have b01 := (less H.g0 (i := 0) (j := 1) (by decide) (by decide)).trans_eq H.ng0
  have b10 := (less H.g1 (i := 1) (j := 0) (by decide) (by decide)).trans_eq H.ng1
  have m0 : q 0 0 * ⟪g 2, x 0 - x 6⟫ + q 0 1 * ⟪g 2, x 1 - x 6⟫ + q 0 2 = 1 := by
    have e := (same H.g2 (i := 2) (j := 3) (by decide) (by decide)).trans H.ng2
    rwa [H.a0, TipPiercing.comb, H.ng2, mul_one] at e
  have η : 0 < ⟪h, x 3 - x 6⟫ := by have := less hh (i := 3) (j := 6) (by decide) (by decide); simpa using this
  have h5 : ⟪h, x 5 - x 6⟫ = ⟪h, x 3 - x 6⟫ := same hh (by decide) (by decide)
  have H0 := less hh (i := 3) (j := 0) (by decide) (by decide)
  have J0 := less hh (i := 3) (j := 2) (by decide) (by decide)
  have r0 : q 0 0 * ⟪h, x 0 - x 6⟫ + q 0 1 * ⟪h, x 1 - x 6⟫ + q 0 2 * ⟪h, x 2 - x 6⟫ = ⟪h, x 3 - x 6⟫ := by
    rw [← TipPiercing.comb, ← H.a0]
  have r2 : q 2 0 * ⟪h, x 0 - x 6⟫ + q 2 1 * ⟪h, x 1 - x 6⟫ + q 2 2 * ⟪h, x 2 - x 6⟫ = ⟪h, x 3 - x 6⟫ := by
    rw [← h5, H.a2, TipPiercing.comb]
  -- the piercing sum: `x 5` is beyond the other two edges
  have K : 1 < q 2 0 + q 2 1 := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, ∀ i, c i = q i i / (∑ l, q i l - 1) := ⟨_, fun _ => rfl⟩
    obtain ⟨cp, cs⟩ := piercing H (not_opens hN) hc
    have R := H.nums.height 2
    have s := cs 0 1 2 (by decide) (by decide) (by decide)
    have c21 : c 2 < 1 := by linarith [cp 0, cp 1]
    rw [hc, div_lt_one R, Fin.sum_univ_three] at c21
    linarith
  have φ : ⟪f 2, x 2 - x 6⟫ < 0 := by
    refine neg_of_mul_neg_right (a := q 2 2) ?_ p22.le
    linarith
  have h02 : q 0 2 < 1 := B 0 2 (by decide)
  -- the heights
  have X : ⟪x 3 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ = q 0 0 * ⟪x 0 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ + q 0 1 * ⟪x 1 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ +
      q 0 2 * ⟪x 2 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ := by rw [H.a0, comb']
  have Z : ⟪x 5 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ = q 2 0 * ⟪x 0 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ + q 2 1 * ⟪x 1 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ +
      q 2 2 * ⟪x 2 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ := by rw [H.a2, comb']
  have hx := H.injective
  have val : ∀ (w s : ℝ) (y : ℝ³), ⟪y, (-((x 1 - x 6) - (x 0 - x 6))) + s • (w • (x 0 - x 6) - (x 2 - x 6))⟫ =
      -⟪y, (x 1 - x 6) - (x 0 - x 6)⟫ + s * (w * ⟪y, x 0 - x 6⟫ - ⟪y, x 2 - x 6⟫) := fun w s y => by
    simp only [inner_add_right, inner_neg_right, real_inner_smul_right, inner_sub_right]
  -- the view from the back
  have back : ∃ z : ℝ, 0 ≤ z ∧
      Side x (-((x 1 - x 6) - (x 0 - x 6))) (z • (x 0 - x 6) - (x 2 - x 6)) 6 1 ∧ Side x (-((x 1 - x 6) - (x 0 - x 6))) (z • (x 0 - x 6) - (x 2 - x 6)) 1 5 ∧
      Side x (-((x 1 - x 6) - (x 0 - x 6))) (z • (x 0 - x 6) - (x 2 - x 6)) 5 3 ∧ Side x (-((x 1 - x 6) - (x 0 - x 6))) (z • (x 0 - x 6) - (x 2 - x 6)) 3 2 ∧
      Side x (-((x 1 - x 6) - (x 0 - x 6))) (z • (x 0 - x 6) - (x 2 - x 6)) 2 6 := by
    obtain ⟨z, z0, zh, zg⟩ : ∃ z : ℝ, 0 ≤ z ∧ (⟪h, (x 1 - x 6) - (x 0 - x 6)⟫ = 0 → ⟪h, x 2 - x 6⟫ < z * ⟪h, x 0 - x 6⟫) ∧
        (⟪g 2, (x 1 - x 6) - (x 0 - x 6)⟫ = 0 → 1 < z * ⟪g 2, x 0 - x 6⟫) := by
      have big : ∀ a b : ℝ, 0 < a → ∀ z : ℝ, |b| / a + 1 ≤ z → b < z * a := fun a b ha z hz => by
        have := mul_le_mul_of_nonneg_right hz ha.le
        rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at this
        linarith [le_abs_self b]
      refine ⟨max 0 (max (if 0 < ⟪h, x 0 - x 6⟫ then |⟪h, x 2 - x 6⟫| / ⟪h, x 0 - x 6⟫ + 1 else 0) (if 0 < ⟪g 2, x 0 - x 6⟫ then |(1 : ℝ)| / ⟪g 2, x 0 - x 6⟫ + 1 else 0)),
        le_max_left _ _, fun e => ?_, fun e => ?_⟩
      · rw [inner_sub_right, sub_eq_zero] at e
        have pos : 0 < ⟪h, x 0 - x 6⟫ := by
          rw [e] at r0
          refine pos_of_mul_pos_right (a := q 0 0 + q 0 1) ?_ (add_pos p00 p01).le
          nlinarith only [r0, mul_lt_mul_of_pos_left J0 p02, mul_pos η (sub_pos.2 h02)]
        exact big _ _ pos _ (by rw [ite_eq_left pos]; exact le_max_of_le_right (le_max_left _ _))
      · rw [inner_sub_right, sub_eq_zero] at e
        have pos : 0 < ⟪g 2, x 0 - x 6⟫ := by
          rw [e] at m0
          refine pos_of_mul_pos_right (a := q 0 0 + q 0 1) ?_ (add_pos p00 p01).le
          linarith
        exact big _ _ pos _ (by rw [ite_eq_left pos]; exact le_max_of_le_right (le_max_right _ _))
    refine ⟨z, z0, ?_⟩
    have g1 : ⟪g 1, -((x 1 - x 6) - (x 0 - x 6))⟫ < 0 := by rw [inner_neg_right, inner_sub_right, H.ng1]; linarith
    have f0 : ⟪f 0, -((x 1 - x 6) - (x 0 - x 6))⟫ < 0 := by rw [inner_neg_right, inner_sub_right, H.nf0]; linarith
    have t1 : 0 < ⟪t 1, -((x 1 - x 6) - (x 0 - x 6))⟫ := by rw [inner_neg_right, inner_sub_right, H.nt1, a3]; norm_num
    have t0 : ⟪t 0, -((x 1 - x 6) - (x 0 - x 6))⟫ < 0 := by rw [inner_neg_right, inner_sub_right, H.nt0, a1]; norm_num
    have t2 : ⟪t 2, -((x 1 - x 6) - (x 0 - x 6))⟫ = 0 := by rw [inner_neg_right, inner_sub_right, a5, a6]; simp
    have f2 : ⟪f 2, -((x 1 - x 6) - (x 0 - x 6))⟫ = 0 := by rw [inner_neg_right, inner_sub_right, H.nf2, e21]; simp
    have hu : 0 < ⟪h, -((x 1 - x 6) - (x 0 - x 6))⟫ ∨ ⟪h, -((x 1 - x 6) - (x 0 - x 6))⟫ = 0 ∧ 0 < ⟪h, z • (x 0 - x 6) - (x 2 - x 6)⟫ := by
      rw [inner_neg_right]
      refine (neg_nonneg.2 hE).lt_or_eq.imp id fun e => ⟨e.symm, ?_⟩
      rw [inner_sub_right, real_inner_smul_right, sub_pos]; exact zh (neg_eq_zero.1 e.symm)
    have gu : 0 < ⟪g 2, -((x 1 - x 6) - (x 0 - x 6))⟫ ∨ ⟪g 2, -((x 1 - x 6) - (x 0 - x 6))⟫ = 0 ∧ 0 < ⟪g 2, z • (x 0 - x 6) - (x 2 - x 6)⟫ := by
      rw [inner_neg_right]
      refine (neg_nonneg.2 gE).lt_or_eq.imp id fun e => ⟨e.symm, ?_⟩
      rw [inner_sub_right, real_inner_smul_right, H.ng2, sub_pos]; exact zg (neg_eq_zero.1 e.symm)
    obtain ⟨c53, c32, c26⟩ := common_sides H hD hh hu gu g1 f0 t1 t0
    obtain ⟨-, -, -, -, -, -, s61, -⟩ := H.sides hD (-((x 1 - x 6) - (x 0 - x 6))) (z • (x 0 - x 6) - (x 2 - x 6))
    obtain ⟨s15, -⟩ := H.top_sides hD hh (-((x 1 - x 6) - (x 0 - x 6))) (z • (x 0 - x 6) - (x 2 - x 6))
    refine ⟨s61 (.inr ⟨t2, ?_⟩) (.inl t0), s15 (.inr ⟨f2, ?_⟩) (.inl g1), c53, c32, c26⟩
    · rw [inner_sub_right, real_inner_smul_right, a5, H.nt2]; norm_num
    · rw [inner_sub_right, real_inner_smul_right, H.nf2]; linarith
  obtain ⟨z, z0, s61, s15, s53, s32, s26⟩ := back
  -- the view from the front
  have P : ⟪x 2 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ ≤ 0 := by
    by_contra D
    rw [not_le] at D
    obtain ⟨w, wK, wh, wg⟩ : ∃ w : ℝ, w < -⟪f 2, x 2 - x 6⟫ ∧ (⟪h, (x 1 - x 6) - (x 0 - x 6)⟫ = 0 → -⟪h, x 2 - x 6⟫ < w * ⟪h, x 0 - x 6⟫) ∧
        (⟪g 2, (x 1 - x 6) - (x 0 - x 6)⟫ = 0 → 0 < 1 + w * ⟪g 2, x 0 - x 6⟫) := by
      have gpos : ⟪g 2, (x 1 - x 6) - (x 0 - x 6)⟫ = 0 → 0 < ⟪g 2, x 0 - x 6⟫ := fun e => by
        rw [inner_sub_right, sub_eq_zero] at e
        rw [e] at m0
        refine pos_of_mul_pos_right (a := q 0 0 + q 0 1) ?_ (add_pos p00 p01).le
        linarith
      set K' := -⟪f 2, x 2 - x 6⟫ with hK
      have K0 : 0 < K' := neg_pos.2 φ
      by_cases e : ⟪h, (x 1 - x 6) - (x 0 - x 6)⟫ = 0
      swap
      · refine ⟨0, K0, fun k => absurd k e, fun _ => by norm_num⟩
      have e' := e
      rw [inner_sub_right, sub_eq_zero] at e'
      rw [e'] at r0 r2
      have pos : 0 < ⟪h, x 0 - x 6⟫ := by
        refine pos_of_mul_pos_right (a := q 0 0 + q 0 1) ?_ (add_pos p00 p01).le
        nlinarith only [r0, mul_lt_mul_of_pos_left J0 p02, mul_pos η (sub_pos.2 h02)]
      have key : 0 < ⟪h, x 2 - x 6⟫ + K' * ⟪h, x 0 - x 6⟫ := by
        refine pos_of_mul_pos_right (a := q 2 2) ?_ p22.le
        have : q 2 2 * K' = q 2 0 + q 2 1 - 1 := by rw [hK]; linarith
        have e2 : q 2 2 * (⟪h, x 2 - x 6⟫ + K' * ⟪h, x 0 - x 6⟫) = ⟪h, x 3 - x 6⟫ - ⟪h, x 0 - x 6⟫ := by
          linear_combination r2 + ⟪h, x 0 - x 6⟫ * this
        rw [e2]; exact sub_pos.2 H0
      obtain ⟨ε, ε0, εK, εk⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ K' ∧ ε * ⟪h, x 0 - x 6⟫ < ⟪h, x 2 - x 6⟫ + K' * ⟪h, x 0 - x 6⟫ := by
        refine ⟨min K' ((⟪h, x 2 - x 6⟫ + K' * ⟪h, x 0 - x 6⟫) / (2 * ⟪h, x 0 - x 6⟫)), lt_min K0 (div_pos key (by linarith)), min_le_left _ _, ?_⟩
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) pos.le) ?_
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith only [mul_pos key pos]
      refine ⟨K' - ε, by linarith, fun _ => by linarith, fun k => ?_⟩
      have := mul_nonneg (sub_nonneg.2 εK) (gpos k).le
      linarith
    have V : ∀ y : ℝ³, ⟪y, (x 2 - x 6) + w • (x 0 - x 6)⟫ = ⟪y, x 2 - x 6⟫ + w * ⟪y, x 0 - x 6⟫ := fun y => by
      rw [inner_add_right, real_inner_smul_right]
    have g1 : ⟪g 1, -((x 1 - x 6) - (x 0 - x 6))⟫ < 0 := by rw [inner_neg_right, inner_sub_right, H.ng1]; linarith
    have f0 : ⟪f 0, -((x 1 - x 6) - (x 0 - x 6))⟫ < 0 := by rw [inner_neg_right, inner_sub_right, H.nf0]; linarith
    have t1 : 0 < ⟪t 1, -((x 1 - x 6) - (x 0 - x 6))⟫ := by rw [inner_neg_right, inner_sub_right, H.nt1, a3]; norm_num
    have t0 : ⟪t 0, -((x 1 - x 6) - (x 0 - x 6))⟫ < 0 := by rw [inner_neg_right, inner_sub_right, H.nt0, a1]; norm_num
    have t2 : ⟪t 2, -((x 1 - x 6) - (x 0 - x 6))⟫ = 0 := by rw [inner_neg_right, inner_sub_right, a5, a6]; simp
    have f2 : ⟪f 2, -((x 1 - x 6) - (x 0 - x 6))⟫ = 0 := by rw [inner_neg_right, inner_sub_right, H.nf2, e21]; simp
    have g0 : 0 < ⟪g 0, -((x 1 - x 6) - (x 0 - x 6))⟫ := by rw [inner_neg_right, inner_sub_right, H.ng0]; linarith
    have hu : 0 < ⟪h, -((x 1 - x 6) - (x 0 - x 6))⟫ ∨ ⟪h, -((x 1 - x 6) - (x 0 - x 6))⟫ = 0 ∧ 0 < ⟪h, (x 2 - x 6) + w • (x 0 - x 6)⟫ := by
      rw [inner_neg_right]
      refine (neg_nonneg.2 hE).lt_or_eq.imp id fun e => ⟨e.symm, ?_⟩
      rw [V]; linarith [wh (neg_eq_zero.1 e.symm)]
    have gu : 0 < ⟪g 2, -((x 1 - x 6) - (x 0 - x 6))⟫ ∨ ⟪g 2, -((x 1 - x 6) - (x 0 - x 6))⟫ = 0 ∧ 0 < ⟪g 2, (x 2 - x 6) + w • (x 0 - x 6)⟫ := by
      rw [inner_neg_right]
      refine (neg_nonneg.2 gE).lt_or_eq.imp id fun e => ⟨e.symm, ?_⟩
      rw [V, H.ng2]; exact wg (neg_eq_zero.1 e.symm)
    obtain ⟨c53, c32, c26⟩ := common_sides H hD hh hu gu g1 f0 t1 t0
    have c60 : Side x (-((x 1 - x 6) - (x 0 - x 6))) ((x 2 - x 6) + w • (x 0 - x 6)) 6 0 :=
      side60 H hD t1 t2 (by rw [V, H.nt2, a5]; norm_num)
    have c05 : Side x (-((x 1 - x 6) - (x 0 - x 6))) ((x 2 - x 6) + w • (x 0 - x 6)) 0 5 :=
      side05 H hD g0 f2 (by rw [V, H.nf2]; linarith)
    have Zp : 0 < ⟪x 5 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ - ⟪x 0 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ := by
      have k : ⟪x 5 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ - ⟪x 0 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ = (1 - q 2 0) * -⟪x 0 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ +
          q 2 1 * ⟪x 1 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ + q 2 2 * ⟪x 2 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ := by rw [Z]; ring
      rw [k]
      exact add_pos (add_pos (mul_pos (sub_pos.2 (B 2 0 (by decide))) (neg_pos.2 L0)) (mul_pos p21 M0)) (mul_pos p22 D)
    refine hN (rim5' hx (neg_ne_zero.2 fun k => by rw [k, inner_zero_right] at M0; exact lt_irrefl _ M0) 5 3 2 6 0 (by decide) c53 c32 c26 c60 c05 ?_ ?_ ?_)
    · simp only [inner_neg_right]; linarith
    · simp only [inner_neg_right]; linarith
    · simp only [sub_self, inner_zero_left, inner_neg_right]; linarith
  -- the view from the back, if `x 3` is not above the tip
  have low : ⟪x 3 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ ≤ 0 → ⟪x 3 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ < ⟪x 5 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ → False := by
    intro Xn XZ
    refine hN (rim5' hx (neg_ne_zero.2 fun k => by rw [k, inner_zero_right] at M0; exact lt_irrefl _ M0) 1 5 3 2 6 (by decide) s15 s53 s32 s26 s61 ?_ ?_ ?_)
    · simp only [sub_self, inner_zero_left, inner_neg_right]; linarith
    · simp only [inner_neg_right]; linarith
    · simp only [inner_neg_right]; linarith
  have Zn : ⟪x 5 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ ≤ 0 := by
    by_contra Zp
    rw [not_le] at Zp
    have cyc : ∀ l : Fin 5 → Fin 7, l = ![6, 1, 5, 3, 2] →
        ∀ i, Side x (-((x 1 - x 6) - (x 0 - x 6))) (z • (x 0 - x 6) - (x 2 - x 6)) (l i) (l (i + 1)) := fun l hl i => by
      subst hl; fin_cases i
      exacts [s61, s15, s53, s32, s26]
    have det : ∀ a b c s : ℝ, det3 (a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6)) (x 1 - x 6) (-((x 1 - x 6) - (x 0 - x 6)) + s • (z • (x 0 - x 6) - (x 2 - x 6))) =
        -(a * s + c * (1 + s * z)) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := fun a b c s => by
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    have det' : ∀ a b c s : ℝ, det3 (a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6)) (x 2 - x 6) (-((x 1 - x 6) - (x 0 - x 6)) + s • (z • (x 0 - x 6) - (x 2 - x 6))) =
        (a + b * (1 + s * z)) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := fun a b c s => by
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    have det'' : ∀ a b c s : ℝ, det3 (x 1 - x 6) (a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6)) (-((x 1 - x 6) - (x 0 - x 6)) + s • (z • (x 0 - x 6) - (x 2 - x 6))) =
        (a * s + c * (1 + s * z)) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := fun a b c s => by
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    rcases P.lt_or_eq with D | D
    swap
    · -- the level line at `x 2`, crossing the side from the tip to `x 1`
      refine hN (level hx _ _ (-1) 1 le_rfl (by omega) ![2, 6, 1, 5, 3] (by decide) (fun i => by
        fin_cases i
        exacts [s26, s61, s15, s53, s32]) ?_)
      have height : ∀ (s : ℝ) (y : ℝ³), ⟪-((x 1 - x 6) - (x 0 - x 6)) + s • (z • (x 0 - x 6) - (x 2 - x 6)), y - x 2⟫ =
          -⟪y - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ + s * (z * ⟪y - x 6, x 0 - x 6⟫ - ⟪y - x 6, x 2 - x 6⟫ - z * ⟪x 2 - x 6, x 0 - x 6⟫ + ⟪x 2 - x 6, x 2 - x 6⟫) := fun s y => by
        rw [show y - x 2 = (y - x 6) - (x 2 - x 6) by abel, real_inner_comm, val, inner_sub_left (y - x 6) (x 2 - x 6), inner_sub_left (y - x 6) (x 2 - x 6), inner_sub_left (y - x 6) (x 2 - x 6), D]
        ring
      have low : ∀ y : ℝ³, 0 < ⟪y - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ →
        ∀ᶠ s in 𝓝[>] (0 : ℝ), -1 * ⟪-((x 1 - x 6) - (x 0 - x 6)) + s • (z • (x 0 - x 6) - (x 2 - x 6)), y - x 2⟫ > 0 := fun y hy => by
        refine near_pos (by simp only [height]; fun_prop) ?_
        rw [height]; linarith
      have neg : ∀ y : ℝ³, ⟪y - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ < 0 →
        ∀ᶠ s in 𝓝[>] (0 : ℝ), -1 * ⟪-((x 1 - x 6) - (x 0 - x 6)) + s • (z • (x 0 - x 6) - (x 2 - x 6)), y - x 2⟫ < 0 := fun y hy => by
        refine near_neg (by simp only [height]; fun_prop) ?_
        rw [height]; linarith
      have e6 : ∀ᶠ s in 𝓝[>] (0 : ℝ), -1 * ⟪-((x 1 - x 6) - (x 0 - x 6)) + s • (z • (x 0 - x 6) - (x 2 - x 6)), x 6 - x 2⟫ < 0 := by
        have R : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
        refine eventually_mem_nhdsWithin.mono fun s (s0 : 0 < s) => ?_
        rw [height, sub_self, inner_zero_left, inner_zero_left, inner_zero_left, neg_zero, zero_add, mul_zero, sub_zero, zero_sub]
        have : 0 < s * (-(z * ⟪x 2 - x 6, x 0 - x 6⟫) + ⟪x 2 - x 6, x 2 - x 6⟫) := by
          refine mul_pos s0 (add_pos_of_nonneg_of_pos (neg_nonneg.2 ?_) R)
          exact mul_nonpos_of_nonneg_of_nonpos z0 (by rwa [real_inner_comm])
        linarith
      have d1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), det3 (x 1 - x 6) (x 6 - x 2) (-((x 1 - x 6) - (x 0 - x 6)) + s • (z • (x 0 - x 6) - (x 2 - x 6))) ≤ 0 := by
        refine eventually_mem_nhdsWithin.mono fun s (s0 : 0 < s) => ?_
        rw [show x 6 - x 2 = (0 : ℝ) • (x 0 - x 6) + (0 : ℝ) • (x 1 - x 6) + (-1 : ℝ) • (x 2 - x 6) by module, det'']
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [mul_nonneg s0.le z0]) hD.le
      have d2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), det3 (x 1 - x 6) (x 3 - x 2) (-((x 1 - x 6) - (x 0 - x 6)) + s • (z • (x 0 - x 6) - (x 2 - x 6))) ≤ 0 := by
        have e : x 3 - x 2 = q 0 0 • (x 0 - x 6) + q 0 1 • (x 1 - x 6) + (q 0 2 - 1) • (x 2 - x 6) := by
          rw [show x 3 - x 2 = (x 3 - x 6) - (x 2 - x 6) by abel, H.a0]; module
        have : ∀ᶠ s in 𝓝[>] (0 : ℝ), q 0 0 * s + (q 0 2 - 1) * (1 + s * z) < 0 := near_neg (by fun_prop) (by simpa using h02)
        refine this.mono fun s hs => ?_
        rw [e, det'']
        exact mul_nonpos_of_nonpos_of_nonneg hs.le hD.le
      have X0 : 0 < ⟪x 3 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ := D ▸ up
      filter_upwards [e6, low (x 1) M0, low (x 5) Zp, low (x 3) X0, d1, d2] with s k1 k2 k3 k4 k5 k6
      refine ⟨fun i i1 i2 => ?_, fun i i1 i5 => ?_, k5, k6⟩
      · obtain rfl : i = 1 := by omega
        exact k1
      · interval_cases i
        exacts [k2, k3, k4]
    by_cases Xn : ⟪x 3 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ ≤ 0
    · exact low Xn (lt_of_le_of_lt Xn Zp)
    rw [not_le] at Xn
    -- the level line at the tip, crossing the side from `x 3` to `x 2`
    refine hN (level hx _ _ 1 3 (by omega) (by omega) ![6, 1, 5, 3, 2] (by decide) (cyc _ rfl) ?_)
    have height : ∀ (s : ℝ) (y : ℝ³), ⟪-((x 1 - x 6) - (x 0 - x 6)) + s • (z • (x 0 - x 6) - (x 2 - x 6)), y⟫ =
        -⟪y, (x 1 - x 6) - (x 0 - x 6)⟫ + s * (z * ⟪y, x 0 - x 6⟫ - ⟪y, x 2 - x 6⟫) := fun s y => by
      rw [real_inner_comm, val]
    have neg : ∀ y : ℝ³, 0 < ⟪y, (x 1 - x 6) - (x 0 - x 6)⟫ → ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 * ⟪-((x 1 - x 6) - (x 0 - x 6)) + s • (z • (x 0 - x 6) - (x 2 - x 6)), y⟫ < 0 := fun y hy => by
      refine near_neg (by simp only [height]; fun_prop) ?_
      rw [height]; linarith
    have pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < 1 * ⟪-((x 1 - x 6) - (x 0 - x 6)) + s • (z • (x 0 - x 6) - (x 2 - x 6)), x 2 - x 6⟫ := by
      refine near_pos (by simp only [height]; fun_prop) ?_
      rw [height]; linarith
    have d1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), det3 (x 2 - x 3) (x 1 - x 6) (-((x 1 - x 6) - (x 0 - x 6)) + s • (z • (x 0 - x 6) - (x 2 - x 6))) ≤ 0 := by
      have e : x 2 - x 3 = (-q 0 0) • (x 0 - x 6) + (-q 0 1) • (x 1 - x 6) + (1 - q 0 2) • (x 2 - x 6) := by
        rw [show x 2 - x 3 = (x 2 - x 6) - (x 3 - x 6) by abel, H.a0]; module
      have : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < -q 0 0 * s + (1 - q 0 2) * (1 + s * z) := near_pos (by fun_prop) (by simpa using h02)
      refine this.mono fun s hs => ?_
      rw [e, det]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hs.le) hD.le
    have d2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), det3 (x 2 - x 3) (x 2 - x 6) (-((x 1 - x 6) - (x 0 - x 6)) + s • (z • (x 0 - x 6) - (x 2 - x 6))) ≤ 0 := by
      refine eventually_mem_nhdsWithin.mono fun s (s0 : 0 < s) => ?_
      have e : x 2 - x 3 = (-q 0 0) • (x 0 - x 6) + (-q 0 1) • (x 1 - x 6) + (1 - q 0 2) • (x 2 - x 6) := by
        rw [show x 2 - x 3 = (x 2 - x 6) - (x 3 - x 6) by abel, H.a0]; module
      rw [e, det']
      refine mul_nonpos_of_nonpos_of_nonneg ?_ hD.le
      nlinarith only [p00, mul_nonneg p01.le (mul_nonneg s0.le z0), p01]
    filter_upwards [neg (x 1 - x 6) M0, neg (x 5 - x 6) Zp, neg (x 3 - x 6) Xn, pos, d1, d2] with s k1 k2 k3 k4 k5 k6
    refine ⟨fun i i1 i3 => ?_, fun i i3 i5 => ?_, k5, k6⟩
    · interval_cases i
      exacts [k1, k2, k3]
    · obtain rfl : i = 4 := by omega
      exact k4
  refine ⟨P, Zn, ?_⟩
  by_contra XZ
  rw [not_le] at XZ
  exact low (XZ.le.trans Zn) XZ

/-- The same, with either orientation. -/
private theorem three_any (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (B : ∀ i l, i ≠ l → q i l < 1) (G02 : ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0)
    (up : ⟪x 2 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ < ⟪x 3 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫)
    (L0 : ⟪x 0 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ < 0) (M0 : 0 < ⟪x 1 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫)
    (gE : ⟪g 2, (x 1 - x 6) - (x 0 - x 6)⟫ ≤ 0) (hE : ⟪h, (x 1 - x 6) - (x 0 - x 6)⟫ ≤ 0) :
    ⟪x 2 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ ≤ 0 ∧ ⟪x 5 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ ≤ 0 ∧ ⟪x 5 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ ≤ ⟪x 3 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  swap
  · exact three_first H hD hh hN B G02 up L0 M0 gE hE
  have e : ∀ i : Fin 7, -x i - -x 6 = -(x i - x 6) := TipPiercing.neg_sub'
  have e' : ∀ a b : ℝ³, -a - -b = -(a - b) := fun a b => by abel
  have := three_first H.neg (by simp only [e, det_neg]; linarith) (neg_normal hh) (fun k => hN (of_neg k)) B (by simpa only [e, inner_neg_neg] using G02)
    (by simpa only [e, e', inner_neg_neg] using up) (by simpa only [e, e', inner_neg_neg] using L0) (by simpa only [e, e', inner_neg_neg] using M0)
    (by simpa only [e, e', inner_neg_neg] using gE) (by simpa only [e, e', inner_neg_neg] using hE)
  simpa only [e, e', inner_neg_neg] using this

theorem three_heights_along : ThreeHeightsAlongBaseEdgeBelowOne := by
  intro x q ten hq B hN i j k hij hjk hik E rfl m h hm hh gE hE
  obtain ⟨m0, t, f, g, H, hgk⟩ := exists_solid_with (nine_of_ten ten) hq k hm
  have heights := heights_along x q ten hq B hN
  have up := (heights i j k hij hjk hik _ rfl).2
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ³, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have e2 : ∀ l m, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = (![x 0, x 1, x 2] l - x 6) - (![x 0, x 1, x 2] m - x 6) := fun l m => (sub_sub_sub_cancel_right _ _ _).symm
  have G : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0 := fun i j k a b c =>
    no_acute_perm a b c H hh hN B
  have L : ∀ l, 0 < ⟪![x 0, x 1, x 2] l - x 6, ![x 0, x 1, x 2] l - x 6⟫ := fun l =>
    real_inner_self_pos.2 (sub_ne_zero.2 (by fin_cases l <;> exact H.injective.ne (by decide)))
  have M0 : 0 < ⟪![x 0, x 1, x 2] j - x 6, (![x 0, x 1, x 2] j - x 6) - (![x 0, x 1, x 2] i - x 6)⟫ := by
    rw [inner_sub_right, real_inner_comm (![x 0, x 1, x 2] i - x 6)]; linarith [G i j k hij hjk hik, L j]
  have L0 : ⟪![x 0, x 1, x 2] i - x 6, (![x 0, x 1, x 2] j - x 6) - (![x 0, x 1, x 2] i - x 6)⟫ < 0 := by
    rw [inner_sub_right]; linarith [G i j k hij hjk hik, L i]
  have gE' : ⟪g k, (![x 0, x 1, x 2] j - x 6) - (![x 0, x 1, x 2] i - x 6)⟫ ≤ 0 := by
    rw [← e2, hgk, real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 m0).le gE
  rw [e2] at gE hE up ⊢
  have p0 : perm x i j k 0 = ![x 0, x 1, x 2] i := rfl
  have p1 : perm x i j k 1 = ![x 0, x 1, x 2] j := rfl
  have p2 : perm x i j k 2 = ![x 0, x 1, x 2] k := rfl
  have p3 : perm x i j k 3 = ![x 3, x 4, x 5] i := rfl
  have p5 : perm x i j k 5 = ![x 3, x 4, x 5] k := rfl
  have p6 : perm x i j k 6 = x 6 := rfl
  have p7 : (g ∘ ![i, j, k]) 2 = g k := rfl
  have K := three_any (H.perm hij hjk hik) (top_perm hh i j k hij hjk hik) (not_perm hij hjk hik hN) (below_perm hij hjk hik B)
  simp only [p0, p1, p2, p3, p5, p6, p7] at K
  exact K (G i k j hik hjk.symm hij) up L0 M0 gE' hE

end MinimalityExtra.BaseEdgeHeights
