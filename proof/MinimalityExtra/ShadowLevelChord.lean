module

public import MinimalityExtra.Hinge
public import MinimalityExtra.TricappedViews

/-!
# A shadow with a level chord

Two corners `a` and `b` of the shadow have the same height. The corners on one side of `ab` are not lower, those on the other side are not higher, and the feet on the
line `ab` are in order along both chains. Then the turn about `ab` opens the solid. The number of points and of corners is arbitrary.

The proof looks at one corner at a time, and treats both chains together: Let `d` be the direction from `a` to `b`. The sign of `⟪d, q⟫` for the side `q` from a corner to
the next one says in which chain the corner is. `det3 v p q` is a signed area on the screen, seen along `v`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality.TricappedViews (inner3 eventually_pos)

namespace MinimalityExtra.ShadowLevelChord

/-! ### Vectors on the screen -/

theorem inner_cross (a p q : ℝ³) : ⟪a, cross p q⟫ = det3 a p q := by
  simp [inner3, cross, det3]; ring

/-- Cramer's rule on the screen. -/
theorem cramer (v p q w m : ℝ³) (hm : ⟪m, v⟫ = 0) : det3 v p q * ⟪m, w⟫ = det3 v w q * ⟪m, p⟫ + det3 v p w * ⟪m, q⟫ := by
  have e : det3 v p q * ⟪m, w⟫ = det3 v w q * ⟪m, p⟫ + det3 v p w * ⟪m, q⟫ + det3 w p q * ⟪m, v⟫ := by simp only [det3, inner3]; ring
  rw [e, hm]; ring

theorem zero_of {v p q m : ℝ³} (hm : ⟪m, v⟫ = 0) (h : det3 v p q ≠ 0) (hp : ⟪m, p⟫ = 0) (hq : ⟪m, q⟫ = 0) : m = 0 := by
  have := cramer v p q m m hm
  rw [hp, hq, mul_zero, mul_zero, add_zero] at this
  exact inner_self_eq_zero (𝕜 := ℝ).1 ((mul_eq_zero.1 this).resolve_left h)

/-- The two sides at a corner `p`-`0`-`q`, and a point `w` inside the angle: `w` is not the farthest point in any direction. -/
theorem inside {v p q w m : ℝ³} (hm : ⟪m, v⟫ = 0) (m0 : m ≠ 0) {s : ℝ} (hG : s * det3 v p q < 0) (h1 : s * det3 v w q < 0) (h2 : s * det3 v p w < 0)
    (hp : ⟪m, p⟫ ≤ 0) (hq : ⟪m, q⟫ ≤ 0) : ⟪m, w⟫ < 0 := by
  have e : s * det3 v p q * ⟪m, w⟫ = s * det3 v w q * ⟪m, p⟫ + s * det3 v p w * ⟪m, q⟫ := by linear_combination s * cramer v p q w m hm
  by_contra hc; push Not at hc
  have a := mul_nonneg_of_nonpos_of_nonpos h1.le hp
  have b := mul_nonneg_of_nonpos_of_nonpos h2.le hq
  have t := mul_nonpos_of_nonpos_of_nonneg hG.le hc
  exact m0 (zero_of hm (right_ne_zero_of_mul hG.ne) ((mul_eq_zero.1 (by linarith : s * det3 v w q * ⟪m, p⟫ = 0)).resolve_left h1.ne)
    ((mul_eq_zero.1 (by linarith : s * det3 v p w * ⟪m, q⟫ = 0)).resolve_left h2.ne))

/-- The two sides at a corner, whose feet on the direction `d` are on different sides of the corner. If the corner is the farthest point in the direction `m`,
then the sign of `⟪d, q⟫` says to which side of `d` the direction `m` points. -/
theorem outer {v p q d m : ℝ³} (hd : ⟪d, v⟫ = 0) (hm : ⟪m, v⟫ = 0) (m0 : m ≠ 0) {s : ℝ} (hG : s * det3 v p q < 0) (hpq : ⟪d, p⟫ * ⟪d, q⟫ < 0)
    (hp : ⟪m, p⟫ ≤ 0) (hq : ⟪m, q⟫ ≤ 0) : 0 < s * det3 d v m * ⟪d, q⟫ := by
  have G0 := right_ne_zero_of_mul hG.ne
  have q0 := right_ne_zero_of_mul hpq.ne
  have vv : 0 < ⟪v, v⟫ := real_inner_self_pos.2 fun h => G0 (by simp [h, det3])
  have e : det3 d v m * det3 v p q = ⟪v, v⟫ * (⟪d, q⟫ * ⟪m, p⟫ - ⟪d, p⟫ * ⟪m, q⟫) := by
    have : det3 d v m * det3 v p q = ⟪v, v⟫ * (⟪d, q⟫ * ⟪m, p⟫ - ⟪d, p⟫ * ⟪m, q⟫)
        + ⟪d, v⟫ * (⟪m, q⟫ * ⟪v, p⟫ - ⟪m, p⟫ * ⟪v, q⟫) + ⟪m, v⟫ * (⟪d, p⟫ * ⟪v, q⟫ - ⟪d, q⟫ * ⟪v, p⟫) := by simp only [det3, inner3]; ring
    rw [this, hd, hm]; ring
  have a := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg ⟪d, q⟫) hp
  have b := mul_nonneg_of_nonpos_of_nonpos hpq.le hq
  have neg : ⟪d, q⟫ * ⟪d, q⟫ * ⟪m, p⟫ - ⟪d, p⟫ * ⟪d, q⟫ * ⟪m, q⟫ < 0 := lt_of_le_of_ne (by linarith) fun h => m0 (zero_of hm G0
    ((mul_eq_zero.1 (by linarith : ⟪d, q⟫ * ⟪d, q⟫ * ⟪m, p⟫ = 0)).resolve_left (mul_ne_zero q0 q0))
    ((mul_eq_zero.1 (by linarith : ⟪d, p⟫ * ⟪d, q⟫ * ⟪m, q⟫ = 0)).resolve_left hpq.ne))
  refine (mul_pos_iff_of_pos_left (mul_self_pos.2 G0)).1 (lt_of_lt_of_eq (mul_pos_of_neg_of_neg hG (mul_neg_of_pos_of_neg vv neg)) ?_)
  linear_combination (-(s * det3 v p q * ⟪d, q⟫)) * e

theorem turn {d v m : ℝ³} (y : ℝ³) (hd : ⟪d, v⟫ = 0) (hm : ⟪m, v⟫ = 0) : ⟪v, v⟫ * det3 m d y = ⟪v, y⟫ * det3 d v m := by
  have e : ⟪v, v⟫ * det3 m d y - ⟪v, y⟫ * det3 d v m = ⟪m, v⟫ * det3 d y v - ⟪d, v⟫ * det3 m y v := by simp only [det3, inner3]; ring
  rw [hd, hm] at e; linarith

/-! ### The outline -/

variable {n k : ℕ}

theorem succ_succ_ne (i : Fin (k + 3)) : i + 1 + 1 ≠ i ∧ i + 1 + 1 ≠ i + 1 ∧ i ≠ i + 1 := by
  have h2 : (1 + 1 : Fin (k + 3)) ≠ 0 := fun h => by
    have h' := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h'; omega
  exact ⟨fun h => h2 (by rwa [add_assoc, add_eq_left] at h), by simp, by simp⟩

/-- The polygon has an orientation: All points are on the same side of all sides of the closed path. -/
theorem orientation {x : Fin n → ℝ³} {u d : ℝ³} {r : Fin (k + 3) → Fin n} (hr : Function.Injective r) (h : HasOutline x u r) (du : ⟪d, u⟫ = 0)
    (hX : ∀ i, ⟪d, x (r (i + 1)) - x (r i)⟫ ≠ 0) :
    ∃ s : ℝ, ∀ i j, j ≠ r i → j ≠ r (i + 1) → 0 < s * det3 u (x (r (i + 1)) - x (r i)) (x j - x (r i)) := by
  have side : ∀ i, ∃ s : ℝ, ∀ j, j ≠ r i → j ≠ r (i + 1) → 0 < s * det3 u (x (r (i + 1)) - x (r i)) (x j - x (r i)) := fun i => by
    obtain ⟨m, mu, me, hm⟩ := h.2 i
    set e := x (r (i + 1)) - x (r i)
    have key : ∀ y : ℝ³, det3 u e m * ⟪m, y⟫ = det3 u e y * ⟪m, m⟫ := fun y => by
      have := cramer u e m y m mu
      rwa [me, mul_zero, zero_add] at this
    refine ⟨-det3 u e m, fun j h1 h2 => ?_⟩
    have a := hm j h1 h2
    have K0 : det3 u e m ≠ 0 := fun h0 => by
      have k := key (cross d u)
      have : det3 u e (cross d u) = ⟪d, u⟫ * ⟪e, u⟫ - ⟪u, u⟫ * ⟪d, e⟫ := by simp only [inner3]; simp [cross, det3]; ring
      rw [h0, zero_mul, this, du, zero_mul, zero_sub] at k
      rw [inner_self_eq_zero (𝕜 := ℝ).1 ((mul_eq_zero.1 k.symm).resolve_left (neg_ne_zero.2 (mul_ne_zero (real_inner_self_pos.2 h.1).ne' (hX i)))),
        inner_zero_left] at a
      exact lt_irrefl _ a
    by_contra hc
    have b := mul_nonneg (by linarith : 0 ≤ det3 u e m * det3 u e (x j - x (r i))) (real_inner_self_nonneg (x := m))
    rw [mul_assoc, ← key, ← mul_assoc] at b
    exact b.not_gt (mul_neg_of_pos_of_neg (mul_self_pos.2 K0) a)
  obtain ⟨s, h0⟩ := side 0
  refine ⟨s, fun i => ?_⟩
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    rw [← Fin.coeSucc_eq_succ]
    set a := i.castSucc
    obtain ⟨t, h1⟩ := side (a + 1)
    obtain ⟨n1, n2, n3⟩ := succ_succ_ne a
    have p1 := ih (r (a + 1 + 1)) (hr.ne n1) (hr.ne n2)
    have p2 := h1 (r a) (hr.ne n3) (hr.ne n1.symm)
    have e : det3 u (x (r (a + 1 + 1)) - x (r (a + 1))) (x (r a) - x (r (a + 1))) = det3 u (x (r (a + 1)) - x (r a)) (x (r (a + 1 + 1)) - x (r a)) := by
      simp only [det3, PiLp.sub_apply]; ring
    rw [e] at p2
    -- `s` and `t` have the same sign
    refine fun j j1 j2 => (mul_pos_iff_of_pos_left (mul_pos p2 p2)).1 (lt_of_lt_of_eq (mul_pos (mul_pos p1 p2) (h1 j j1 j2)) ?_)
    ring

/-- The theorem, with one condition for the heights in both chains. -/
theorem opens {x : Fin n → ℝ³} {u : ℝ³} {r : Fin (k + 3) → Fin n} {c : Fin (k + 3)} (hr : Function.Injective r) (h : HasOutline x u r)
    (hl : ⟪u, x (r c) - x (r 0)⟫ = 0) (h1 : ∀ i, i < c → 0 < ⟪x (r c) - x (r 0), x (r (i + 1)) - x (r i)⟫)
    (h2 : ∀ i, c ≤ i → ⟪x (r c) - x (r 0), x (r (i + 1)) - x (r i)⟫ < 0)
    (hh : ∀ i, 0 ≤ ⟪u, x (r i) - x (r 0)⟫ * ⟪x (r c) - x (r 0), x (r (i + 1)) - x (r i)⟫) : IsLocallyRupert (univ.image x) := by
  have c0 : c ≠ 0 := fun e => by have := h2 0 e.le; simp [e] at this
  set d := x (r c) - x (r 0) with hd
  have du : ⟪d, u⟫ = 0 := by rw [real_inner_comm]; exact hl
  -- the feet
  set F : Fin (k + 3) → ℝ := fun i => ⟪d, x (r i)⟫ with hF
  have dF : ∀ i j, ⟪d, x (r i) - x (r j)⟫ = F i - F j := fun i j => inner_sub_right _ _ _
  have up : ∀ i, i < c → F i < F (i + 1) := fun i hi => by have := h1 i hi; rw [dF] at this; linarith
  have down : ∀ i, c ≤ i → F (i + 1) < F i := fun i hi => by have := h2 i hi; rw [dF] at this; linarith
  have before : ∀ i, i ≠ 0 → (i ≤ c → F (i - 1) < F i) ∧ (c < i → F i < F (i - 1)) := fun i i0 => by
    have a : ((i - 1 : Fin (k + 3)) : ℕ) = (i : ℕ) - 1 := Fin.val_sub_one_of_ne_zero i0
    have b : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun e => i0 (Fin.ext e)
    have u := up (i - 1)
    have d := down (i - 1)
    rw [sub_add_cancel] at u d
    exact ⟨fun hi => u (by rw [Fin.le_def] at hi; rw [Fin.lt_def]; omega), fun hi => d (by rw [Fin.lt_def] at hi; rw [Fin.le_def]; omega)⟩
  have low : ∀ i, i ≠ 0 → F 0 < F i := by
    have a : ∀ i, i ≠ 0 → ∃ l, F l < F i := fun i i0 => (le_or_gt i c).elim (fun h => ⟨_, (before i i0).1 h⟩) fun h => ⟨_, down i h.le⟩
    obtain ⟨j, hj⟩ := Finite.exists_min F
    obtain rfl : j = 0 := by by_contra e; obtain ⟨l, hl⟩ := a j e; exact (hj l).not_gt hl
    exact fun i i0 => (a i i0).elim fun l hl => (hj l).trans_lt hl
  have high : ∀ i, i ≠ c → F i < F c := by
    have a : ∀ i, i ≠ c → ∃ l, F i < F l := fun i ic => (lt_or_gt_of_ne ic).elim (fun h => ⟨_, up i h⟩) fun h =>
      ⟨_, (before i ((Fin.zero_le c).trans_lt h).ne').2 h⟩
    obtain ⟨j, hj⟩ := Finite.exists_max F
    have e : j = c := by by_contra e; obtain ⟨l, hl⟩ := a j e; exact (hj l).not_gt hl
    exact fun i ic => (a i ic).elim fun l hl => e ▸ hl.trans_le (hj l)
  have bend : ∀ i, i ≠ 0 → i ≠ c → ⟪d, x (r (i - 1)) - x (r i)⟫ * ⟪d, x (r (i + 1)) - x (r i)⟫ < 0 := fun i i0 ic => by
    rw [dF, dF]
    rcases lt_or_gt_of_ne ic with ic | ic
    · exact mul_neg_of_neg_of_pos (sub_neg.2 ((before i i0).1 ic.le)) (sub_pos.2 (up i ic))
    · exact mul_neg_of_pos_of_neg (sub_pos.2 ((before i i0).2 ic)) (sub_neg.2 (down i ic.le))
  obtain ⟨s, hT⟩ := orientation hr h du fun i => (lt_or_ge i c).elim (fun hi => (h1 i hi).ne') fun hi => (h2 i hi).ne
  have dd : 0 < ⟪d, d⟫ := by have := high 0 c0.symm; rw [hd, inner_sub_right, ← hd]; exact sub_pos.2 this
  -- the two chains are on different sides of the chord
  have sides : ∀ i, i ≠ 0 → i ≠ c → s * det3 u d (x (r i) - x (r 0)) * ⟪d, x (r (i + 1)) - x (r i)⟫ < 0 := fun i i0 ic => by
    set q := x (r (i + 1)) - x (r i) with hq
    have pos : ∀ j, j ≠ i → 0 ≤ s * det3 u q (x (r j) - x (r i)) ∧ (j ≠ i + 1 → 0 < s * det3 u q (x (r j) - x (r i))) := fun j hj => by
      by_cases e : j = i + 1
      · exact ⟨by rw [e, ← hq, show det3 u q q = 0 by simp only [det3]; ring, mul_zero], fun h => absurd e h⟩
      · have := hT i (r j) (hr.ne hj) (hr.ne e)
        exact ⟨this.le, fun _ => this⟩
    have g0 := sub_pos.2 (low i i0)
    have gc := sub_pos.2 (high i ic)
    have sum : 0 < (F c - F i) * (s * det3 u q (x (r 0) - x (r i))) + (F i - F 0) * (s * det3 u q (x (r c) - x (r i))) := by
      by_cases e : 0 = i + 1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg gc.le (pos 0 i0.symm).1) (mul_pos g0 ((pos c ic.symm).2 (e ▸ c0)))
      · exact add_pos_of_pos_of_nonneg (mul_pos gc ((pos 0 i0.symm).2 e)) (mul_nonneg g0.le (pos c ic.symm).1)
    have e1 := cramer u q (x (r 0) - x (r i)) d d du
    have e2 := cramer u q (x (r c) - x (r i)) d d du
    rw [dF 0 i] at e1
    rw [dF c i] at e2
    rw [show det3 u d (x (r 0) - x (r i)) = -det3 u d (x (r i) - x (r 0)) by simp only [det3, PiLp.sub_apply]; ring] at e1
    rw [show det3 u d (x (r c) - x (r i)) = -det3 u d (x (r i) - x (r 0)) by simp only [det3, hd, PiLp.sub_apply]; ring] at e2
    refine neg_pos.1 ((mul_pos_iff_of_pos_left (add_pos gc g0)).1 (lt_of_lt_of_eq (mul_pos dd sum) ?_))
    linear_combination (s * (F c - F i)) * e1 + (s * (F i - F 0)) * e2
  -- the tilt
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, j ≠ r i → j ≠ r (i + 1) →
      0 < s * det3 (u + (ε * s) • cross d u) (x (r (i + 1)) - x (r i)) (x j - x (r i)) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun j1 => eventually_imp_distrib_left.2 fun j2 =>
      (eventually_pos (s * (s * det3 (cross d u) (x (r (i + 1)) - x (r i)) (x j - x (r i)))) (hT i j j1 j2)).mono fun ε h => by
        refine lt_of_lt_of_eq h ?_
        simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨ε, hV, ε0⟩ := (ev.and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  set v := u + (ε * s) • cross d u with hv
  have dv : ⟪d, v⟫ = 0 := by
    rw [hv, inner_add_right, inner_smul_right, du, inner_cross, show det3 d d u = 0 by simp only [det3]; ring]; ring
  have height : ∀ i, i ≠ 0 → i ≠ c → 0 < ⟪v, x (r i) - x (r 0)⟫ * ⟪d, x (r (i + 1)) - x (r i)⟫ := fun i i0 ic => by
    have e : ⟪v, x (r i) - x (r 0)⟫ = ⟪u, x (r i) - x (r 0)⟫ - ε * (s * det3 u d (x (r i) - x (r 0))) := by
      rw [hv, inner_add_left, real_inner_smul_left, real_inner_comm (x (r i) - x (r 0)) (cross d u), inner_cross]; simp only [det3]; ring
    rw [e]; linarith [hh i, mul_neg_of_pos_of_neg ε0 (sides i i0 ic)]
  -- the corners in the new view
  have corner : ∀ i, s * det3 v (x (r (i - 1)) - x (r i)) (x (r (i + 1)) - x (r i)) < 0 := fun i => by
    obtain ⟨n1, n2, n3⟩ := succ_succ_ne (i - 1)
    rw [sub_add_cancel] at n1 n2 n3
    have := hV i (r (i - 1)) (hr.ne n3) (hr.ne n1.symm)
    simp only [det3] at this ⊢; linarith
  have v0 : v ≠ 0 := fun e => by simpa [e, det3] using corner 0
  -- a point that is farthest in some direction is a corner
  have isCorner : ∀ m : ℝ³, m ≠ 0 → ⟪m, v⟫ = 0 → ∀ j, (∀ l, ⟪m, x l⟫ ≤ ⟪m, x j⟫) → ∃ i, r i = j := fun m m0 mv j hj => by
    by_contra hc; push Not at hc
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ⟪m, x (r i)⟫
    have t1 := hV (i - 1) j (hc _).symm (hc _).symm
    have t2 := hV i j (hc _).symm (hc _).symm
    rw [sub_add_cancel] at t1
    have := inside mv m0 (corner i) (w := x j - x (r i)) (by simp only [det3] at t2 ⊢; linarith) (by simp only [det3, PiLp.sub_apply] at t1 ⊢; linarith)
      (by rw [inner_sub_right]; linarith [hi (i - 1)]) (by rw [inner_sub_right]; linarith [hi (i + 1)])
    rw [inner_sub_right] at this; linarith [hj (r i)]
  have axis : ∀ m y : ℝ³, ⟪m, cross ((-s) • d) y⟫ = -(s * det3 m d y) := fun m y => by
    rw [inner_cross]; simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := {0, c}) (t := (univ : Finset (Fin (k + 3)))) (by
    rw [card_univ, Fintype.card_fin]; exact card_le_two.trans_lt (by omega))
  simp only [mem_insert, mem_singleton, not_or] at hi
  refine hingeIsLocallyRupert _ v (x (r 0)) ((-s) • d) v0 ⟨x (r i), by simp, fun h0 => ?_⟩ fun m m0 mv y hy hmax => ?_
  · have := axis u (x (r i) - x (r 0))
    rw [h0, inner_zero_right] at this
    exact left_ne_zero_of_mul (sides i hi.1 hi.2).ne (by linarith)
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hy
    have hj : ∀ l, ⟪m, x l⟫ ≤ ⟪m, x j⟫ := fun l => hmax _ (by simp)
    obtain ⟨i, rfl⟩ := isCorner m m0 mv j hj
    by_cases i0 : i = 0
    · left; rw [i0, sub_self]; ext l; fin_cases l <;> simp [cross]
    by_cases ic : i = c
    · left; rw [ic, ← hd]; ext l; fin_cases l <;> simp [cross] <;> ring
    -- a corner that is not on the hinge moves in
    right
    have o := outer dv mv m0 (corner i) (bend i i0 ic) (by rw [inner_sub_right]; linarith [hj (r (i - 1))]) (by rw [inner_sub_right]; linarith [hj (r (i + 1))])
    have q0 := right_ne_zero_of_mul (bend i i0 ic).ne
    rw [axis, neg_lt_zero]
    refine (mul_pos_iff_of_pos_left (mul_pos (real_inner_self_pos.2 v0) (mul_self_pos.2 q0))).1 (lt_of_lt_of_eq (mul_pos (height i i0 ic) o) ?_)
    linear_combination (-(s * ⟪d, x (r (i + 1)) - x (r i)⟫ * ⟪d, x (r (i + 1)) - x (r i)⟫)) * turn (x (r i) - x (r 0)) dv mv

end MinimalityExtra.ShadowLevelChord

namespace MinimalityExtra

theorem HasOutline.neg {n k : ℕ} {x : Fin n → ℝ³} {u : ℝ³} {r : Fin (k + 1) → Fin n} (h : HasOutline x u r) : HasOutline x (-u) r :=
  ⟨neg_ne_zero.2 h.1, fun i => (h.2 i).imp fun m hm => ⟨by rw [inner_neg_right, hm.1, neg_zero], hm.2⟩⟩

theorem shadowWithLevelChordIsLocallyRupert : ShadowWithLevelChordIsLocallyRupert := by
  intro n k x u r c hr h hl h1 h2 h3
  have mid : ⟪u, x (r c) - x (r 0)⟫ * ⟪x (r c) - x (r 0), x (r (c + 1)) - x (r c)⟫ = 0 := by rw [hl, zero_mul]
  rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · refine ShadowLevelChord.opens hr h hl h1 h2 fun i => ?_
    rcases lt_trichotomy i c with hi | rfl | hi
    exacts [mul_nonneg (h3 i hi) (h1 i hi).le, mid.ge, mul_nonneg_of_nonpos_of_nonpos (h4 i hi) (h2 i hi.le).le]
  · refine ShadowLevelChord.opens hr h.neg (by rw [inner_neg_left, hl, neg_zero]) h1 h2 fun i => ?_
    rw [inner_neg_left, neg_mul, neg_nonneg]
    rcases lt_trichotomy i c with hi | rfl | hi
    exacts [mul_nonpos_of_nonpos_of_nonneg (h3 i hi) (h1 i hi).le, mid.le, mul_nonpos_of_nonneg_of_nonpos (h4 i hi) (h2 i hi.le).le]

end MinimalityExtra
