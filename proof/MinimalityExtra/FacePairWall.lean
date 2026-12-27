module

public import MinimalityExtra
public import MinimalityExtra.PlaneView
public import MinimalityExtra.ParallelFaces
public import MinimalityExtra.LevelLine
public import Minimality.SlideDS

/-!
# Two faces that contain all vertices: a view parallel to one of them

Proof of `TwoFacesSeenAlongOneOfThemIsLocallyRupert`. We forget the vertices of the first face `n = α` that are over the inside of its side `ab`. In the rest,
the only vertices outside of the hidden face `m = β` are `a` and `b`. They are no peaks. Let `y` be a peak on the hidden face. The linear function on the screen that is
equal to the depth on the hidden face is not greater than the depth at the other vertices. So it is greater at `y` than at the neighbors of `y`, and `y` is its
maximum (`lower_of_peak`). So there is one peak.

The forgotten vertices are over a side of the shadow for all views parallel to the first face. So we can use `hasInwardMotion_of_slideG`, which
turns the view in this plane until there is no horizontal double normal.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.FacePairWall

open MinimalityExtra.PlaneView (IsSide exists_rim)

/-- Prove a polynomial identity between inner products, cross products and determinants. -/
local macro "coords" : tactic => `(tactic| (
  simp only [det3_expand, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring))

local macro "vcoords" : tactic => `(tactic| (
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> coords))

/-! ### Identities -/

theorem cramer (q s u y : ℝ³) : det3 q s u • y = det3 y s u • q + det3 q y u • s + det3 q s y • u := by vcoords

theorem det_smul (p q u : ℝ³) (c : ℝ) : det3 p q (c • u) = c * det3 p q u := by coords

theorem det_eq_inner (p q u : ℝ³) : det3 p q u = ⟪cross u p, q⟫ := by coords

theorem det_eq_inner_view (p q u : ℝ³) : det3 p q u = ⟪cross p q, u⟫ := by coords

theorem det_shift (a p v u : ℝ³) : det3 (p - a) (v - a) u = det3 (v - p) (a - p) u := by coords
theorem det_flip (a p v u : ℝ³) : det3 (a - p) (v - p) u = -det3 (p - a) (v - a) u := by coords
theorem det_self (p u : ℝ³) : det3 p p u = 0 := by coords
theorem det_zero (a p u : ℝ³) : det3 p (a - a) u = 0 := by coords

theorem det_face (n p q u : ℝ³) : ⟪n, n⟫ * det3 p q u =
    ⟪cross n u, p⟫ * ⟪n, q⟫ + ⟪n, u⟫ * ⟪cross n p, q⟫ - ⟪n, p⟫ * ⟪cross n u, q⟫ := by coords

theorem cross_cross_self (n u : ℝ³) : cross n (cross n u) = ⟪n, u⟫ • n - ⟪n, n⟫ • u := by vcoords
theorem cross_cross_self' (n u : ℝ³) : cross u (cross n u) = ⟪u, u⟫ • n - ⟪n, u⟫ • u := by vcoords
theorem inner_n_cross (n u : ℝ³) : ⟪n, cross n u⟫ = 0 := by coords
theorem inner_cross_left (p q : ℝ³) : ⟪cross p q, p⟫ = 0 := by coords
theorem inner_cross_right (p q : ℝ³) : ⟪cross p q, q⟫ = 0 := by coords
theorem cross_smul_self (p : ℝ³) (s : ℝ) : cross p (s • p) = 0 := by
  ext i; fin_cases i <;> simp [cross] <;> ring

/-- A direction orthogonal to `u` and to `n × u` is parallel to `n`. -/
theorem eq_smul_of_orthogonal {n u l : ℝ³} (hu : u ≠ 0) (hn : n ≠ 0) (hnu : ⟪n, u⟫ = 0) (h1 : ⟪l, u⟫ = 0) (h2 : ⟪l, cross n u⟫ = 0) :
    ∃ r : ℝ, l = r • n := by
  have hc : cross u (cross n u) = ⟪u, u⟫ • n := by rw [cross_cross_self', hnu, zero_smul, sub_zero]
  have hc0 : cross u (cross n u) ≠ 0 := by rw [hc]; exact smul_ne_zero (inner_self_ne_zero.2 hu) hn
  obtain ⟨κ, h⟩ := MinimalityExtra.ParallelFaces.exists_smul (n := u) (l := cross n u) (w := l) hc0
    (by rw [real_inner_comm]; exact h1) (by rw [real_inner_comm]; exact h2)
  refine ⟨κ * ⟪u, u⟫, ?_⟩
  rw [mul_smul, ← hc]; exact h

/-- A vector orthogonal to `n` and to `n × z` is parallel to `z`. -/
theorem eq_smul_view {n z w : ℝ³} (hz : z ≠ 0) (hn : n ≠ 0) (hnz : ⟪n, z⟫ = 0) (h1 : ⟪n, w⟫ = 0) (h2 : ⟪cross n z, w⟫ = 0) :
    ∃ δ : ℝ, w = δ • z := by
  have hc : cross n (cross n z) = (-⟪n, n⟫) • z := by rw [cross_cross_self, hnz, zero_smul, zero_sub, neg_smul]
  have hc0 : cross n (cross n z) ≠ 0 := by rw [hc]; exact smul_ne_zero (neg_ne_zero.2 (inner_self_ne_zero.2 hn)) hz
  obtain ⟨κ, h⟩ := MinimalityExtra.ParallelFaces.exists_smul (n := n) (l := cross n z) (w := w) hc0 h1 h2
  refine ⟨κ * -⟪n, n⟫, ?_⟩
  rw [mul_smul, ← hc]; exact h

/-- The sign of a screen direction `p` on a vector `w` of the face. -/
theorem end_sign {n u p w : ℝ³} (hu : u ≠ 0) (hn : n ≠ 0) (hnu : ⟪n, u⟫ = 0) (hnw : ⟪n, w⟫ = 0) (hpu : ⟪p, u⟫ = 0) (hpw : ⟪p, w⟫ < 0) :
    ⟪p, cross n u⟫ * ⟪cross n u, w⟫ < 0 := by
  have huu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  have hE : cross n u ≠ 0 := by
    intro h
    have h1 := cross_cross_self n u
    rw [h, hnu, zero_smul, zero_sub] at h1
    have h2 : cross n (0 : ℝ³) = 0 := by ext i; fin_cases i <;> simp [cross]
    rw [h2] at h1
    exact smul_ne_zero (inner_self_ne_zero.2 hn) hu (neg_eq_zero.1 h1.symm)
  have hEE : 0 < ⟪cross n u, cross n u⟫ := real_inner_self_pos.2 hE
  have hun : ⟪u, n⟫ = 0 := by rw [real_inner_comm]; exact hnu
  have hEu : ⟪cross n u, u⟫ = 0 := inner_cross_right n u
  obtain ⟨κ, h⟩ := MinimalityExtra.ParallelFaces.exists_smul (n := n) (l := u) (w := ⟪u, u⟫ • w - ⟪u, w⟫ • u) hE
    (by rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hnw, hnu]; ring)
    (by rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring)
  have h : ⟪u, u⟫ • w - ⟪u, w⟫ • u = κ • cross n u := h
  have h1 := congrArg (fun x => ⟪p, x⟫) h
  have h2 := congrArg (fun x => ⟪cross n u, x⟫) h
  simp only [inner_sub_right, real_inner_smul_right, hpu, hEu, mul_zero, sub_zero] at h1 h2
  have h3 : κ * ⟪p, cross n u⟫ < 0 := by rw [← h1]; exact mul_neg_of_pos_of_neg huu hpw
  have h4 : ⟪u, u⟫ * (⟪p, cross n u⟫ * ⟪cross n u, w⟫) = (κ * ⟪p, cross n u⟫) * ⟪cross n u, cross n u⟫ := by
    linear_combination ⟪p, cross n u⟫ * h2
  by_contra! hc
  have := mul_nonneg huu.le hc
  rw [h4] at this
  linarith [mul_neg_of_neg_of_pos h3 hEE]

/-! ### One peak -/

theorem cyclicUnimodal_of_onePeak {k : ℕ} [NeZero k] (hk : 3 ≤ k) {f : ZMod k → ℝ} (hinj : Function.Injective f)
    (h : ∀ i j, f (i - 1) < f i → f (i + 1) < f i → f (j - 1) < f j → f (j + 1) < f j → i = j) : IsCyclicUnimodal f := by
  refine ⟨hinj, card_eq_one.2 ?_⟩
  obtain ⟨m, _, hm⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  have : Fact (1 < k) := ⟨by omega⟩
  have h1k : (1 : ZMod k) ≠ 0 := one_ne_zero
  have m1 : f (m - 1) < f m := lt_of_le_of_ne (hm _ (mem_univ _)) fun e => h1k (by linear_combination -(hinj e))
  have m2 : f (m + 1) < f m := lt_of_le_of_ne (hm _ (mem_univ _)) fun e => h1k (by linear_combination hinj e)
  refine ⟨m, ?_⟩
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩; exact h i m h1 h2 m1 m2
  · rintro rfl; exact ⟨m1, m2⟩

/-- Let `x i` be a peak of the outline on the hidden face `m = β`. Then the function `y` on the screen has its only maximum there. -/
theorem lower_of_peak {k : ℕ} [NeZero k] (hk : 3 ≤ k) {x : ZMod k → ℝ³} {z m : ℝ³} {ρ β : ℝ} (hm : ⟪m, z⟫ < 0)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < ρ * det3 (x (i + 1) - x i) (x j - x i) z) (hβ : ∀ i, ⟪m, x i⟫ ≤ β) {i : ZMod k}
    (hi : ⟪m, x i⟫ = β) (h1 : ⟪z, x (i - 1)⟫ < ⟪z, x i⟫) (h2 : ⟪z, x (i + 1)⟫ < ⟪z, x i⟫) {j : ZMod k} (hj : j ≠ i) :
    ⟪(-⟪m, z⟫) • z + ⟪z, z⟫ • m, x j⟫ < ⟪(-⟪m, z⟫) • z + ⟪z, z⟫ • m, x i⟫ := by
  have : Fact (1 < k) := ⟨by omega⟩
  have h1k : (1 : ZMod k) ≠ 0 := one_ne_zero
  have h2k : (2 : ZMod k) ≠ 0 := fun h => by
    have h' : ((2 : ℕ) : ZMod k) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact absurd (Nat.le_of_dvd two_pos h') (by omega)
  set y := (-⟪m, z⟫) • z + ⟪z, z⟫ • m with hy
  have hz : 0 < ⟪z, z⟫ := real_inner_self_pos.2 (by rintro rfl; simp at hm)
  have hyz : ⟪y, z⟫ = 0 := by rw [hy, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have low : ∀ j, ⟪z, x j⟫ < ⟪z, x i⟫ → ⟪y, x j - x i⟫ < 0 := fun j h => by
    have e : ⟪y, x j - x i⟫ = -⟪m, z⟫ * (⟪z, x j⟫ - ⟪z, x i⟫) + ⟪z, z⟫ * (⟪m, x j⟫ - ⟪m, x i⟫) := by
      rw [hy, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_right]
    rw [e, hi]
    have a1 := mul_neg_of_pos_of_neg (neg_pos.2 hm) (sub_neg.2 h)
    have a2 := mul_nonpos_of_nonneg_of_nonpos hz.le (sub_nonpos.2 (hβ j))
    linarith
  have l1 := low _ h1
  have l2 := low _ h2
  have side : ∀ j, 0 ≤ ρ * det3 (x (i + 1) - x i) (x j - x i) z := fun j => by
    by_cases e1 : j = i
    · rw [e1, det_zero, mul_zero]
    by_cases e2 : j = i + 1
    · rw [e2, det_self, mul_zero]
    exact (hcyc i j e1 e2).le
  have side' : ∀ j, 0 ≤ ρ * det3 (x j - x i) (x (i - 1) - x i) z := fun j => by
    rw [← det_shift]
    by_cases e1 : j = i - 1
    · rw [e1, det_zero, mul_zero]
    by_cases e2 : j = i
    · rw [e2, det_self, mul_zero]
    have := hcyc (i - 1) j e1 (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at this
    exact this.le
  have hD : 0 < ρ * det3 (x (i + 1) - x i) (x (i - 1) - x i) z :=
    hcyc i (i - 1) (fun h => h1k (by linear_combination -h)) (fun h => h2k (by linear_combination -h))
  have e := congrArg (fun w => ρ * ⟪y, w⟫) (cramer (x (i + 1) - x i) (x (i - 1) - x i) z (x j - x i))
  simp only [inner_add_right, real_inner_smul_right, hyz] at e
  have goal : ⟪y, x j - x i⟫ < 0 := by
    have b1 := mul_nonpos_of_nonneg_of_nonpos (side' j) l2.le
    have b2 := mul_nonpos_of_nonneg_of_nonpos (side j) l1.le
    have b3 : ρ * det3 (x j - x i) (x (i - 1) - x i) z * ⟪y, x (i + 1) - x i⟫ +
        ρ * det3 (x (i + 1) - x i) (x j - x i) z * ⟪y, x (i - 1) - x i⟫ < 0 := by
      by_cases e2 : j = i + 1
      · have := mul_neg_of_pos_of_neg hD l2
        rw [e2] at b2 ⊢; linarith
      · have := mul_neg_of_pos_of_neg (hcyc i j hj e2) l1
        linarith
    by_contra! hc
    have b4 := mul_nonneg hD.le hc
    linarith
  rwa [inner_sub_right, sub_neg] at goal

/-! ### The conditions on the view -/

/-- The conditions on the view `z` that hold for all views next to a given one. -/
structure Good (V : Finset ℝ³) (n m a b d : ℝ³) (α s : ℝ) (z : ℝ³) : Prop where
  hidden : ⟪m, z⟫ < 0
  ab : ⟪z, a⟫ < ⟪z, b⟫
  bd : ⟪z, b⟫ < ⟪z, d⟫
  left : ∀ v ∈ V, ⟪n, v⟫ = α → v ≠ a → 0 < ⟪cross n z, b - a⟫ * ⟪cross n z, v - a⟫
  right : ∀ v ∈ V, ⟪n, v⟫ = α → v ≠ b → 0 < ⟪cross n z, b - a⟫ * ⟪cross n z, b - v⟫
  side : ∀ v ∈ V, v ≠ b → v ≠ d → 0 < s * det3 (d - b) (v - b) z

theorem continuous_inner_cross (n w : ℝ³) : Continuous fun z : ℝ³ => ⟪cross n z, w⟫ := by
  have : (fun z : ℝ³ => ⟪cross n z, w⟫) = fun z => ⟪cross w n, z⟫ := by funext z; coords
  rw [this]; fun_prop

theorem continuous_det (p q : ℝ³) : Continuous fun z : ℝ³ => det3 p q z := by
  simp only [det_eq_inner_view]; fun_prop

variable {V : Finset ℝ³} {n m a b d : ℝ³} {α β s : ℝ}

theorem Good.eventually {u : ℝ³} (h : Good V n m a b d α s u) : ∀ᶠ z in 𝓝 u, Good V n m a b d α s z := by
  have pos : ∀ g : ℝ³ → ℝ, Continuous g → 0 < g u → ∀ᶠ z in 𝓝 u, 0 < g z := fun g hg h0 =>
    hg.continuousAt.eventually (lt_mem_nhds h0)
  have e1 := pos (fun z => -⟪m, z⟫) (by fun_prop) (neg_pos.2 h.hidden)
  have e2 := pos (fun z => ⟪z, b⟫ - ⟪z, a⟫) (by fun_prop) (sub_pos.2 h.ab)
  have e3 := pos (fun z => ⟪z, d⟫ - ⟪z, b⟫) (by fun_prop) (sub_pos.2 h.bd)
  have e4 : ∀ᶠ z in 𝓝 u, ∀ v ∈ V, ⟪n, v⟫ = α → v ≠ a → 0 < ⟪cross n z, b - a⟫ * ⟪cross n z, v - a⟫ := by
    refine (eventually_all_finset V).2 fun v hv => ?_
    by_cases c : ⟪n, v⟫ = α ∧ v ≠ a
    · exact (pos _ ((continuous_inner_cross n _).mul (continuous_inner_cross n _)) (h.left v hv c.1 c.2)).mono fun z hz _ _ => hz
    · exact Eventually.of_forall fun z h1 h2 => absurd ⟨h1, h2⟩ c
  have e5 : ∀ᶠ z in 𝓝 u, ∀ v ∈ V, ⟪n, v⟫ = α → v ≠ b → 0 < ⟪cross n z, b - a⟫ * ⟪cross n z, b - v⟫ := by
    refine (eventually_all_finset V).2 fun v hv => ?_
    by_cases c : ⟪n, v⟫ = α ∧ v ≠ b
    · exact (pos _ ((continuous_inner_cross n _).mul (continuous_inner_cross n _)) (h.right v hv c.1 c.2)).mono fun z hz _ _ => hz
    · exact Eventually.of_forall fun z h1 h2 => absurd ⟨h1, h2⟩ c
  have e6 : ∀ᶠ z in 𝓝 u, ∀ v ∈ V, v ≠ b → v ≠ d → 0 < s * det3 (d - b) (v - b) z := by
    refine (eventually_all_finset V).2 fun v hv => ?_
    by_cases c : v ≠ b ∧ v ≠ d
    · exact (pos _ (continuous_const.mul (continuous_det _ _)) (h.side v hv c.1 c.2)).mono fun z hz _ _ => hz
    · exact Eventually.of_forall fun z h1 h2 => absurd ⟨h1, h2⟩ c
  filter_upwards [e1, e2, e3, e4, e5, e6] with z h1 h2 h3 h4 h5 h6
  exact ⟨neg_pos.1 h1, sub_pos.1 h2, sub_pos.1 h3, h4, h5, h6⟩

/-- Along a line of views. -/
theorem eventually_line {u e : ℝ³} {p : ℝ³ → Prop} (h : ∀ᶠ z in 𝓝 u, p z) : ∀ᶠ t in 𝓝[>] (0 : ℝ), p (u + t • e) := by
  have hc : Continuous fun t : ℝ => u + t • e := by fun_prop
  have : Tendsto (fun t : ℝ => u + t • e) (𝓝 0) (𝓝 u) := by simpa using hc.tendsto 0
  exact (this.eventually h).filter_mono nhdsWithin_le_nhds

/-- The conditions of the theorem give `Good`. -/
theorem exists_good {u : ℝ³} (hn : n ≠ 0) (hnu : ⟪n, u⟫ = 0) (hmu : ⟪m, u⟫ < 0) (ha : a ∈ V) (hb : b ∈ V)
    (hab : a ≠ b) (hna : ⟪n, a⟫ = α) (hnb : ⟪n, b⟫ = α) (hnd : ⟪n, d⟫ < α)
    (hpa : ∃ p : ℝ³, ⟪p, u⟫ = 0 ∧ ∀ v ∈ V, ⟪n, v⟫ = α → v ≠ a → ⟪p, v⟫ < ⟪p, a⟫)
    (hpb : ∃ p : ℝ³, ⟪p, u⟫ = 0 ∧ ∀ v ∈ V, ⟪n, v⟫ = α → v ≠ b → ⟪p, v⟫ < ⟪p, b⟫)
    (hpd : ∃ p : ℝ³, ⟪p, u⟫ = 0 ∧ ⟪p, d⟫ = ⟪p, b⟫ ∧ ∀ v ∈ V, v ≠ b → v ≠ d → ⟪p, v⟫ < ⟪p, b⟫)
    (h1 : ⟪u, a⟫ < ⟪u, b⟫) (h2 : ⟪u, b⟫ < ⟪u, d⟫) : ∃ s, Good V n m a b d α s u := by
  have hu : u ≠ 0 := by rintro rfl; simp at hmu
  obtain ⟨p, p1, p2⟩ := hpa
  obtain ⟨q, q1, q2⟩ := hpb
  obtain ⟨g, g1, g2, g3⟩ := hpd
  have neg : ∀ x y : ℝ³, ⟪cross n u, x - y⟫ = -⟪cross n u, y - x⟫ := fun x y => by rw [← inner_neg_right, neg_sub]
  have pa : ∀ v ∈ V, ⟪n, v⟫ = α → v ≠ a → ⟪p, cross n u⟫ * ⟪cross n u, v - a⟫ < 0 := fun v hv h h' =>
    end_sign hu hn hnu (by rw [inner_sub_right, h, hna, sub_self]) p1 (by rw [inner_sub_right]; linarith [p2 v hv h h'])
  have qb : ∀ v ∈ V, ⟪n, v⟫ = α → v ≠ b → ⟪q, cross n u⟫ * ⟪cross n u, v - b⟫ < 0 := fun v hv h h' =>
    end_sign hu hn hnu (by rw [inner_sub_right, h, hnb, sub_self]) q1 (by rw [inner_sub_right]; linarith [q2 v hv h h'])
  have hp := pa b hb hnb hab.symm
  have hq := qb a ha hna hab
  -- two numbers with the same sign as a third one
  have same : ∀ P X Y : ℝ, P * X < 0 → P * Y < 0 → 0 < X * Y := fun P X Y h h' => by
    have h3 : 0 < P * X * (P * Y) := mul_pos_of_neg_of_neg h h'
    have h4 : P * X * (P * Y) = P ^ 2 * (X * Y) := by ring
    rw [h4] at h3
    exact pos_of_mul_pos_right h3 (sq_nonneg P)
  have hc : cross u (d - b) ≠ 0 := by
    intro h0
    -- `d - b` is a multiple of `u`, but it is not parallel to the face
    have h6 : ⟪cross u (d - b), cross u n⟫ = ⟪u, u⟫ * ⟪n, d - b⟫ - ⟪n, u⟫ * ⟪u, d - b⟫ := by coords
    rw [h0, inner_zero_left, hnu, zero_mul, sub_zero, inner_sub_right, hnb] at h6
    have h7 := (mul_eq_zero.1 h6.symm).resolve_left (inner_self_ne_zero.2 hu)
    linarith
  obtain ⟨c, hgc⟩ := MinimalityExtra.LevelLine.eq_smul_cross (m := g) (u := u) (d := d - b) hc g1 (by rw [inner_sub_right, g2, sub_self])
  refine ⟨-c, hmu, h1, h2, fun v hv h h' => same _ _ _ hp (pa v hv h h'), fun v hv h h' => ?_, fun v hv h h' => ?_⟩
  · have := same _ _ _ hq (qb v hv h h')
    rw [neg a b, neg v b] at this
    linarith
  · have h3 := g3 v hv h h'
    have h4 : ⟪g, v - b⟫ = c * det3 (d - b) (v - b) u := by
      rw [det_eq_inner, ← real_inner_smul_left]; exact congrArg (fun x => ⟪x, v - b⟫) hgc
    rw [inner_sub_right] at h4
    linarith

/-- A vertex of the first face between `a` and `b` is over the inside of the side `ab`. -/
theorem over_side (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) {z v : ℝ³} (h : Good V n m a b d α s z) (hn : n ≠ 0) (hnz : ⟪n, z⟫ = 0)
    (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) (hna : ⟪n, a⟫ = α) (hnb : ⟪n, b⟫ = α) (hv : v ∈ V) (hnv : ⟪n, v⟫ = α) (hva : v ≠ a) (hvb : v ≠ b) :
    ∃ c δ : ℝ, 0 < c ∧ c < 1 ∧ δ ≠ 0 ∧ v = a + c • (b - a) + δ • z := by
  have hz : z ≠ 0 := by have := h.hidden; rintro rfl; simp at this
  have l := h.left v hv hnv hva
  have r := h.right v hv hnv hvb
  have hX : ⟪cross n z, b - a⟫ ≠ 0 := fun h0 => by rw [h0, zero_mul] at l; exact lt_irrefl _ l
  set X := ⟪cross n z, b - a⟫
  set Y := ⟪cross n z, v - a⟫ with hY
  have hr : ⟪cross n z, b - v⟫ = X - Y := by rw [hY, ← inner_sub_right]; congr 1; abel
  rw [hr] at r
  have hXX : 0 < X * X := mul_self_pos.2 hX
  have e : Y / X = X * Y / (X * X) := by field_simp
  obtain ⟨δ, hδ⟩ := eq_smul_view (w := v - a - (Y / X) • (b - a)) hz hn hnz
    (by rw [inner_sub_right, inner_sub_right, real_inner_smul_right, inner_sub_right, hnv, hna, hnb]; ring)
    (by rw [inner_sub_right, real_inner_smul_right]; exact sub_eq_zero.2 (div_mul_cancel₀ _ hX).symm)
  have hv' : v = a + (Y / X) • (b - a) + δ • z := by rw [← hδ]; abel
  refine ⟨Y / X, δ, by rw [e]; exact div_pos l hXX, by rw [e, div_lt_one hXX]; linarith, ?_, hv'⟩
  rintro rfl
  refine EdgeShadow.cross_ne_zero_of_convexIndependent hV a ha b hb v hv hab hva.symm hvb.symm ?_
  have : v - a = (Y / X) • (b - a) := by rw [zero_smul, add_zero] at hv'; rw [sub_eq_iff_eq_add']; exact hv'
  rw [this, cross_smul_self]

/-! ### Special positions -/

/-- The set of the vertices that we keep. -/
noncomputable def kept (V : Finset ℝ³) (n a b : ℝ³) (α : ℝ) : Finset ℝ³ := insert a (insert b (V.filter fun v => ⟪n, v⟫ < α))

theorem mem_kept {v : ℝ³} : v ∈ kept V n a b α ↔ v = a ∨ v = b ∨ v ∈ V ∧ ⟪n, v⟫ < α := by simp [kept]

/-- No vertex is on the perpendicular plane through `a` and `b`. -/
theorem no_foot (hn : n ≠ 0) (hna : ⟪n, a⟫ = α) (hnb : ⟪n, b⟫ = α) (H2 : ∀ v ∈ V, ⟪n, v⟫ < α → ∀ s r : ℝ, v ≠ a + s • (b - a) + r • n)
    {y y' : ℝ³} (hy : y ∈ kept V n a b α) (hy' : y' = a ∨ y' = b) {c r : ℝ} (hr : r ≠ 0) (h : y - y' + c • (b - a) = r • n) : False := by
  have hny' : ⟪n, y'⟫ = α := by rcases hy' with rfl | rfl <;> assumption
  by_cases hF : ⟪n, y⟫ = α
  · have h1 := congrArg (fun x => ⟪n, x⟫) h
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, hF, hny', hna, hnb, sub_self, mul_zero, add_zero] at h1
    exact mul_ne_zero hr (inner_self_ne_zero.2 hn) h1.symm
  · rcases mem_kept.1 hy with rfl | rfl | ⟨h1, h2⟩
    · exact hF hna
    · exact hF hnb
    · have h3 : y = y' - c • (b - a) + r • n := by rw [← h]; abel
      rcases hy' with rfl | rfl
      · exact H2 y h1 h2 (-c) r (by rw [h3]; module)
      · exact H2 y h1 h2 (1 - c) r (by rw [h3]; module)

/-- An edge parallel to the first face is `ab`. -/
theorem parallel_edge (hna : ⟪n, a⟫ = α) (hnb : ⟪n, b⟫ = α)
    (H1 : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ⟪n, v⟫ < α → ⟪n, w⟫ < α → ⟪n, v⟫ ≠ ⟪n, w⟫ ∧ ∀ r : ℝ, w ≠ v + r • n)
    {y y' : ℝ³} (hy : y ∈ kept V n a b α) (hy' : y' ∈ kept V n a b α) (hne : y ≠ y') (h : ⟪n, y' - y⟫ = 0) :
    (y = a ∨ y = b) ∧ (y' = a ∨ y' = b) ∧ ∃ c : ℝ, y' - y = c • (b - a) := by
  rw [inner_sub_right] at h
  rcases mem_kept.1 hy with rfl | rfl | ⟨h1, h2⟩ <;> rcases mem_kept.1 hy' with rfl | rfl | ⟨h3, h4⟩
  · exact absurd rfl hne
  · exact ⟨Or.inl rfl, Or.inr rfl, 1, (one_smul _ _).symm⟩
  · linarith
  · exact ⟨Or.inr rfl, Or.inl rfl, -1, by module⟩
  · exact absurd rfl hne
  · linarith
  · linarith
  · linarith
  · exact absurd (by linarith) (H1 y h1 y' h3 hne h2 h4).1

/-- No bad direction of a pair of sides is perpendicular to the first face. -/
theorem not_mem_pairDirs {k : ℕ} [NeZero k] {x : ZMod k → ℝ³} (hx : ∀ i, x i ∈ kept V n a b α) (hne : ∀ i, x i ≠ x (i + 1))
    (hn : n ≠ 0) (hna : ⟪n, a⟫ = α) (hnb : ⟪n, b⟫ = α)
    (H1 : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ⟪n, v⟫ < α → ⟪n, w⟫ < α → ⟪n, v⟫ ≠ ⟪n, w⟫ ∧ ∀ r : ℝ, w ≠ v + r • n)
    (H2 : ∀ v ∈ V, ⟪n, v⟫ < α → ∀ s r : ℝ, v ≠ a + s • (b - a) + r • n) (i j : ZMod k) {r : ℝ} (hr : r ≠ 0) :
    r • n ∉ pairDirs x i j := by
  classical
  have flat : ∀ i, ⟪r • n, x (i + 1) - x i⟫ = 0 → (x i = a ∨ x i = b) ∧ (x (i + 1) = a ∨ x (i + 1) = b) ∧
      ∃ c : ℝ, x (i + 1) - x i = c • (b - a) := fun i h => by
    rw [real_inner_smul_left] at h
    exact parallel_edge hna hnb H1 (hx i) (hx (i + 1)) (hne i) ((mul_eq_zero.1 h).resolve_left hr)
  have perp : ∀ w e : ℝ³, ⟪perpTo w e, e⟫ = 0 := fun w e => by
    by_cases he : e = 0
    · rw [he, inner_zero_right]
    · rw [perpTo, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ (inner_self_ne_zero.2 he), sub_self]
  -- the foot of a vertex on the line of the side `j`
  have foot : ∀ (j : ZMod k) (y y' : ℝ³), y ∈ kept V n a b α → (y' = x j ∨ y' = x (j + 1)) → r • n = perpTo (y' - y) (x (j + 1) - x j) → False := by
    intro j y y' hy hy' h
    obtain ⟨h1, h2, c, h3⟩ := flat j (by rw [h]; exact perp _ _)
    rw [perpTo, h3, smul_smul] at h
    generalize ⟪y' - y, c • (b - a)⟫ / ⟪c • (b - a), c • (b - a)⟫ * c = t at h
    refine no_foot hn hna hnb H2 hy (y' := y') (by rcases hy' with rfl | rfl <;> assumption) (c := t) (neg_ne_zero.2 hr) ?_
    rw [neg_smul, h]; abel
  intro h
  rw [pairDirs, mem_filter, mem_insert, mem_biUnion] at h
  obtain ⟨h | ⟨⟨p, q⟩, hpq, h⟩, h0⟩ := h
  · obtain ⟨-, -, c, h1⟩ := flat i (by rw [h]; exact inner_cross_left _ _)
    obtain ⟨-, -, c', h2⟩ := flat j (by rw [h]; exact inner_cross_right _ _)
    rw [h1, h2] at h
    exact h0 (h.trans (by ext i; fin_cases i <;> simp [cross] <;> ring))
  · simp only [mem_product, mem_insert, mem_singleton] at hpq h
    obtain ⟨hp, hq⟩ := hpq
    rcases h with h | h | h
    · exact foot j (x p) (x q) (hx p) (by rcases hq with rfl | rfl <;> simp) h
    · exact foot i (x q) (x p) (hx q) (by rcases hp with rfl | rfl <;> simp) h
    · by_cases c1 : x p = a ∨ x p = b
      · exact no_foot hn hna hnb H2 (hx q) c1 (c := 0) hr (by rw [h]; module)
      by_cases c2 : x q = a ∨ x q = b
      · exact no_foot hn hna hnb H2 (hx p) c2 (c := 0) (neg_ne_zero.2 hr) (by rw [neg_smul, h]; module)
      rcases mem_kept.1 (hx p) with e | e | ⟨p1, p2⟩
      · exact c1 (Or.inl e)
      · exact c1 (Or.inr e)
      rcases mem_kept.1 (hx q) with e | e | ⟨q1, q2⟩
      · exact c2 (Or.inl e)
      · exact c2 (Or.inr e)
      refine (H1 _ p1 _ q1 (fun e => h0 (by rw [h, e, sub_self])) p2 q2).2 r ?_
      rw [h]; abel

/-- No three of the vertices that we keep are on a plane perpendicular to the screen for all views along the first face. -/
theorem triple (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) {u : ℝ³} (hu : u ≠ 0) (hn : n ≠ 0) (hnu : ⟪n, u⟫ = 0) (ha : a ∈ V) (hb : b ∈ V)
    (hna : ⟪n, a⟫ = α) (hnb : ⟪n, b⟫ = α)
    (H1 : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ⟪n, v⟫ < α → ⟪n, w⟫ < α → ⟪n, v⟫ ≠ ⟪n, w⟫ ∧ ∀ r : ℝ, w ≠ v + r • n)
    {x y w : ℝ³} (hx : x ∈ kept V n a b α) (hy : y ∈ kept V n a b α) (hw : w ∈ kept V n a b α) (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
    ⟪cross (y - x) (w - x), u⟫ ≠ 0 ∨ ⟪cross (y - x) (w - x), cross n u⟫ ≠ 0 := by
  have mem : ∀ y ∈ kept V n a b α, y ∈ V := fun y hy => by rcases mem_kept.1 hy with rfl | rfl | h; exacts [ha, hb, h.1]
  by_contra! h
  obtain ⟨r, hr⟩ := eq_smul_of_orthogonal hu hn hnu h.1 h.2
  have h0 := EdgeShadow.cross_ne_zero_of_convexIndependent hV x (mem x hx) y (mem y hy) w (mem w hw) hxy hxw hyw
  have hr0 : r ≠ 0 := by rintro rfl; exact h0 (by rw [hr, zero_smul])
  have z1 : ⟪n, y - x⟫ = 0 := by
    have := inner_cross_left (y - x) (w - x)
    rw [hr, real_inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left hr0
  have z2 : ⟪n, w - x⟫ = 0 := by
    have := inner_cross_right (y - x) (w - x)
    rw [hr, real_inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left hr0
  obtain ⟨a1, a2, -⟩ := parallel_edge hna hnb H1 hx hy hxy z1
  obtain ⟨-, a3, -⟩ := parallel_edge hna hnb H1 hx hw hxw z2
  rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> rcases a3 with rfl | rfl <;> simp_all

/-! ### The theorem -/

/-- The outline at the view `z`: `x 0 = a`, `x 1 = b`, and `d` is a neighbor of `b`. The depths have one peak. -/
theorem unimodal {k : ℕ} [NeZero k] (hk : 3 ≤ k) {x : ZMod k → ℝ³} {z : ℝ³} {ρ : ℝ} (hG : Good V n m a b d α s z)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < ρ * det3 (x (i + 1) - x i) (x j - x i) z)
    (hβ : ∀ i, ⟪m, x i⟫ ≤ β) (hx : ∀ i, x i = a ∨ x i = b ∨ ⟪m, x i⟫ = β) (hxinj : Function.Injective x) (h0 : x 0 = a) (h1 : x 1 = b)
    (hd : x 2 = d) (hinj : Function.Injective fun i => ⟪x i, z⟫) : IsCyclicUnimodal fun i => ⟪x i, z⟫ := by
  refine cyclicUnimodal_of_onePeak hk hinj fun i j i1 i2 j1 j2 => ?_
  have c : ∀ i, ⟪x i, z⟫ = ⟪z, x i⟫ := fun i => real_inner_comm _ _
  simp only [c] at i1 i2 j1 j2
  have face : ∀ i, ⟪z, x (i + 1)⟫ < ⟪z, x i⟫ → ⟪m, x i⟫ = β := by
    intro i hi
    rcases hx i with h | h | h
    · have : i = 0 := hxinj (h.trans h0.symm)
      rw [this, zero_add, h0, h1] at hi
      exact absurd hG.ab hi.not_gt
    · have : i = 1 := hxinj (h.trans h1.symm)
      rw [this, one_add_one_eq_two, h1, hd] at hi
      exact absurd hG.bd hi.not_gt
    · exact h
  by_contra hne
  exact lt_asymm (lower_of_peak hk hG.hidden hcyc hβ (face i i2) i1 i2 (Ne.symm hne)) (lower_of_peak hk hG.hidden hcyc hβ (face j j2) j1 j2 hne)

theorem hasInwardMotion {u : ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³))
    (hface : ∀ v ∈ V, ⟪n, v⟫ ≤ α ∧ ⟪m, v⟫ ≤ β ∧ (⟪n, v⟫ = α ∨ ⟪m, v⟫ = β)) (hnu : ⟪n, u⟫ = 0) (ha : a ∈ V) (hb : b ∈ V) (hd : d ∈ V)
    (hab : a ≠ b) (hna : ⟪n, a⟫ = α) (hnb : ⟪n, b⟫ = α) (hnd : ⟪n, d⟫ < α) (hG : Good V n m a b d α s u)
    (H1 : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ⟪n, v⟫ < α → ⟪n, w⟫ < α → ⟪n, v⟫ ≠ ⟪n, w⟫ ∧ ∀ r : ℝ, w ≠ v + r • n)
    (H2 : ∀ v ∈ V, ⟪n, v⟫ < α → ∀ s r : ℝ, v ≠ a + s • (b - a) + r • n) : HasInwardMotion V := by
  classical
  have hn : n ≠ 0 := by rintro rfl; rw [inner_zero_left] at hna hnd; linarith
  have hu : u ≠ 0 := by have := hG.hidden; rintro rfl; simp at this
  have hnn : 0 < ⟪n, n⟫ := real_inner_self_pos.2 hn
  set W := kept V n a b α with hW
  have WV : ∀ y ∈ W, y ∈ V := fun y hy => by rcases mem_kept.1 hy with rfl | rfl | h; exacts [ha, hb, h.1]
  have aW : a ∈ W := mem_kept.2 (Or.inl rfl)
  have bW : b ∈ W := mem_kept.2 (Or.inr (Or.inl rfl))
  have dW : d ∈ W := mem_kept.2 (Or.inr (Or.inr ⟨hd, hnd⟩))
  have hda : d ≠ a := by rintro rfl; linarith
  have hdb : d ≠ b := by rintro rfl; linarith
  set e := cross n u with he
  have hne : ⟪n, e⟫ = 0 := inner_n_cross n u
  -- a view in general position
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ W, ∀ y ∈ W, ∀ w ∈ W, x ≠ y → x ≠ w → y ≠ w → det3 (y - x) (w - x) (u + t • e) ≠ 0 := by
    refine (eventually_all_finset W).2 fun x hx => (eventually_all_finset W).2 fun y hy => (eventually_all_finset W).2 fun w hw => ?_
    by_cases c : x ≠ y ∧ x ≠ w ∧ y ≠ w
    swap
    · exact Eventually.of_forall fun t h1 h2 h3 => absurd ⟨h1, h2, h3⟩ c
    have h := triple hV hu hn hnu ha hb hna hnb H1 hx hy hw c.1 c.2.1 c.2.2
    simp only [det_eq_inner_view, inner_add_right, real_inner_smul_right]
    by_cases c' : ⟪cross (y - x) (w - x), cross n u⟫ = 0
    · have h' := h.resolve_right (not_not.2 c')
      exact Eventually.of_forall fun t _ _ _ => by rw [he, c', mul_zero, add_zero]; exact h'
    · exact (eventually_ne_affine c').mono fun t ht _ _ _ => ht
  obtain ⟨t₁, hgen, hG₁⟩ := (ev.and (eventually_line (e := e) hG.eventually)).exists
  set u₁ := u + t₁ • e with hu₁
  have hnu₁ : ⟪n, u₁⟫ = 0 := by rw [hu₁, inner_add_right, real_inner_smul_right, hnu, hne, mul_zero, add_zero]
  have hu₁0 : u₁ ≠ 0 := by have := hG₁.hidden; intro h; rw [h] at this; simp at this
  -- the orientation of the side `ab`
  set ρ := -⟪cross n u₁, b - a⟫ with hρ
  have hρ0 : ρ ≠ 0 := by
    have := hG₁.left b hb hnb hab.symm
    intro h
    rw [neg_eq_zero.1 h, zero_mul] at this
    exact lt_irrefl _ this
  have off : ∀ v ∈ W, v ≠ a → v ≠ b → v ∈ V ∧ ⟪n, v⟫ < α := fun v hv h1 h2 =>
    ((mem_kept.1 hv).resolve_left h1).resolve_left h2
  let X : {v // v ∈ W} → ℝ³ := Subtype.val
  have sab : IsSide X (ρ • u₁) ⟨a, aW⟩ ⟨b, bW⟩ := by
    refine ⟨fun h => hab (congrArg Subtype.val h), fun v h1 h2 => ?_⟩
    have hv := (off v.1 v.2 (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h))).2
    rw [det_smul]
    have h3 := det_face n (b - a) (v.1 - a) u₁
    rw [hnu₁, inner_sub_right n b a, hnb, hna, sub_self, zero_mul, zero_mul, add_zero, sub_zero, inner_sub_right n v.1 a, hna] at h3
    have h4 : ⟪n, n⟫ * (ρ * det3 (b - a) (v.1 - a) u₁) = ρ ^ 2 * (α - ⟪n, v.1⟫) := by rw [hρ]; linear_combination ρ * h3
    have h5 : 0 < ⟪n, n⟫ * (ρ * det3 (b - a) (v.1 - a) u₁) := by rw [h4]; exact mul_pos (by positivity) (by linarith)
    exact pos_of_mul_pos_right h5 hnn.le
  have hgen' : ∀ x y w : {v // v ∈ W}, x ≠ y → x ≠ w → y ≠ w → det3 (X y - X x) (X w - X x) (ρ • u₁) ≠ 0 := fun x y w h1 h2 h3 => by
    rw [det_smul]
    exact mul_ne_zero hρ0 (hgen _ x.2 _ y.2 _ w.2 (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h)) (fun h => h3 (Subtype.ext h)))
  have hcard : 3 ≤ Fintype.card {v // v ∈ W} := by
    rw [Fintype.card_coe]
    exact two_lt_card.2 ⟨a, aW, b, bW, d, dW, hab, hda.symm, hdb.symm⟩
  obtain ⟨k, _, l, hk, hlinj, hside, hl0⟩ := exists_rim hgen' sab hcard
  have hl1 : l 1 = ⟨b, bW⟩ := by
    have := hside 0
    rw [zero_add, hl0] at this
    exact this.head_unique sab
  have hl2 : l 2 = ⟨d, dW⟩ := by
    have h12 := hside 1
    rw [hl1, one_add_one_eq_two] at h12
    have hs : ∀ v ∈ W, v ≠ b → v ≠ d → 0 < s * det3 (d - b) (v - b) u₁ := fun v hv => hG₁.side v (WV v hv)
    have ha' := hs a aW hab hda.symm
    rcases lt_trichotomy (s * ρ) 0 with h | h | h
    · -- then `db` is the side before `b`
      exfalso
      have sdb : IsSide X (ρ • u₁) ⟨d, dW⟩ ⟨b, bW⟩ := by
        refine ⟨fun h => hdb (congrArg Subtype.val h), fun v h1 h2 => ?_⟩
        have h3 := hs v.1 v.2 (fun h => h2 (Subtype.ext h)) (fun h => h1 (Subtype.ext h))
        rw [det_smul]
        change 0 < ρ * det3 (b - d) (v.1 - d) u₁
        rw [det_flip b d v.1]
        by_contra! hc
        linarith only [mul_neg_of_neg_of_pos h h3,
          mul_nonneg (sq_nonneg s) (show 0 ≤ ρ * det3 (d - b) (v.1 - b) u₁ by linarith only [hc])]
      exact hda (congrArg Subtype.val (sdb.tail_unique sab))
    · rcases mul_eq_zero.1 h with h | h
      · rw [h, zero_mul] at ha'; exact absurd ha' (lt_irrefl _)
      · exact absurd h hρ0
    · have sbd : IsSide X (ρ • u₁) ⟨b, bW⟩ ⟨d, dW⟩ := by
        refine ⟨fun h => hdb (congrArg Subtype.val h).symm, fun v h1 h2 => ?_⟩
        have h3 := hs v.1 v.2 (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h))
        rw [det_smul]
        change 0 < ρ * det3 (d - b) (v.1 - b) u₁
        by_contra! hc
        linarith only [mul_pos h h3, mul_nonneg (sq_nonneg s) (show 0 ≤ -(ρ * det3 (d - b) (v.1 - b) u₁) by linarith)]
      exact h12.head_unique sbd
  set x : ZMod k → ℝ³ := fun i => (l i).1 with hx
  have hxinj : Function.Injective x := fun i j h => hlinj (Subtype.ext h)
  have hx0 : x 0 = a := congrArg Subtype.val hl0
  have hx1 : x 1 = b := congrArg Subtype.val hl1
  have hx2 : x 2 = d := congrArg Subtype.val hl2
  have hxW : ∀ i, x i ∈ W := fun i => (l i).2
  -- the sides of the views next to `u₁`
  have evs : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v ∈ W, ∀ i, v ≠ x i → v ≠ x (i + 1) → 0 < ρ * det3 (x (i + 1) - x i) (v - x i) (u₁ + t • e) := by
    refine eventually_line (p := fun z => ∀ v ∈ W, ∀ i, v ≠ x i → v ≠ x (i + 1) → 0 < ρ * det3 (x (i + 1) - x i) (v - x i) z) ?_
    refine (eventually_all_finset W).2 fun v hv => eventually_all.2 fun i => ?_
    by_cases c : v ≠ x i ∧ v ≠ x (i + 1)
    swap
    · exact Eventually.of_forall fun z h1 h2 => absurd ⟨h1, h2⟩ c
    have h := (hside i).2 ⟨v, hv⟩ (fun h => c.1 (congrArg Subtype.val h)) (fun h => c.2 (congrArg Subtype.val h))
    rw [det_smul] at h
    exact ((continuous_const.mul (continuous_det _ _)).continuousAt.eventually (lt_mem_nhds h)).mono fun z hz _ _ => hz
  set M := V.filter fun v => ⟪n, v⟫ = α ∧ v ≠ a ∧ v ≠ b with hM
  have hxM : ∀ i, x i ∉ M := fun i h => by
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 h
    exact (off _ (hxW i) h2 h3).2.ne h1
  have h1k : ∀ i : ZMod k, i ≠ i + 1 := fun i h => by
    have : Fact (1 < k) := ⟨by omega⟩
    exact (one_ne_zero : (1 : ZMod k) ≠ 0) (by linear_combination -h)
  refine hasInwardMotion_of_slideG V M u₁ e hu₁0 x (fun i => WV _ (hxW i)) hxM hxinj hk ρ hρ0 ?_ ?_
  · filter_upwards [evs, eventually_line (e := e) hG₁.eventually] with t ht hGt
    have hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < ρ * det3 (x (i + 1) - x i) (x j - x i) (u₁ + t • e) := fun i j h1 h2 =>
      ht _ (hxW j) i (hxinj.ne h1) (hxinj.ne h2)
    refine ⟨hcyc, fun y hy hyM hyx i => ht y ?_ i (hyx i) (hyx (i + 1)), fun v hv => ?_, Or.inl fun hinj => ?_⟩
    · by_cases h1 : y = a
      · exact h1 ▸ aW
      by_cases h2 : y = b
      · exact h2 ▸ bW
      refine mem_kept.2 (Or.inr (Or.inr ⟨hy, lt_of_le_of_ne (hface y hy).1 fun h => hyM (mem_filter.2 ⟨hy, h, h1, h2⟩)⟩))
    · obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hv
      obtain ⟨c, δ, c1, c2, c3, c4⟩ := over_side hV hGt hn
        (by rw [inner_add_right, real_inner_smul_right, hnu₁, hne, mul_zero, add_zero]) ha hb hab hna hnb h1 h2 h3 h4
      exact ⟨0, c, δ, c1, c2, c3, by rw [zero_add, hx0, hx1]; exact c4⟩
    · refine unimodal hk hGt hcyc (fun i => (hface _ (WV _ (hxW i))).2.1) (fun i => ?_) hxinj hx0 hx1 hx2 hinj
      rcases mem_kept.1 (hxW i) with h | h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ((hface _ h1).2.2.resolve_left h2.ne))
  · intro i j _ l hl
    by_contra! hc
    obtain ⟨c1, c2, -⟩ := hc
    have c1' : ⟪l, u⟫ = 0 := by rw [hu₁, inner_add_right, real_inner_smul_right, c2, mul_zero, add_zero] at c1; exact c1
    obtain ⟨r, rfl⟩ := eq_smul_of_orthogonal hu hn hnu c1' c2
    have hr : r ≠ 0 := by
      rintro rfl
      exact (mem_filter.1 hl).2 (zero_smul _ _)
    exact not_mem_pairDirs hxW (fun i => hxinj.ne (h1k i)) hn hna hnb H1 H2 i j hr hl

theorem _root_.MinimalityExtra.twoFacesSeenAlongOneOfThemIsLocallyRupert : MinimalityExtra.TwoFacesSeenAlongOneOfThemIsLocallyRupert := by
  intro V n m u a b d α β hV hface hnu hmu ha hb hd hab hna hnb hnd hpa hpb hpd h1 h2 H1 H2
  have hn : n ≠ 0 := by rintro rfl; rw [inner_zero_left] at hna hnd; linarith
  obtain ⟨s, hG⟩ := exists_good hn hnu hmu ha hb hab hna hnb hnd hpa hpb hpd h1 h2
  exact (hasInwardMotion hV hface hnu ha hb hd hab hna hnb hnd hG H1 H2).isLocallyRupert

/-! ### The wall -/

/-- Two faces, one visible and one hidden, give a direction on the screen. -/
theorem exists_screen {g h u : ℝ³} (hg : 0 < ⟪g, u⟫) (hh : ⟪h, u⟫ < 0) :
    ∃ p : ℝ³, ⟪p, u⟫ = 0 ∧ (∀ v c : ℝ³, ⟪g, v⟫ = ⟪g, c⟫ → ⟪h, v⟫ = ⟪h, c⟫ → ⟪p, v⟫ = ⟪p, c⟫) ∧
      ∀ v c : ℝ³, ⟪g, v⟫ ≤ ⟪g, c⟫ → ⟪h, v⟫ ≤ ⟪h, c⟫ → ¬ (⟪g, v⟫ = ⟪g, c⟫ ∧ ⟪h, v⟫ = ⟪h, c⟫) → ⟪p, v⟫ < ⟪p, c⟫ := by
  refine ⟨(-⟪h, u⟫) • g + ⟪g, u⟫ • h, ?_, fun v c h1 h2 => ?_, fun v c h1 h2 h3 => ?_⟩
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  · simp only [inner_add_left, real_inner_smul_left]; rw [h1, h2]
  · simp only [inner_add_left, real_inner_smul_left]
    have a1 := mul_nonneg (neg_pos.2 hh).le (sub_nonneg.2 h1)
    have a2 := mul_nonneg hg.le (sub_nonneg.2 h2)
    by_contra! hc
    have z1 := (mul_eq_zero.1 (show -⟪h, u⟫ * (⟪g, c⟫ - ⟪g, v⟫) = 0 by linarith)).resolve_left (neg_pos.2 hh).ne'
    have z2 := (mul_eq_zero.1 (show ⟪g, u⟫ * (⟪h, c⟫ - ⟪h, v⟫) = 0 by linarith)).resolve_left hg.ne'
    exact h3 ⟨by linarith, by linarith⟩

/-- There is a number `t` between the bounds. -/
theorem exists_between_bounds {A B D J M : ℝ} (hB : 0 < B) (hD : 0 < D) (h : A ≤ 0 ∨ M < D / A ∧ J / B < D / A) :
    ∃ t, M < t ∧ J < t * B ∧ t * A < D := by
  rcases le_or_gt A 0 with hA | hA
  · refine ⟨max (max M (J / B)) 0 + 1, ?_, ?_, ?_⟩
    · linarith [le_max_left (max M (J / B)) 0, le_max_left M (J / B)]
    · rw [← div_lt_iff₀ hB]; linarith [le_max_left (max M (J / B)) 0, le_max_right M (J / B)]
    · have : 0 ≤ max (max M (J / B)) 0 + 1 := by linarith [le_max_right (max M (J / B)) 0]
      linarith [mul_nonpos_of_nonneg_of_nonpos this hA]
  · obtain ⟨h1, h2⟩ := h.resolve_left (not_le.2 hA)
    obtain ⟨t, t1, t2⟩ := exists_between (max_lt h1 h2)
    exact ⟨t, (le_max_left _ _).trans_lt t1, (div_lt_iff₀ hB).1 ((le_max_right _ _).trans_lt t1), (lt_div_iff₀ hA).1 t2⟩

theorem _root_.MinimalityExtra.wallForTwoFacesIsLocallyRupert : MinimalityExtra.WallForTwoFacesIsLocallyRupert := by
  intro V n m e z a b d g₁ g₂ g₃ g₄ α β M hV hface hne hnz hmz hme ha hb hd hab hna hnb hnd h12 hd1 hd2 h34 z1 z2 z3 z4 m1 m2 m3 m4 hB hD hw H1 H2
  obtain ⟨t, t1, t2, t3⟩ := exists_between_bounds (J := ⟪e, b - d⟫) hB hD hw
  have front : ∀ g : ℝ³, 0 < ⟪g, z⟫ → -⟪g, e⟫ / ⟪g, z⟫ ≤ M → 0 < ⟪g, e + t • z⟫ := fun g h1 h2 => by
    have := (div_lt_iff₀ h1).1 (h2.trans_lt t1)
    rw [inner_add_right, real_inner_smul_right]; linarith
  have back : ∀ g : ℝ³, ⟪g, z⟫ < 0 → -⟪g, e⟫ / ⟪g, z⟫ ≤ M → ⟪g, e + t • z⟫ < 0 := fun g h1 h2 => by
    have := (div_lt_iff_of_neg h1).1 (h2.trans_lt t1)
    rw [inner_add_right, real_inner_smul_right]; linarith
  obtain ⟨p, p1, p2, p3⟩ := exists_screen (front g₁ z1 m1) (back g₂ z2 m2)
  obtain ⟨q, q1, -, q3⟩ := exists_screen (front g₃ z3 m3) (back g₄ z4 m4)
  have hdep : ∀ v w : ℝ³, ⟪e + t • z, w⟫ - ⟪e + t • z, v⟫ = ⟪e, w - v⟫ + t * ⟪z, w - v⟫ := fun v w => by
    rw [← inner_sub_right, inner_add_left, real_inner_smul_left]
  have neg : ∀ x v w : ℝ³, ⟪x, v - w⟫ = -⟪x, w - v⟫ := fun x v w => by rw [← inner_neg_right, neg_sub]
  refine MinimalityExtra.twoFacesSeenAlongOneOfThemIsLocallyRupert V n m (e + t • z) a b d α β hV hface ?_ ?_ ha hb hd hab hna hnb hnd
    ⟨q, q1, fun v hv h1 h2 => q3 v a (h34 v hv).1 (h34 v hv).2.1 fun h => h2 ((h34 v hv).2.2 h1 h.1 h.2)⟩
    ⟨p, p1, fun v hv h1 h2 => p3 v b (h12 v hv).1 (h12 v hv).2.1 fun h => ?_⟩
    ⟨p, p1, p2 d b hd1 hd2, fun v hv h1 h2 => p3 v b (h12 v hv).1 (h12 v hv).2.1 fun h => ((h12 v hv).2.2 h.1 h.2).elim h1 h2⟩ ?_ ?_ H1 H2
  · rw [inner_add_right, real_inner_smul_right, hne, hnz, mul_zero, add_zero]
  · rw [inner_add_right, real_inner_smul_right, hmz, mul_zero, add_zero]; exact hme
  · rcases (h12 v hv).2.2 h.1 h.2 with rfl | rfl
    · exact h2 rfl
    · exact hnd.ne h1
  · have := hdep a b
    rw [neg z b a] at this
    linarith
  · have := hdep b d
    rw [neg e d b] at this
    linarith

end Minimality.FacePairWall

end
