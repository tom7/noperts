module

public import MinimalityExtra.HubTilt

/-!
# An edge of a hub with an angle of at most 90 degrees

Proof of `RightHubEdgeIsLocallyRupert` of `MinimalityExtra.lean`. With `a = x 1 - x 0` and `p = x 5 - x 0`, a
vertex has three coordinates: along `a`, along the part `F a p` of `p` perpendicular to `a`, and the depth,
along `a × p`. `wedge` uses the angle and `same_side` the faces at `0`. `adj` is about the edges `24` and `36`.
`data` collects what is known about the coordinates and `views` about the shadows. The planar part of the proof
is in `HubTilt.lean`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

namespace HubEdge

open MinimalityExtra.PlaneView HubRim HubTilt

/-! ### Coordinates along `a`, along the part `F` of `p` perpendicular to `a`, and along `a × p` -/

noncomputable def F (a p : ℝ³) : ℝ³ := ⟪a, a⟫ • p - ⟪a, p⟫ • a

theorem inner_F (a p y : ℝ³) : ⟪F a p, y⟫ = ⟪a, a⟫ * ⟪p, y⟫ - ⟪a, p⟫ * ⟪a, y⟫ := by
  simp [F, inner_sub_left, inner_smul_left]

theorem F_self (a p : ℝ³) : ⟪F a p, a⟫ = 0 := by
  rw [inner_F, real_inner_comm a p]; ring

theorem inner3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem cross_apply (a b : ℝ³) : cross a b 0 = a 1 * b 2 - a 2 * b 1 ∧
    cross a b 1 = a 2 * b 0 - a 0 * b 2 ∧ cross a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross]

theorem det_coord (a p y z : ℝ³) :
    ⟪a, a⟫ * Minimality.det3 y z (cross a p) = ⟪a, y⟫ * ⟪F a p, z⟫ - ⟪F a p, y⟫ * ⟪a, z⟫ := by
  rw [Minimality.det3_expand, inner_F, inner_F]
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem inner_coord (a p m y : ℝ³) :
    ⟪a, a⟫ * ⟪cross a p, cross a p⟫ * ⟪m, y⟫ =
      ⟪cross a p, cross a p⟫ * ⟪m, a⟫ * ⟪a, y⟫ + ⟪m, F a p⟫ * ⟪F a p, y⟫ +
        ⟪a, a⟫ * ⟪m, cross a p⟫ * ⟪cross a p, y⟫ := by
  rw [real_inner_comm (F a p) m, inner_F, inner_F]
  simp only [inner3, (cross_apply a p).1, (cross_apply a p).2.1, (cross_apply a p).2.2]; ring

theorem det_swap_inner (e w w' n L : ℝ³) (h1 : ⟪n, L⟫ = 0) (h2 : ⟪e, L⟫ = 0) :
    Minimality.det3 e w n * ⟪L, w'⟫ = Minimality.det3 e w' n * ⟪L, w⟫ := by
  have : Minimality.det3 e w n * ⟪L, w'⟫ - Minimality.det3 e w' n * ⟪L, w⟫ =
      ⟪n, L⟫ * Minimality.det3 w w' e - Minimality.det3 w w' n * ⟪e, L⟫ := by
    simp only [Minimality.det3_expand]
    simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [h1, h2] at this
  linarith

/-! ### Real algebra -/

/-- The two faces at the edge `a` make an angle of at most 90 degrees: all other vertices are on one
side of `a` in the view, and the two faces are on different sides of the plane. -/
theorem wedge {T M1 M2 M1' M2' f4 h4 f6 h6 : ℝ} (hT : 0 < T) (h1 : M1 < 0) (h1' : M1' < 0)
    (hm : T * (M1 * M1') + M2 * M2' ≤ 0) (e4 : M1 * f4 + M2 * h4 = 0) (l4 : M1' * f4 + M2' * h4 < 0)
    (e6 : M1' * f6 + M2' * h6 = 0) (l6 : M1 * f6 + M2 * h6 < 0) :
    h4 * h6 < 0 ∧ 0 < f4 ∧ 0 < f6 ∧ ∀ f h, M1 * f + M2 * h < 0 → M1' * f + M2' * h < 0 → 0 < f := by
  have h2 : M2 * M2' < 0 := by linarith only [hm, mul_pos hT (mul_pos_of_neg_of_neg h1 h1')]
  have key : ∀ f h, M1 * f + M2 * h ≤ 0 → M1' * f + M2' * h ≤ 0 →
      (M1 * f + M2 * h < 0 ∨ M1' * f + M2' * h < 0) → 0 < f := by
    intro f h a b c
    by_contra hf
    push Not at hf
    have a1 := mul_nonneg_of_nonpos_of_nonpos h1.le hf
    have b1 := mul_nonneg_of_nonpos_of_nonpos h1'.le hf
    have a2 : M2 * h ≤ 0 := by linarith
    have b2 : M2' * h ≤ 0 := by linarith
    have a3 := mul_nonneg_of_nonpos_of_nonpos a2 b2
    have a4 : M2 * h * (M2' * h) = M2 * M2' * h ^ 2 := by ring
    have a5 : h = 0 := by
      by_contra h0
      have := mul_neg_of_neg_of_pos h2 (pow_pos (abs_pos.2 h0) 2)
      rw [sq_abs] at this
      linarith
    subst a5
    rcases c with c | c <;> linarith
  have p4 := key f4 h4 e4.le l4.le (Or.inr l4)
  have p6 := key f6 h6 l6.le e6.le (Or.inl l6)
  refine ⟨?_, p4, p6, fun f h a b => key f h a.le b.le (Or.inl a)⟩
  have a1 : 0 < M2 * h4 := by linarith [mul_neg_of_neg_of_pos h1 p4]
  have a2 : 0 < M2' * h6 := by linarith [mul_neg_of_neg_of_pos h1' p6]
  have a3 : M2 * h4 * (M2' * h6) = M2 * M2' * (h4 * h6) := by ring
  have := mul_pos a1 a2
  by_contra h0
  push Not at h0
  linarith only [this, mul_nonpos_of_nonpos_of_nonneg h2.le h0]

/-- The vertices `2` and `4` are on the same side of the plane through `0`, `1`, `5`. -/
theorem same_side {n1 n2 n3 k1 k2 k3 t2 f2 h2 t4 f4 h4 t5 f5 : ℝ} (f2p : 0 < f2) (f4p : 0 < f4)
    (f5p : 0 < f5) (hh : h4 ≠ 0) (hn1 : n1 < 0) (hk1 : k1 < 0) (a2 : n1 * t2 + n2 * f2 + n3 * h2 = 0)
    (a4 : n1 * t4 + n2 * f4 + n3 * h4 = 0) (a5 : n1 * t5 + n2 * f5 < 0)
    (b2 : k1 * t2 + k2 * f2 + k3 * h2 = 0) (b5 : k1 * t5 + k2 * f5 = 0)
    (b4 : k1 * t4 + k2 * f4 + k3 * h4 < 0) : 0 < h4 * h2 := by
  by_contra h0
  push Not at h0
  obtain ⟨tq, htq⟩ : ∃ tq, tq = h4 ^ 2 * t2 - h4 * h2 * t4 := ⟨_, rfl⟩
  obtain ⟨fq, hfq⟩ : ∃ fq, fq = h4 ^ 2 * f2 - h4 * h2 * f4 := ⟨_, rfl⟩
  have hfp : 0 < fq := by
    have : 0 < h4 ^ 2 := by positivity
    rw [hfq]; linarith only [mul_pos this f2p, mul_nonneg (neg_nonneg.2 h0) f4p.le]
  have q1 : n1 * tq + n2 * fq = 0 := by
    rw [htq, hfq]; linear_combination h4 ^ 2 * a2 - h4 * h2 * a4
  have q2 : k1 * tq + k2 * fq ≤ 0 := by
    have : k1 * tq + k2 * fq = -(h4 * h2) * (k1 * t4 + k2 * f4 + k3 * h4) := by
      rw [htq, hfq]; linear_combination h4 ^ 2 * b2
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) b4.le
  have r1 : n1 * (t5 * fq - tq * f5) < 0 := by
    have : n1 * (t5 * fq - tq * f5) = fq * (n1 * t5 + n2 * f5) := by linear_combination -f5 * q1
    rw [this]; exact mul_neg_of_pos_of_neg hfp a5
  have r2 : k1 * (t5 * fq - tq * f5) ≥ 0 := by
    have : k1 * (t5 * fq - tq * f5) = -(f5 * (k1 * tq + k2 * fq)) := by linear_combination fq * b5
    rw [this]; nlinarith only [f5p, q2]
  have z : 0 < t5 * fq - tq * f5 := by
    by_contra h
    push Not at h
    linarith [mul_nonneg_of_nonpos_of_nonpos hn1.le h]
  linarith [mul_neg_of_neg_of_pos hk1 z]

/-! ### Two neighbors `j` and `k` on one side of the plane -/

section Pair

variable {x : Fin 7 → ℝ³}

theorem _root_.MinimalityExtra.IsOuterNormal.eq {t : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x t m) {i j : Fin 7}
    (hi : i ∈ t) (hj : j ∈ t) : ⟪m, x j - x i⟫ = 0 := by
  rw [inner_sub_right, ((h i hi j).1 hj), sub_self]

theorem _root_.MinimalityExtra.IsOuterNormal.lt {t : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x t m) {i j : Fin 7}
    (hi : i ∈ t) (hj : j ∉ t) : ⟪m, x j - x i⟫ < 0 := by
  rw [inner_sub_right]; linarith [(h i hi j).2 hj]

/-- If `N` is perpendicular to `y` and `z`, it is parallel to `y × z`. -/
theorem det_normal {N y z : ℝ³} (h1 : ⟪N, y⟫ = 0) (h2 : ⟪N, z⟫ = 0) (u a : ℝ³) :
    Minimality.det3 y z u * ⟪N, a⟫ = Minimality.det3 y z a * ⟪N, u⟫ := by
  have : Minimality.det3 y z u * ⟪N, a⟫ - Minimality.det3 y z a * ⟪N, u⟫ =
      ⟪N, z⟫ * Minimality.det3 y a u - ⟪N, y⟫ * Minimality.det3 z a u := by
    simp only [Minimality.det3_expand, inner3]; ring
  rw [h1, h2] at this
  linarith

/-- In a generic view with `01` on the rim, the edge from `j` to `k` is a side of the shadow, or one of `j`,
`k` is not on the rim. -/
theorem adj {u m N N' : ℝ³} {j k : Fin 7} (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hjk : j ≠ k)
    (hgen : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → Minimality.det3 (x b - x a) (x c - x a) u ≠ 0)
    (h01 : IsSide x u 0 1) (hm : IsOuterNormal x {0, 1, k} m) (hN : IsOuterNormal x {0, j, k} N)
    (hN' : IsOuterNormal x {1, j, k} N') : Adj (IsSide x u) j k := by
  by_cases hopp : ⟪N, u⟫ * ⟪N', u⟫ < 0
  · -- one face at the edge is visible, the other one is hidden
    obtain ⟨L, hL⟩ : ∃ L, L = ⟪N', u⟫ ^ 2 • N + (-(⟪N, u⟫ * ⟪N', u⟫)) • N' := ⟨_, rfl⟩
    have hN'0 : ⟪N', u⟫ ≠ 0 := by intro h; simp [h] at hopp
    have hLn : ⟪u, L⟫ = 0 := by
      rw [real_inner_comm, hL, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
    have hLk : ⟪x k - x j, L⟫ = 0 := by
      rw [real_inner_comm, hL, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hN.eq (by simp) (by simp), hN'.eq (by simp) (by simp)]; ring
    have hLv : ∀ v, v ≠ j → v ≠ k → ⟪L, x v - x j⟫ < 0 := by
      intro v h1 h2
      rw [hL, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have p1 : 0 < ⟪N', u⟫ ^ 2 := by positivity
      have a1 : ⟪N, x v - x j⟫ ≤ 0 := by
        by_cases h : v = 0
        · exact (hN.eq (by simp) (by simp [h])).le
        · exact (hN.lt (by simp) (by simp [h, h1, h2])).le
      have a2 : ⟪N', x v - x j⟫ ≤ 0 := by
        by_cases h : v = 1
        · exact (hN'.eq (by simp) (by simp [h])).le
        · exact (hN'.lt (by simp) (by simp [h, h1, h2])).le
      by_cases h : v = 0
      · have a3 : ⟪N', x v - x j⟫ < 0 := hN'.lt (by simp) (by simp [h, hj0.symm, hk0.symm])
        linarith only [mul_nonpos_of_nonneg_of_nonpos p1.le a1, mul_neg_of_pos_of_neg (neg_pos.2 hopp) a3]
      · have a3 : ⟪N, x v - x j⟫ < 0 := hN.lt (by simp) (by simp [h, h1, h2])
        linarith only [mul_neg_of_pos_of_neg p1 a3, mul_nonpos_of_nonneg_of_nonpos (neg_pos.2 hopp).le a2]
    have same : ∀ v, v ≠ j → v ≠ k → 0 < Minimality.det3 (x k - x j) (x v - x j) u *
        Minimality.det3 (x k - x j) (x 0 - x j) u := by
      intro v h1 h2
      have h3 := det_swap_inner (x k - x j) (x v - x j) (x 0 - x j) u L hLn hLk
      have h4 := hLv v h1 h2
      have h5 := hLv 0 hj0.symm hk0.symm
      have h6 := hgen j k v hjk h1.symm h2.symm
      have h7 : 0 < Minimality.det3 (x k - x j) (x v - x j) u ^ 2 * ⟪L, x 0 - x j⟫ * ⟪L, x v - x j⟫ := by
        rw [mul_assoc]; exact mul_pos (by positivity) (mul_pos_of_neg_of_neg h5 h4)
      have h8 : Minimality.det3 (x k - x j) (x v - x j) u ^ 2 * ⟪L, x 0 - x j⟫ * ⟪L, x v - x j⟫ =
          (Minimality.det3 (x k - x j) (x v - x j) u * Minimality.det3 (x k - x j) (x 0 - x j) u) *
            ⟪L, x v - x j⟫ ^ 2 := by
        linear_combination Minimality.det3 (x k - x j) (x v - x j) u * ⟪L, x v - x j⟫ * h3
      rw [h8] at h7
      exact pos_of_mul_pos_left h7 (sq_nonneg _)
    rcases lt_or_ge 0 (Minimality.det3 (x k - x j) (x 0 - x j) u) with h | h
    · exact Or.inl ⟨hjk, fun v h1 h2 => pos_of_mul_pos_left (same v h1 h2) h.le⟩
    · refine Or.inr (Or.inl ⟨hjk.symm, fun v h1 h2 => ?_⟩)
      rw [det3_flip]
      have := neg_of_mul_pos_left (same v h2 h1) h
      linarith
  · -- both are visible or both are hidden
    right; right
    have a1 : ∀ v (y : ℝ³), ⟪y, x v - x 0⟫ = ⟪y, x v - x 1⟫ + ⟪y, x 1 - x 0⟫ := fun v y => by
      rw [← inner_add_right]; congr 1; abel
    have N1 : ⟪N, x 1 - x 0⟫ < 0 := hN.lt (by simp) (by simp [hj1.symm, hk1.symm])
    have N1' : 0 < ⟪N', x 1 - x 0⟫ := by
      have := hN'.lt (i := 1) (j := 0) (by simp) (by simp [hj0.symm, hk0.symm])
      rw [← neg_sub, inner_neg_right] at this; linarith
    have u1 := det_normal (hN.eq (i := 0) (j := j) (by simp) (by simp))
      (hN.eq (i := 0) (j := k) (by simp) (by simp)) u (x 1 - x 0)
    have u2 := det_normal (hN'.eq (i := 1) (j := j) (by simp) (by simp))
      (hN'.eq (i := 1) (j := k) (by simp) (by simp)) u (x 1 - x 0)
    have e : Minimality.det3 (x j - x 1) (x k - x 1) (x 1 - x 0) =
        Minimality.det3 (x j - x 0) (x k - x 0) (x 1 - x 0) := by
      simp only [Minimality.det3_expand, PiLp.sub_apply]; ring
    rw [e] at u2
    have g0 := hgen 0 j k hj0.symm hk0.symm hjk
    have g1 := hgen 1 j k hj1.symm hk1.symm hjk
    have hH : Minimality.det3 (x j - x 0) (x k - x 0) (x 1 - x 0) ≠ 0 := by
      intro h
      have h1 := det_normal (hm.eq (i := 0) (j := 1) (by simp) (by simp))
        (hm.eq (i := 0) (j := k) (by simp) (by simp)) u (x j - x 0)
      have h2 : Minimality.det3 (x 1 - x 0) (x k - x 0) (x j - x 0) =
          -Minimality.det3 (x j - x 0) (x k - x 0) (x 1 - x 0) := by
        simp only [Minimality.det3_expand]; ring
      rw [h2, h, neg_zero, zero_mul] at h1
      exact mul_ne_zero (hgen 0 1 k (by decide) hk0.symm hk1.symm)
        (hm.lt (i := 0) (j := j) (by simp) (by simp [hj0, hj1, hjk])).ne h1
    have prod : Minimality.det3 (x j - x 0) (x k - x 0) u * Minimality.det3 (x j - x 1) (x k - x 1) u < 0 := by
      refine lt_of_le_of_ne ?_ (mul_ne_zero g0 g1)
      by_contra h
      push Not at h
      have h1 := mul_pos h (mul_pos (neg_pos.2 N1) N1')
      have h2 := mul_nonneg (sq_nonneg (Minimality.det3 (x j - x 0) (x k - x 0) (x 1 - x 0))) (not_lt.1 hopp)
      have h3 : Minimality.det3 (x j - x 0) (x k - x 0) u * Minimality.det3 (x j - x 1) (x k - x 1) u *
          (-⟪N, x 1 - x 0⟫ * ⟪N', x 1 - x 0⟫) =
          -(Minimality.det3 (x j - x 0) (x k - x 0) (x 1 - x 0) ^ 2 * (⟪N, u⟫ * ⟪N', u⟫)) := by
        linear_combination -(Minimality.det3 (x j - x 1) (x k - x 1) u * ⟪N', x 1 - x 0⟫) * u1 -
          Minimality.det3 (x j - x 0) (x k - x 0) (x 1 - x 0) * ⟪N, u⟫ * u2
      linarith
    have r : ∀ a b c : Fin 7, Minimality.det3 (x b - x a) (x c - x a) u =
        -Minimality.det3 (x c - x a) (x b - x a) u := fun a b c => by
      simp only [Minimality.det3_expand]; ring
    rcases mul_neg_iff.1 prod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl fun s => not_isSide_of_inside (a := 0) (b := 1) (c := k) (h01.2 j hj0 hj1) ?_ ?_
      · rw [r]; linarith
      · rwa [det3_rotate]
    · refine Or.inr fun s => not_isSide_of_inside (a := 0) (b := 1) (c := j) (h01.2 k hk0 hk1) h2 ?_ 
      rw [det3_rotate, r]; linarith

theorem lagrange (y z M : ℝ³) : ⟪y, y⟫ * ⟪M, z⟫ - ⟪y, z⟫ * ⟪M, y⟫ = Minimality.det3 y z (cross y M) := by
  simp only [Minimality.det3_expand, inner3, (cross_apply y M).1, (cross_apply y M).2.1,
    (cross_apply y M).2.2]
  ring

/-- No three vertices are collinear, since there are enough faces. -/
theorem cross_ne_zero {F : Finset (Finset (Fin 7))} (hF : ∀ s ∈ F, ∃ M, IsOuterNormal x s M) {a b c : Fin 7}
    (hab : x a ≠ x b) (hac : x a ≠ x c) (hbc : x b ≠ x c)
    (h : (∃ s ∈ F, a ∈ s ∧ b ∈ s ∧ c ∉ s) ∨ (∃ s ∈ F, a ∈ s ∧ c ∈ s ∧ b ∉ s) ∨
      (∃ s ∈ F, b ∈ s ∧ c ∈ s ∧ a ∉ s) ∨ ((∃ s ∈ F, a ∈ s ∧ b ∉ s ∧ c ∉ s) ∧
        (∃ s ∈ F, b ∈ s ∧ a ∉ s ∧ c ∉ s) ∧ (∃ s ∈ F, c ∈ s ∧ a ∉ s ∧ b ∉ s))) :
    Minimality.cross (x b - x a) (x c - x a) ≠ 0 := by
  intro h0
  have hY : 0 < ⟪x b - x a, x b - x a⟫ := real_inner_self_pos.2 (sub_ne_zero.2 hab.symm)
  -- `x c - x a` is `r` times `x b - x a`
  have key : ∀ M : ℝ³, ⟪x b - x a, x b - x a⟫ * ⟪M, x c - x a⟫ =
      ⟪x b - x a, x c - x a⟫ * ⟪M, x b - x a⟫ := by
    intro M
    have e : ⟪x b - x a, x b - x a⟫ * ⟪M, x c - x a⟫ - ⟪x b - x a, x c - x a⟫ * ⟪M, x b - x a⟫ =
        Minimality.det3 (x b - x a) (x c - x a) (cross (x b - x a) M) := lagrange _ _ _
    rw [Minimality.det3, h0, inner_zero_left] at e
    linarith
  have sub : ∀ M : ℝ³, ⟪M, x c - x b⟫ = ⟪M, x c - x a⟫ - ⟪M, x b - x a⟫ := fun M => by
    rw [← inner_sub_right]; congr 1; abel
  have sub' : ∀ M : ℝ³, ∀ i j : Fin 7, ⟪M, x i - x j⟫ = -⟪M, x j - x i⟫ := fun M i j => by
    rw [← inner_neg_right, neg_sub]
  generalize ⟪x b - x a, x b - x a⟫ = Y at *
  generalize ⟪x b - x a, x c - x a⟫ = r at *
  rcases h with ⟨s, hs, h1, h2, h3⟩ | ⟨s, hs, h1, h2, h3⟩ | ⟨s, hs, h1, h2, h3⟩ |
    ⟨⟨s, hs, h1, h2, h3⟩, ⟨s', hs', h1', h2', h3'⟩, ⟨s'', hs'', h1'', h2'', h3''⟩⟩
  · obtain ⟨M, hM⟩ := hF s hs
    have := key M
    rw [hM.eq h1 h2, mul_zero] at this
    exact (mul_neg_of_pos_of_neg hY (hM.lt h1 h3)).ne this
  · obtain ⟨M, hM⟩ := hF s hs
    have e := key M
    rw [hM.eq h1 h2, mul_zero] at e
    have hr : r = 0 := (mul_eq_zero.1 e.symm).resolve_right (hM.lt h1 h3).ne
    have := key (x c - x a)
    rw [hr, zero_mul] at this
    exact mul_ne_zero hY.ne' (inner_self_ne_zero.2 (sub_ne_zero.2 hac.symm)) this
  · obtain ⟨M, hM⟩ := hF s hs
    have e := key M
    have e1 := hM.eq h1 h2
    have e2 := hM.lt h1 h3
    rw [sub] at e1
    rw [sub'] at e2
    have hr : r = Y := by
      have : (Y - r) * ⟪M, x b - x a⟫ = 0 := by linear_combination e - Y * e1
      linarith [(mul_eq_zero.1 this).resolve_right (by intro h; linarith : ⟪M, x b - x a⟫ ≠ 0)]
    have h4 : ⟪x c - x b, x c - x b⟫ = 0 := by
      refine (mul_eq_zero.1 (?_ : Y * _ = 0)).resolve_left hY.ne'
      have h5 := key (x c - x b)
      rw [hr] at h5
      rw [sub]; linear_combination h5
    exact inner_self_ne_zero.2 (sub_ne_zero.2 hbc.symm) h4
  · obtain ⟨M, hM⟩ := hF s hs
    obtain ⟨M', hM'⟩ := hF s' hs'
    obtain ⟨M'', hM''⟩ := hF s'' hs''
    have a1 := hM.lt h1 h2
    have a2 := hM.lt h1 h3
    have b1 := hM'.lt h1' h2'
    have b2 := hM'.lt h1' h3'
    have c1 := hM''.lt h1'' h2''
    have c2 := hM''.lt h1'' h3''
    rw [sub'] at b1 c1 c2
    rw [sub] at b2 c2
    have r0 : 0 < r := by
      by_contra hr
      push Not at hr
      linarith [key M, mul_neg_of_pos_of_neg hY a2, mul_nonneg_of_nonpos_of_nonpos hr a1.le]
    have r1 : r < Y := by
      by_contra hr
      push Not at hr
      linarith [key M', mul_lt_mul_of_pos_left (by linarith : ⟪M', x c - x a⟫ < ⟪M', x b - x a⟫) hY,
        mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ ⟪M', x b - x a⟫)]
    linarith [key M'', mul_lt_mul_of_pos_left (by linarith : ⟪M'', x b - x a⟫ < ⟪M'', x c - x a⟫) r0,
      mul_lt_mul_of_pos_right r1 (by linarith : 0 < ⟪M'', x c - x a⟫)]

end Pair

/-! ### The coordinates of the vertices -/

section Coord

variable (x : Fin 7 → ℝ³)

noncomputable def T : ℝ := ⟪x 1 - x 0, x 1 - x 0⟫

noncomputable def C : ℝ := ⟪cross (x 1 - x 0) (x 5 - x 0), cross (x 1 - x 0) (x 5 - x 0)⟫

noncomputable def t (v : Fin 7) : ℝ := ⟪x 1 - x 0, x v - x 0⟫

noncomputable def f (v : Fin 7) : ℝ := ⟪F (x 1 - x 0) (x 5 - x 0), x v - x 0⟫

noncomputable def h (v : Fin 7) : ℝ := ⟪cross (x 1 - x 0) (x 5 - x 0), x v - x 0⟫

/-- The vector of a direction. -/
noncomputable def vec (g : Dir) : ℝ³ := (g.p * C x) • (x 1 - x 0) + g.q • F (x 1 - x 0) (x 5 - x 0) +
  (g.r * T x) • cross (x 1 - x 0) (x 5 - x 0)

/-- The eight faces that are used. -/
def hubFaces : Finset (Finset (Fin 7)) :=
  {{0, 1, 4}, {0, 1, 6}, {0, 4, 2}, {0, 2, 5}, {0, 5, 3}, {0, 3, 6}, {1, 2, 4}, {1, 3, 6}}

/-- The assumptions of `RightHubEdgeIsLocallyRupert`. -/
def Hub : Prop := ∃ m m' : ℝ³, IsOuterNormal x {0, 1, 4} m ∧ IsOuterNormal x {0, 1, 6} m' ∧ ⟪m, m'⟫ ≤ 0 ∧
  ∀ s ∈ hubFaces, ∃ l, IsOuterNormal x s l

variable {x}

theorem sub_t (a b : Fin 7) : ⟪x 1 - x 0, x b - x a⟫ = t x b - t x a := by
  rw [t, t, ← inner_sub_right]; congr 1; abel

theorem sub_f (a b : Fin 7) : ⟪F (x 1 - x 0) (x 5 - x 0), x b - x a⟫ = f x b - f x a := by
  rw [f, f, ← inner_sub_right]; congr 1; abel

theorem sub_h (a b : Fin 7) : ⟪cross (x 1 - x 0) (x 5 - x 0), x b - x a⟫ = h x b - h x a := by
  rw [h, h, ← inner_sub_right]; congr 1; abel

theorem det_a (a p y z : ℝ³) : ⟪cross a p, cross a p⟫ * Minimality.det3 y z a =
    ⟪F a p, y⟫ * ⟪cross a p, z⟫ - ⟪cross a p, y⟫ * ⟪F a p, z⟫ := by
  rw [Minimality.det3_expand, inner_F, inner_F]
  simp only [inner3, (cross_apply a p).1, (cross_apply a p).2.1, (cross_apply a p).2.2]; ring

theorem det_F (a p y z : ℝ³) : Minimality.det3 y z (F a p) =
    ⟪cross a p, y⟫ * ⟪a, z⟫ - ⟪a, y⟫ * ⟪cross a p, z⟫ := by
  rw [Minimality.det3_expand]
  simp only [F, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner3, (cross_apply a p).1,
    (cross_apply a p).2.1, (cross_apply a p).2.2]; ring

theorem det_vec (g : Dir) (a b v : Fin 7) :
    Minimality.det3 (x b - x a) (x v - x a) (vec x g) = E (t x) (f x) (h x) g a b v := by
  have h1 := det_a (x 1 - x 0) (x 5 - x 0) (x b - x a) (x v - x a)
  have h2 := det_F (x 1 - x 0) (x 5 - x 0) (x b - x a) (x v - x a)
  have h3 : T x * Minimality.det3 (x b - x a) (x v - x a) (cross (x 1 - x 0) (x 5 - x 0)) =
      (t x b - t x a) * (f x v - f x a) - (f x b - f x a) * (t x v - t x a) := by
    rw [← sub_t, ← sub_f, ← sub_f, ← sub_t]
    exact det_coord (x 1 - x 0) (x 5 - x 0) (x b - x a) (x v - x a)
  simp only [sub_t, sub_f, sub_h] at h1 h2
  have e : Minimality.det3 (x b - x a) (x v - x a) (vec x g) =
      g.p * (C x * Minimality.det3 (x b - x a) (x v - x a) (x 1 - x 0)) +
      g.q * Minimality.det3 (x b - x a) (x v - x a) (F (x 1 - x 0) (x 5 - x 0)) +
      g.r * (T x * Minimality.det3 (x b - x a) (x v - x a) (cross (x 1 - x 0) (x 5 - x 0))) := by
    simp only [Minimality.det3, vec, inner_add_right, real_inner_smul_right]; ring
  rw [e, C, h1, h2, h3]
  simp only [HubTilt.E, K₁, K₂, J]

theorem dep_vec (g : Dir) (i j : Fin 7) : ⟪x j - x i, vec x g⟫ =
    dep (t x) (f x) (h x) (C x) (T x) g j - dep (t x) (f x) (h x) (C x) (T x) g i := by
  rw [real_inner_comm]
  simp only [vec, inner_add_left, real_inner_smul_left, sub_t, sub_f, sub_h, dep]
  ring

theorem Hub.inj (H : Hub x) {a b : Fin 7} (hab : a ≠ b) : x a ≠ x b := by
  obtain ⟨-, -, -, -, -, hf⟩ := H
  have : ∀ a b : Fin 7, a ≠ b → ∃ s ∈ hubFaces, a ∈ s ∧ b ∉ s ∨ b ∈ s ∧ a ∉ s := by decide
  obtain ⟨s, hs, h⟩ := this a b hab
  obtain ⟨M, hM⟩ := hf s hs
  intro e
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hM.lt h1 h2
    rw [e, sub_self, inner_zero_right] at this; exact lt_irrefl _ this
  · have := hM.lt h1 h2
    rw [e, sub_self, inner_zero_right] at this; exact lt_irrefl _ this

/-- A face contains `a` and `b`, but not `c`. -/
def Two (a b c : Fin 7) : Prop := ∃ s ∈ hubFaces, a ∈ s ∧ b ∈ s ∧ c ∉ s

/-- A face contains `a`, but not `b` or `c`. -/
def One (a b c : Fin 7) : Prop := ∃ s ∈ hubFaces, a ∈ s ∧ b ∉ s ∧ c ∉ s

instance (a b c : Fin 7) : Decidable (Two a b c) := by unfold Two; infer_instance

instance (a b c : Fin 7) : Decidable (One a b c) := by unfold One; infer_instance

theorem Hub.cross_ne (H : Hub x) {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Minimality.cross (x b - x a) (x c - x a) ≠ 0 := by
  refine cross_ne_zero H.choose_spec.choose_spec.2.2.2 (H.inj hab) (H.inj hac) (H.inj hbc) ?_
  exact (by decide +kernel : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
    Two a b c ∨ Two a c b ∨ Two b c a ∨ (One a b c ∧ One b a c ∧ One c a b)) a b c hab hac hbc

theorem Hub.data (H : Hub x) : Data (t x) (f x) (h x) (C x) (T x) := by
  have H' := H
  obtain ⟨m, m', hm, hm', hang, hf⟩ := H'
  obtain ⟨N, hN⟩ := hf {0, 4, 2} (by decide)
  obtain ⟨K, hK⟩ := hf {0, 2, 5} (by decide)
  obtain ⟨K', hK'⟩ := hf {0, 5, 3} (by decide)
  obtain ⟨N', hN'⟩ := hf {0, 3, 6} (by decide)
  have hT : 0 < T x := real_inner_self_pos.2 (sub_ne_zero.2 (H.inj (by decide)))
  have hC : 0 < C x := by
    refine real_inner_self_pos.2 fun h0 => H.cross_ne (a := 0) (b := 1) (c := 5) (by decide) (by decide) (by decide) ?_
    exact h0
  have h5 : h x 5 = 0 := by
    simp [h, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have h1 : h x 1 = 0 := by
    simp [h, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hTC := mul_pos hT hC
  -- coordinates of the normals
  have coord : ∀ (M : ℝ³) v, C x * ⟪M, x 1 - x 0⟫ * t x v + ⟪M, F (x 1 - x 0) (x 5 - x 0)⟫ * f x v +
      T x * ⟪M, cross (x 1 - x 0) (x 5 - x 0)⟫ * h x v = T x * C x * ⟪M, x v - x 0⟫ :=
    fun M v => (inner_coord (x 1 - x 0) (x 5 - x 0) M (x v - x 0)).symm
  have facet0 : ∀ {s : Finset (Fin 7)} {M : ℝ³}, IsOuterNormal x s M → 0 ∈ s → ∀ v,
      (v ∈ s → C x * ⟪M, x 1 - x 0⟫ * t x v + ⟪M, F (x 1 - x 0) (x 5 - x 0)⟫ * f x v +
        T x * ⟪M, cross (x 1 - x 0) (x 5 - x 0)⟫ * h x v = 0) ∧
      (v ∉ s → C x * ⟪M, x 1 - x 0⟫ * t x v + ⟪M, F (x 1 - x 0) (x 5 - x 0)⟫ * f x v +
        T x * ⟪M, cross (x 1 - x 0) (x 5 - x 0)⟫ * h x v < 0) := by
    intro s M hM h0 v
    rw [coord]
    exact ⟨fun h => by rw [hM.eq h0 h, mul_zero], fun h => mul_neg_of_pos_of_neg hTC (hM.lt h0 h)⟩
  have m1 : ⟪m, x 1 - x 0⟫ = 0 := hm.eq (by simp) (by simp)
  have m1' : ⟪m', x 1 - x 0⟫ = 0 := hm'.eq (by simp) (by simp)
  have mF : ∀ M : ℝ³, ⟪M, x 1 - x 0⟫ = 0 → ⟪M, x 5 - x 0⟫ < 0 →
      ⟪M, F (x 1 - x 0) (x 5 - x 0)⟫ < 0 := by
    intro M e1 e2
    rw [real_inner_comm, inner_F, real_inner_comm M, real_inner_comm M, e1]
    rw [mul_zero, sub_zero]
    exact mul_neg_of_pos_of_neg hT e2
  have mang : T x * (⟪m, F (x 1 - x 0) (x 5 - x 0)⟫ * ⟪m', F (x 1 - x 0) (x 5 - x 0)⟫) +
      (T x * ⟪m, cross (x 1 - x 0) (x 5 - x 0)⟫) * (T x * ⟪m', cross (x 1 - x 0) (x 5 - x 0)⟫) ≤ 0 := by
    have e := inner_coord (x 1 - x 0) (x 5 - x 0) m m'
    rw [m1, real_inner_comm m' (F _ _), real_inner_comm m' (cross _ _)] at e
    have h := mul_nonpos_of_nonneg_of_nonpos (mul_pos hT hTC).le hang
    simp only [T, C] at h ⊢
    linear_combination h - ⟪x 1 - x 0, x 1 - x 0⟫ * e
  have w4 := (facet0 hm (by simp) 4).1 (by simp)
  have w4' := (facet0 hm' (by simp) 4).2 (by decide)
  have w6 := (facet0 hm (by simp) 6).2 (by decide)
  have w6' := (facet0 hm' (by simp) 6).1 (by simp)
  have wv := fun v (hv : v ∉ ({0, 1, 4} : Finset (Fin 7))) => (facet0 hm (by simp) v).2 hv
  have wv' := fun v (hv : v ∉ ({0, 1, 6} : Finset (Fin 7))) => (facet0 hm' (by simp) v).2 hv
  simp only [m1, m1', mul_zero, zero_mul, zero_add] at w4 w4' w6 w6' wv wv'
  obtain ⟨h46, f4, f6, hfpos⟩ := wedge hT (mF m m1 (hm.lt (by simp) (by decide)))
    (mF m' m1' (hm'.lt (by simp) (by decide))) mang w4 w4' w6' w6
  have f2 := hfpos _ _ (wv 2 (by decide)) (wv' 2 (by decide))
  have f3 := hfpos _ _ (wv 3 (by decide)) (wv' 3 (by decide))
  have f5 := hfpos _ _ (wv 5 (by decide)) (wv' 5 (by decide))
  have neg1 : ∀ {s : Finset (Fin 7)} {M : ℝ³}, IsOuterNormal x s M → 0 ∈ s → 1 ∉ s →
      C x * ⟪M, x 1 - x 0⟫ < 0 := fun hM h0 h1 => mul_neg_of_pos_of_neg hC (hM.lt h0 h1)
  have s5 := (facet0 hN (by simp) 5).2 (by decide)
  have s5' := (facet0 hN' (by simp) 5).2 (by decide)
  have t5 := (facet0 hK (by simp) 5).1 (by simp)
  have t5' := (facet0 hK' (by simp) 5).1 (by simp)
  rw [h5, mul_zero, add_zero] at s5 s5' t5 t5'
  have h42 := same_side f2 f4 f5 (left_ne_zero_of_mul h46.ne) (neg1 hN (by simp) (by decide))
    (neg1 hK (by simp) (by decide)) ((facet0 hN (by simp) 2).1 (by simp))
    ((facet0 hN (by simp) 4).1 (by simp)) s5 ((facet0 hK (by simp) 2).1 (by simp)) t5
    ((facet0 hK (by simp) 4).2 (by decide))
  have h63 := same_side f3 f6 f5 (right_ne_zero_of_mul h46.ne) (neg1 hN' (by simp) (by decide))
    (neg1 hK' (by simp) (by decide)) ((facet0 hN' (by simp) 3).1 (by simp))
    ((facet0 hN' (by simp) 6).1 (by simp)) s5' ((facet0 hK' (by simp) 3).1 (by simp)) t5'
    ((facet0 hK' (by simp) 6).2 (by decide))
  refine ⟨hT, hC, by simp [t], by simp [f], by simp [h], rfl, F_self _ _, h1, h5, ?_, h46, h42, h63, ?_, ?_⟩
  · intro v hv0 hv1
    fin_cases v
    · exact absurd rfl hv0
    · exact absurd rfl hv1
    exacts [f2, f3, f4, f5, f6]
  · intro s hs
    obtain ⟨M, hM⟩ := hf s hs
    obtain ⟨i, hi⟩ : s.Nonempty := (by decide +kernel : ∀ s ∈ hubFaces, s.Nonempty) s hs
    refine ⟨C x * ⟪M, x 1 - x 0⟫, ⟪M, F (x 1 - x 0) (x 5 - x 0)⟫,
      T x * ⟪M, cross (x 1 - x 0) (x 5 - x 0)⟫, T x * C x * ⟪M, x i - x 0⟫, fun v => ?_⟩
    rw [coord]
    have e : ⟪M, x v - x 0⟫ = ⟪M, x v - x i⟫ + ⟪M, x i - x 0⟫ := by
      rw [← inner_add_right]; congr 1; abel
    refine ⟨fun hv => by rw [e, hM.eq hi hv, zero_add], fun hv => ?_⟩
    exact mul_lt_mul_of_pos_left (by linarith [hM.lt hi hv]) hTC
  · intro a b v hab hav hbv j0 k2 k1
    refine H.cross_ne hab hav hbv ?_
    have e1 := det_vec (x := x) ⟨1, 0, 0⟩ a b v
    have e2 := det_vec (x := x) ⟨0, 1, 0⟩ a b v
    have e3 := det_vec (x := x) ⟨0, 0, 1⟩ a b v
    simp only [HubTilt.E, j0, k1, k2, vec, one_mul, zero_mul, zero_smul, add_zero, zero_add, one_smul, mul_zero,
      Minimality.det3, real_inner_smul_right] at e1 e2 e3
    have c1 := (mul_eq_zero.1 e1).resolve_left hC.ne'
    have c3 := (mul_eq_zero.1 e3).resolve_left hT.ne'
    generalize Minimality.cross (x b - x a) (x v - x a) = c at *
    have := inner_coord (x 1 - x 0) (x 5 - x 0) c c
    rw [c1, c3, e2] at this
    simp only [mul_zero, zero_mul, add_zero] at this
    exact inner_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hTC.ne')

theorem Hub.views (H : Hub x) :
    Views (Minimality.HasInwardMotion (univ.image x)) (t x) (f x) (h x) (C x) (T x) := by
  intro g₀ g₁ g₂
  have hf := H.choose_spec.choose_spec.2.2.2
  obtain ⟨u, hu⟩ := exists_generic (ι := (Fin 7 × Fin 7 × Fin 7) ⊕ (Fin 7 × Fin 7))
    (Sum.elim (fun i => Minimality.cross (x i.2.1 - x i.1) (x i.2.2 - x i.1)) (fun i => x i.2 - x i.1))
    (vec x g₀) (vec x g₁) (vec x g₂)
  have hgen : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → Minimality.det3 (x b - x a) (x c - x a) u ≠ 0 :=
    fun a b c h1 h2 h3 => (hu (Sum.inl (a, b, c))).1 (H.cross_ne h1 h2 h3)
  have hd : ∀ i j, ⟪x j - x i, u⟫ = ⟪x j, u⟫ - ⟪x i, u⟫ := fun i j => inner_sub_left _ _ _
  refine ⟨IsSide x u, fun a b v => Minimality.det3 (x b - x a) (x v - x a) u, fun v => ⟪x v, u⟫, ?_, ?_, ?_,
    hgen, fun a b => Iff.rfl, fun a b v => det3_flip _ _ _ _, fun a b c v s h1 h2 h3 =>
    not_isSide_of_inside h1 h2 h3, fun a b h => exists_unimodal hgen h, fun h01 => ?_, fun h01 => ?_⟩
  · intro a b v hl
    refine (hu (Sum.inl (a, b, v))).2 ?_
    simp only [← det_vec] at hl
    exact hl
  · intro i j hl
    have := (hu (Sum.inr (i, j))).2 (by simp only [← dep_vec] at hl; exact hl)
    simp only [Sum.elim_inr, hd] at this
    exact sub_pos.1 this
  · intro i j hij e
    refine (hu (Sum.inr (i, j))).1 (sub_ne_zero.2 (H.inj hij).symm) ?_
    simp only [Sum.elim_inr, hd]
    exact sub_eq_zero.2 e.symm
  · obtain ⟨m, hm⟩ := hf {0, 1, 4} (by decide)
    obtain ⟨N, hN⟩ := hf {0, 2, 4} (by decide)
    obtain ⟨N', hN'⟩ := hf {1, 2, 4} (by decide)
    exact adj (by decide) (by decide) (by decide) (by decide) (by decide) hgen h01 hm hN hN'
  · obtain ⟨m, hm⟩ := hf {0, 1, 6} (by decide)
    obtain ⟨N, hN⟩ := hf {0, 3, 6} (by decide)
    obtain ⟨N', hN'⟩ := hf {1, 3, 6} (by decide)
    exact adj (by decide) (by decide) (by decide) (by decide) (by decide) hgen h01 hm hN hN'

/-! ### Exchanging `2` with `3` and `4` with `6` -/

theorem swap_swap : ∀ v, swap (swap v) = v := by decide

theorem image_swap : univ.image (x ∘ swap) = univ.image x := by
  ext y
  simp only [mem_image, mem_univ, true_and, Function.comp]
  exact ⟨fun ⟨i, hi⟩ => ⟨swap i, hi⟩, fun ⟨i, hi⟩ => ⟨swap i, by rw [swap_swap]; exact hi⟩⟩

theorem _root_.MinimalityExtra.IsOuterNormal.swap {s : Finset (Fin 7)} {l : ℝ³}
    (hl : IsOuterNormal x (s.image HubTilt.swap) l) : IsOuterNormal (x ∘ HubTilt.swap) s l := by
  have hs : ∀ v, HubTilt.swap v ∈ s.image HubTilt.swap ↔ v ∈ s := fun v => by
    refine ⟨fun hv => ?_, mem_image_of_mem _⟩
    obtain ⟨w, hw, e⟩ := mem_image.1 hv
    have := congrArg HubTilt.swap e
    rw [swap_swap, swap_swap] at this
    exact this ▸ hw
  intro i hi j
  have := hl (HubTilt.swap i) ((hs i).2 hi) (HubTilt.swap j)
  rwa [hs] at this

theorem Hub.swap (H : Hub x) : Hub (x ∘ HubTilt.swap) := by
  obtain ⟨m, m', hm, hm', hang, hf⟩ := H
  refine ⟨m', m, IsOuterNormal.swap ?_, IsOuterNormal.swap ?_, by rwa [real_inner_comm], fun s hs => ?_⟩
  · convert hm' using 1; decide
  · convert hm using 1; decide
  · obtain ⟨l, hl⟩ := hf (s.image HubTilt.swap)
      ((by decide +kernel : ∀ s ∈ hubFaces, s.image HubTilt.swap ∈ hubFaces) s hs)
    exact ⟨l, hl.swap⟩

theorem Hub.hasInwardMotion_up (H : Hub x) (h4 : 0 < h x 4) : Minimality.HasInwardMotion (univ.image x) := by
  rcases sides H.data H.views h4 with h | Z
  · exact h
  rcases le_total (f x 2) (f x 3) with h | h
  · exact ray H.data H.views Z h
  · rw [← image_swap]
    exact ray H.swap.data H.swap.views (Z.swap H.data) h

theorem Hub.hasInwardMotion (H : Hub x) : Minimality.HasInwardMotion (univ.image x) := by
  rcases mul_neg_iff.1 H.data.h46 with ⟨h4, -⟩ | ⟨-, h6⟩
  · exact H.hasInwardMotion_up h4
  · rw [← image_swap]
    exact H.swap.hasInwardMotion_up h6

end Coord

theorem _root_.MinimalityExtra.rightHubEdgeIsLocallyRupert : RightHubEdgeIsLocallyRupert := by
  intro x m m' hm hm' hang hf
  refine (Hub.hasInwardMotion ⟨m, m', hm, hm', hang, fun s hs => ?_⟩).isLocallyRupert
  simp only [hubFaces, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨m, hm⟩
  · exact ⟨m', hm'⟩
  all_goals exact hf _ (by simp)

end HubEdge

end MinimalityExtra
