module

public import MinimalityExtra.PlaneView

/-!
# An edge of a hub with an angle of at most 90 degrees

Proof of `RightHubEdgeIsLocallyRupert` of `MinimalityExtra.lean`. With `a = x 1 - x 0` and `p = x 5 - x 0`, a
vertex has three coordinates: along `a`, along the part `F a p` of `p` perpendicular to `a`, and the depth,
along `a × p`. `wedge` uses the angle and `same_side` the faces at `0`. `pair` is about the edges `24` and `36`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

namespace HubEdge

open MinimalityExtra.PlaneView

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
  have h2 : M2 * M2' < 0 := by nlinarith [mul_pos hT (mul_pos_of_neg_of_neg h1 h1')]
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
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h2.le h0]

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
    rw [hfq]; nlinarith [mul_pos this f2p, mul_nonneg (neg_nonneg.2 h0) f4p.le]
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
    rw [this]; nlinarith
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

/-- The shadow of `j` is inside the triangle of `0`, `1`, `k`. So `j` is not on the rim. -/
theorem not_isSide {p : ℝ³} {j k : Fin 7} (hT : 0 < ⟪x 1 - x 0, x 1 - x 0⟫)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hjk : j ≠ k)
    (hfj : 0 < ⟪F (x 1 - x 0) p, x j - x 0⟫)
    (h1 : 0 < ⟪x 1 - x 0, x j - x 0⟫ * ⟪F (x 1 - x 0) p, x k - x 0⟫ -
      ⟪x 1 - x 0, x k - x 0⟫ * ⟪F (x 1 - x 0) p, x j - x 0⟫)
    (h2 : ⟪x 1 - x 0, x j - x 0⟫ * ⟪F (x 1 - x 0) p, x k - x 0⟫ -
      ⟪x 1 - x 0, x k - x 0⟫ * ⟪F (x 1 - x 0) p, x j - x 0⟫ < ⟪x 1 - x 0, x 1 - x 0⟫ *
        (⟪F (x 1 - x 0) p, x k - x 0⟫ - ⟪F (x 1 - x 0) p, x j - x 0⟫)) (s : Fin 7) :
    ¬ IsSide x (cross (x 1 - x 0) p) j s := by
  intro hs
  have hF1 : ⟪F (x 1 - x 0) p, x 1 - x 0⟫ = 0 := F_self _ _
  generalize hA : x 1 - x 0 = A at *
  have e : ∀ v, ⟪A, A⟫ * Minimality.det3 (x s - x j) (x v - x j) (cross A p) =
      (⟪A, x s - x 0⟫ - ⟪A, x j - x 0⟫) * (⟪F A p, x v - x 0⟫ - ⟪F A p, x j - x 0⟫) -
      (⟪F A p, x s - x 0⟫ - ⟪F A p, x j - x 0⟫) * (⟪A, x v - x 0⟫ - ⟪A, x j - x 0⟫) := by
    intro v
    rw [det_coord, ← inner_sub_right, ← inner_sub_right, ← inner_sub_right, ← inner_sub_right]
    simp only [sub_sub_sub_cancel_right]
  have nn : ∀ v, v ≠ j → 0 ≤ Minimality.det3 (x s - x j) (x v - x j) (cross A p) ∧
      (v ≠ s → 0 < Minimality.det3 (x s - x j) (x v - x j) (cross A p)) := by
    intro v hv
    by_cases hvs : v = s
    · refine ⟨?_, fun h => absurd hvs h⟩
      rw [hvs, Minimality.det3_expand]; exact le_of_eq (by ring)
    · exact ⟨(hs.2 v hv hvs).le, fun _ => hs.2 v hv hvs⟩
  have e0 := e 0
  have e1 := e 1
  have ek := e k
  rw [hA] at e1
  simp only [sub_self, inner_zero_right] at e0
  have n0 := nn 0 hj0.symm
  have n1 := nn 1 hj1.symm
  have nk := nn k hjk.symm
  generalize Minimality.det3 (x s - x j) (x 0 - x j) (cross A p) = D0 at *
  generalize Minimality.det3 (x s - x j) (x 1 - x j) (cross A p) = D1 at *
  generalize Minimality.det3 (x s - x j) (x k - x j) (cross A p) = Dk at *
  rw [hF1] at e1
  generalize ⟪A, A⟫ = T at *
  generalize ⟪A, x j - x 0⟫ = tj at *
  generalize ⟪A, x k - x 0⟫ = tk at *
  generalize ⟪F A p, x j - x 0⟫ = fj at *
  generalize ⟪F A p, x k - x 0⟫ = fk at *
  have sum : T * (T * fj * Dk + (tj * fk - tk * fj) * D1 +
      (T * (fk - fj) - (tj * fk - tk * fj)) * D0) = 0 := by
    linear_combination T * fj * ek + (tj * fk - tk * fj) * e1 +
      (T * (fk - fj) - (tj * fk - tk * fj)) * e0
  have sum' := (mul_eq_zero.1 sum).resolve_left hT.ne'
  have w1 := mul_nonneg (mul_pos hT hfj).le nk.1
  have w2 := mul_nonneg h1.le n1.1
  have w3 := mul_nonneg (sub_pos.2 h2).le n0.1
  by_cases h0s : (0 : Fin 7) = s
  · have := mul_pos h1 (n1.2 (by rw [← h0s]; decide))
    linarith
  · have := mul_pos (sub_pos.2 h2) (n0.2 h0s)
    linarith

/-- The edge from `j` to `k` is a side of the shadow, or one of `j`, `k` is not on the rim. -/
theorem pair {p m N N' : ℝ³} {j k : Fin 7} (hT : 0 < ⟪x 1 - x 0, x 1 - x 0⟫)
    (hC : 0 < ⟪cross (x 1 - x 0) p, cross (x 1 - x 0) p⟫)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hjk : j ≠ k)
    (hgen : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      Minimality.det3 (x b - x a) (x c - x a) (cross (x 1 - x 0) p) ≠ 0)
    (hfj : 0 < ⟪F (x 1 - x 0) p, x j - x 0⟫) (hfk : 0 < ⟪F (x 1 - x 0) p, x k - x 0⟫)
    (hm : IsOuterNormal x {0, 1, k} m) (hN : IsOuterNormal x {0, j, k} N)
    (hN' : IsOuterNormal x {1, j, k} N') :
    IsSide x (cross (x 1 - x 0) p) j k ∨ IsSide x (cross (x 1 - x 0) p) k j ∨
      (∀ s, ¬ IsSide x (cross (x 1 - x 0) p) j s) ∨ (∀ s, ¬ IsSide x (cross (x 1 - x 0) p) k s) := by
  obtain ⟨n, hn⟩ : ∃ n, n = cross (x 1 - x 0) p := ⟨_, rfl⟩
  by_cases hopp : ⟪N, n⟫ * ⟪N', n⟫ < 0
  · -- one face at the edge is visible, the other one is hidden
    obtain ⟨L, hL⟩ : ∃ L, L = ⟪N', n⟫ ^ 2 • N + (-(⟪N, n⟫ * ⟪N', n⟫)) • N' := ⟨_, rfl⟩
    have hN'0 : ⟪N', n⟫ ≠ 0 := by intro h; simp [h] at hopp
    have hLn : ⟪n, L⟫ = 0 := by
      rw [real_inner_comm, hL, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
    have hLk : ⟪x k - x j, L⟫ = 0 := by
      rw [real_inner_comm, hL, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hN.eq (by simp) (by simp), hN'.eq (by simp) (by simp)]; ring
    have hLv : ∀ v, v ≠ j → v ≠ k → ⟪L, x v - x j⟫ < 0 := by
      intro v h1 h2
      rw [hL, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have p1 : 0 < ⟪N', n⟫ ^ 2 := by positivity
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
        nlinarith [mul_nonpos_of_nonneg_of_nonpos p1.le a1, mul_neg_of_pos_of_neg (neg_pos.2 hopp) a3]
      · have a3 : ⟪N, x v - x j⟫ < 0 := hN.lt (by simp) (by simp [h, h1, h2])
        nlinarith [mul_neg_of_pos_of_neg p1 a3, mul_nonpos_of_nonneg_of_nonpos (neg_pos.2 hopp).le a2]
    have same : ∀ v, v ≠ j → v ≠ k → 0 < Minimality.det3 (x k - x j) (x v - x j) n *
        Minimality.det3 (x k - x j) (x 0 - x j) n := by
      intro v h1 h2
      have h3 := det_swap_inner (x k - x j) (x v - x j) (x 0 - x j) n L hLn hLk
      have h4 := hLv v h1 h2
      have h5 := hLv 0 hj0.symm hk0.symm
      have h6 := hgen j k v hjk h1.symm h2.symm
      rw [← hn] at h6
      have h7 : 0 < Minimality.det3 (x k - x j) (x v - x j) n ^ 2 * ⟪L, x 0 - x j⟫ * ⟪L, x v - x j⟫ := by
        rw [mul_assoc]; exact mul_pos (by positivity) (mul_pos_of_neg_of_neg h5 h4)
      have h8 : Minimality.det3 (x k - x j) (x v - x j) n ^ 2 * ⟪L, x 0 - x j⟫ * ⟪L, x v - x j⟫ =
          (Minimality.det3 (x k - x j) (x v - x j) n * Minimality.det3 (x k - x j) (x 0 - x j) n) *
            ⟪L, x v - x j⟫ ^ 2 := by
        linear_combination Minimality.det3 (x k - x j) (x v - x j) n * ⟪L, x v - x j⟫ * h3
      rw [h8] at h7
      exact pos_of_mul_pos_left h7 (sq_nonneg _)
    rw [← hn]
    rcases lt_or_ge 0 (Minimality.det3 (x k - x j) (x 0 - x j) n) with h | h
    · exact Or.inl ⟨hjk, fun v h1 h2 => pos_of_mul_pos_left (same v h1 h2) h.le⟩
    · refine Or.inr (Or.inl ⟨hjk.symm, fun v h1 h2 => ?_⟩)
      rw [det3_flip]
      have := neg_of_mul_pos_left (same v h2 h1) h
      linarith
  · -- both are visible or both are hidden
    right; right
    have cm := inner_coord (x 1 - x 0) p m
    have cN := inner_coord (x 1 - x 0) p N
    have cN' := inner_coord (x 1 - x 0) p N'
    have hF1 : ⟪F (x 1 - x 0) p, x 1 - x 0⟫ = 0 := F_self _ _
    have hn1 : ⟪cross (x 1 - x 0) p, x 1 - x 0⟫ = 0 := by
      simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    have m1 : ⟪m, x 1 - x 0⟫ = 0 := hm.eq (by simp) (by simp)
    have mk : ⟪m, x k - x 0⟫ = 0 := hm.eq (by simp) (by simp)
    have mj : ⟪m, x j - x 0⟫ < 0 := hm.lt (by simp) (by simp [hj0, hj1, hjk])
    have N1 : ⟪N, x 1 - x 0⟫ < 0 := hN.lt (by simp) (by simp [hj1.symm, hk1.symm])
    have Nj : ⟪N, x j - x 0⟫ = 0 := hN.eq (by simp) (by simp)
    have Nk : ⟪N, x k - x 0⟫ = 0 := hN.eq (by simp) (by simp)
    have sub1 : ∀ v, ⟪N', x v - x 0⟫ = ⟪N', x v - x 1⟫ + ⟪N', x 1 - x 0⟫ := fun v => by
      rw [← inner_add_right]; congr 1; abel
    have N1' : 0 < ⟪N', x 1 - x 0⟫ := by
      have := hN'.lt (i := 1) (j := 0) (by simp) (by simp [hj0.symm, hk0.symm])
      rw [← neg_sub, inner_neg_right] at this; linarith
    have Nj' : ⟪N', x j - x 0⟫ = ⟪N', x 1 - x 0⟫ := by
      rw [sub1, hN'.eq (by simp) (by simp), zero_add]
    have Nk' : ⟪N', x k - x 0⟫ = ⟪N', x 1 - x 0⟫ := by
      rw [sub1, hN'.eq (by simp) (by simp), zero_add]
    have g0 := mul_ne_zero hT.ne' (hgen 0 j k hj0.symm hk0.symm hjk)
    have g1 := mul_ne_zero hT.ne' (hgen 1 j k hj1.symm hk1.symm hjk)
    rw [det_coord] at g0 g1
    have s1 : ∀ v (y : ℝ³), ⟪y, x v - x 1⟫ = ⟪y, x v - x 0⟫ - ⟪y, x 1 - x 0⟫ := fun v y => by
      rw [← inner_sub_right]; congr 1; abel
    simp only [s1, hF1, sub_zero] at g1
    have r1 := not_isSide (p := p) hT hj0 hj1 hjk hfj
    have r2 := not_isSide (p := p) hT hk0 hk1 hjk.symm hfk
    have cmk := cm (x k - x 0)
    have cmj := cm (x j - x 0)
    have cNj := cN (x j - x 0)
    have cNk := cN (x k - x 0)
    have cNj' := cN' (x j - x 0)
    have cNk' := cN' (x k - x 0)
    have cN1' := cN' (x 1 - x 0)
    rw [mk, m1] at cmk
    rw [m1] at cmj
    rw [Nj] at cNj
    rw [Nk] at cNk
    rw [Nj'] at cNj'
    rw [Nk'] at cNk'
    rw [hn] at hopp
    generalize ⟪cross (x 1 - x 0) p, cross (x 1 - x 0) p⟫ = C at *
    generalize ⟪F (x 1 - x 0) p, x j - x 0⟫ = fj at *
    generalize ⟪F (x 1 - x 0) p, x k - x 0⟫ = fk at *
    generalize ⟪x 1 - x 0, x j - x 0⟫ = tj at *
    generalize ⟪x 1 - x 0, x k - x 0⟫ = tk at *
    generalize ⟪cross (x 1 - x 0) p, x j - x 0⟫ = hj at *
    generalize ⟪cross (x 1 - x 0) p, x k - x 0⟫ = hk at *
    generalize ⟪x 1 - x 0, x 1 - x 0⟫ = T at *
    generalize ⟪m, cross (x 1 - x 0) p⟫ = m3 at *
    generalize ⟪N, cross (x 1 - x 0) p⟫ = n3 at *
    generalize ⟪N', cross (x 1 - x 0) p⟫ = n3' at *
    generalize ⟪m, F (x 1 - x 0) p⟫ = m2 at *
    generalize ⟪N, F (x 1 - x 0) p⟫ = n2 at *
    generalize ⟪N', F (x 1 - x 0) p⟫ = n2' at *
    generalize ⟪N, x 1 - x 0⟫ = n1 at *
    generalize ⟪N', x 1 - x 0⟫ = n1' at *
    generalize ⟪m, x j - x 0⟫ = mj' at *
    -- the two faces at the edge meet the line of `0` and `1` on the two sides
    have u1 : C * n1 * (tj * fk - tk * fj) = -(T * n3 * (hj * fk - hk * fj)) := by
      linear_combination fj * cNk - fk * cNj
    have u2 : C * n1' * (tj * fk - tk * fj - T * (fk - fj)) = -(T * n3' * (hj * fk - hk * fj)) := by
      linear_combination fj * cNk' - fk * cNj'
    have hH : hj * fk - hk * fj ≠ 0 := by
      intro h
      have : fk * (T * C * mj') = 0 := by linear_combination fk * cmj - fj * cmk + T * m3 * h
      have := mul_neg_of_pos_of_neg (mul_pos hT hC) mj
      nlinarith
    have g1' : tj * fk - tk * fj - T * (fk - fj) ≠ 0 := by
      intro h; exact g1 (by linear_combination h)
    have g0' : tj * fk - tk * fj ≠ 0 := by
      intro h; exact g0 (by linear_combination h)
    have prod : (tj * fk - tk * fj) * (tj * fk - tk * fj - T * (fk - fj)) < 0 := by
      have a1 : (C ^ 2 * (n1 * n1')) * ((tj * fk - tk * fj) * (tj * fk - tk * fj - T * (fk - fj))) =
          T ^ 2 * (hj * fk - hk * fj) ^ 2 * (n3 * n3') := by
        linear_combination C * n1' * (tj * fk - tk * fj - T * (fk - fj)) * u1 -
          T * n3 * (hj * fk - hk * fj) * u2
      have a2 : C ^ 2 * (n1 * n1') < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos N1 N1')
      have a3 : 0 ≤ T ^ 2 * (hj * fk - hk * fj) ^ 2 * (n3 * n3') :=
        mul_nonneg (by positivity) (not_lt.1 hopp)
      rw [← a1] at a3
      exact lt_of_le_of_ne (nonpos_of_mul_nonneg_right a3 a2) (mul_ne_zero g0' g1')
    rcases mul_neg_iff.1 prod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (r1 h1 (by linarith))
    · exact Or.inr (r2 (by linarith) (by linarith))

/-- Two labels that are neighbors on the rim, or not both on it. -/
theorem exists_index {u : ℝ³} {k : ℕ} [NeZero k] {l : ZMod k → Fin 7}
    (hinj : Function.Injective l) (hl : ∀ i, IsSide x u (l i) (l (i + 1))) {a b : Fin 7}
    (h : IsSide x u a b ∨ IsSide x u b a ∨ (∀ s, ¬ IsSide x u a s) ∨ (∀ s, ¬ IsSide x u b s)) :
    ∃ p, (p = 0 ∨ l p = a ∨ l p = b) ∧ ∀ i, l i = a ∨ l i = b → i = p ∨ i = p + 1 := by
  by_cases ha : ∃ i, l i = a
  · obtain ⟨i, hi⟩ := ha
    by_cases hb : ∃ j, l j = b
    · obtain ⟨j, hj⟩ := hb
      rcases h with h | h | h | h
      · refine ⟨i, Or.inr (Or.inl hi), ?_⟩
        rintro s (hs | hs)
        · exact Or.inl (hinj (hs.trans hi.symm))
        · refine Or.inr (hinj (hs.trans ?_))
          exact h.head_unique (hi ▸ hl i)
      · refine ⟨j, Or.inr (Or.inr hj), ?_⟩
        rintro s (hs | hs)
        · refine Or.inr (hinj (hs.trans ?_))
          exact h.head_unique (hj ▸ hl j)
        · exact Or.inl (hinj (hs.trans hj.symm))
      · exact absurd (hi ▸ hl i) (h _)
      · exact absurd (hj ▸ hl j) (h _)
    · refine ⟨i, Or.inr (Or.inl hi), ?_⟩
      rintro s (hs | hs)
      · exact Or.inl (hinj (hs.trans hi.symm))
      · exact absurd ⟨s, hs⟩ hb
  · by_cases hb : ∃ j, l j = b
    · obtain ⟨j, hj⟩ := hb
      refine ⟨j, Or.inr (Or.inr hj), ?_⟩
      rintro s (hs | hs)
      · exact absurd ⟨s, hs⟩ ha
      · exact Or.inl (hinj (hs.trans hj.symm))
    · refine ⟨0, Or.inl rfl, ?_⟩
      rintro s (hs | hs)
      · exact absurd ⟨s, hs⟩ ha
      · exact absurd ⟨s, hs⟩ hb

end Pair

theorem exists_third : ∀ i j : Fin 7, ∃ k, i ≠ k ∧ j ≠ k := by decide

theorem _root_.MinimalityExtra.rightHubEdgeIsLocallyRupert : RightHubEdgeIsLocallyRupert := by
  intro x m m' hm hm' hang hf hgen
  obtain ⟨N, hN⟩ := hf {0, 4, 2} (by simp)
  obtain ⟨K, hK⟩ := hf {0, 2, 5} (by simp)
  obtain ⟨K', hK'⟩ := hf {0, 5, 3} (by simp)
  obtain ⟨N', hN'⟩ := hf {0, 3, 6} (by simp)
  obtain ⟨Q, hQ⟩ := hf {1, 2, 4} (by simp)
  obtain ⟨Q', hQ'⟩ := hf {1, 3, 6} (by simp)
  simp only [det3_eq] at hgen
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    obtain ⟨k, h1, h2⟩ := exists_third i j
    refine hgen i j k hne h1 h2 ?_
    rw [hij, Minimality.det3_expand]; simp
  have hT : 0 < ⟪x 1 - x 0, x 1 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have hC0 : cross (x 1 - x 0) (x 5 - x 0) ≠ 0 := by
    intro h
    refine hgen 0 1 2 (by decide) (by decide) (by decide) ?_
    rw [h, Minimality.det3_expand]; simp
  have hC := real_inner_self_pos.2 hC0
  have h5 : ⟪cross (x 1 - x 0) (x 5 - x 0), x 5 - x 0⟫ = 0 := by
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have h1 : ⟪cross (x 1 - x 0) (x 5 - x 0), x 1 - x 0⟫ = 0 := by
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hTC := mul_pos hT hC
  -- coordinates of the normals
  have facet0 : ∀ {t : Finset (Fin 7)} {M : ℝ³}, IsOuterNormal x t M → 0 ∈ t → ∀ v,
      (v ∈ t → ⟪cross (x 1 - x 0) (x 5 - x 0), cross (x 1 - x 0) (x 5 - x 0)⟫ * ⟪M, x 1 - x 0⟫ *
        ⟪x 1 - x 0, x v - x 0⟫ + ⟪M, F (x 1 - x 0) (x 5 - x 0)⟫ * ⟪F (x 1 - x 0) (x 5 - x 0), x v - x 0⟫ +
        ⟪x 1 - x 0, x 1 - x 0⟫ * ⟪M, cross (x 1 - x 0) (x 5 - x 0)⟫ *
          ⟪cross (x 1 - x 0) (x 5 - x 0), x v - x 0⟫ = 0) ∧
      (v ∉ t → ⟪cross (x 1 - x 0) (x 5 - x 0), cross (x 1 - x 0) (x 5 - x 0)⟫ * ⟪M, x 1 - x 0⟫ *
        ⟪x 1 - x 0, x v - x 0⟫ + ⟪M, F (x 1 - x 0) (x 5 - x 0)⟫ * ⟪F (x 1 - x 0) (x 5 - x 0), x v - x 0⟫ +
        ⟪x 1 - x 0, x 1 - x 0⟫ * ⟪M, cross (x 1 - x 0) (x 5 - x 0)⟫ *
          ⟪cross (x 1 - x 0) (x 5 - x 0), x v - x 0⟫ < 0) := by
    intro t M hM h0 v
    rw [← inner_coord]
    exact ⟨fun h => by rw [hM.eq h0 h, mul_zero], fun h => mul_neg_of_pos_of_neg hTC (hM.lt h0 h)⟩
  have m1 : ⟪m, x 1 - x 0⟫ = 0 := hm.eq (by simp) (by simp)
  have m1' : ⟪m', x 1 - x 0⟫ = 0 := hm'.eq (by simp) (by simp)
  have mF : ∀ M : ℝ³, ⟪M, x 1 - x 0⟫ = 0 → ⟪M, x 5 - x 0⟫ < 0 →
      ⟪M, F (x 1 - x 0) (x 5 - x 0)⟫ < 0 := by
    intro M e1 e2
    rw [real_inner_comm, inner_F, real_inner_comm M, real_inner_comm M, e1]
    simpa using mul_neg_of_pos_of_neg hT e2
  have mang : ⟪x 1 - x 0, x 1 - x 0⟫ * (⟪m, F (x 1 - x 0) (x 5 - x 0)⟫ *
      ⟪m', F (x 1 - x 0) (x 5 - x 0)⟫) + (⟪x 1 - x 0, x 1 - x 0⟫ * ⟪m, cross (x 1 - x 0) (x 5 - x 0)⟫) *
      (⟪x 1 - x 0, x 1 - x 0⟫ * ⟪m', cross (x 1 - x 0) (x 5 - x 0)⟫) ≤ 0 := by
    have e := inner_coord (x 1 - x 0) (x 5 - x 0) m m'
    rw [m1, real_inner_comm m' (F _ _), real_inner_comm m' (cross _ _)] at e
    have h := mul_nonpos_of_nonneg_of_nonpos (mul_pos hT hTC).le hang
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
  have neg1 : ∀ {t : Finset (Fin 7)} {M : ℝ³}, IsOuterNormal x t M → 0 ∈ t → 1 ∉ t →
      ⟪cross (x 1 - x 0) (x 5 - x 0), cross (x 1 - x 0) (x 5 - x 0)⟫ * ⟪M, x 1 - x 0⟫ < 0 :=
    fun hM h0 h1 => mul_neg_of_pos_of_neg hC (hM.lt h0 h1)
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
  -- the edges `24` and `36`
  have p24 := pair (j := 2) (k := 4) hT hC (by decide) (by decide) (by decide) (by decide) (by decide)
    hgen f2 f4 hm (by convert hN using 1; decide) hQ
  have p36 := pair (j := 3) (k := 6) hT hC (by decide) (by decide) (by decide) (by decide) (by decide)
    hgen f3 f6 hm' hN' hQ'
  -- the rim
  have side : IsSide x (cross (x 1 - x 0) (x 5 - x 0)) 0 1 := by
    refine ⟨by decide, fun v h0 h1' => ?_⟩
    have hF1 : ⟪F (x 1 - x 0) (x 5 - x 0), x 1 - x 0⟫ = 0 := F_self _ _
    have e := det_coord (x 1 - x 0) (x 5 - x 0) (x 1 - x 0) (x v - x 0)
    rw [hF1, zero_mul, sub_zero] at e
    have : Minimality.det3 (x 1 - x 0) (x v - x 0) (cross (x 1 - x 0) (x 5 - x 0)) =
        ⟪F (x 1 - x 0) (x 5 - x 0), x v - x 0⟫ := mul_left_cancel₀ hT.ne' e
    rw [this]
    fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1'
    exacts [f2, f3, f4, f5, f6]
  obtain ⟨k, _, l, hk, hl, hsides, hl0⟩ := exists_rim hgen side (by simp)
  obtain ⟨p, hp0, hp⟩ := exists_index hl hsides p24
  obtain ⟨q, hq0, hq⟩ := exists_index hl hsides p36
  generalize hnn : cross (x 1 - x 0) (x 5 - x 0) = n at *
  have hd : ∀ v, ⟪n, x v⟫ = ⟪n, x v - x 0⟫ + ⟪n, x 0⟫ := fun v => by rw [inner_sub_right]; ring
  have cases7 : ∀ v : Fin 7, v = 0 ∨ v = 1 ∨ v = 5 ∨ (v = 2 ∨ v = 4) ∨ (v = 3 ∨ v = 6) := by decide
  have lev : ∀ v, v = 0 ∨ v = 1 ∨ v = 5 → ⟪n, x v⟫ = ⟪n, x 0⟫ := by
    rintro v (rfl | rfl | rfl)
    · rfl
    · rw [hd 1, h1, zero_add]
    · rw [hd 5, h5, zero_add]
  have hrim : ∀ i, ∀ v ∈ univ.image x, v ≠ x (l i) → v ≠ x (l (i + 1)) →
      0 < Minimality.det3 (x (l (i + 1)) - x (l i)) (v - x (l i)) n := by
    intro i v hv h1 h2
    obtain ⟨w, -, rfl⟩ := mem_image.1 hv
    exact (hsides i).2 w (fun e => h1 (e ▸ rfl)) (fun e => h2 (e ▸ rfl))
  have hcard : ∀ s : Finset (Fin 7), #s ≤ 3 → (∀ v, ⟪n, x v⟫ = ⟪n, x 0⟫ → v ∈ s) →
      #{i | ⟪n, x (l i)⟫ = ⟪n, x 0⟫} ≤ 3 := by
    intro s hs hv
    refine le_trans (card_le_card_of_injOn l (fun i hi => hv _ ?_) hl.injOn) hs
    simpa using hi
  rcases mul_neg_iff.1 h46 with ⟨h4, h6⟩ | ⟨h4, h6⟩
  · have h2 := pos_of_mul_pos_right h42 h4.le
    have h3 := neg_of_mul_pos_right h63 h6.le
    have up : ∀ v, v = 2 ∨ v = 4 → ⟪n, x 0⟫ < ⟪n, x v⟫ := by
      rintro v (rfl | rfl)
      · linarith [hd 2]
      · linarith [hd 4]
    have dn : ∀ v, v = 3 ∨ v = 6 → ⟪n, x v⟫ < ⟪n, x 0⟫ := by
      rintro v (rfl | rfl)
      · linarith [hd 3]
      · linarith [hd 6]
    refine (hasInwardMotion_of_planeView (c := ⟪n, x 0⟫) hk (hinj.comp hl)
      (fun i => mem_image_of_mem x (mem_univ (l i))) hrim
      (hcard {0, 1, 5} (by decide) fun v hv => ?_)
      ⟨p, ?_, fun i hi h1 h2 => ?_⟩ ⟨q, fun i hi h1 h2 => ?_⟩).isLocallyRupert
    · rcases cases7 v with rfl | rfl | rfl | h | h
      · simp
      · simp
      · simp
      · exact absurd hv (up v h).ne'
      · exact absurd hv (dn v h).ne
    · rcases hp0 with rfl | h
      · exact (congrArg (fun v => ⟪n, x v⟫) hl0).ge
      · exact (up _ h).le
    · exfalso
      have : l i = 2 ∨ l i = 4 := by
        rcases cases7 (l i) with h | h | h | h | h
        · exact absurd (lev _ (Or.inl h)) hi.ne'
        · exact absurd (lev _ (Or.inr (Or.inl h))) hi.ne'
        · exact absurd (lev _ (Or.inr (Or.inr h))) hi.ne'
        · exact h
        · exact absurd hi (dn _ h).not_gt
      exact (hp i this).elim h1 h2
    · exfalso
      have : l i = 3 ∨ l i = 6 := by
        rcases cases7 (l i) with h | h | h | h | h
        · exact absurd (lev _ (Or.inl h)) hi.ne
        · exact absurd (lev _ (Or.inr (Or.inl h))) hi.ne
        · exact absurd (lev _ (Or.inr (Or.inr h))) hi.ne
        · exact absurd hi (up _ h).not_gt
        · exact h
      exact (hq i this).elim h1 h2
  · have h2 := neg_of_mul_pos_right h42 h4.le
    have h3 := pos_of_mul_pos_right h63 h6.le
    have up : ∀ v, v = 3 ∨ v = 6 → ⟪n, x 0⟫ < ⟪n, x v⟫ := by
      rintro v (rfl | rfl)
      · linarith [hd 3]
      · linarith [hd 6]
    have dn : ∀ v, v = 2 ∨ v = 4 → ⟪n, x v⟫ < ⟪n, x 0⟫ := by
      rintro v (rfl | rfl)
      · linarith [hd 2]
      · linarith [hd 4]
    refine (hasInwardMotion_of_planeView (c := ⟪n, x 0⟫) hk (hinj.comp hl)
      (fun i => mem_image_of_mem x (mem_univ (l i))) hrim
      (hcard {0, 1, 5} (by decide) fun v hv => ?_)
      ⟨q, ?_, fun i hi h1 h2 => ?_⟩ ⟨p, fun i hi h1 h2 => ?_⟩).isLocallyRupert
    · rcases cases7 v with rfl | rfl | rfl | h | h
      · simp
      · simp
      · simp
      · exact absurd hv (dn v h).ne
      · exact absurd hv (up v h).ne'
    · rcases hq0 with rfl | h
      · exact (congrArg (fun v => ⟪n, x v⟫) hl0).ge
      · exact (up _ h).le
    · exfalso
      have : l i = 3 ∨ l i = 6 := by
        rcases cases7 (l i) with h | h | h | h | h
        · exact absurd (lev _ (Or.inl h)) hi.ne'
        · exact absurd (lev _ (Or.inr (Or.inl h))) hi.ne'
        · exact absurd (lev _ (Or.inr (Or.inr h))) hi.ne'
        · exact absurd hi (dn _ h).not_gt
        · exact h
      exact (hq i this).elim h1 h2
    · exfalso
      have : l i = 2 ∨ l i = 4 := by
        rcases cases7 (l i) with h | h | h | h | h
        · exact absurd (lev _ (Or.inl h)) hi.ne
        · exact absurd (lev _ (Or.inr (Or.inl h))) hi.ne
        · exact absurd (lev _ (Or.inr (Or.inr h))) hi.ne
        · exact h
        · exact absurd hi (up _ h).not_gt
      exact (hp i this).elim h1 h2

end HubEdge

end MinimalityExtra
