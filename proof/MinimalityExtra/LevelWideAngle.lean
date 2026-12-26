module

public import MinimalityExtra.Counterforces
public import MinimalityExtra.LeverPentagon

/-!
# A level side of the shadow with a wide angle

Proofs of `LevelSideWithWideAngleIsFree` and `LevelSideBetweenParallelSidesIsFree`.

- `inward`, `inward_parallel`: One direction points to the inner side of all sides except the level one.
- `weak`: The turn that moves each corner in this direction, with a speed proportional to its depth, opens the shadow weakly.
- `balance`, `balance_parallel`: The forces at the ends that stay on their lines are not in balance.
- `freeAt_neg`: A view is free if the opposite one is. So the outline may be taken counterclockwise.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.LevelWideAngle

open _root_.MinimalityExtra.LeverPentagon (S Ccw ccw_or index_ne cramer4)

local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring))

/-! ### The direction -/

theorem inward_aux {A B p q a c : ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < A * B - A * q - B * p)
    (h1 : 0 < a * (B - q) - c * p) (h2 : 0 < c * (A - p) - a * q) : 0 < a + c := by
  have hBq : 0 < B - q := by
    refine pos_of_mul_pos_right (a := A) ?_ hA.le
    linarith [mul_nonneg hB.le hp]
  have hAp : 0 < A - p := by
    refine pos_of_mul_pos_right (a := B) ?_ hB.le
    linarith [mul_nonneg hA.le hq]
  rcases le_or_gt 0 c with hc | hc
  · have : 0 < a := pos_of_mul_pos_left (b := B - q) (by linarith [mul_nonneg hc hp]) hBq.le
    linarith
  · exfalso
    have ha : a < 0 := by
      by_contra h0
      linarith [mul_neg_of_neg_of_pos hc hAp, mul_nonneg (not_lt.1 h0) hq]
    linarith [mul_pos h1 hAp, mul_nonneg h2.le hp, mul_neg_of_neg_of_pos ha h]

/-- The level side is `a b`, and its neighbors are `c` (next to `b`) and `d` (next to `a`). The side `p q` is another side. -/
theorem inward {a b c d p q u : ℝ³} (D : 0 < det3 (c - b) (a - d) u) (h1 : 0 < det3 (c - b) (a - b) u) (h2 : 0 < det3 (a - d) (b - d) u)
    (h3 : 0 ≤ det3 (c - b) (p - b) u) (h4 : 0 ≤ det3 (a - d) (p - d) u) (h5 : 0 < det3 (b - a) (p - a) u)
    (h6 : 0 < det3 (q - p) (b - p) u) (h7 : 0 < det3 (q - p) (a - p) u) : 0 < det3 (q - p) ((a - d) - (c - b)) u := by
  have e : det3 (q - p) ((a - d) - (c - b)) u = det3 (c - b) (q - p) u + det3 (q - p) (a - d) u := by coords
  rw [e]
  refine inward_aux h1 h2 h3 h4 ?_ ?_ ?_
  · refine (mul_pos D h5).trans_eq ?_; coords
  · refine (mul_pos D h6).trans_eq ?_; coords
  · refine (mul_pos D h7).trans_eq ?_; coords

theorem inward_parallel {a b c d p q u : ℝ³} (D : det3 (c - b) (a - d) u = 0) (h1 : 0 < det3 (b - a) (c - a) u) (h2 : 0 < det3 (a - d) (b - d) u)
    (h3 : 0 ≤ det3 (c - b) (p - b) u) (h4 : 0 ≤ det3 (a - d) (p - d) u) (h5 : 0 < det3 (b - a) (p - a) u)
    (h6 : 0 < det3 (q - p) (b - p) u) (h7 : 0 < det3 (q - p) (a - p) u) : 0 < det3 (q - p) (a - d) u := by
  have e3 : det3 (a - d) (b - d) u * det3 (c - b) (p - b) u =
      -det3 (c - b) (a - d) u * det3 (b - a) (p - a) u + det3 (b - a) (c - a) u * (det3 (a - d) (b - d) u - det3 (a - d) (p - d) u) := by coords
  have e6 : det3 (a - d) (b - d) u * det3 (q - p) (b - p) u =
      det3 (q - p) (a - d) u * det3 (b - a) (p - a) u - det3 (b - a) (q - p) u * (det3 (a - d) (b - d) u - det3 (a - d) (p - d) u) := by coords
  have e7 : det3 (a - d) (b - d) u * det3 (q - p) (a - p) u =
      det3 (q - p) (a - d) u * det3 (b - a) (p - a) u + det3 (b - a) (q - p) u * det3 (a - d) (p - d) u := by coords
  have le : 0 ≤ det3 (a - d) (b - d) u - det3 (a - d) (p - d) u := by
    refine nonneg_of_mul_nonneg_right (a := det3 (b - a) (c - a) u) ?_ h1
    rw [D, neg_zero, zero_mul, zero_add] at e3
    rw [← e3]; exact mul_nonneg h2.le h3
  refine pos_of_mul_pos_left (b := det3 (b - a) (p - a) u) ?_ h5.le
  rcases le_total 0 (det3 (b - a) (q - p) u) with h | h
  · linarith [mul_pos h2 h6, mul_nonneg h le]
  · linarith [mul_pos h2 h7, mul_nonneg (neg_nonneg.2 h) h4]

/-! ### The forces -/

theorem balance {a b c d u : ℝ³} {c0 d0 c1 d3 : ℝ} (n1 : 0 ≤ c0) (n2 : 0 ≤ d0) (n3 : 0 ≤ c1) (n4 : 0 ≤ d3) (hl : ⟪u, b - a⟫ = 0)
    (h1 : 0 < det3 (b - a) (c - a) u) (h2 : 0 < det3 (b - a) (d - a) u) (hw : ⟪b - a, d - a⟫ < 0 ∨ ⟪a - b, c - b⟫ < 0)
    (F : (c0 + d0) • cross u (b - a) + c1 • cross u (c - b) + d3 • cross u (a - d) = 0)
    (T : cross (c0 • a + d0 • b) (cross u (b - a)) + cross (c1 • b) (cross u (c - b)) + cross (d3 • a) (cross u (a - d)) = 0) :
    c0 = 0 ∧ d0 = 0 ∧ c1 = 0 ∧ d3 = 0 := by
  have hu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 (by rintro rfl; simp [det3] at h1)
  have hE : 0 < ⟪b - a, b - a⟫ := real_inner_self_pos.2 (by intro h; rw [h] at h1; simp [det3] at h1)
  have T1 := congrArg (fun v => ⟪v, u⟫) T
  have F1 := congrArg (fun v => ⟪v, cross u a⟫) F
  have F2 := congrArg (fun v => ⟪v, cross u (b - a)⟫) F
  have F3 := congrArg (fun v => ⟪v, b - a⟫) F
  simp only [inner_zero_left] at T1 F1 F2 F3
  have e1 : d0 * ⟪b - a, b - a⟫ + c1 * -⟪a - b, c - b⟫ = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hu.ne'
    have : ⟪u, u⟫ * (d0 * ⟪b - a, b - a⟫ + c1 * -⟪a - b, c - b⟫) - ⟪u, b - a⟫ * (d0 * ⟪u, b - a⟫ + c1 * ⟪u, c - b⟫) = 0 := by
      rw [← sub_zero (0 : ℝ)]; nth_rw 2 [← F1]; rw [← T1]; coords
    rw [hl] at this; linarith
  have e2 : c0 * ⟪b - a, b - a⟫ + d3 * -⟪b - a, d - a⟫ = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hu.ne'
    have : ⟪u, u⟫ * ((c0 + d0) * ⟪b - a, b - a⟫ + c1 * -⟪a - b, c - b⟫ + d3 * -⟪b - a, d - a⟫) -
        ⟪u, b - a⟫ * ((c0 + d0) * ⟪u, b - a⟫ + c1 * ⟪u, c - b⟫ + d3 * ⟪u, a - d⟫) = 0 := by
      rw [← F2]; coords
    rw [hl] at this; linear_combination this - ⟪u, u⟫ * e1
  have e3 : d3 * det3 (b - a) (d - a) u = c1 * det3 (b - a) (c - a) u := by
    rw [← sub_eq_zero, ← F3]; coords
  have z1 : c1 = 0 → d3 = 0 := fun h => by
    rw [h, zero_mul] at e3; exact (mul_eq_zero.1 e3).resolve_right h2.ne'
  have z3 : d3 = 0 → c1 = 0 := fun h => by
    rw [h, zero_mul] at e3; exact (mul_eq_zero.1 e3.symm).resolve_right h1.ne'
  have key : c1 = 0 := by
    rcases hw with h | h
    · refine z3 ((mul_eq_zero.1 ?_).resolve_right (neg_pos.2 h).ne')
      linarith [mul_nonneg n1 hE.le, mul_nonneg n4 (neg_pos.2 h).le]
    · refine (mul_eq_zero.1 ?_).resolve_right (neg_pos.2 h).ne'
      linarith [mul_nonneg n2 hE.le, mul_nonneg n3 (neg_pos.2 h).le]
  have key3 := z1 key
  rw [key, zero_mul, add_zero] at e1
  rw [key3, zero_mul, add_zero] at e2
  exact ⟨(mul_eq_zero.1 e2).resolve_right hE.ne', (mul_eq_zero.1 e1).resolve_right hE.ne', key, key3⟩

theorem balance_aux {μ c1 d1 c3 d3 z1 z2 z3 k2 k3 : ℝ} (hμ : 0 < μ) (n1 : 0 ≤ c1) (n2 : 0 ≤ d1) (n4 : 0 ≤ d3)
    (hz : 0 < z1) (h3 : 0 < k3) (F : μ * (c1 + d1) = c3 + d3) (W : μ * (c1 * z1 + d1 * z2) = c3 * z3)
    (K : μ * (d1 * k2) = c3 * k3) (h : z3 * k2 < z2 * k3 ∨ (z3 - z1) * k2 < (z2 - z1) * k3) : c1 = 0 ∧ d1 = 0 ∧ c3 = 0 ∧ d3 = 0 := by
  have hd : d1 = 0 := by
    rcases h with h | h
    · have e : μ * c1 * (z1 * k3) + μ * d1 * (z2 * k3 - z3 * k2) = 0 := by linear_combination k3 * W - z3 * K
      have := mul_nonneg (mul_nonneg hμ.le n1) (mul_pos hz h3).le
      have := mul_nonneg (mul_nonneg hμ.le n2) (sub_pos.2 h).le
      exact (mul_eq_zero.1 ((mul_eq_zero.1 (by linarith : μ * d1 * (z2 * k3 - z3 * k2) = 0)).resolve_right (sub_pos.2 h).ne')).resolve_left hμ.ne'
    · have e : d3 * (z1 * k3) + μ * d1 * ((z2 - z1) * k3 - (z3 - z1) * k2) = 0 := by linear_combination k3 * W - (z3 - z1) * K - z1 * k3 * F
      have := mul_nonneg n4 (mul_pos hz h3).le
      have := mul_nonneg (mul_nonneg hμ.le n2) (sub_pos.2 h).le
      exact (mul_eq_zero.1 ((mul_eq_zero.1 (by linarith : μ * d1 * ((z2 - z1) * k3 - (z3 - z1) * k2) = 0)).resolve_right (sub_pos.2 h).ne')).resolve_left hμ.ne'
  subst hd
  have hc : c3 = 0 := (mul_eq_zero.1 (by rw [← K]; ring)).resolve_right h3.ne'
  subst hc
  have h1 : c1 = 0 := by
    have : c1 * (μ * z1) = 0 := by linear_combination W
    exact (mul_eq_zero.1 this).resolve_right (mul_pos hμ hz).ne'
  subst h1
  exact ⟨rfl, rfl, rfl, by linarith⟩

theorem perp {W u e : ℝ³} (hn : 0 < ⟪cross u e, cross u e⟫) (h : cross W (cross u e) = 0) : ⟪W, e⟫ = 0 ∧ ⟪W, u⟫ = 0 := by
  have h3 := congrArg (fun v => ⟪v, cross e (cross u e)⟫) h
  have h4 := congrArg (fun v => ⟪v, cross u (cross u e)⟫) h
  simp only [inner_zero_left] at h3 h4
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_right hn.ne'
    rw [← h3]; coords
  · refine (mul_eq_zero.1 ?_).resolve_right hn.ne'
    rw [← h4]; coords

theorem balance_parallel {a b c d u : ℝ³} {σ c0 d0 c1 d1 c3 d3 : ℝ} (n1 : 0 ≤ c0) (n2 : 0 ≤ d0) (n3 : 0 ≤ c1) (n4 : 0 ≤ d1) (n6 : 0 ≤ d3)
    (hl : ⟪u, b - a⟫ = 0) (h1 : 0 < det3 (b - a) (c - a) u) (h2 : 0 < det3 (b - a) (d - a) u) (D : det3 (c - b) (d - a) u = 0)
    (hz : 0 < ⟪b - a, d - a⟫) (hd : 0 < σ * ⟪u, d - a⟫)
    (h : ⟪d - a, d - a⟫ * (σ * ⟪u, c - a⟫) < ⟪d - a, c - a⟫ * (σ * ⟪u, d - a⟫) ∨
      (⟪d - a, d - a⟫ - ⟪b - a, d - a⟫) * (σ * ⟪u, c - a⟫) < (⟪d - a, c - a⟫ - ⟪b - a, d - a⟫) * (σ * ⟪u, d - a⟫))
    (F : (c0 + d0) • cross u (b - a) + (c1 + d1) • cross u (c - b) + (c3 + d3) • cross u (a - d) = 0)
    (T : cross (c0 • a + d0 • b) (cross u (b - a)) + cross (c1 • b + d1 • c) (cross u (c - b)) + cross (c3 • d + d3 • a) (cross u (a - d)) = 0) :
    c0 = 0 ∧ d0 = 0 ∧ c1 = 0 ∧ d1 = 0 ∧ c3 = 0 ∧ d3 = 0 := by
  -- no force at the level side
  have F1 := congrArg (fun v => ⟪v, d - a⟫) F
  simp only [inner_zero_left] at F1
  have s0 : c0 + d0 = 0 := by
    have : (c0 + d0) * det3 (b - a) (d - a) u + (c1 + d1) * det3 (c - b) (d - a) u = 0 := by rw [← F1]; coords
    rw [D, mul_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right h2.ne'
  obtain rfl : c0 = 0 := by linarith
  obtain rfl : d0 = 0 := by linarith
  -- the parallel side
  obtain ⟨μ, κ, hμ, e⟩ : ∃ μ κ : ℝ, 0 < μ ∧ c - b = μ • (d - a) + κ • u := by
    refine ⟨det3 (b - a) (c - a) u / det3 (b - a) (d - a) u, det3 (b - a) (d - a) (c - b) / det3 (b - a) (d - a) u, div_pos h1 h2, ?_⟩
    have R := cramer4 (b - a) (d - a) (c - b) u
    have e1 : det3 (d - a) (c - b) u = 0 := by rw [← neg_zero, ← D]; coords
    have e2 : det3 (c - b) (b - a) u = -det3 (b - a) (c - a) u := by coords
    rw [e1, e2, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg, sub_eq_iff_eq_add] at R
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, add_comm, ← R, smul_smul, inv_mul_cancel₀ h2.ne', one_smul]
  have N : cross u (c - b) = μ • cross u (d - a) := by
    rw [e]; ext i; fin_cases i <;> simp [cross] <;> ring
  have pos : 0 < ⟪cross u (d - a), cross u (d - a)⟫ := by
    refine real_inner_self_pos.2 fun h0 => h2.ne' ?_
    have : det3 (b - a) (d - a) u = -⟪cross u (d - a), b - a⟫ := by coords
    rw [this, h0, inner_zero_left, neg_zero]
  rw [N] at F T
  have F2 := congrArg (fun v => ⟪v, cross u (d - a)⟫) F
  simp only [inner_zero_left] at F2
  have r1 : μ * (c1 + d1) = c3 + d3 := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right pos.ne')
    have e : cross u (a - d) = -cross u (d - a) := by ext i; fin_cases i <;> simp [cross] <;> ring
    rw [← F2, e]
    simp only [inner_add_left, real_inner_smul_left, inner_neg_left, add_zero, zero_mul]
    ring
  have W : cross (μ • (c1 • (b - a) + d1 • (c - a)) - c3 • (d - a)) (cross u (d - a)) = 0 := by
    have c0 : cross a 0 = 0 := by ext i; fin_cases i <;> simp [cross]
    have e0 := congrArg₂ (fun v w => v - cross a w) T F
    simp only [c0, sub_zero] at e0
    rw [← e0]
    ext i; fin_cases i <;> simp [cross] <;> ring
  obtain ⟨r2, r3⟩ := perp pos W
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at r2 r3
  replace r2 : μ * (c1 * ⟪b - a, d - a⟫ + d1 * ⟪d - a, c - a⟫) = c3 * ⟪d - a, d - a⟫ := by
    rw [real_inner_comm (c - a) (d - a)]; simp only [inner_sub_left]; linear_combination r2
  replace r3 : μ * (c1 * ⟪u, b - a⟫ + d1 * ⟪u, c - a⟫) = c3 * ⟪u, d - a⟫ := by
    rw [real_inner_comm (b - a) u, real_inner_comm (c - a) u, real_inner_comm (d - a) u]; simp only [inner_sub_left]; linear_combination r3
  rw [hl, mul_zero, zero_add] at r3
  exact ⟨rfl, rfl, balance_aux hμ n3 n4 n6 hz hd r1 r2 (by linear_combination σ * r3) h⟩

/-! ### The outline -/

section Outline

variable {k : ℕ} {y : ZMod (k + 3) → ℝ³} {u : ℝ³}

theorem ne1 (i : ZMod (k + 3)) : i ≠ i + 1 := (index_ne (k := k + 2) (by omega) i).1
theorem ne2 (i : ZMod (k + 3)) : i ≠ i + 1 + 1 := (index_ne (k := k + 2) (by omega) i).2
theorem one_ne : (1 : ZMod (k + 3)) ≠ 0 := fun h => ne1 (k := k) 0 (by rw [zero_add, h])
theorem two_ne : (1 + 1 : ZMod (k + 3)) ≠ 0 := fun h => ne2 (k := k) 0 (by rw [zero_add, h])
theorem neg_ne : (-1 : ZMod (k + 3)) ≠ 1 := fun h => two_ne (k := k) (by nth_rw 1 [← h]; exact neg_add_cancel 1)

theorem sum3 {M : Type*} [AddCommMonoid M] (f : ZMod (k + 3) → M) (h : ∀ m, m ≠ 0 → m ≠ 1 → m ≠ -1 → f m = 0) :
    ∑ m, f m = f 0 + f 1 + f (-1) := by
  classical
  rw [← sum_subset (subset_univ {0, 1, -1}) fun m _ hm => ?_, sum_insert, sum_insert, sum_singleton, add_assoc]
  · simpa using neg_ne.symm
  · have := one_ne (k := k)
    simp [this, this.symm]
  · simp only [mem_insert, mem_singleton, not_or] at hm
    exact h m hm.1 hm.2.1 hm.2.2

theorem nonneg (hs : ∀ i j : ZMod (k + 3), j ≠ i → j ≠ i + 1 → 0 < det3 (y (i + 1) - y i) (y j - y i) u) (i j : ZMod (k + 3)) :
    0 ≤ det3 (y (i + 1) - y i) (y j - y i) u := by
  by_cases h1 : j = i
  · subst h1; simp [det3]
  by_cases h2 : j = i + 1
  · subst h2; refine le_of_eq ?_; coords
  · exact (hs i j h1 h2).le

/-- The velocity of `p` across `w`, for the turn that moves each point in the direction `b`, with a speed proportional to the height above `a`. -/
theorem row (u b a p w : ℝ³) (σ : ℝ) :
    det3 w (cross (σ • cross u b) p + -cross (σ • cross u b) a) u = σ * ⟪u, p - a⟫ * det3 w b u := by coords

variable {σ : ℝ} {b : ℝ³}

theorem weak (h1 : ⟪u, y 1 - y 0⟫ = 0) (hh : ∀ i, i ≠ 0 → i ≠ 1 → 0 < σ * ⟪u, y i - y 0⟫)
    (hb : ∀ m, m ≠ 0 → 0 ≤ det3 (y (m + 1) - y m) b u) : OpensWeakly y u (σ • cross u b) (-cross (σ • cross u b) (y 0)) := by
  have h : ∀ i, 0 ≤ σ * ⟪u, y i - y 0⟫ := fun i => by
    by_cases i0 : i = 0
    · simp [i0]
    by_cases i1 : i = 1
    · simp [i1, h1]
    exact (hh i i0 i1).le
  intro m
  rw [row, row]
  by_cases m0 : m = 0
  · subst m0; simp [h1]
  · exact ⟨mul_nonneg (h _) (hb m m0), mul_nonneg (h _) (hb m m0)⟩

/-- An end that stays on the line of its side is an end of the level side, or the direction is parallel to the side. -/
theorem tight (hh : ∀ i, i ≠ 0 → i ≠ 1 → 0 < σ * ⟪u, y i - y 0⟫) {m i : ZMod (k + 3)}
    (h : det3 (y (m + 1) - y m) (cross (σ • cross u b) (y i) + -cross (σ • cross u b) (y 0)) u = 0) (i0 : i ≠ 0) (i1 : i ≠ 1) :
    det3 (y (m + 1) - y m) b u = 0 := by
  rw [row] at h
  exact (mul_eq_zero.1 h).resolve_left (hh i i0 i1).ne'

theorem wide {V : Finset ℝ³} (hy : ∀ i, y i ∈ V) (hV : ∀ m, IsStrictSide V (y m) (y (m + 1)) u)
    (hs : ∀ i j : ZMod (k + 3), j ≠ i → j ≠ i + 1 → 0 < det3 (y (i + 1) - y i) (y j - y i) u)
    (h1 : ⟪u, y 1 - y 0⟫ = 0) (hh : ∀ i, i ≠ 0 → i ≠ 1 → 0 < σ * ⟪u, y i - y 0⟫)
    (D : 0 < det3 (y (1 + 1) - y 1) (y 0 - y (-1)) u) (hw : ⟪y 1 - y 0, y (-1) - y 0⟫ < 0 ∨ ⟪y 0 - y 1, y (1 + 1) - y 1⟫ < 0) :
    FreeAt V u ∧ IsLocallyRupert V := by
  have o := one_ne (k := k)
  have t := two_ne (k := k)
  have g := neg_ne (k := k)
  have o' : (-1 : ZMod (k + 3)) ≠ 0 := neg_ne_zero.2 o
  have c0 : (-1 : ZMod (k + 3)) + 1 = 0 := neg_add_cancel 1
  have s1 := hs (-1) 1 g.symm (by rwa [c0])
  rw [c0] at s1
  have s0 := fun (j : ZMod (k + 3)) (j0 : j ≠ 0) (j1 : j ≠ 1) => by simpa using hs 0 j j0 (by simpa using j1)
  have hb : ∀ m, m ≠ 0 → 0 < det3 (y (m + 1) - y m) ((y 0 - y (-1)) - (y (1 + 1) - y 1)) u := by
    intro m m0
    by_cases m1 : m = 1
    · subst m1; refine D.trans_eq ?_; coords
    by_cases m2 : m = -1
    · subst m2; rw [c0]; refine D.trans_eq ?_; coords
    have n4 := nonneg hs (-1) m
    rw [c0] at n4
    exact inward D (hs 1 0 o.symm t.symm) s1 (nonneg hs 1 m) n4 (s0 m m0 m1) (hs m 1 (Ne.symm m1) fun e => m0 (by simpa using e.symm))
      (hs m 0 m0.symm fun e => m2 (eq_neg_of_add_eq_zero_left e.symm))
  refine motionWithoutCounterforcesIsFree V (k + 3) y u _ _ hy hV (weak (σ := σ) h1 hh fun m hm => (hb m hm).le) fun c d n hc hd F T => ?_
  have zc : ∀ m, m ≠ 0 → m ≠ 1 → c m = 0 := fun m m0 m1 => by
    by_contra h; exact (hb m m0).ne' (tight hh (hc m h) m0 m1)
  have zd : ∀ m, m ≠ 0 → m ≠ -1 → d m = 0 := fun m m0 m1 => by
    by_contra h; exact (hb m m0).ne' (tight hh (hd m h) (fun e => m1 (eq_neg_of_add_eq_zero_left e)) fun e => m0 (by simpa using e))
  have zz : ∀ v : ℝ³, cross 0 v = 0 := fun v => by ext i; fin_cases i <;> simp [cross]
  rw [sum3 _ fun m m0 m1 m2 => by rw [zc m m0 m1, zd m m0 m2, add_zero, zero_smul]] at F
  rw [sum3 _ fun m m0 m1 m2 => by rw [zc m m0 m1, zd m m0 m2, zero_smul, zero_smul, add_zero, zz]] at T
  simp only [c0, zero_add, zc (-1) o' g, zd 1 o g.symm, add_zero, zero_smul] at F T
  obtain ⟨r1, r2, r3, r4⟩ := balance (n 0).1 (n 0).2 (n 1).1 (n (-1)).2 h1 (s0 _ t fun e => o (by simpa using e)) (s0 _ o' g) hw F T
  intro m
  by_cases m0 : m = 0
  · subst m0; exact ⟨r1, r2⟩
  constructor
  · by_cases m1 : m = 1
    · subst m1; exact r3
    · exact zc m m0 m1
  · by_cases m1 : m = -1
    · subst m1; exact r4
    · exact zd m m0 m1

theorem parallel {V : Finset ℝ³} (hy : ∀ i, y i ∈ V) (hV : ∀ m, IsStrictSide V (y m) (y (m + 1)) u)
    (hs : ∀ i j : ZMod (k + 3), j ≠ i → j ≠ i + 1 → 0 < det3 (y (i + 1) - y i) (y j - y i) u)
    (h1 : ⟪u, y 1 - y 0⟫ = 0) (hh : ∀ i, i ≠ 0 → i ≠ 1 → 0 < σ * ⟪u, y i - y 0⟫)
    (D : det3 (y (1 + 1) - y 1) (y (-1) - y 0) u = 0) (hz : 0 < ⟪y 1 - y 0, y (-1) - y 0⟫)
    (h : ⟪y (-1) - y 0, y (-1) - y 0⟫ * (σ * ⟪u, y (1 + 1) - y 0⟫) < ⟪y (-1) - y 0, y (1 + 1) - y 0⟫ * (σ * ⟪u, y (-1) - y 0⟫) ∨
      (⟪y (-1) - y 0, y (-1) - y 0⟫ - ⟪y 1 - y 0, y (-1) - y 0⟫) * (σ * ⟪u, y (1 + 1) - y 0⟫) <
        (⟪y (-1) - y 0, y (1 + 1) - y 0⟫ - ⟪y 1 - y 0, y (-1) - y 0⟫) * (σ * ⟪u, y (-1) - y 0⟫)) :
    FreeAt V u ∧ IsLocallyRupert V := by
  have o := one_ne (k := k)
  have t := two_ne (k := k)
  have g := neg_ne (k := k)
  have o' : (-1 : ZMod (k + 3)) ≠ 0 := neg_ne_zero.2 o
  have t' : (1 + 1 : ZMod (k + 3)) ≠ 1 := fun e => o (by simpa using e)
  have c0 : (-1 : ZMod (k + 3)) + 1 = 0 := neg_add_cancel 1
  have s1 := hs (-1) 1 g.symm (by rwa [c0])
  rw [c0] at s1
  have s0 := fun (j : ZMod (k + 3)) (j0 : j ≠ 0) (j1 : j ≠ 1) => by simpa using hs 0 j j0 (by simpa using j1)
  have D' : det3 (y (1 + 1) - y 1) (y 0 - y (-1)) u = 0 := by
    rw [show det3 (y (1 + 1) - y 1) (y 0 - y (-1)) u = -det3 (y (1 + 1) - y 1) (y (-1) - y 0) u by coords, D, neg_zero]
  have hb : ∀ m, m ≠ 0 → m ≠ 1 → m ≠ -1 → 0 < det3 (y (m + 1) - y m) (y 0 - y (-1)) u := by
    intro m m0 m1 m2
    have n4 := nonneg hs (-1) m
    rw [c0] at n4
    exact inward_parallel D' (s0 _ t t') s1 (nonneg hs 1 m) n4 (s0 m m0 m1) (hs m 1 (Ne.symm m1) fun e => m0 (by simpa using e.symm))
      (hs m 0 m0.symm fun e => m2 (eq_neg_of_add_eq_zero_left e.symm))
  have hb' : ∀ m, m ≠ 0 → 0 ≤ det3 (y (m + 1) - y m) (y 0 - y (-1)) u := by
    intro m m0
    by_cases m1 : m = 1
    · subst m1; exact D'.ge
    by_cases m2 : m = -1
    · subst m2; rw [c0]; refine le_of_eq ?_; coords
    · exact (hb m m0 m1 m2).le
  refine motionWithoutCounterforcesIsFree V (k + 3) y u _ _ hy hV (weak (σ := σ) h1 hh hb') fun c d n hc hd F T => ?_
  have zc : ∀ m, m ≠ 0 → m ≠ 1 → m ≠ -1 → c m = 0 := fun m m0 m1 m2 => by
    by_contra h; exact (hb m m0 m1 m2).ne' (tight hh (hc m h) m0 m1)
  have zd : ∀ m, m ≠ 0 → m ≠ 1 → m ≠ -1 → d m = 0 := fun m m0 m1 m2 => by
    by_contra h; exact (hb m m0 m1 m2).ne' (tight hh (hd m h) (fun e => m2 (eq_neg_of_add_eq_zero_left e)) fun e => m0 (by simpa using e))
  have zz : ∀ v : ℝ³, cross 0 v = 0 := fun v => by ext i; fin_cases i <;> simp [cross]
  rw [sum3 _ fun m m0 m1 m2 => by rw [zc m m0 m1 m2, zd m m0 m1 m2, add_zero, zero_smul]] at F
  rw [sum3 _ fun m m0 m1 m2 => by rw [zc m m0 m1 m2, zd m m0 m1 m2, zero_smul, zero_smul, add_zero, zz]] at T
  simp only [c0, zero_add] at F T
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := balance_parallel (n 0).1 (n 0).2 (n 1).1 (n 1).2 (n (-1)).2 h1 (s0 _ t t') (s0 _ o' g) D hz
    (hh _ o' g) h F T
  intro m
  by_cases m0 : m = 0
  · subst m0; exact ⟨r1, r2⟩
  by_cases m1 : m = 1
  · subst m1; exact ⟨r3, r4⟩
  by_cases m2 : m = -1
  · subst m2; exact ⟨r5, r6⟩
  · exact ⟨zc m m0 m1 m2, zd m m0 m1 m2⟩

end Outline

/-! ### Both directions of the view -/

theorem freeAt_neg {V : Finset ℝ³} {u : ℝ³} (h : FreeAt V (-u)) : FreeAt V u := by
  obtain ⟨ω, τ, h⟩ := h
  refine ⟨ω, τ, fun v hv => ?_⟩
  rcases h v hv with ⟨a, ha, b, hb, h1, h2, h3⟩ | ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4⟩
  · refine .inl ⟨b, hb, a, ha, h1.trans_eq ?_, h3.trans_eq ?_, h2.trans_eq ?_⟩ <;> coords
  · refine .inr ⟨a, ha, c, hc, b, hb, h1.trans_eq ?_, h4.trans_eq ?_, h3.trans_eq ?_, h2.trans_eq ?_⟩ <;> coords

variable {n k : ℕ} {x : Fin n → ℝ³} {u : ℝ³} {r : Fin (k + 3) → Fin n}

theorem strict {p : ZMod (k + 3) → Fin n} (h : Ccw (k := k + 2) x u p) (m : ZMod (k + 3)) :
    IsStrictSide (univ.image x) (x (p m)) (x (p (m + 1))) u := by
  intro v hv v1 v2
  obtain ⟨j, -, rfl⟩ := mem_image.1 hv
  exact h m j (fun e => v1 (e ▸ rfl)) fun e => v2 (e ▸ rfl)

theorem sides {p : ZMod (k + 3) → Fin n} (hr : Function.Injective p) (h : Ccw (k := k + 2) x u p) (i j : ZMod (k + 3)) (h1 : j ≠ i) (h2 : j ≠ i + 1) :
    0 < det3 (x (p (i + 1)) - x (p i)) (x (p j) - x (p i)) u := h i (p j) (hr.ne h1) (hr.ne h2)

/-- The heights are all negative or all positive. -/
theorem sign {h : Fin (k + 3) → ℝ} (H : (∀ i, i ≠ 0 → i ≠ 1 → h i < 0) ∨ ∀ i, i ≠ 0 → i ≠ 1 → 0 < h i) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i, i ≠ 0 → i ≠ 1 → 0 < σ * h i ∧ σ * h i = |h i| := by
  rcases H with H | H
  · exact ⟨-1, .inr rfl, fun i h0 h1 => ⟨by linarith [H i h0 h1], by rw [abs_of_neg (H i h0 h1)]; ring⟩⟩
  · exact ⟨1, .inl rfl, fun i h0 h1 => ⟨by linarith [H i h0 h1], by rw [abs_of_pos (H i h0 h1)]; ring⟩⟩

theorem two_eq : (2 : Fin (k + 3)) = (1 + 1 : ZMod (k + 3)) := Fin.ext (Nat.add_mod 1 1 (k + 3))

/-- The two sides meet on the inner side. -/
theorem meet {a b c d v : ℝ³} {s t w : ℝ} (hs : 0 < s) (e : a + s • (d - a) = b + t • (c - b) + w • v) (h : 0 < det3 (c - b) (a - b) v) :
    0 < det3 (c - b) (a - d) v := by
  have e2 : det3 (c - b) (a - b) v - s * det3 (c - b) (a - d) v = det3 (c - b) (a + s • (d - a)) v - det3 (c - b) (b + t • (c - b) + w • v) v := by coords
  rw [e, sub_self, sub_eq_zero] at e2
  exact pos_of_mul_pos_right (h.trans_eq e2) hs.le

theorem wide_ccw (hr : Function.Injective r) (hc : Ccw x u r) (h1 : ⟪u, x (r 1) - x (r 0)⟫ = 0)
    (hh : (∀ i, i ≠ 0 → i ≠ 1 → ⟪u, x (r i) - x (r 0)⟫ < 0) ∨ ∀ i, i ≠ 0 → i ≠ 1 → 0 < ⟪u, x (r i) - x (r 0)⟫)
    (hm : ∃ s t c : ℝ, 0 < s ∧ x (r 0) + s • (x (r (-1)) - x (r 0)) = x (r 1) + t • (x (r 2) - x (r 1)) + c • u)
    (hw : ⟪x (r 1) - x (r 0), x (r (-1)) - x (r 0)⟫ < 0 ∨ ⟪x (r 0) - x (r 1), x (r 2) - x (r 1)⟫ < 0) :
    FreeAt (univ.image x) u ∧ IsLocallyRupert (univ.image x) := by
  obtain ⟨σ, -, hσ⟩ := sign hh
  obtain ⟨s, t, c, hs, e⟩ := hm
  have S1 := sides (k := k) hr hc 1 0 one_ne.symm two_ne.symm
  rw [two_eq] at e hw
  exact wide (k := k) (y := fun i => x (r i)) (σ := σ) (fun i => mem_image_of_mem _ (mem_univ _)) (strict hc) (sides hr hc) h1
    (fun i i0 i1 => (hσ i i0 i1).1) (meet hs e S1) hw

theorem parallel_ccw (hr : Function.Injective r) (hc : Ccw x u r) (h1 : ⟪u, x (r 1) - x (r 0)⟫ = 0)
    (hh : (∀ i, i ≠ 0 → i ≠ 1 → ⟪u, x (r i) - x (r 0)⟫ < 0) ∨ ∀ i, i ≠ 0 → i ≠ 1 → 0 < ⟪u, x (r i) - x (r 0)⟫)
    (D : det3 (x (r 2) - x (r 1)) (x (r (-1)) - x (r 0)) u = 0) (hz : 0 < ⟪x (r 1) - x (r 0), x (r (-1)) - x (r 0)⟫)
    (h : ⟪x (r (-1)) - x (r 0), x (r (-1)) - x (r 0)⟫ / |⟪u, x (r (-1)) - x (r 0)⟫| < ⟪x (r (-1)) - x (r 0), x (r 2) - x (r 0)⟫ / |⟪u, x (r 2) - x (r 0)⟫| ∨
      (⟪x (r (-1)) - x (r 0), x (r (-1)) - x (r 0)⟫ - ⟪x (r (-1)) - x (r 0), x (r 1) - x (r 0)⟫) / |⟪u, x (r (-1)) - x (r 0)⟫| <
        (⟪x (r (-1)) - x (r 0), x (r 2) - x (r 0)⟫ - ⟪x (r (-1)) - x (r 0), x (r 1) - x (r 0)⟫) / |⟪u, x (r 2) - x (r 0)⟫|) :
    FreeAt (univ.image x) u ∧ IsLocallyRupert (univ.image x) := by
  obtain ⟨σ, -, hσ⟩ := sign hh
  have t' : (1 + 1 : ZMod (k + 3)) ≠ 1 := fun e => one_ne (k := k) (by simpa using e)
  obtain ⟨a1, a2⟩ := hσ 2 (by rw [two_eq]; exact two_ne) (by rw [two_eq]; exact t')
  obtain ⟨b1, b2⟩ : 0 < σ * ⟪u, x (r (-1)) - x (r 0)⟫ ∧ σ * ⟪u, x (r (-1)) - x (r 0)⟫ = |⟪u, x (r (-1)) - x (r 0)⟫| :=
    hσ _ (neg_ne_zero.2 (one_ne (k := k))) (neg_ne (k := k))
  rw [← a2, ← b2, div_lt_div_iff₀ b1 a1, div_lt_div_iff₀ b1 a1, real_inner_comm (x (r 1) - x (r 0))] at h
  rw [two_eq] at D h
  exact parallel (k := k) (y := fun i => x (r i)) (σ := σ) (fun i => mem_image_of_mem _ (mem_univ _)) (strict hc) (sides hr hc) h1
    (fun i i0 i1 => (hσ i i0 i1).1) D hz h

/-- The heights for the opposite view. -/
theorem flip_heights (hh : (∀ i, i ≠ 0 → i ≠ 1 → ⟪u, x (r i) - x (r 0)⟫ < 0) ∨ ∀ i, i ≠ 0 → i ≠ 1 → 0 < ⟪u, x (r i) - x (r 0)⟫) :
    (∀ i, i ≠ 0 → i ≠ 1 → ⟪-u, x (r i) - x (r 0)⟫ < 0) ∨ ∀ i, i ≠ 0 → i ≠ 1 → 0 < ⟪-u, x (r i) - x (r 0)⟫ := by
  simp only [inner_neg_left, neg_lt_zero, neg_pos]; exact hh.symm

theorem _root_.MinimalityExtra.levelSideWithWideAngleIsFree : LevelSideWithWideAngleIsFree := by
  intro n k x u r hr ho h1 hh hm hw
  rcases ccw_or (by omega) hr ho with hc | hc
  · exact wide_ccw hr hc h1 hh hm hw
  · obtain ⟨s, t, c, hs, e⟩ := hm
    obtain ⟨h2, h3⟩ := wide_ccw hr hc (by rw [inner_neg_left, h1, neg_zero]) (flip_heights hh) ⟨s, t, -c, hs, by rw [e, neg_smul_neg]⟩ hw
    exact ⟨freeAt_neg h2, h3⟩

theorem _root_.MinimalityExtra.levelSideBetweenParallelSidesIsFree : LevelSideBetweenParallelSidesIsFree := by
  intro n k x u r hr ho h1 hh D hz z d h
  rcases ccw_or (by omega) hr ho with hc | hc
  · exact parallel_ccw hr hc h1 hh D hz h
  · obtain ⟨h2, h3⟩ := parallel_ccw hr hc (by rw [inner_neg_left, h1, neg_zero]) (flip_heights hh) (by rw [show ∀ v w : ℝ³, det3 v w (-u) = -det3 v w u from fun v w => by coords, D, neg_zero]) hz
      (by simpa only [inner_neg_left, abs_neg] using h)
    exact ⟨freeAt_neg h2, h3⟩

end MinimalityExtra.LevelWideAngle
