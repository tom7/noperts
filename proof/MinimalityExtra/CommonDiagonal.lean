module

public import MinimalityExtra.PairOfOutlines
public import MinimalityExtra.PentagonalBipyramid.Statements1

/-!
# Two quadrilateral outlines with a common diagonal

Proof of `TwoQuadrilateralsCommonDiagonalLocally`, from `TwoOutlinesWithOppositeTurnsLocally`.

- `fan`: Four directions at a corner.
- `corners`: The turns of the path `c p d q`, if `c` and `d` are in the convex quadrilateral `a p b q`, on the two sides of its diagonal `p q`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.CommonDiagonal

open PairOfOutlines (D D_cyc D_turn D_smul turn turn_pos)
open PentagonOutline (Turns turns_of_outline)

theorem D_anti (z o a b : ℝ³) : D z o a b = -D z o b a := by simp only [D, det3, PiLp.sub_apply]; ring

/-- `c` is between `a` and `q`, and `d` is between `q` and `b`. So the turn from `d` to `c` has the sign of the turn from `b` to `a`. -/
theorem fan {z o q a b c d : ℝ³} (h1 : 0 < D z o q a) (h2 : 0 < D z o b q) (h3 : 0 ≤ D z o b a) (h4 : 0 ≤ D z o b d) (h5 : 0 ≤ D z o c a) (h6 : 0 ≤ D z o q c) (h7 : 0 ≤ D z o d q) :
    0 ≤ D z o d c := by
  have e1 := PairOfOutlines.D_four z o q a d c
  have e2 := PairOfOutlines.D_four z o b q a d
  rw [D_anti z o a c, D_anti z o q d] at e1
  rw [D_anti z o q d] at e2
  have e : D z o q a * D z o b q * D z o d c = D z o b d * D z o q c * D z o q a + D z o d q * D z o c a * D z o b q + D z o d q * D z o q c * D z o b a := by
    linear_combination D z o b q * e1 - D z o q c * e2
  refine nonneg_of_mul_nonneg_right (a := D z o q a * D z o b q) ?_ (mul_pos h1 h2)
  rw [e]
  exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg h4 h6) h1.le) (mul_nonneg (mul_nonneg h7 h5) h2.le)) (mul_nonneg (mul_nonneg h7 h6) h3)

theorem corners {n : ℕ} {x : Fin n → ℝ³} {z : ℝ³} {a b c d p q : Fin n} (pa : 0 < D z (x p) (x q) (x a)) (pb : 0 < D z (x p) (x b) (x q))
    (s1 : ∀ j, 0 ≤ D z (x a) (x p) (x j)) (s2 : ∀ j, 0 ≤ D z (x p) (x b) (x j)) (s3 : ∀ j, 0 ≤ D z (x b) (x q) (x j)) (s4 : ∀ j, 0 ≤ D z (x q) (x a) (x j))
    (hc : 0 ≤ D z (x p) (x q) (x c)) (hd : 0 ≤ D z (x p) (x d) (x q)) : 0 ≤ D z (x c) (x p) (x d) ∧ 0 ≤ D z (x d) (x q) (x c) := by
  have k1 := s1 c
  have k3 := s3 d
  have k4 := s4 b
  rw [D_cyc] at k1 k3
  constructor
  · rw [D_cyc]
    exact fan pa pb (s2 a) (s2 d) k1 hc hd
  · rw [D_cyc]
    rw [D_cyc] at pa hc
    rw [← D_cyc] at pb hd
    exact fan (o := x q) (q := x p) (a := x b) (b := x a) (c := x d) (d := x c) pb pa k4 (s4 c) k3 hd hc

theorem weak {n k : ℕ} {x : Fin n → ℝ³} {s : ℝ} {u : ℝ³} {r : Fin (k + 1) → Fin n} (h : Turns x s u r) (i : Fin (k + 1)) (j : Fin n) : 0 ≤ D (s • u) (x (r i)) (x (r (i + 1))) (x j) := by
  by_cases h1 : j = r i
  · rw [h1]; refine le_of_eq ?_; simp only [D, det3, PiLp.sub_apply]; ring
  by_cases h2 : j = r (i + 1)
  · rw [h2]; refine le_of_eq ?_; simp only [D, det3, PiLp.sub_apply]; ring
  exact (h.2 i j h1 h2).le

theorem outline_smul {n k : ℕ} {x : Fin n → ℝ³} {s : ℝ} {u : ℝ³} {r : Fin (k + 1) → Fin n} (s0 : s ≠ 0) (h : HasOutline x u r) : HasOutline x (s • u) r :=
  ⟨smul_ne_zero s0 h.1, fun i => by
    obtain ⟨m, h1, h2⟩ := h.2 i
    exact ⟨m, by rw [real_inner_smul_right, h1, mul_zero], h2⟩⟩

/-- A convex quadrilateral `a p b q`, and two points `c`, `d` on the sides of `a` and `b`. The path `c p d q` turns to the left. -/
theorem turns_nonneg {n : ℕ} {x : Fin n → ℝ³} {s : ℝ} {u : ℝ³} {a b c d p q : Fin n} (hr : Function.Injective ![a, p, b, q]) (h : Turns x s u ![a, p, b, q])
    (h1 : 0 ≤ D u (x p) (x q) (x a) * D u (x p) (x q) (x c)) (h2 : 0 ≤ D u (x p) (x q) (x b) * D u (x p) (x q) (x d)) :
    0 ≤ D (s • u) (x c) (x p) (x d) ∧ 0 ≤ D (s • u) (x p) (x d) (x q) ∧ 0 ≤ D (s • u) (x d) (x q) (x c) ∧ 0 ≤ D (s • u) (x q) (x c) (x p) := by
  have ne : ∀ i j : Fin 4, i ≠ j → (![a, p, b, q] : Fin 4 → Fin n) i ≠ ![a, p, b, q] j := fun i j => hr.ne
  have ss : 0 < s * s := by rcases h.1 with rfl | rfl <;> norm_num
  have pa : 0 < D (s • u) (x p) (x q) (x a) := by rw [← D_cyc]; exact h.2 0 q (ne 3 0 (by decide)) (ne 3 1 (by decide))
  have pb : 0 < D (s • u) (x p) (x b) (x q) := h.2 1 q (ne 3 1 (by decide)) (ne 3 2 (by decide))
  have hc : 0 ≤ D (s • u) (x p) (x q) (x c) := by
    refine nonneg_of_mul_nonneg_right ?_ pa
    rw [D_smul, D_smul]; linarith [mul_nonneg ss.le h1]
  have hd : 0 ≤ D (s • u) (x p) (x d) (x q) := by
    refine nonneg_of_mul_nonneg_right ?_ pb
    rw [D_anti _ _ (x b), D_anti _ _ (x d), D_smul, D_smul]; linarith [mul_nonneg ss.le h2]
  obtain ⟨k1, k2⟩ := corners pa pb (weak h 0) (weak h 1) (weak h 2) (weak h 3) hc hd
  exact ⟨k1, hd, k2, by rwa [D_cyc] at hc⟩

theorem _root_.MinimalityExtra.twoQuadrilateralsCommonDiagonalLocally : TwoQuadrilateralsCommonDiagonalLocally := by
  intro n x a b c d p q v w hr hr' hv hw s h1 h2 h3 h4 A
  obtain ⟨σ, hσ⟩ := turns_of_outline (k := 3) (by omega) hr hv
  obtain ⟨τ, hτ⟩ := turns_of_outline (k := 3) (by omega) hr' hw
  have σ0 : σ ≠ 0 := by rcases hσ.1 with rfl | rfl <;> norm_num
  have τ0 : -τ ≠ 0 := by rcases hτ.1 with rfl | rfl <;> norm_num
  obtain ⟨p1, p2, p3, p4⟩ := turns_nonneg hr hσ h1 h2
  obtain ⟨q1, q2, q3, q4⟩ := turns_nonneg hr' hτ h3 h4
  have T : ∀ i : Fin 4, 0 < turn x (k := 1) ![a, p, b, q] i (σ • v) := fun i => by rw [PairOfOutlines.turn_smul]; exact turn_pos hr hσ i
  have T' : ∀ i : Fin 4, 0 < turn x (k := 1) ![c, p, d, q] i (τ • w) := fun i => by rw [PairOfOutlines.turn_smul]; exact turn_pos hr' hτ i
  have ng : (-τ) • w = (-1 : ℝ) • τ • w := by rw [smul_smul, neg_one_mul]
  have R : ∀ i : Fin 4, 0 ≤ turn x (k := 1) ![a, p, b, q] i ((-τ) • w) := fun i => by
    rw [ng, PairOfOutlines.turn_smul]
    have : turn x (k := 1) ![a, p, b, q] i (τ • w) ≤ 0 := by
      have f : ∀ i j k, D (τ • w) i j k = -D (τ • w) k j i := fun i j k => by simp only [D, det3, PiLp.sub_apply]; ring
      fin_cases i
      · change det3 (x p - x a) (x b - x p) (τ • w) ≤ 0
        rw [D_turn, f]; linarith
      · change det3 (x b - x p) (x q - x b) (τ • w) ≤ 0
        rw [D_turn, f]; linarith
      · change det3 (x q - x b) (x a - x q) (τ • w) ≤ 0
        rw [D_turn, f]; linarith
      · change det3 (x a - x q) (x p - x a) (τ • w) ≤ 0
        rw [D_turn, f]; linarith
    linarith
  have R' : ∀ i : Fin 4, 0 ≤ turn x (k := 1) ![c, p, d, q] i (σ • v) := fun i => by
    fin_cases i
    · change 0 ≤ det3 (x p - x c) (x d - x p) (σ • v)
      rw [D_turn]; exact p1
    · change 0 ≤ det3 (x d - x p) (x q - x d) (σ • v)
      rw [D_turn]; exact p2
    · change 0 ≤ det3 (x q - x d) (x c - x q) (σ • v)
      rw [D_turn]; exact p3
    · change 0 ≤ det3 (x c - x q) (x p - x c) (σ • v)
      rw [D_turn]; exact p4
  refine twoOutlinesWithOppositeTurnsLocally n 1 1 x ![a, p, b, q] ![c, p, d, q] (σ • v) ((-τ) • w) hr hr' (outline_smul σ0 hv) (fun i => mul_nonneg (T i).le (R i)) (outline_smul τ0 hw).1
    (subset_closure ⟨outline_smul τ0 hw, fun i => ?_⟩) A
  refine mul_nonpos_of_nonneg_of_nonpos (R' i) ?_
  have := (T' i).le
  change turn x (k := 1) ![c, p, d, q] i ((-τ) • w) ≤ 0
  rw [ng, PairOfOutlines.turn_smul]; linarith

end MinimalityExtra.CommonDiagonal
