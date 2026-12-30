module

public import Mathlib

/-!
# Right-angled solids with equal lengths near the Septopert: the inequalities

The numbers for `MinimalityExtra.RightAngledSolidNearTheSeptopert`. The outer picture is a pentagon with the corners `(0, 0)`, `(1, e)`, `(Xj, Yj)`, `(Xi, Yi)`, `(0, Yb)`. A point is strictly inside if five signs are positive (`Strict`).
`Weak` allows a point on a side, if the direction `(1, 4)` leads to the inside.

* `Outer`: The bounds for the outer pentagon.
* `weak_tip`, ..., `weak_Ai`: The seven points of the inner copy.
* `numbers`: All seven together, after a small translation.
* `twist_bounds`: What the failure of the two comparisons says about two rows.
-/

@[expose] public section

open Filter Topology

namespace EqualLengthBox

/-- The point `(x, y)` is strictly on the left of the five sides of the pentagon. -/
def Strict (e Xj Yj Xi Yi Yb x y : ℝ) : Prop :=
  0 < y - e * x ∧ 0 < (Xj - 1) * (y - e) - (Yj - e) * (x - 1) ∧ 0 < (Xi - Xj) * (y - Yj) - (Yi - Yj) * (x - Xj) ∧
    0 < (0 - Xi) * (y - Yi) - (Yb - Yi) * (x - Xi) ∧ 0 < Yb * x

/-- The point `(x, y)` is on the left of the five sides, or on a side that the direction `(1, 4)` crosses to the left. -/
def Weak (e Xj Yj Xi Yi Yb x y : ℝ) : Prop :=
  (0 < y - e * x ∨ 0 ≤ y - e * x ∧ e < 4) ∧
  (0 < (Xj - 1) * (y - e) - (Yj - e) * (x - 1) ∨ 0 ≤ (Xj - 1) * (y - e) - (Yj - e) * (x - 1) ∧ 0 < (Xj - 1) * 4 - (Yj - e)) ∧
  0 < (Xi - Xj) * (y - Yj) - (Yi - Yj) * (x - Xj) ∧ 0 < (0 - Xi) * (y - Yi) - (Yb - Yi) * (x - Xi) ∧ (0 ≤ x ∧ 0 < Yb)

theorem eventually_pos {a b : ℝ} (h : 0 < a ∨ 0 ≤ a ∧ 0 < b) : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < a + δ * b := by
  rcases h with h | ⟨h, hb⟩
  · have hc : Continuous fun δ : ℝ => a + δ * b := by fun_prop
    exact (hc.tendsto' 0 a (by simp)).eventually (lt_mem_nhds h) |>.filter_mono nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact add_pos_of_nonneg_of_pos h (mul_pos hδ hb)

theorem Weak.eventually {e Xj Yj Xi Yi Yb x y : ℝ} (h : Weak e Xj Yj Xi Yi Yb x y) : ∀ᶠ δ : ℝ in 𝓝[>] 0, Strict e Xj Yj Xi Yi Yb (x + δ) (y + 4 * δ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have k1 := eventually_pos (b := 4 - e) (h1.imp_right fun h => ⟨h.1, sub_pos.2 h.2⟩)
  have k2 := eventually_pos h2
  have k3 := eventually_pos (b := (Xi - Xj) * 4 - (Yi - Yj)) (.inl h3)
  have k4 := eventually_pos (b := (0 - Xi) * 4 - (Yb - Yi)) (.inl h4)
  have k5 := eventually_pos (a := Yb * x) (b := Yb) (.inr ⟨mul_nonneg h6.le h5, h6⟩)
  filter_upwards [k1, k2, k3, k4, k5] with δ a1 a2 a3 a4 a5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Bounds for the outer pentagon. The slope of the upper left side is between `1.21` and `1.4`. -/
structure Outer (e Xj Yj Xi Yi Yb : ℝ) : Prop where
  e0 : 0 < e
  e1 : e < 103 / 1000
  Xj0 : 1806 / 1000 < Xj
  Xj1 : Xj < 1856 / 1000
  Yj0 : 2207 / 1000 < Yj - e
  Yj1 : Yj - e < 2312 / 1000
  Xi0 : 1306 / 1000 < Xi
  Xi1 : Xi < 1356 / 1000
  Yb0 : 1 < Yb
  Yb1 : Yb < 1196 / 1000
  a0 : 452 / 1000 < Xj - Xi
  b0 : 0 < Yi - Yj
  b1 : Yi - Yj < 625 / 1000
  s0 : 121 / 100 * Xi < Yi - Yb
  s1 : Yi - Yb < 7 / 5 * Xi

section Points

variable {e Xj Yj Xi Yi Yb : ℝ} (O : Outer e Xj Yj Xi Yi Yb)
include O

theorem weak_tip : Weak e Xj Yj Xi Yi Yb 0 (2 * e) := by
  obtain ⟨e0, e1, Xj0, Xj1, Yj0, Yj1, Xi0, Xi1, Yb0, Yb1, a0, b0, b1, s0, s1⟩ := O
  refine ⟨.inl (by linarith), .inl ?_, ?_, ?_, le_rfl, by linarith⟩
  · nlinarith [mul_pos (show 0 < Xj - 1 by linarith) e0]
  · nlinarith [mul_pos (show 0 < Xj - Xi by linarith) (show 0 < Yj - 2 * e by linarith), mul_pos b0 (show 0 < Xj by linarith)]
  · nlinarith [mul_pos (show 0 < Xi by linarith) (show 0 < Yb - 2 * e by linarith)]

theorem weak_Bi : Weak e Xj Yj Xi Yi Yb 1 e := by
  obtain ⟨e0, e1, Xj0, Xj1, Yj0, Yj1, Xi0, Xi1, Yb0, Yb1, a0, b0, b1, s0, s1⟩ := O
  refine ⟨.inr ⟨by linarith, by linarith⟩, .inr ⟨by linarith, by linarith⟩, ?_, ?_, zero_le_one, by linarith⟩
  · nlinarith [mul_pos (show 0 < Xj - Xi by linarith) (show 0 < Yj - e by linarith), mul_pos b0 (show 0 < Xj - 1 by linarith)]
  · nlinarith [mul_pos (show 0 < Xi by linarith) (show 0 < Yb - e by linarith)]

theorem weak_Bj {y : ℝ} (h0 : 1 / 2 < y) (h1 : y < Yb) : Weak e Xj Yj Xi Yi Yb 0 y := by
  obtain ⟨e0, e1, Xj0, Xj1, Yj0, Yj1, Xi0, Xi1, Yb0, Yb1, a0, b0, b1, s0, s1⟩ := O
  refine ⟨.inl (by linarith), .inl ?_, ?_, ?_, le_rfl, by linarith⟩
  · nlinarith [mul_pos (show 0 < Xj - 1 by linarith) (show 0 < y - e by linarith)]
  · nlinarith [mul_pos (show 0 < Xj - Xi by linarith) (show 0 < Yj - y by linarith), mul_pos b0 (show 0 < Xj by linarith)]
  · nlinarith [mul_pos (show 0 < Xi by linarith) (show 0 < Yb - y by linarith)]

/-- A point well inside, such as `A_k`. -/
theorem weak_Ak {x y : ℝ} (x0 : 113 / 100 < x) (x1 : x < 120 / 100) (y0 : 13 / 10 < y) (y1 : y < 18 / 10) : Weak e Xj Yj Xi Yi Yb x y := by
  obtain ⟨e0, e1, Xj0, Xj1, Yj0, Yj1, Xi0, Xi1, Yb0, Yb1, a0, b0, b1, s0, s1⟩ := O
  refine ⟨.inl ?_, .inl ?_, ?_, ?_, by linarith, by linarith⟩
  · nlinarith [mul_pos e0 (show 0 < 120 / 100 - x by linarith)]
  · nlinarith [mul_pos (show 0 < Xj - 1 - 806 / 1000 by linarith) (show 0 < y - e by linarith), mul_pos (show 0 < 2312 / 1000 - (Yj - e) by linarith) (show 0 < x - 1 by linarith)]
  · nlinarith [mul_pos (show 0 < Xj - Xi by linarith) (show 0 < Yj - y by linarith), mul_pos b0 (show 0 < Xj - x by linarith)]
  · nlinarith [mul_pos (show 0 < Xi by linarith) (show 0 < 18 / 10 - y by linarith), mul_pos (show 0 < Yi - Yb - 121 / 100 * Xi by linarith) (show 0 < x by linarith),
      mul_pos (show 0 < Xi by linarith) (show 0 < x - 113 / 100 by linarith)]

/-- The point `B_k`. It is close to the corner `A_i` and lower. -/
theorem weak_Bk {y : ℝ} (y0 : 2 < y) (h : 44 / 1000 < Yi - y) (l : Xi - 133 / 100 < 241 / 10000) (r : 133 / 100 - Xi < 236 / 10000) : Weak e Xj Yj Xi Yi Yb (133 / 100) y := by
  obtain ⟨e0, e1, Xj0, Xj1, Yj0, Yj1, Xi0, Xi1, Yb0, Yb1, a0, b0, b1, s0, s1⟩ := O
  refine ⟨.inl (by linarith), .inl ?_, ?_, ?_, by norm_num, by linarith⟩
  · nlinarith [mul_pos (show 0 < Xj - 1 - 806 / 1000 by linarith) (show 0 < y - e by linarith)]
  · nlinarith [mul_pos (show 0 < Xj - Xi - 452 / 1000 by linarith) (show 0 < Yi - y by linarith), mul_pos b0 (show 0 < 236 / 10000 - (133 / 100 - Xi) by linarith)]
  · nlinarith [mul_pos (show 0 < Xi by linarith) (show 0 < Yi - y - 44 / 1000 by linarith), mul_pos (show 0 < Yi - Yb by linarith) (show 0 < 241 / 10000 - (Xi - 133 / 100) by linarith),
      mul_pos (show 0 < Yi - Yb by linarith) (show 0 < 236 / 10000 - (133 / 100 - Xi) by linarith)]

/-- The point `A_j` of the copy: to the left and a little lower. -/
theorem weak_Aj {u v E d : ℝ} (E0 : 0 < E) (d0 : 0 ≤ d) (hs : E + d ≤ 1 / 50) (hu : u = -(33 / 100 * E + 233 / 100 * d)) (v0 : 0 < v) (v1 : v < 363 / 1000 * E + 138 / 100 * d) :
    Weak e Xj Yj Xi Yi Yb (Xj + u) (Yj - v) := by
  obtain ⟨e0, e1, Xj0, Xj1, Yj0, Yj1, Xi0, Xi1, Yb0, Yb1, a0, b0, b1, s0, s1⟩ := O
  have u0 : 0 < -u := by rw [hu]; linarith
  have u1 : -u < 5 / 100 := by rw [hu]; linarith
  refine ⟨.inl ?_, .inl ?_, ?_, ?_, by linarith, by linarith⟩
  · nlinarith [mul_pos e0 (show 0 < 2 - (Xj + u) by linarith)]
  · nlinarith [mul_pos (show 0 < Yj - e - 2207 / 1000 by linarith) u0, mul_pos (show 0 < 1856 / 1000 - Xj by linarith) v0]
  · nlinarith [mul_pos (show 0 < Xj - Xi by linarith) v0, mul_pos b0 u0]
  · nlinarith [mul_pos (show 0 < Xi by linarith) (show 0 < 2415 / 1000 - (Yj - v) by linarith), mul_pos (show 0 < Yi - Yb - 121 / 100 * Xi by linarith) (show 0 < Xj + u by linarith),
      mul_pos (show 0 < Xi by linarith) (show 0 < Xj + u - 1756 / 1000 by linarith)]

/-- The point `A_i` of the copy. -/
theorem weak_Ai {u v E f M ε : ℝ} (E0 : 0 < E) (E1 : E ≤ 1 / 50) (f0 : 0 ≤ f) (fE : f ≤ E) (M0 : -(604 / 1000 * f) ≤ M) (M1 : M ≤ 604 / 1000 * f) (ε0 : -(132 / 1000 * f) ≤ ε) (ε1 : ε ≤ 132 / 1000 * f)
    (hu : u = (146 / 127 + 133 / 100) * M + ε - 133 / 100 * f) (hv : v ≤ 353 / 100 * M - 153 / 100 * f - 117 / 100 * E) (v0 : -(1 / 5) < v) : Weak e Xj Yj Xi Yi Yb (Xi + u) (Yi + v) := by
  obtain ⟨e0, e1, Xj0, Xj1, Yj0, Yj1, Xi0, Xi1, Yb0, Yb1, a0, b0, b1, s0, s1⟩ := O
  have u0 : -(6 / 100) < u := by rw [hu]; linarith
  have u1 : u < 6 / 100 := by rw [hu]; linarith
  have u2 : u ≤ 3 / 10 * f := by rw [hu]; linarith
  have v1 : 56 / 100 * f + E / 1000 ≤ -v := by linarith
  refine ⟨.inl ?_, .inl ?_, ?_, ?_, by linarith, by linarith⟩
  · nlinarith [mul_pos e0 (show 0 < 2 - (Xi + u) by linarith)]
  · nlinarith [mul_pos (show 0 < Xj - 1 - 806 / 1000 by linarith) (show 0 < Yi + v - e by linarith), mul_pos (show 0 < 2312 / 1000 - (Yj - e) by linarith) (show 0 < Xi + u - 1 by linarith)]
  · have h1 : (Yi - Yj) * u ≤ 625 / 1000 * (3 / 10 * f) :=
      (mul_le_mul_of_nonneg_left u2 b0.le).trans (mul_le_mul_of_nonneg_right b1.le (by linarith))
    have h2 : 452 / 1000 * (56 / 100 * f + E / 1000) ≤ (Xj - Xi) * -v :=
      (mul_le_mul_of_nonneg_left v1 (by norm_num)).trans (mul_le_mul_of_nonneg_right a0.le (by linarith))
    linarith
  · obtain ⟨c, hc⟩ : ∃ c, c = Yi - Yb := ⟨_, rfl⟩
    rw [← hc] at s0 s1
    have h1 : Xi * (117 / 100 * f + 153 / 100 * f - 353 / 100 * M) ≤ Xi * -v := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : c * ((146 / 127 + 133 / 100) * M - 132 / 1000 * f - 133 / 100 * f) ≤ c * u := mul_le_mul_of_nonneg_left (by rw [hu]; linarith) (by linarith)
    have h2 : Xi * (56 / 100 * f + E / 1000) ≤ Xi * -v := mul_le_mul_of_nonneg_left v1 (by linarith)
    have p1 := mul_nonneg (show 0 ≤ 604 / 1000 * f - M by linarith) (show 0 ≤ c - 121 / 100 * Xi by linarith)
    have p2 := mul_nonneg (show 0 ≤ 604 / 1000 * f - M by linarith) (show 0 ≤ 7 / 5 * Xi - c by linarith)
    have p3 := mul_nonneg (show 0 ≤ M + 604 / 1000 * f by linarith) (show 0 ≤ c - 121 / 100 * Xi by linarith)
    have p4 := mul_nonneg (show 0 ≤ M + 604 / 1000 * f by linarith) (show 0 ≤ 7 / 5 * Xi - c by linarith)
    have p5 := mul_nonneg f0 (show 0 ≤ 7 / 5 * Xi - c by linarith)
    have p6 := mul_nonneg f0 (show 0 ≤ Xi by linarith)
    have p7 := mul_pos E0 (show 0 < Xi by linarith)
    have e : (0 - Xi) * (Yi + v - Yi) - (Yb - Yi) * (Xi + u - Xi) = Xi * -v + c * u := by rw [hc]; ring
    rw [e]
    nlinarith

end Points

/-- The bounds for the outer pentagon, from the bounds for the coordinates. -/
theorem outer_of {a₁ a₂ a₃ b₁ b₂ b₃ ρ : ℝ} (ha₁ : |a₁ - 11 / 14| ≤ 1 / 100) (ha₂ : |a₂ - 2 / 7| ≤ 1 / 100) (ha₃ : |a₃ - 11 / 14| ≤ 1 / 100)
    (hb₁ : |b₁ - 2 / 7| ≤ 1 / 100) (hb₂ : |b₂ - 11 / 14| ≤ 1 / 100) (hb₃ : |b₃ - 11 / 14| ≤ 1 / 100) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 771 / 10000) :
    Outer (133 / 100 * ρ) (a₁ + 133 / 100 * a₃) (a₂ + 253 / 100 * a₃ + ρ * (133 / 100 * a₁ + 253 / 100 * a₂ - a₃)) (b₁ + 133 / 100 * b₃)
      (b₂ + 253 / 100 * b₃ + ρ * (133 / 100 * b₁ + 253 / 100 * b₂ - b₃)) (1 + 253 / 100 * ρ) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 133 / 100 * a₁ + 253 / 100 * a₂ - a₃ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 133 / 100 * b₁ + 253 / 100 * b₂ - b₃ := ⟨_, rfl⟩
  rw [← hN, ← hP]
  have a1 := abs_le.1 ha₁; have a2 := abs_le.1 ha₂; have a3 := abs_le.1 ha₃
  have b1 := abs_le.1 hb₁; have b2 := abs_le.1 hb₂; have b3 := abs_le.1 hb₃
  have n0 := mul_le_mul_of_nonneg_left (show 932 / 1000 ≤ N by linarith) ρ0.le
  have n1 := mul_le_mul_of_nonneg_left (show N ≤ 10309 / 10000 by linarith) ρ0.le
  have p0 := mul_le_mul_of_nonneg_left (show 1533 / 1000 ≤ P by linarith) ρ0.le
  have p1 := mul_le_mul_of_nonneg_left (show P ≤ 1631 / 1000 by linarith) ρ0.le
  clear hN hP ha₁ ha₂ ha₃ hb₁ hb₂ hb₃
  constructor <;> linarith

theorem weak_Bk_of {e Xj Yj Yb b₁ b₂ b₃ ρ : ℝ} (hb₁ : |b₁ - 2 / 7| ≤ 1 / 100) (hb₂ : |b₂ - 11 / 14| ≤ 1 / 100) (hb₃ : |b₃ - 11 / 14| ≤ 1 / 100) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 771 / 10000)
    (O : Outer e Xj Yj (b₁ + 133 / 100 * b₃) (b₂ + 253 / 100 * b₃ + ρ * (133 / 100 * b₁ + 253 / 100 * b₂ - b₃)) Yb) :
    Weak e Xj Yj (b₁ + 133 / 100 * b₃) (b₂ + 253 / 100 * b₃ + ρ * (133 / 100 * b₁ + 253 / 100 * b₂ - b₃)) Yb (133 / 100) (253 / 100 + 366 / 100 * ρ) := by
  have b1 := abs_le.1 hb₁; have b2 := abs_le.1 hb₂; have b3 := abs_le.1 hb₃
  have p0 := mul_le_mul_of_nonneg_left (show 1533 / 1000 ≤ 133 / 100 * b₁ + 253 / 100 * b₂ - b₃ by linarith) ρ0.le
  exact weak_Bk O (by linarith) (by linarith) (by linarith) (by linarith)

theorem weak_Ak_of {e Xj Yj Xi Yi Yb c₁ c₂ c₃ ρ : ℝ} (hc₁ : |c₁ - 11 / 14| ≤ 1 / 100) (hc₂ : |c₂ - 11 / 14| ≤ 1 / 100) (hc₃ : |c₃ - 2 / 7| ≤ 1 / 100) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 771 / 10000)
    (O : Outer e Xj Yj Xi Yi Yb) : Weak e Xj Yj Xi Yi Yb (c₁ + 133 / 100 * c₃) (c₂ + 253 / 100 * c₃ - ρ * (133 / 100 * c₁ + 253 / 100 * c₂ - c₃) + 266 / 100 * ρ) := by
  have c1 := abs_le.1 hc₁; have c2 := abs_le.1 hc₂; have c3 := abs_le.1 hc₃
  have q0 := mul_le_mul_of_nonneg_left (show 26 / 10 ≤ 133 / 100 * c₁ + 253 / 100 * c₂ - c₃ by linarith) ρ0.le
  have q1 := mul_le_mul_of_nonneg_left (show 133 / 100 * c₁ + 253 / 100 * c₂ - c₃ ≤ 285 / 100 by linarith) ρ0.le
  exact weak_Ak O (by linarith) (by linarith) (by linarith) (by linarith)

/-- **The passage in numbers.** The outer rows are `(a₁, a₂, a₃)` for `A_j` and `(b₁, b₂, b₃)` for `A_i`, in the order `i`, `j`, `k` of the columns, and the rows of the copy have a prime. -/
theorem numbers {a₁ a₂ a₃ b₁ b₂ b₃ a₁' a₂' a₃' b₁' b₂' b₃' c₁' c₂' c₃' E d η f M ε : ℝ}
    (ha₁ : |a₁ - 11 / 14| ≤ 1 / 100) (ha₂ : |a₂ - 2 / 7| ≤ 1 / 100) (ha₃ : |a₃ - 11 / 14| ≤ 1 / 100)
    (hb₁ : |b₁ - 2 / 7| ≤ 1 / 100) (hb₂ : |b₂ - 11 / 14| ≤ 1 / 100) (hb₃ : |b₃ - 11 / 14| ≤ 1 / 100)
    (ha₁' : |a₁' - 11 / 14| ≤ 1 / 100) (ha₂' : |a₂' - 2 / 7| ≤ 1 / 100) (ha₃' : |a₃' - 11 / 14| ≤ 1 / 100)
    (hb₁' : |b₁' - 2 / 7| ≤ 1 / 100) (hb₂' : |b₂' - 11 / 14| ≤ 1 / 100) (hb₃' : |b₃' - 11 / 14| ≤ 1 / 100)
    (hc₁' : |c₁' - 11 / 14| ≤ 1 / 100) (hc₂' : |c₂' - 11 / 14| ≤ 1 / 100) (hc₃' : |c₃' - 2 / 7| ≤ 1 / 100)
    (E0 : 0 < E) (d0 : 0 ≤ d) (e₁ : a₁ - a₁' = d - E) (e₃ : a₃ - a₃' = d + E) (e₂ : a₂ - a₂' = 146 / 127 * d + η) (hη : |η| ≤ 132 / 1000 * E)
    (f0 : 0 ≤ f) (fE : f ≤ E) (g₂ : b₂' - b₂ = M + f) (g₃ : b₃' - b₃ = M - f) (g₁ : b₁' - b₁ = 146 / 127 * M + ε) (hM : |M| ≤ 604 / 1000 * f) (hε : |ε| ≤ 132 / 1000 * f) :
    ∃ ρ s₁ s₂ : ℝ,
      let X (x _y z : ℝ) := x + 133 / 100 * z
      let Y (σ x y z : ℝ) := y + 253 / 100 * z + σ * ρ * (133 / 100 * x + 253 / 100 * y - z)
      let S (x y z : ℝ) := Strict (Y 1 1 0 0) (X a₁ a₂ a₃) (Y 1 a₁ a₂ a₃) (X b₁ b₂ b₃) (Y 1 b₁ b₂ b₃) (Y 1 0 1 0) (X x y z + s₁) (Y (-1) x y z + s₂)
      S 0 0 0 ∧ S 1 0 0 ∧ S 0 1 0 ∧ S 0 0 1 ∧ S a₁' a₂' a₃' ∧ S b₁' b₂' b₃' ∧ S c₁' c₂' c₃' := by
  have hs : E + d ≤ 1 / 50 := by have := abs_le.1 ha₃; have := abs_le.1 ha₃'; linarith
  obtain ⟨N, hN⟩ : ∃ N, N = 133 / 100 * a₁ + 253 / 100 * a₂ - a₃ := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N', N' = 133 / 100 * a₁' + 253 / 100 * a₂' - a₃' := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 133 / 100 * b₁ + 253 / 100 * b₂ - b₃ := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = 133 / 100 * b₁' + 253 / 100 * b₂' - b₃' := ⟨_, rfl⟩
  have row : ∀ {x y z : ℝ}, |x - 11 / 14| ≤ 1 / 100 → |y - 2 / 7| ≤ 1 / 100 → |z - 11 / 14| ≤ 1 / 100 → 932 / 1000 ≤ 133 / 100 * x + 253 / 100 * y - z ∧ 133 / 100 * x + 253 / 100 * y - z ≤ 10309 / 10000 := by
    intro x y z hx hy hz
    have := abs_le.1 hx; have := abs_le.1 hy; have := abs_le.1 hz
    constructor <;> linarith
  have row' : ∀ {x y z : ℝ}, |x - 2 / 7| ≤ 1 / 100 → |y - 11 / 14| ≤ 1 / 100 → |z - 11 / 14| ≤ 1 / 100 → 1533 / 1000 ≤ 133 / 100 * x + 253 / 100 * y - z ∧ 133 / 100 * x + 253 / 100 * y - z ≤ 1631 / 1000 := by
    intro x y z hx hy hz
    have := abs_le.1 hx; have := abs_le.1 hy; have := abs_le.1 hz
    constructor <;> linarith
  obtain ⟨N0, N1⟩ : 932 / 1000 ≤ N ∧ N ≤ 10309 / 10000 := by rw [hN]; exact row ha₁ ha₂ ha₃
  obtain ⟨N0', N1'⟩ : 932 / 1000 ≤ N' ∧ N' ≤ 10309 / 10000 := by rw [hN']; exact row ha₁' ha₂' ha₃'
  obtain ⟨P0, P1⟩ : 1533 / 1000 ≤ P ∧ P ≤ 1631 / 1000 := by rw [hP]; exact row' hb₁ hb₂ hb₃
  obtain ⟨P0', P1'⟩ : 1533 / 1000 ≤ P' ∧ P' ≤ 1631 / 1000 := by rw [hP']; exact row' hb₁' hb₂' hb₃'
  obtain ⟨D, hD⟩ : ∃ D, D = 266 / 100 - N - N' := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 23 / 10 * (E + d) / D := ⟨_, rfl⟩
  have D0 : 0 < D := by linarith only [hD, N1, N1']
  have key : ρ * D = 23 / 10 * (E + d) := by rw [hρ]; exact div_mul_cancel₀ _ D0.ne'
  have ρ0 : 0 < ρ := by rw [hρ]; exact div_pos (by linarith only [E0, d0]) D0
  have ρ1 : ρ ≤ 771 / 10000 := by
    rw [hρ, div_le_iff₀ D0]; linarith only [hs, hD, N1, N1']
  have k2 : ρ * N + ρ * N' = 266 / 100 * ρ - 23 / 10 * (E + d) := by rw [← key, hD]; ring
  have k3 : 23 / 10 * E ≤ 796 / 1000 * ρ := by
    have := mul_le_mul_of_nonneg_left (show D ≤ 796 / 1000 by linarith only [hD, N0, N0']) ρ0.le
    linarith only [this, key, d0]
  have p0 := mul_le_mul_of_nonneg_left P0 ρ0.le
  have p1 := mul_le_mul_of_nonneg_left P1 ρ0.le
  have p0' := mul_le_mul_of_nonneg_left P0' ρ0.le
  have p1' := mul_le_mul_of_nonneg_left P1' ρ0.le
  have O := outer_of ha₁ ha₂ ha₃ hb₁ hb₂ hb₃ ρ0 ρ1
  have w4 := (weak_Bk_of hb₁ hb₂ hb₃ ρ0 ρ1 O).eventually
  have w7 := (weak_Ak_of hc₁' hc₂' hc₃' ρ0 ρ1 O).eventually
  rw [← hN, ← hP] at O w4 w7
  obtain ⟨η0, η1⟩ := abs_le.1 hη
  obtain ⟨M0, M1⟩ := abs_le.1 hM
  obtain ⟨ε0, ε1⟩ := abs_le.1 hε
  have w1 := (weak_tip O).eventually
  have w2 := (weak_Bi O).eventually
  have w3 := (weak_Bj O (y := 1 + 13 / 100 * ρ) (by linarith only [ρ0]) (by linarith only [ρ0])).eventually
  have w5 := (weak_Aj O (u := a₁' + 133 / 100 * a₃' - (a₁ + 133 / 100 * a₃)) (v := a₂ + 253 / 100 * a₃ + ρ * N - (a₂' + 253 / 100 * a₃' - ρ * N' + 266 / 100 * ρ)) E0 d0 hs
    (by linarith only [e₁, e₃]) (by linarith only [e₂, e₃, k2, η0, E0, d0]) (by linarith only [e₂, e₃, k2, η1, E0, d0])).eventually
  have w6 := (weak_Ai O (u := b₁' + 133 / 100 * b₃' - (b₁ + 133 / 100 * b₃)) (v := b₂' + 253 / 100 * b₃' - ρ * P' + 266 / 100 * ρ - (b₂ + 253 / 100 * b₃ + ρ * P)) E0
    (by linarith only [hs, d0]) f0 fE M0 M1 ε0 ε1 (by linarith only [g₁, g₃]) (by linarith only [g₂, g₃, p0, p0', k3, E0])
    (by linarith only [g₂, g₃, p1, p1', M0, fE, f0, hs, d0, ρ1])).eventually
  obtain ⟨δ, z1, z2, z3, z4, z5, z6, z7⟩ := (w1.and (w2.and (w3.and (w4.and (w5.and (w6.and w7)))))).exists
  refine ⟨ρ, δ, 266 / 100 * ρ + 4 * δ, ?_⟩
  intro X Y S
  have tr : ∀ {x y z x' y' : ℝ}, Strict (133 / 100 * ρ) (a₁ + 133 / 100 * a₃) (a₂ + 253 / 100 * a₃ + ρ * N) (b₁ + 133 / 100 * b₃) (b₂ + 253 / 100 * b₃ + ρ * P) (1 + 253 / 100 * ρ) x' y' →
      x' = X x y z + δ → y' = Y (-1) x y z + (266 / 100 * ρ + 4 * δ) → S x y z := by
    intro x y z x' y' h hx hy
    simp only [S]
    rw [← hx, ← hy]
    convert h using 1 <;> simp only [Y, hN, hP] <;> ring
  refine ⟨tr z1 ?_ ?_, tr z2 ?_ ?_, tr z3 ?_ ?_, tr z4 ?_ ?_, tr z5 ?_ ?_, tr z6 ?_ ?_, tr z7 ?_ ?_⟩ <;> simp only [X, Y, hN, hN', hP, hP'] <;> ring

/-- **What the two comparisons give.** Here `S₁ = 2 m₁ - 1` and `2 p₁` are the sum minus `1` and the difference of the two entries off the diagonal, and `z₁` is the entry on the diagonal. The first inequality is
the comparison close to the axis, the second one the comparison along `(73/200, 127/400, 127/400)`. -/
theorem twist_bounds {m₁ p₁ z₁ m₂ p₂ z₂ : ℝ} (hu₁ : |m₁ + p₁ - 11 / 14| ≤ 1 / 100) (hv₁ : |m₁ - p₁ - 11 / 14| ≤ 1 / 100) (hz₁ : |z₁ - 2 / 7| ≤ 1 / 100)
    (h0 : |(2 * m₁ - 1) - (2 * m₂ - 1)| ≤ 2 * |p₂ * (2 * m₁ - 1) - p₁ * (2 * m₂ - 1)|)
    (h1 : |(73 / 200 * (2 * m₁ - 1) - 127 / 200 * z₁) - (73 / 200 * (2 * m₂ - 1) - 127 / 200 * z₂)| ≤
      2 * |p₂ * (73 / 200 * (2 * m₁ - 1) - 127 / 200 * z₁) - p₁ * (73 / 200 * (2 * m₂ - 1) - 127 / 200 * z₂)|) :
    |m₁ - m₂| ≤ 604 / 1000 * |p₁ - p₂| ∧ |z₁ - z₂ - 146 / 127 * (m₁ - m₂)| ≤ 132 / 1000 * |p₁ - p₂| := by
  have hp : |p₁| ≤ 1 / 100 := by rw [abs_le] at *; constructor <;> linarith
  have gen : ∀ H K c : ℝ, 0 ≤ H → H ≤ c → |H - K| ≤ 2 * |p₂ * H - p₁ * K| → 98 / 100 * |H - K| ≤ 2 * (c * |p₁ - p₂|) := by
    intro H K c H0 Hc h
    have e : p₂ * H - p₁ * K = p₁ * (H - K) - H * (p₁ - p₂) := by ring
    have t := abs_sub (p₁ * (H - K)) (H * (p₁ - p₂))
    rw [← e, abs_mul, abs_mul, abs_of_nonneg H0] at t
    have t1 := mul_le_mul_of_nonneg_right hp (abs_nonneg (H - K))
    have t2 := mul_le_mul_of_nonneg_right Hc (abs_nonneg (p₁ - p₂))
    linarith
  have F := abs_nonneg (p₁ - p₂)
  have g0 := gen _ _ (59143 / 100000) (by rw [abs_le] at *; linarith) (by rw [abs_le] at *; linarith) h0
  have g1 := gen _ _ (4087 / 100000) (by rw [abs_le] at *; linarith) (by rw [abs_le] at *; linarith) h1
  have a0 : (2 * m₁ - 1) - (2 * m₂ - 1) = 2 * (m₁ - m₂) := by ring
  have a1 : (73 / 200 * (2 * m₁ - 1) - 127 / 200 * z₁) - (73 / 200 * (2 * m₂ - 1) - 127 / 200 * z₂) = -(127 / 200) * (z₁ - z₂ - 146 / 127 * (m₁ - m₂)) := by ring
  rw [a0, abs_mul, abs_of_pos two_pos] at g0
  rw [a1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 127 / 200)] at g1
  constructor <;> linarith

end EqualLengthBox
