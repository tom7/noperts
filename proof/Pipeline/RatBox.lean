module

public import EuclideanSpaceNotation

@[expose] public section

/-!
# Rational boxes

Boxes with rational corners around a point of ℝ³, and bounds for products and
squares of numbers in rational intervals. They are for checks in the kernel.
-/

namespace Noperts.Pipeline

/-- A closed rational box. -/
structure RatBox where
  lo : Fin 3 → ℚ
  hi : Fin 3 → ℚ

def RatBox.Mem (B : RatBox) (v : ℝ³) : Prop := ∀ c, (B.lo c : ℝ) ≤ v c ∧ v c ≤ (B.hi c : ℝ)

/-- Enclosure of a product of two intervals. -/
def mulLo (a b c d : ℚ) : ℚ := min (min (a * c) (a * d)) (min (b * c) (b * d))

def mulHi (a b c d : ℚ) : ℚ := max (max (a * c) (a * d)) (max (b * c) (b * d))

theorem min_mul_le {p q t k : ℝ} (hp : p ≤ t) (hq : t ≤ q) : min (p * k) (q * k) ≤ t * k := by
  rcases le_total 0 k with hk | hk
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

theorem mul_le_max {p q t k : ℝ} (hp : p ≤ t) (hq : t ≤ q) : t * k ≤ max (p * k) (q * k) := by
  rcases le_total 0 k with hk | hk
  · exact (by nlinarith : t * k ≤ q * k).trans (le_max_right _ _)
  · exact (by nlinarith : t * k ≤ p * k).trans (le_max_left _ _)

theorem mulLo_le {a b c d : ℚ} {x y : ℝ} (hx : (a : ℝ) ≤ x ∧ x ≤ b) (hy : (c : ℝ) ≤ y ∧ y ≤ d) :
    (mulLo a b c d : ℝ) ≤ x * y := by
  unfold mulLo
  push_cast
  -- x y ≥ min (x c) (x d), and x c ≥ min (a c) (b c), x d ≥ min (a d) (b d).
  have h1 : min ((c : ℝ) * x) (d * x) ≤ y * x := min_mul_le hy.1 hy.2
  have h2 : min ((a : ℝ) * c) (b * c) ≤ x * c := min_mul_le hx.1 hx.2
  have h3 : min ((a : ℝ) * d) (b * d) ≤ x * d := min_mul_le hx.1 hx.2
  have e1 : (y : ℝ) * x = x * y := by ring
  rw [e1, mul_comm (c : ℝ) x, mul_comm (d : ℝ) x] at h1
  refine le_trans ?_ h1
  apply le_min
  · exact (min_le_min (min_le_left _ _) (min_le_left _ _)).trans h2
  · exact (min_le_min (min_le_right _ _) (min_le_right _ _)).trans h3

theorem le_mulHi {a b c d : ℚ} {x y : ℝ} (hx : (a : ℝ) ≤ x ∧ x ≤ b) (hy : (c : ℝ) ≤ y ∧ y ≤ d) :
    x * y ≤ (mulHi a b c d : ℝ) := by
  unfold mulHi
  push_cast
  have h1 : y * x ≤ max ((c : ℝ) * x) (d * x) := mul_le_max hy.1 hy.2
  have h2 : x * c ≤ max ((a : ℝ) * c) (b * c) := mul_le_max hx.1 hx.2
  have h3 : x * d ≤ max ((a : ℝ) * d) (b * d) := mul_le_max hx.1 hx.2
  have e1 : (y : ℝ) * x = x * y := by ring
  rw [e1, mul_comm (c : ℝ) x, mul_comm (d : ℝ) x] at h1
  refine h1.trans ?_
  apply max_le
  · exact h2.trans (max_le_max (le_max_left _ _) (le_max_left _ _))
  · exact h3.trans (max_le_max (le_max_right _ _) (le_max_right _ _))

/-- A bound on `(x − q)²` for x in [lo, hi]. -/
def sqDistBound (lo hi q : ℚ) : ℚ := max ((lo - q) ^ 2) ((hi - q) ^ 2)

theorem sq_le_sqDistBound {lo hi q : ℚ} {x : ℝ} (hx : (lo : ℝ) ≤ x ∧ x ≤ hi) :
    (x - q) ^ 2 ≤ (sqDistBound lo hi q : ℝ) := by
  unfold sqDistBound
  push_cast
  obtain ⟨hl, hh⟩ := hx
  rcases le_total (q : ℝ) x with hq | hq
  · exact (by nlinarith : (x - q) ^ 2 ≤ ((hi : ℝ) - q) ^ 2).trans (le_max_right _ _)
  · exact (by nlinarith : (x - q) ^ 2 ≤ ((lo : ℝ) - q) ^ 2).trans (le_max_left _ _)

end Noperts.Pipeline
