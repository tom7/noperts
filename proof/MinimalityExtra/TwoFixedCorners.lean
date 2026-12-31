module

public import Mathlib

@[expose] public section

/-!
# Two-fixed-corner exclusion lemma for mirror shadows

General structural lemmas behind `7f/SPECIAL.md` §2 (Task 10):

1. `fixed_edge_blocks_rigid`: If two fixed corners `A, B` of a 2D shadow
   support the two opposite normal directions `-(B - A)` and `B - A` (i.e.,
   the angle test `0 ≤ (X - A) · (B - A) ≤ ‖B - A‖²` holds for every shadow
   vertex `X`), then no infinitesimal planar rigid motion `v ↦ t + λ J v`
   can move both `A` and `B` strictly inward.

2. `no_two_fixed_near_ends`: For type-703-like shadows where `A = p u₁` and
   `B = q u₂` lie on two unit rays with `u₁ · u₂ < 1` and `p, q > 0`, the angle
   test tested at the origin `X = 0` is impossible (`p ≤ q (u₁·u₂)` and
   `q ≤ p (u₁·u₂)` contradict `u₁·u₂ < 1`).

3. `parallel_side_no_equal_depth`: When two sides `AD` and `BC` are parallel
   with distinct starting coordinates `sA ≠ sB`, choosing the earlier start to
   have a slope at least as large ensures the two depth functions never
   coincide on their overlap.
-/

namespace MinimalityExtra.TwoFixedCorners

/-- 2D dot product on `ℝ × ℝ`. -/
def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- 90-degree rotation `J (x, y) = (-y, x)`. -/
def rot90 (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

/-- Infinitesimal planar rigid motion velocity `t + λ • J v`. -/
def rigidVel (t : ℝ × ℝ) (lam : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (t.1 + lam * (-v.2), t.2 + lam * v.1)

/-- No infinitesimal planar rigid motion can move two fixed endpoints `A, B`
strictly inward along the opposite normals `-(B - A)` and `B - A`. -/
theorem fixed_edge_blocks_rigid (A B t : ℝ × ℝ) (lam : ℝ) :
    ¬ (dot2 (A.1 - B.1, A.2 - B.2) (rigidVel t lam A) < 0 ∧
       dot2 (B.1 - A.1, B.2 - A.2) (rigidVel t lam B) < 0) := by
  rintro ⟨hA, hB⟩
  have hsum : dot2 (A.1 - B.1, A.2 - B.2) (rigidVel t lam A) +
      dot2 (B.1 - A.1, B.2 - A.2) (rigidVel t lam B) = 0 := by
    simp only [dot2, rigidVel]
    ring
  linarith

/-- If `A = p u₁` and `B = q u₂` are the near ends on unit rays with
`u₁·u₂ < 1` (`0 < θ`), and there exist far points `X₁ = P u₁` (`P > p`) and
`X₂ = Q u₂` (`Q > q`) in the shadow, then the two-fixed-corner angle test
cannot hold simultaneously at `X₁` and `X₂`. -/
theorem no_two_fixed_near_ends {p q P Q : ℝ} {u1 u2 : ℝ × ℝ}
    (hp : 0 < p) (hq : 0 < q) (hP : p < P) (hQ : q < Q)
    (hu1 : dot2 u1 u1 = 1) (hu2 : dot2 u2 u2 = 1)
    (hcos : dot2 u1 u2 < 1) :
    ¬ (0 ≤ dot2 (P * u1.1 - p * u1.1, P * u1.2 - p * u1.2)
                (q * u2.1 - p * u1.1, q * u2.2 - p * u1.2) ∧
       dot2 (Q * u2.1 - q * u2.1, Q * u2.2 - q * u2.2)
            (p * u1.1 - q * u2.1, p * u1.2 - q * u2.2) ≥ 0) := by
  rintro ⟨h0, h1⟩
  have e0 : dot2 (P * u1.1 - p * u1.1, P * u1.2 - p * u1.2)
        (q * u2.1 - p * u1.1, q * u2.2 - p * u1.2) =
      (P - p) * (q * dot2 u1 u2 - p) := by
    simp only [dot2] at hu1 ⊢
    linear_combination -(P - p) * p * hu1
  have e1 : dot2 (Q * u2.1 - q * u2.1, Q * u2.2 - q * u2.2)
        (p * u1.1 - q * u2.1, p * u1.2 - q * u2.2) =
      (Q - q) * (p * dot2 u1 u2 - q) := by
    simp only [dot2] at hu2 ⊢
    linear_combination -(Q - q) * q * hu2
  have hle1 : p ≤ q * dot2 u1 u2 := by
    have : 0 ≤ (P - p) * (q * dot2 u1 u2 - p) := by linarith
    have : 0 ≤ q * dot2 u1 u2 - p := nonneg_of_mul_nonneg_right this (by linarith)
    linarith
  have hle2 : q ≤ p * dot2 u1 u2 := by
    have : 0 ≤ (Q - q) * (p * dot2 u1 u2 - q) := by linarith
    have : 0 ≤ p * dot2 u1 u2 - q := nonneg_of_mul_nonneg_right this (by linarith)
    linarith
  have hpos : 0 < (p + q) * (1 - dot2 u1 u2) := mul_pos (by linarith) (by linarith)
  linarith

/-- Parallel-side depth separation: if `sA < sB` and the earlier start has
slope `mA ≥ mB > 0`, then `mB * (s - sB) < mA * (s - sA)` on the entire
overlap `s ≥ sB`. -/
theorem parallel_side_no_equal_depth {sA sB mA mB s : ℝ}
    (hs : sA < sB) (hmB : 0 < mB) (hm : mB ≤ mA) (hov : sB ≤ s) :
    mB * (s - sB) < mA * (s - sA) := by
  have h1 : mA * (s - sB) < mA * (s - sA) :=
    mul_lt_mul_of_pos_left (by linarith) (lt_of_lt_of_le hmB hm)
  have h2 : mB * (s - sB) ≤ mA * (s - sB) :=
    mul_le_mul_of_nonneg_right hm (by linarith)
  linarith

/-- For any two distinct starting coordinates `sA ≠ sB`, there exists an open
set of positive slope pairs `(mA, mB)` avoiding equal depth everywhere on the
overlap `s ≥ max sA sB`. -/
theorem exists_open_slopes_avoiding_equal_depth {sA sB : ℝ} (hne : sA ≠ sB) :
    ∃ (loA hiA loB hiB : ℝ), 0 < loA ∧ loA < hiA ∧ 0 < loB ∧ loB < hiB ∧
      ∀ mA mB s, loA < mA → mA < hiA → loB < mB → mB < hiB →
        max sA sB ≤ s → mA * (s - sA) ≠ mB * (s - sB) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨2, 3, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro mA mB s hA0 _ hB0 hB1 hs
    have hov : sB ≤ s := le_trans (le_max_right _ _) hs
    exact (parallel_side_no_equal_depth hlt (by linarith) (by linarith) hov).ne'
  · refine ⟨1, 2, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro mA mB s hA0 hA1 hB0 _ hs
    have hov : sA ≤ s := le_trans (le_max_left _ _) hs
    exact (parallel_side_no_equal_depth hgt (by linarith) (by linarith) hov).ne

end MinimalityExtra.TwoFixedCorners
