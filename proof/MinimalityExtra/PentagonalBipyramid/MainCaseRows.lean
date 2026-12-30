module

public import MinimalityExtra.PentagonalBipyramid.MainCaseShape

/-!
# The rows of the first view, and the two heights of the stopped wall, without conditions

`rows_side`: where the first view does not have its signs, its two rows `S3` and `S9` follow from `S1`, `S2`, `S4`.
`near_fails`: for `g ≤ 0` the test of the stopped wall fails at the near height if it fails at the far height `n`. Both are real algebra.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace MinimalityExtra.PentagonalBipyramid.OpenShape

open FiveRows

/-- The rows `S1`, `S2`, `S4` in solved form. -/
theorem solved {n y beta b x t r q l sig v J : ℝ} (J0 : 0 < J)
    (S1 : (1 + x) * q + (beta - x) * sig ≤ beta - n - y * r)
    (S2 : (beta + l) * (n + y * (1 + r)) ≤ (n - v) *
      ((n + y * (1 + r)) + (beta - n - y * r) * (1 + (1 + beta) * x / J) + (y - 1) * ((1 + beta) * x / J * q - l)
        - (1 + beta) * x / J * (beta + y) * sig))
    (S4 : (1 + beta) * (n - v) * (beta - (n + t)) + (t + v) * ((n + t) * (beta + l) - (b - 1) * (1 - l) * (n - v))
      ≤ (1 + beta) * (n - v) * (q + beta * sig)) :
    (q + beta * sig) + x * (q - sig) ≤ beta - n - y * r ∧
    J * (y * (beta - n + beta * r) + v * (beta + y) + (y * ((n - v) + (1 + r)) + v) * l)
      ≤ x * (1 + beta) * (n - v) * ((beta - n - y * r) - (q + beta * sig) + y * (q - sig)) ∧
    (1 + beta) * (n - v) * ((beta - n - y * r) - (q + beta * sig))
      ≤ b * (t + v) * ((n - v) * (1 - l)) - (1 + beta) * (n - v) * (v + y * r) - (t + v) ^ 2 * (beta + l) :=
  ⟨row1 rfl rfl S1, row2 rfl rfl rfl rfl rfl rfl rfl rfl (div_mul_cancel₀ _ J0.ne') J0.le S2, row4 rfl rfl rfl rfl rfl rfl rfl S4⟩

/-- `S2` without `q`, `l`, `sig`, `v` bounds `b`. -/
theorem b_lt {n y beta b x t r J : ℝ} (n0 : 0 < n) (y0 : 0 < y) (x0 : 0 < x) (t0 : 0 < t) (r0 : 0 < r) (nb : n < beta) (yb : y ≤ b)
    (H1 : x * (n + t) + t < y * (1 + r)) (hJ : J = (1 + x) * (b - (n + t)) + (n - x + y * r)) (h : J * y * (1 + r) ≤ x * (1 + beta) * n) :
    b < 1 + beta := by
  by_contra! hb
  have beta0 : 0 < beta := n0.trans nb
  have eJ : J = x * (b - 1) + (b - y) + (y * (1 + r) - x * (n + t) - t) := by rw [hJ]; ring
  have h1 : x * beta ≤ x * (b - 1) := mul_le_mul_of_nonneg_left (by linarith) x0.le
  have xb : 0 < x * beta := mul_pos x0 beta0
  have J0 : 0 < J := by linarith
  have hy : J * y ≤ x * (1 + beta) * n := by
    have := mul_pos (mul_pos J0 y0) r0
    linarith
  rcases le_or_gt ((1 + beta) * n) (beta * y) with c | c
  · have h2 := mul_le_mul_of_nonneg_left c x0.le
    have h3 := mul_lt_mul_of_pos_right (show x * beta < J by linarith) y0
    linarith
  have hJ2 : x * beta + (1 + beta) - y < J := by linarith
  rcases le_or_gt y (x * beta) with c2 | c2
  · -- `J > a`
    have h2 : (1 + beta) * (y * (1 + r)) ≤ J * (y * (1 + r)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_pos y0 (by linarith)).le
    have h3 : (1 + beta) * (x * n) < (1 + beta) * (y * (1 + r)) :=
      mul_lt_mul_of_pos_left (by have := mul_pos x0 t0; linarith) (by linarith)
    linarith
  · have h2 := mul_pos (sub_pos.2 c2) (sub_pos.2 c)
    have h3 := mul_lt_mul_of_pos_right hJ2 (mul_pos y0 beta0)
    have h4 := mul_le_mul_of_nonneg_right hy beta0.le
    have h5 := mul_pos (mul_pos (sub_pos.2 nb) y0) (show 0 < 1 + beta by linarith)
    linarith

/-- **The two rows of the first view from the other rows**, for every `y` and `g`. -/
theorem rows_side {n y beta b x t r q l sig v : ℝ} (n0 : 0 < n) (y0 : 0 < y) (x0 : 0 < x) (t0 : 0 < t) (r0 : 0 < r) (b1 : 1 ≤ b)
    (B0 : 0 ≤ b - (n + t)) (Jb0 : 0 < (1 + x) * (b - (n + t)) + (n - x + y * r))
    (nF : n * ((b - (n + t)) + (n - x + y * r)) ≤ (1 + r) * x * (b - (n + t)))
    (rD : r < beta - n)
    (e0 : 0 < beta - n - y * r) (H1 : x * (n + t) + t < y * (1 + r)) (l0 : 0 ≤ l) (v0 : 0 ≤ v) (vn : v < n) (q0 : 0 ≤ q) (sig0 : 0 ≤ sig)
    (S1 : (1 + x) * q + (beta - x) * sig ≤ beta - n - y * r)
    (S2 : (beta + l) * (n + y * (1 + r)) ≤ (n - v) *
      ((n + y * (1 + r)) + (beta - n - y * r) * (1 + (1 + beta) * x / ((1 + x) * (b - (n + t)) + (n - x + y * r)))
        + (y - 1) * ((1 + beta) * x / ((1 + x) * (b - (n + t)) + (n - x + y * r)) * q - l)
        - (1 + beta) * x / ((1 + x) * (b - (n + t)) + (n - x + y * r)) * (beta + y) * sig))
    (S4 : (1 + beta) * (n - v) * (beta - (n + t)) + (t + v) * ((n + t) * (beta + l) - (b - 1) * (1 - l) * (n - v))
      ≤ (1 + beta) * (n - v) * (q + beta * sig)) :
    (1 - l) * (n - v) ≤ (1 + beta) * x * (b - (n + t)) / ((1 + x) * (b - (n + t)) + (n - x + y * r)) * (1 + q - sig) ∧
    x * (1 + beta) * (q + (beta - n + beta * r) / (1 + r + n) * sig)
      ≤ (y * (1 + r) - x * (n + t) - t) * l
        + (beta - n + beta * r) / (1 + r + n) * (x * (1 + beta - (n + t)) + y * (1 + r) - t) := by
  obtain ⟨J, hJ⟩ : ∃ J, J = (1 + x) * (b - (n + t)) + (n - x + y * r) := ⟨_, rfl⟩
  rw [← hJ] at Jb0 S2 ⊢
  obtain ⟨r1, r2, r4⟩ := solved Jb0 S1 S2 S4
  have yr : 0 < y * r := mul_pos y0 r0
  have D0 : 0 < beta - n := by linarith
  have beta0 : 0 < beta := by linarith
  have a0 : 0 < 1 + beta := by linarith
  have d0 : 0 < n - v := by linarith
  have T0 : 0 < 1 + x := by linarith
  have by0 : 0 < beta + y := by linarith
  have xa : 0 < x * (1 + beta) := mul_pos x0 a0
  have F0 : 0 < beta - n + beta * r := by have := mul_pos beta0 r0; linarith
  have Rn : 0 < 1 + r + n := by linarith
  -- `S2` with `v = l = 0`
  have sb : J * (y * (beta - n + beta * r)) ≤ x * (1 + beta) * (n - v) * ((beta - n - y * r) - (q + beta * sig) + y * (q - sig)) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ Jb0.le) r2
    have := mul_nonneg v0 by0.le
    have := mul_nonneg (add_nonneg (mul_nonneg y0.le (show 0 ≤ (n - v) + (1 + r) by linarith)) v0) l0
    linarith
  have br : 0 < (beta - n - y * r) - (q + beta * sig) + y * (q - sig) :=
    pos_of_mul_pos_right ((mul_pos Jb0 (mul_pos y0 F0)).trans_le sb) (mul_pos xa d0).le
  have sc : J * (y * (beta - n + beta * r)) ≤ x * (1 + beta) * n * ((beta - n - y * r) - (q + beta * sig) + y * (q - sig)) :=
    sb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) xa.le) br.le)
  have Rx : n ≤ (1 + r) * x := by
    rcases le_or_gt (n - x + y * r) 0 with g | g
    · have := mul_pos r0 x0
      linarith
    · have Bp : 0 < b - (n + t) := by
        refine lt_of_le_of_ne B0 fun h => ?_
        rw [← h] at nF
        have := mul_pos n0 g
        linarith
      refine le_of_mul_le_mul_right ?_ Bp
      have := mul_pos n0 g
      linarith
  constructor
  · have W : (1 - l) * (n - v) ≤ n := by
      have h1 := mul_le_mul_of_nonneg_right (show 1 - l ≤ 1 by linarith) d0.le
      linarith
    have k2 : (1 + beta) * (sig - q) ≤ beta - n - r := by
      rcases le_or_gt 1 y with y1 | y1
      · have key : (beta + y) * (sig - q) ≤ beta - n - y * r := by
          have := mul_nonneg q0 (show 0 ≤ 1 + beta by linarith)
          linarith
        have h1 := mul_le_mul_of_nonneg_left key a0.le
        have h2 := mul_nonneg D0.le (sub_nonneg.2 y1)
        have h3 := mul_nonneg (mul_nonneg beta0.le r0.le) (sub_nonneg.2 y1)
        refine le_of_mul_le_mul_left (a := beta + y) ?_ by0
        linarith
      · -- `a y r ≤ b t`
        have ar : (1 + beta) * (y * r) ≤ b * t := by
          have r6 := six (X := x + y) rfl y0.le (add_pos x0 y0) a0.le d0.le r1 r2 r4
          have Xn : n * (x + y) ≤ (1 + x) * (beta + y) := by
            have h1 := mul_le_mul_of_nonneg_left (show n + y * (1 + r) ≤ beta + y by linarith) T0.le
            have h2 := mul_nonneg n0.le (sub_nonneg.2 y1.le)
            have h3 := mul_nonneg (mul_nonneg y0.le (show 0 ≤ 1 + r by linarith)) T0.le
            linarith
          have r9 := nine (n := n) (t := t) (R := 1 + r) (H1 := y * (1 + r) - x * (n + t) - t) rfl rfl rfl rfl rfl
            (show J = x * (b - 1) + (b - y) + (y * (1 + r) - x * (n + t) - t) by rw [hJ]; ring)
            (add_pos x0 y0) x0.le y0.le v0 d0.le l0 b1 y1.le (by linarith) F0.le (by linarith) beta0.le Xn r6
          have b0 : 0 ≤ b - 1 := by linarith
          have p1 : 0 ≤ beta * n * v := mul_nonneg (mul_pos beta0 n0).le v0
          have p2 : 0 ≤ (b - 1) * v ^ 2 := mul_nonneg b0 (sq_nonneg _)
          have p3 : 0 ≤ beta * (2 * t * v + t ^ 2) := mul_nonneg beta0.le (add_nonneg (mul_nonneg (by linarith) v0) (sq_nonneg _))
          have p4 : 0 ≤ (t + v) ^ 2 * l := mul_nonneg (sq_nonneg _) l0
          have p5 : 0 ≤ (b - 1) * (1 + x) * y * ((beta - n + beta * r) + ((n - v) + (1 + r)) * l) / (x + y) :=
            div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg b0 T0.le) y0.le)
              (add_nonneg F0.le (mul_nonneg (by linarith) l0))) (add_pos x0 y0).le
          have bt : 0 ≤ b * t := mul_nonneg (by linarith) t0.le
          have p6 := mul_nonneg (mul_nonneg bt d0.le) l0
          refine le_of_mul_le_mul_right ?_ d0
          linarith
        -- `x n ≤ y b`
        have xy : x * n ≤ y * b := by
          have R0 : 0 < 1 + r := by linarith
          have h1 : x * n * r ≤ b * t := by
            have g1 := mul_le_mul_of_nonneg_right (show x * n ≤ y * (1 + r) by have := mul_pos x0 t0; linarith) r0.le
            have g2 := mul_le_mul_of_nonneg_right (show 1 + r ≤ 1 + beta by linarith) yr.le
            linarith
          have h2 := mul_le_mul_of_nonneg_left H1.le (show 0 ≤ b by linarith)
          have h3 := mul_nonneg (mul_pos x0 n0).le (sub_nonneg.2 b1)
          have h4 := mul_nonneg (show 0 ≤ b by linarith) (mul_pos x0 t0).le
          refine le_of_mul_le_mul_right ?_ R0
          linarith
        have Jy : x * n * (1 - y) ≤ J * y := by
          have h1 : b * (1 - y) ≤ J := by
            have e : J = b * (1 - y) + (b - 1) * y + x * (b - 1) + (y * (1 + r) - x * (n + t) - t) := by rw [hJ]; ring
            have := mul_nonneg (sub_nonneg.2 b1) y0.le
            have := mul_nonneg x0.le (sub_nonneg.2 b1)
            linarith
          have h2 := mul_le_mul_of_nonneg_right h1 y0.le
          have h3 := mul_le_mul_of_nonneg_right xy (sub_nonneg.2 y1.le)
          linarith
        have h4 : (1 - y) * (beta - n + beta * r) ≤ (1 + beta) * ((beta - n - y * r) - (q + beta * sig) + y * (q - sig)) := by
          have h5 := mul_le_mul_of_nonneg_right Jy F0.le
          refine le_of_mul_le_mul_left ?_ (mul_pos x0 n0)
          linarith
        have h6 := mul_nonneg (mul_nonneg q0 a0.le) a0.le
        refine le_of_mul_le_mul_left (a := beta + y) ?_ by0
        linarith
    have k3 : 1 + r + n ≤ (1 + beta) * (1 + q - sig) := by linarith
    have k4 : n * J ≤ (1 + beta) * x * (b - (n + t)) * (1 + q - sig) := by
      have h1 := mul_le_mul_of_nonneg_left k3 (mul_nonneg x0.le B0)
      have e : n * J = n * ((b - (n + t)) + (n - x + y * r)) + x * (b - (n + t)) * n := by rw [hJ]; ring
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ Jb0]
    exact (mul_le_mul_of_nonneg_right W Jb0.le).trans k4
  obtain ⟨F, hF⟩ : ∃ F, F = beta - n + beta * r := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = beta - n - y * r := ⟨_, rfl⟩
  rw [← hF] at F0 ⊢
  rw [← he] at S1 br e0
  have KT : e * (1 + r + n) ≤ F * (1 + x) := by
    have h1 := mul_nonneg D0.le (sub_nonneg.2 Rx)
    have h2 := mul_nonneg (mul_pos n0 r0).le T0.le
    have h3 := mul_nonneg yr.le Rn.le
    rw [he, hF]; linarith
  have Ka : e * (1 + r + n) ≤ F * (1 + beta - e) := by
    have ea : 1 + beta - e = 1 + n + y * r := by rw [he]; ring
    have h1 := mul_le_mul_of_nonneg_right (show e ≤ beta - n by rw [he]; linarith) Rn.le
    have h2 := mul_le_mul_of_nonneg_left (show 1 + n ≤ 1 + beta - e by rw [ea]; linarith) F0.le
    have h3 : (beta - n) * (1 + r + n) ≤ F * (1 + n) := by
      have h4 := mul_nonneg (mul_nonneg r0.le D0.le) n0.le
      have h5 := mul_nonneg (mul_pos n0 r0).le (show 0 ≤ 1 + n by linarith)
      rw [hF]; linarith
    linarith
  have main : (1 + r + n) * q + F * sig ≤ F := by
    obtain ⟨U, hU⟩ : ∃ U, U = beta - x := ⟨_, rfl⟩
    rw [← hU] at S1
    have xy0 : 0 < x + y := by linarith
    have a1 : 0 < (1 + beta) * (x + y) := mul_pos a0 xy0
    have l1 : 0 ≤ (1 + r + n) * (beta + y) + F * (y - 1) := by
      have h1 := mul_nonneg F0.le y0.le
      have h2 := mul_nonneg Rn.le y0.le
      have h3 : F ≤ (1 + r + n) * beta := by
        have := mul_pos n0 beta0
        rw [hF]; linarith
      linarith
    rcases le_or_gt (U * (1 + r + n)) (F * (1 + x)) with c2 | c2
    · have h1 := mul_le_mul_of_nonneg_left S1 l1
      have h2 := mul_le_mul_of_nonneg_left (show (beta + y) * sig - (y - 1) * q ≤ e by linarith) (sub_nonneg.2 c2)
      have h3 : e * (1 + r + n + F) ≤ F * (1 + beta) := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 xy0.le
      refine le_of_mul_le_mul_left ?_ a1
      have eq : (1 + beta) * (x + y) * ((1 + r + n) * q + F * sig)
          = ((1 + r + n) * (beta + y) + F * (y - 1)) * ((1 + x) * q + U * sig)
            + (F * (1 + x) - U * (1 + r + n)) * ((beta + y) * sig - (y - 1) * q) := by rw [hU]; ring
      have eq2 : ((1 + r + n) * (beta + y) + F * (y - 1)) * e + (F * (1 + x) - U * (1 + r + n)) * e = e * (1 + r + n + F) * (x + y) := by
        rw [hU]; ring
      linarith
    · have h1 := mul_le_mul_of_nonneg_left S1 Rn.le
      have h2 := mul_le_mul_of_nonneg_right c2.le sig0
      refine le_of_mul_le_mul_left ?_ T0
      linarith
  have K : q + F / (1 + r + n) * sig ≤ F / (1 + r + n) := by
    rw [div_mul_eq_mul_div, ← sub_nonneg]
    have h : F / (1 + r + n) - (q + F * sig / (1 + r + n)) = (F - ((1 + r + n) * q + F * sig)) / (1 + r + n) := by field_simp
    rw [h]; exact div_nonneg (by linarith) Rn.le
  have h1 := mul_le_mul_of_nonneg_left K xa.le
  have H0 : 0 < y * (1 + r) - x * (n + t) - t := by linarith
  have h2 := mul_nonneg H0.le l0
  have h3 := mul_nonneg (div_pos F0 Rn).le H0.le
  have eq : x * (1 + beta - (n + t)) + y * (1 + r) - t = x * (1 + beta) + (y * (1 + r) - x * (n + t) - t) := by ring
  rw [eq]
  linarith

/-- The row without `q`, `l`, `sig`, `v` for `y ≥ 1`, with the term in `r` reduced. -/
theorem row_wide {n y beta b x t r q l sig v J : ℝ} (n0 : 0 < n) (y1 : 1 ≤ y) (x0 : 0 < x) (r0 : 0 < r) (yb : y ≤ b)
    (hJ : J = (1 + x) * (b - (n + t)) + (n - x + y * r)) (e0 : 0 < beta - n - y * r) (H1 : x * (n + t) + t < y * (1 + r))
    (l0 : 0 ≤ l) (v0 : 0 ≤ v) (vn : v < n) (sig0 : 0 ≤ sig)
    (r2 : J * (y * (beta - n + beta * r) + v * (beta + y) + (y * ((n - v) + (1 + r)) + v) * l)
      ≤ x * (1 + beta) * (n - v) * ((beta - n - y * r) - (q + beta * sig) + y * (q - sig)))
    (S9 : x * (1 + beta) * (q + (beta - n + beta * r) / (1 + r + n) * sig)
      ≤ (y * (1 + r) - x * (n + t) - t) * l
        + (beta - n + beta * r) / (1 + r + n) * (x * (1 + beta - (n + t)) + y * (1 + r) - t)) :
    (1 + x) * y * (1 + r + n) * (b - y) + (n + y * (1 + r)) * (y * (1 + r) - x * (n + t) - t) + x * y * (y - 1) * (1 + r + n)
      ≤ x * (1 + beta) * n * (n + y) := by
  have yr : 0 < y * r := mul_pos (by linarith) r0
  have beta0 : 0 < beta := by linarith
  have F0 : 0 < beta - n + beta * r := by have := mul_pos beta0 r0; linarith
  have Rn : 0 < 1 + r + n := by linarith
  have K0 := div_pos F0 Rn
  have xan : 0 < x * (1 + beta) * n := mul_pos (mul_pos x0 (by linarith)) n0
  have h := twentynine (n := n) (y := y) (beta := beta) (b := b) (x := x) (r := r) (R := 1 + r) (a := 1 + beta) (N := n + y * (1 + r))
    (K := (beta - n + beta * r) / (1 + r + n)) (H1 := y * (1 + r) - x * (n + t) - t) (J := J) (l := l) (q := q) (sig := sig)
    rfl rfl rfl rfl (div_mul_cancel₀ _ Rn.ne') rfl (by rw [hJ]; ring) rfl rfl x0 (by linarith) y1 yb beta0.le K0 (by linarith) (by linarith) e0.le
    sig0 v0 (by linarith) l0 r2 (by
      have e : x * (1 + beta - (n + t)) + y * (1 + r) - t = x * (1 + beta) + (y * (1 + r) - x * (n + t) - t) := by ring
      rw [e] at S9; exact S9)
  have h2 : x * (1 + beta) * n * r ≤ x * (1 + beta) * n * (beta + y) * r / ((beta - n + beta * r) / (1 + r + n)) := by
    rw [le_div_iff₀ K0]
    have h3 : (beta - n + beta * r) / (1 + r + n) ≤ beta + y := by
      rw [div_le_iff₀ Rn]
      have := mul_pos n0 beta0
      have := mul_pos (show 0 < y by linarith) Rn
      linarith
    have := mul_le_mul_of_nonneg_left h3 (mul_pos xan r0).le
    linarith
  linarith

/-- For `y ≥ 1` and `g ≤ 0`: `b < 2 + beta`. -/
theorem b_lt_wide {n y beta b x t r : ℝ} (n0 : 0 < n) (y1 : 1 ≤ y) (x0 : 0 < x) (t0 : 0 < t) (r0 : 0 < r) (yb : y ≤ b) (beta0 : 0 < beta)
    (H1 : x * (n + t) + t < y * (1 + r)) (nx : n ≤ x)
    (h : (1 + x) * y * (1 + r + n) * (b - y) + (n + y * (1 + r)) * (y * (1 + r) - x * (n + t) - t) + x * y * (y - 1) * (1 + r + n)
      ≤ x * (1 + beta) * n * (n + y)) : b < 2 + beta := by
  by_contra! hb
  have y0 : 0 < y := by linarith
  have yR : 0 < y * (1 + r + n) := mul_pos y0 (by linarith)
  have h1 := mul_nonneg yR.le (sub_nonneg.2 yb)
  have h2 := mul_pos (show 0 < n + y * (1 + r) by have := mul_pos y0 r0; linarith) (sub_pos.2 H1)
  have h3 := mul_le_mul_of_nonneg_left (show 1 + beta ≤ b - 1 by linarith) (mul_pos x0 yR).le
  have xa : 0 < x * (1 + beta) := mul_pos x0 (by linarith)
  have h4 : y * (1 + r + n) < n * (n + y) := by
    refine lt_of_mul_lt_mul_left (a := x * (1 + beta)) ?_ xa.le
    linarith
  have h5 := mul_le_mul_of_nonneg_right nx n0.le
  have h6 := mul_pos x0 t0
  linarith

/-- The bracket at `r`. -/
theorem bracket {n y beta b x t p r g : ℝ} (n0 : 0 < n) (y0 : 0 < y) (x0 : 0 < x) (t0 : 0 < t) (p0 : 0 < p) (r0 : 0 < r) (yb : y ≤ b)
    (hg : g = n - x + y * r) (g0 : g ≤ 0) (e0 : 0 < beta - n - y * r) (H1 : x * (n + t) + t < y * (1 + r))
    (px : p * x < 1) (hF : beta - n + beta * r < p * b * n)
    (hb : b < 1 + beta ∨ 1 ≤ y ∧
      (1 + x) * y * (1 + r + n) * (b - y) + (n + y * (1 + r)) * (y * (1 + r) - x * (n + t) - t) + x * y * (y - 1) * (1 + r + n)
        ≤ x * (1 + beta) * n * (n + y)) :
    0 ≤ (1 + x) * ((1 + beta) * n) * p - (1 + p) * (n * (beta - x) - beta * g) := by
  obtain ⟨w, hw⟩ : ∃ w, w = y * r := ⟨_, rfl⟩
  have w0 : 0 < w := hw ▸ mul_pos y0 r0
  obtain ⟨D, hD⟩ : ∃ D, D = beta - n := ⟨_, rfl⟩
  have eb : beta = n + D := by rw [hD]; ring
  have D0 : 0 < D := by linarith
  have beta0 : 0 < beta := by linarith
  have an : 0 < (1 + beta) * n := mul_pos (by linarith) n0
  have xn : n + w ≤ x := by rw [hw]; linarith
  have pD : D < p * (b * n) := by have := mul_pos beta0 r0; linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = n * (beta - x) - beta * g := ⟨_, rfl⟩
  have eQ : Q = D * (x - w) - n * w := by rw [hQ, hg, ← hw, eb]; ring
  rw [← hQ]
  have bn : 0 < b * n := mul_pos (by linarith) n0
  have xD : x * D < b * n := by
    have h1 := mul_lt_mul_of_pos_left pD x0
    have h2 := mul_lt_mul_of_pos_right px bn
    linarith
  by_contra! k
  have Q0 : 0 < Q := by
    by_contra! c
    have := mul_nonneg (show 0 ≤ 1 + p by linarith) (neg_nonneg.2 c)
    have := mul_pos (mul_pos (show 0 < 1 + x by linarith) an) p0
    linarith
  have k2 : D * ((1 + x) * ((1 + beta) * n)) < Q * (D + b * n) := by
    rcases le_or_gt ((1 + x) * ((1 + beta) * n)) Q with c | c
    · have := mul_le_mul_of_nonneg_left c D0.le
      have := mul_pos Q0 bn
      linarith
    · have h1 := mul_lt_mul_of_pos_right pD (sub_pos.2 c)
      have h2 := mul_lt_mul_of_pos_right (show p * ((1 + x) * ((1 + beta) * n) - Q) < Q by linarith) bn
      linarith
  -- `δ > w (D + b n) + n w`
  have k3 : w * (D + b * n) + n * w < x * (D + b * n) - (1 + x) * ((1 + beta) * n) := by
    refine lt_of_mul_lt_mul_left (a := D) ?_ D0.le
    have h1 := mul_pos (mul_pos n0 w0) bn
    rw [eQ] at k2
    linarith
  have yes : ¬ b < 1 + beta := fun c => by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c.le n0.le) x0.le
    have h2 := mul_pos w0 (add_pos D0 bn)
    have h3 := mul_pos n0 w0
    have h4 := mul_lt_mul_of_pos_right c n0
    linarith
  obtain ⟨y1, s29⟩ := hb.resolve_left yes
  obtain ⟨ka, hka⟩ : ∃ ka, ka = b - (1 + beta) := ⟨_, rfl⟩
  have ka0 : 0 ≤ ka := by rw [hka]; linarith
  obtain ⟨de, hde⟩ : ∃ de, de = x * (D + b * n) - (1 + x) * ((1 + beta) * n) := ⟨_, rfl⟩
  rw [← hde] at k3
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = y * (1 + r) - x * (n + t) - t := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; linarith
  obtain ⟨tt, htt⟩ : ∃ tt, tt = (1 + x) * t := ⟨_, rfl⟩
  have tt0 : 0 < tt := htt ▸ mul_pos (by linarith) t0
  obtain ⟨h, hh⟩ : ∃ h, h = b - y := ⟨_, rfl⟩
  have h0 : 0 ≤ h := by rw [hh]; linarith
  have b0 : 0 < b := by linarith
  have key : (1 + x) * y * (1 + r + n) * (b - y) + (n + y * (1 + r)) * (y * (1 + r) - x * (n + t) - t) + x * y * (y - 1) * (1 + r + n)
        - x * (1 + beta) * n * (n + y)
      = y * (x * ka + de) + (Z + tt - w) * (n * (1 + beta) + n + b) + x * n * (1 + n) * h + n * (Z + tt - w) * h
        + w * (n + y * (1 + r) + y - x * n) - (n + y * (1 + r)) * tt + w * (x * beta + x * ka + h) := by
    subst hde hka hh hZ htt hw hD; ring
  have a1 : (w * (D + b * n) + n * w) * y ≤ de * y := mul_le_mul_of_nonneg_right k3.le y0.le
  have a2 := mul_nonneg y0.le (mul_nonneg x0.le ka0)
  have a3 := mul_nonneg (mul_nonneg (mul_pos x0 n0).le (show 0 ≤ 1 + n by linarith)) h0
  have a4 := mul_nonneg (mul_nonneg n0.le (add_pos Z0 tt0).le) h0
  have a5 : 0 < Z * (n * (1 + beta) + n + b) := mul_pos Z0 (by linarith)
  have a6 : 0 ≤ tt * (n * (1 + beta) + h) := mul_nonneg tt0.le (by linarith)
  have a7 := mul_nonneg w0.le (mul_nonneg x0.le ka0)
  -- the terms with `w`
  have a8 : 0 ≤ w * ((y - 1) * (b * n) + y * D + n * (x - n) + (x - n) * D + (y - 1) * n * 2 + n + Z) := by
    refine mul_nonneg w0.le ?_
    have := mul_nonneg (sub_nonneg.2 y1) bn.le
    have := mul_pos y0 D0
    have := mul_nonneg n0.le (show 0 ≤ x - n by linarith)
    have := mul_nonneg (show 0 ≤ x - n by linarith) D0.le
    have := mul_nonneg (sub_nonneg.2 y1) n0.le
    linarith
  have e1 : y * (1 + r) = x * n + tt + Z := by rw [hZ, htt]; ring
  have e2 : y * (1 + r) = y + w := by rw [hw]; ring
  have e3 : (n * (1 + beta) + n + b) * tt - (n + y * (1 + r)) * tt = tt * (n * (1 + beta) + h) - tt * w := by rw [e2, hh]; ring
  have e4 : w * (n + y * (1 + r) + y - x * n) = w * (n + tt + Z + y) := by rw [e1]; ring
  rw [e4] at key
  rw [eb] at *
  rw [hh] at *
  linarith

/-- **The stopped wall for `g ≤ 0`.** If its test fails at the far height `n`, then it fails at every height from `0` to `n`. -/
theorem near_fails {n y beta b x t p r z S g U Br h : ℝ} (n0 : 0 < n) (y0 : 0 < y) (x0 : 0 < x) (t0 : 0 < t) (p0 : 0 < p) (r0 : 0 < r) (yb : y ≤ b)
    (hg : g = n - x + y * r) (g0 : g ≤ 0) (hU : U = beta - x) (e0 : 0 < beta - n - y * r) (H1 : x * (n + t) + t < y * (1 + r))
    (hBr : Br = (1 - p * x) * (beta - n - r) - r * (1 + p) * (x + y)) (S0 : 0 < S) (hS : x * S = (1 + x) * (n - z) - g)
    (hz : z * (p * (1 + x)) ≤ r * (x - p * y)) (hF : beta - n + beta * r < p * b * n) (b2 : b < 2 + beta)
    (hb : b < 1 + beta ∨ 1 ≤ y ∧
      (1 + x) * y * (1 + r + n) * (b - y) + (n + y * (1 + r)) * (y * (1 + r) - x * (n + t) - t) + x * y * (y - 1) * (1 + r + n)
        ≤ x * (1 + beta) * n * (n + y))
    (hn : h ≤ n) (fail : (1 + p) * S * (n * U - beta * g) ≤ Br * max ((1 + beta) * n) (S * beta)) :
    (1 + p) * S * (h * U - beta * g) ≤ Br * max ((1 + beta) * h) (S * beta) := by
  obtain ⟨w, hw⟩ : ∃ w, w = y * r := ⟨_, rfl⟩
  have w0 : 0 < w := hw ▸ mul_pos y0 r0
  obtain ⟨D, hD⟩ : ∃ D, D = beta - n := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = D - w := ⟨_, rfl⟩
  have e0' : 0 < e := by rw [he, hD, hw]; exact e0
  have D0 : 0 < D := by linarith
  have beta0 : 0 < beta := by linarith
  have a0 : 0 < 1 + beta := by linarith
  have an : 0 < (1 + beta) * n := mul_pos a0 n0
  have P0 : 0 < 1 + p := by linarith
  have pD : D < p * ((2 + beta) * n) := by
    have := mul_pos beta0 r0
    have := mul_lt_mul_of_pos_right b2 (mul_pos p0 n0)
    linarith
  have xn : n + w ≤ x := by rw [hw]; linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = n * U - beta * g := ⟨_, rfl⟩
  have eQ : Q = n * e + D * (-g) := by rw [hQ, he, hD, hU, hg, hw]; ring
  have Q0 : 0 < Q := by
    have := mul_pos n0 e0'
    have := mul_nonneg D0.le (neg_nonneg.2 g0)
    linarith
  have eB : Br = (1 + p) * e - (1 + x) * (p * D + r) := by rw [hBr, he, hD, hw]; ring
  rw [← hQ] at fail
  have RQ : 0 < (1 + p) * S * Q := mul_pos (mul_pos P0 S0) Q0
  have B : 0 < Br := by
    by_contra! B
    exact absurd fail (not_le.2 ((mul_nonpos_of_nonpos_of_nonneg B (an.le.trans (le_max_left _ _))).trans_lt RQ))
  rcases max_cases ((1 + beta) * n) (S * beta) with ⟨m, -⟩ | ⟨m, -⟩ <;> rw [m] at fail
  · exfalso
    have px : p * x < 1 := by
      refine lt_of_mul_lt_mul_right ?_ D0.le
      have := mul_pos w0 P0
      have := mul_pos r0 (show 0 < 1 + x by linarith)
      have e3 : Br = D * (1 - p * x) - w * (1 + p) - r * (1 + x) := by rw [eB, he]; ring
      linarith
    have k1 := bracket n0 y0 x0 t0 p0 r0 yb hg g0 e0 H1 px hF hb
    rw [← hU, ← hQ] at k1
    -- the rest
    have k2 : 0 < (1 + p) * ((1 + x) * n - g + w) * Q - (1 + beta) * n * x * e * (1 + p) + (1 + x) * p * D * ((1 + beta) * n) * x := by
      have h1 : e * (x - w) ≤ Q := by
        have h := mul_nonneg w0.le (neg_nonneg.2 g0)
        have e3 : Q - e * (x - w) = w * (-g) := by rw [eQ, he, hg, ← hw]; ring
        linarith
      have c0 : 0 < (1 + x) * n - g + w := by have := mul_pos x0 n0; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos P0 c0).le
      have h5 := mul_le_mul_of_nonneg_left pD.le (mul_pos (mul_pos e0' x0) x0).le
      have h6 : 0 < e * x * ((1 + beta) * (-g) + w * D) :=
        mul_pos (mul_pos e0' x0) (add_pos_of_nonneg_of_pos (mul_nonneg a0.le (neg_nonneg.2 g0)) (mul_pos w0 D0))
      have h7 : 0 ≤ e * x * p * (x - w) := mul_nonneg (mul_pos (mul_pos e0' x0) p0).le (by linarith)
      have h8 : 0 ≤ p * n * w * x * ((1 + x) * (1 + beta) - e) := by
        refine mul_nonneg (mul_pos (mul_pos (mul_pos p0 n0) w0) x0).le ?_
        have := mul_pos x0 a0
        linarith
      have e3 : (1 + p) * ((1 + x) * n - g + w) * (e * (x - w)) - (1 + beta) * n * x * e * (1 + p) + (1 + x) * p * D * ((1 + beta) * n) * x
          = e * x * ((1 + beta) * (-g) + w * D) + (e * x * x * (p * ((2 + beta) * n)) - e * x * x * D) + e * x * p * (x - w)
            + p * n * w * x * ((1 + x) * (1 + beta) - e) := by
        have e4 : beta = n + D := by rw [hD]; ring
        have e5 : g = n - x + w := by rw [hg, hw]
        have e6 : D = e + w := by rw [he]; ring
        rw [e4, e5, e6]; ring
      linarith
    have k3 := mul_nonneg (mul_nonneg r0.le x0.le) k1
    have k4 := mul_pos p0 k2
    have k5 := mul_le_mul_of_nonneg_right hz (mul_pos P0 Q0).le
    have k6 := mul_le_mul_of_nonneg_left fail (mul_pos p0 x0).le
    have e8 : p * x * ((1 + p) * S * Q) = p * ((1 + p) * (x * S) * Q) := by ring
    rw [e8, hS, eB] at k6
    rw [hw] at k4
    linarith
  · have f1 : (1 + p) * Q ≤ Br * beta := by
      refine le_of_mul_le_mul_left ?_ S0
      linarith
    have U0 : 0 ≤ U := by
      by_contra! U0
      have h1 := mul_pos D0 (show 0 < p * ((1 + beta) * x) - U by have := mul_pos p0 (mul_pos a0 x0); linarith)
      have h2 := mul_pos (mul_pos beta0 r0) (show 0 < 1 + x by linarith)
      have e3 : (1 + p) * Q - Br * beta = D * (p * ((1 + beta) * x) - U) + beta * r * (1 + x) := by
        rw [eB, eQ, he, hU, hg, ← hw, hD]; ring
      linarith
    have h1 := mul_le_mul_of_nonneg_right hn U0
    have h2 := mul_le_mul_of_nonneg_left (show h * U - beta * g ≤ Q by rw [hQ]; linarith) (mul_pos P0 S0).le
    have h3 := mul_le_mul_of_nonneg_left (le_max_right ((1 + beta) * h) (S * beta)) B.le
    linarith

end MinimalityExtra.PentagonalBipyramid.OpenShape
