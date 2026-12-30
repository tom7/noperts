module

public import MinimalityExtra.PentagonalBipyramid.SmallY

/-!
# The case `y ≤ 1` at `v > 0`: elimination of `r` and `v`

(16), with the number `p` of the shape kept, only gets weaker when `r` is lowered at fixed `t` and `v` (`sixteen_mono`): the
derivative which this needs has the sign of `n - beta t - (1 - p beta) v`, positive since `t ≤ p n` and `p beta < 1`. So `r` is
lowered to the smallest value which `H1` permits. At that value either the coefficient of `v` in (16) is not positive, and the
solution gives all of `Reduced`, or it is positive at the `t` of the solution (`WallPoint`).
-/

@[expose] public section

noncomputable section

namespace MinimalityExtra.PentagonalBipyramid.SmallY

open FiveRows

/-! ## Moving `r` -/

/-- (16) at `l = 0` may be moved to a smaller `r`, at fixed `t`, `v` and `p`. -/
theorem sixteen_mono {n beta b t p r s v : ℝ} (beta0 : 0 ≤ beta) (t0 : 0 ≤ t) (v0 : 0 ≤ v) (vn : v ≤ n)
    (tp : t ≤ p * n) (pbeta : p * beta ≤ 1) (ts : t < 1 + s) (sr : s ≤ r)
    (h : t * (n + t) * ((1 + r) * beta - (n - v) - p * v * beta)
      ≤ (1 + r - t) * (t + v) * (p * b * (n - v) - ((1 + r) * beta - (n - v)) - p * t * beta)) :
    t * (n + t) * ((1 + s) * beta - (n - v) - p * v * beta)
      ≤ (1 + s - t) * (t + v) * (p * b * (n - v) - ((1 + s) * beta - (n - v)) - p * t * beta) := by
  have us : 0 < 1 + s - t := by linarith
  have ur : 0 < 1 + r - t := by linarith
  have br : 0 ≤ n - beta * t - (1 - p * beta) * v := by
    have h1 := mul_le_mul_of_nonneg_left tp beta0
    have h2 := mul_le_mul_of_nonneg_left vn (sub_nonneg.2 pbeta)
    linarith
  have e : ((1 + s - t) * (t + v) * (p * b * (n - v) - ((1 + s) * beta - (n - v)) - p * t * beta)
        - t * (n + t) * ((1 + s) * beta - (n - v) - p * v * beta)) * (1 + r - t)
      = ((1 + r - t) * (t + v) * (p * b * (n - v) - ((1 + r) * beta - (n - v)) - p * t * beta)
          - t * (n + t) * ((1 + r) * beta - (n - v) - p * v * beta)) * (1 + s - t)
        + (r - s) * ((t + v) * beta * ((1 + r - t) * (1 + s - t)) + t * (n + t) * (n - beta * t - (1 - p * beta) * v)) := by
    ring
  have pos : 0 ≤ (r - s) * ((t + v) * beta * ((1 + r - t) * (1 + s - t))
      + t * (n + t) * (n - beta * t - (1 - p * beta) * v)) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg (mul_nonneg (by linarith) beta0) (mul_pos ur us).le)
      (mul_nonneg (mul_nonneg t0 (by linarith)) br))
  have q := mul_nonneg (sub_nonneg.2 h) us.le
  have := nonneg_of_mul_nonneg_left (e ▸ add_nonneg q pos) ur
  linarith

/-! ## Facts which do not need the sign of the coefficient of `v` -/

/-- `x < n`, from (16) with `p` at the bound of the sixth row. -/
theorem xlt_of_q {n beta b x t r v : ℝ} (n0 : 0 < n) (t0 : 0 < t) (tr : t < 1 + r) (r0 : 0 ≤ r) (nb : n < beta) (v0 : 0 ≤ v)
    (vn : v < n) (ba : b ≤ 1 + beta) (U0 : 0 < beta - x)
    (h : 0 < Q n beta b t r ((1 + beta) * x / (beta - x)) v) : x < n := by
  by_contra hx
  rw [not_lt] at hx
  have beta0 : 0 < beta := n0.trans nb
  have x0 : 0 < x := n0.trans_le hx
  obtain ⟨u, hu⟩ : ∃ u, u = 1 + r - t := ⟨_, rfl⟩
  have u0 : 0 < u := by linarith
  obtain ⟨Fv, hF⟩ : ∃ Fv, Fv = beta - n + beta * r + v := ⟨_, rfl⟩
  have Fv0 : 0 < Fv := by have := mul_nonneg beta0.le r0; linarith
  have UF : beta - x ≤ Fv - v := by have := mul_nonneg beta0.le r0; linarith
  obtain ⟨w, hw⟩ : ∃ w, w = u * (t + v) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; exact mul_nonneg u0.le (by linarith)
  have tm0 : 0 < t * (n + t) := mul_pos t0 (by linarith)
  have h1 : (1 + beta) * x * (w + t * (n + t)) * Fv < (beta - x) * (w * (b * (n - v) - t * beta) + t * (n + t) * v * beta) := by
    have h2 := mul_pos h U0
    have e : Q n beta b t r ((1 + beta) * x / (beta - x)) v * (beta - x)
        = (beta - x) * (w * (b * (n - v) - t * beta) + t * (n + t) * v * beta) - (1 + beta) * x * (w + t * (n + t)) * Fv := by
      unfold Q; rw [hw, hu, hF]; field_simp; ring
    linarith
  have bd : b * (n - v) - t * beta ≤ (1 + beta) * x := by
    have h2 := mul_le_mul ba (show n - v ≤ x by linarith) (by linarith) (by linarith)
    have := mul_nonneg t0.le beta0.le
    linarith
  have h2 : (beta - x) * (w * (b * (n - v) - t * beta)) ≤ (1 + beta) * x * w * Fv := by
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bd w0) U0.le
    have h4 := mul_le_mul_of_nonneg_left (show beta - x ≤ Fv by linarith)
      (mul_nonneg (mul_nonneg (show 0 ≤ 1 + beta by linarith) x0.le) w0)
    linarith
  have h3 : (beta - x) * (v * beta) ≤ (1 + beta) * x * Fv := by
    have h4 : (beta - x) * v ≤ (Fv - v) * x := mul_le_mul UF (by linarith) v0 (by linarith)
    have h5 := mul_le_mul_of_nonneg_right h4 beta0.le
    have h6 : Fv * x * beta ≤ Fv * x * (1 + beta) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg Fv0.le x0.le)
    have h7 := mul_nonneg (mul_nonneg v0 x0.le) beta0.le
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 tm0.le
  linarith

/-- (16) with `p` at the bound `beta` bounds `D = beta - n`. -/
theorem D_of_pb {n beta b t r v : ℝ} (n0 : 0 < n) (t0 : 0 < t) (tr : t < 1 + r) (r0 : 0 ≤ r) (nb : n < beta) (v0 : 0 ≤ v)
    (vn : v ≤ n) (ba : b ≤ 1 + beta) (vb : v * beta ≤ t * b) (h : 0 < Q n beta b t r beta v) :
    beta - n < 16 / 5 ∧ (beta - n) ^ 2 < n * (1 + n) := by
  have beta0 : 0 < beta := n0.trans nb
  obtain ⟨u, hu⟩ : ∃ u, u = 1 + r - t := ⟨_, rfl⟩
  have u0 : 0 < u := by linarith
  obtain ⟨Fv, hF⟩ : ∃ Fv, Fv = beta - n + beta * r := ⟨_, rfl⟩
  have Fv0 : 0 < Fv := by have := mul_nonneg beta0.le r0; linarith
  obtain ⟨w, hw⟩ : ∃ w, w = u * (t + v) := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; exact mul_pos u0 (by linarith)
  have tm0 : 0 < t * (n + t) := mul_pos t0 (by linarith)
  have h1 : beta * (t * (n + t)) * Fv < w * ((1 + beta) * n - beta * Fv) := by
    have e : Q n beta b t r beta v
        = w * (b * (n - v) - t * beta - beta * (Fv + v)) - beta * (t * (n + t)) * Fv := by
      unfold Q; rw [hw, hu, hF]; ring
    have bd : b * (n - v) ≤ (1 + beta) * n :=
      mul_le_mul ba (by linarith) (by linarith) (by linarith)
    have h2 : w * (b * (n - v) - t * beta - beta * (Fv + v)) ≤ w * ((1 + beta) * n - beta * Fv) := by
      refine mul_le_mul_of_nonneg_left ?_ w0.le
      have := mul_nonneg t0.le beta0.le
      have := mul_nonneg v0 beta0.le
      linarith
    linarith
  have pos : 0 < (1 + beta) * n - beta * Fv := by
    have : 0 < beta * (t * (n + t)) * Fv := mul_pos (mul_pos beta0 tm0) Fv0
    exact pos_of_mul_pos_right (this.trans h1) w0.le
  have DF : beta - n ≤ Fv := by have := mul_nonneg beta0.le r0; linarith
  constructor
  · by_contra hc
    rw [not_lt] at hc
    have b5 : 16 / 5 ≤ beta := by linarith
    have s1 : t + v ≤ 37 / 16 * t := by
      have h2 : v * beta ≤ t * (1 + beta) := vb.trans (mul_le_mul_of_nonneg_left ba t0.le)
      have h3 : t * (16 / 5) ≤ t * beta := mul_le_mul_of_nonneg_left b5 t0.le
      have h4 : v * beta ≤ (21 / 16 * t) * beta := by linarith
      have := le_of_mul_le_mul_right h4 beta0
      linarith
    have w1 : w ≤ (1 + r) * (37 / 16 * t) := by
      rw [hw]; exact mul_le_mul (by linarith) s1 (by linarith) (by linarith)
    have F5 : 16 / 5 * (1 + r) ≤ Fv := by
      have := mul_le_mul_of_nonneg_right b5 r0
      linarith
    have h2 : w * ((1 + beta) * n - beta * Fv) ≤ (1 + r) * (37 / 16 * t) * (21 / 16 * beta * n) := by
      refine mul_le_mul w1 ?_ pos.le (mul_nonneg (by linarith) (by linarith))
      have h3 := mul_le_mul_of_nonneg_right (show 1 + beta ≤ 21 / 16 * beta by linarith) n0.le
      have := mul_pos beta0 Fv0
      linarith
    have h3 : beta * (t * n) * (16 / 5 * (1 + r)) ≤ beta * (t * (n + t)) * Fv :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) t0.le) beta0.le) F5 (by linarith)
        (mul_nonneg beta0.le tm0.le)
    have : 0 < beta * t * n * (1 + r) := mul_pos (mul_pos (mul_pos beta0 t0) n0) (by linarith)
    linarith
  · have h2 : beta * (beta - n) ≤ beta * Fv := mul_le_mul_of_nonneg_left DF beta0.le
    have h3 := mul_pos (sub_pos.2 nb) n0
    nlinarith only [h2, h3, pos]

/-! ## What remains -/

/-- The inequalities of `Reduced` without (16). -/
structure Rows (n y D g B tau : ℝ) : Prop where
  n0 : 0 < n
  y0 : 0 < y
  y1 : y ≤ 1
  D0 : 0 < D
  x0 : 0 < n - g * D
  g0 : 0 < g
  B0 : 0 < B
  tau0 : 0 < tau
  H1 : (n - g * D) * n + (1 + (n - g * D)) * (tau * D) ≤ y
  six : ((1 + (n - g * D)) * B + g * D) * y / (n - g * D + y) ≤ (n + B) * n * tau - (D * tau) ^ 2
  twelve :
    let x := n - g * D; let a := 1 + (n + D); let Jv := (1 + x) * B + g * D; let Lv := min (n + D + y) (y * (1 + 1 / n))
    (n + B) * g ≤ B * x + (x * a * n - Jv * y + x * a * max 0 (B * Lv - n * (1 - y)) / (1 + x)) / Lv
  sharp : y < 1 →
    let x := n - g * D; let a := 1 + (n + D); let Jv := (1 + x) * B + g * D; let Lv := min (n + D + y) (y * (1 + 1 / n))
    let Ev := x * a * n - Jv * y
    (n + B) * g ≤ B * x + max (Ev / Lv) (B * Ev / (n * (1 - y)))
  c4 : ((1 + (n - g * D)) * B + g * D) * y ≤ (n - g * D) * (1 + (n + D)) * n
  eighteen : ((1 + (n - g * D)) * B + g * D) * ((n - g * D) * n + (1 + (n - g * D)) * (tau * D))
    ≤ (1 + (n + D)) * (n - g * D) * n

/-- `n < 6` from (12) and the bound of `D`. -/
theorem Rows.n_lt_six {n y D g B tau : ℝ} (h : Rows n y D g B tau) (D5 : D < 16 / 5) : n < 6 := by
  by_contra hc
  rw [not_lt] at hc
  have n0 := h.n0
  have y0 := h.y0
  have y1 := h.y1
  have D0 := h.D0
  have g0 := h.g0
  obtain ⟨x, hx⟩ : ∃ x, x = n - g * D := ⟨_, rfl⟩
  obtain ⟨c, hcn⟩ : ∃ c, c = n + B := ⟨_, rfl⟩
  have eB : B = c - n := by linarith
  have x0 : 0 < x := hx ▸ h.x0
  have H := h.H1
  rw [← hx] at H
  have eJ0 : J n y c x 0 = (1 + x) * B + g * D := by unfold J; rw [eB, hx]; ring
  have J00 : 0 ≤ J n y c x 0 := by
    have := mul_nonneg (show 0 ≤ 1 + x by linarith) h.B0.le
    have := mul_nonneg g0.le D0.le
    rw [eJ0]; linarith
  have eL0 : L n y D 0 = min (n + D + y) (y * (1 + 1 / n)) := by unfold L; rw [add_zero]
  have ex : n - g * D = x := hx.symm
  have h12 := h.twelve
  dsimp only at h12
  rw [ex, ← eJ0, ← eL0, ← hcn, eB] at h12
  have xny : x * n ≤ y := by
    have := mul_nonneg (show 0 ≤ 1 + x by linarith) (mul_nonneg h.tau0.le D0.le)
    linarith
  have x1 : x * n ≤ 1 := xny.trans y1
  have eL : L n y D 0 = y * (1 + 1 / n) := by
    rw [eL0]
    refine min_eq_right ?_
    have h2 : y * (1 / n) ≤ 1 := by
      rw [mul_one_div, div_le_one n0]; linarith
    linarith
  have L0 := L_pos n0 y0 D0.le le_rfl
  have B0 : 0 < c - n := eB ▸ h.B0
  have T0 : 0 < 1 + x := by linarith
  have A0 : 0 ≤ x * (1 + (n + D)) := mul_nonneg x0.le (by linarith)
  have m : max 0 ((c - n) * L n y D 0 - n * (1 - y)) ≤ (c - n) * L n y D 0 :=
    max_le (mul_pos B0 L0).le (by have := mul_nonneg n0.le (sub_nonneg.2 y1); linarith)
  have h2 : (x * (1 + (n + D)) * n - J n y c x 0 * y
        + x * (1 + (n + D)) * max 0 ((c - n) * L n y D 0 - n * (1 - y)) / (1 + x)) / L n y D 0
      ≤ x * (1 + (n + D)) * n / L n y D 0 + x * (1 + (n + D)) * (c - n) / (1 + x) := by
    have e : x * (1 + (n + D)) * n / L n y D 0 + x * (1 + (n + D)) * (c - n) / (1 + x)
        = (x * (1 + (n + D)) * n + x * (1 + (n + D)) * ((c - n) * L n y D 0) / (1 + x)) / L n y D 0 := by
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ L0.le
    have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left m A0) T0.le
    have := mul_nonneg J00 y0.le
    linarith
  have A : x * (1 + (n + D)) * n / L n y D 0 ≤ n + 16 / 5 := by
    rw [div_le_iff₀ L0, eL]
    have e : (n + 16 / 5) * (y * (1 + 1 / n)) = (n + 16 / 5) * y * (n + 1) / n := by field_simp
    rw [e, le_div_iff₀ n0]
    have h3 : (x * n) * ((1 + (n + D)) * n) ≤ y * ((n + 16 / 5) * (n + 1)) := by
      refine mul_le_mul xny ?_ (mul_nonneg (by linarith) n0.le) y0.le
      have := mul_le_mul_of_nonneg_right D5.le n0.le
      linarith
    linarith
  have x6 : x ≤ 1 / 6 := by
    have := mul_le_mul_of_nonneg_left hc x0.le
    linarith
  have C : x * (1 + (n + D)) * (c - n) / (1 + x) ≤ 3 / 2 * (c - n) := by
    rw [div_le_iff₀ T0]
    have h3 : x * (1 + (n + D)) ≤ 3 / 2 * (1 + x) := by
      have h4 := mul_le_mul_of_nonneg_left D5.le x0.le
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 B0.le
    linarith
  have g1 : 7 / 4 ≤ g := by
    have h3 := mul_le_mul_of_nonneg_left D5.le g0.le
    linarith
  have h4 : (c - n) * x ≤ (c - n) * (1 / 6) := mul_le_mul_of_nonneg_left x6 B0.le
  have h5 : c * (7 / 4) ≤ c * g := mul_le_mul_of_nonneg_left g1 (by linarith)
  linarith

/-- The smallest `r` which `H1` permits. -/
def rw1 (n y x t : ℝ) : ℝ := max 0 ((x * n + (1 + x) * t - y) / y)

/-- The one case which `Reduced` does not cover: at the `t` of the solution, with `r` as small as `H1` permits, the coefficient of
`v` in (16) is positive. The inequalities (6), (12), (18) hold there at `v = 0`, and `upper` bounds `t` from above by a rational
function of `n y D g B`. -/
structure WallPoint (n y D g B tau t : ℝ) : Prop where
  low : tau * D ≤ t
  bt : (n + D) * t < n
  yr : y * rw1 n y (n - g * D) t ≤ D
  H1 : (n - g * D) * n + (1 + (n - g * D)) * t ≤ y * (1 + rw1 n y (n - g * D) t)
  six :
    let x := n - g * D; let r := rw1 n y x t
    J n y (n + B) x r * y * F n D r / (x + y) + (1 + (n + D)) * n * (y * r) ≤ (n + B) * n * t - D * t ^ 2
  twelve : Row12 n y D (n + B) (n - g * D) (rw1 n y (n - g * D) t)
  sharp : y < 1 → RowS n y D (n + B) (n - g * D) (rw1 n y (n - g * D) t)
  eighteen :
    let x := n - g * D
    J n y (n + B) x (rw1 n y x t) * (x * n + (1 + x) * t) ≤ (1 + (n + D)) * x * n
  upper :
    let x := n - g * D; let c := n + B; let t0 := (y - x * n) / (1 + x); let J0 := J n y c x 0
    t0 ≤ t → (t - t0) * (n * ((1 + (n + D)) * (1 + x) - c) + 2 * D * t0 + (1 + x) * (y * D + (n + D) * J0) / (x + y))
      ≤ c * n * t0 - D * t0 ^ 2 - J0 * y * D / (x + y)
  c1 :
    let x := n - g * D; let c := n + B; let r := rw1 n y x t
    0 < (1 + r - t) * (c * n - t * D - (c + t) * t) + t * (n + t) * (n + D)
      - (1 + (n + D)) * x / (D + g * D) * ((1 + r + n) * t + (1 + r - t) * F n D r)

/-- The bound of `t` from above on the wall `H1`. -/
theorem upperT {n y D c x t t0 r : ℝ} (n0 : 0 ≤ n) (y0 : 0 < y) (D0 : 0 ≤ D) (x0 : 0 ≤ x) (r0 : 0 ≤ r)
    (yr : y * r = (1 + x) * (t - t0))
    (h : J n y c x r * y * F n D r / (x + y) + (1 + (n + D)) * n * (y * r) ≤ c * n * t - D * t ^ 2) :
    (t - t0) * (n * ((1 + (n + D)) * (1 + x) - c) + 2 * D * t0 + (1 + x) * (y * D + (n + D) * J n y c x 0) / (x + y))
      ≤ c * n * t0 - D * t0 ^ 2 - J n y c x 0 * y * D / (x + y) := by
  have X0 : 0 < x + y := by linarith
  have e : J n y c x r = J n y c x 0 + y * r := by unfold J; ring
  have h1 : (J n y c x 0 * y * D + y * (y * D + (n + D) * J n y c x 0) * r) / (x + y) ≤ J n y c x r * y * F n D r / (x + y) := by
    refine div_le_div_of_nonneg_right ?_ X0.le
    have : 0 ≤ y * (y * r) * ((n + D) * r) :=
      mul_nonneg (mul_nonneg y0.le (mul_nonneg y0.le r0)) (mul_nonneg (by linarith) r0)
    rw [e]; unfold F; linarith
  have e1 : (J n y c x 0 * y * D + y * (y * D + (n + D) * J n y c x 0) * r) / (x + y)
      = J n y c x 0 * y * D / (x + y) + (y * r) * ((y * D + (n + D) * J n y c x 0) / (x + y)) := by ring
  rw [e1, yr] at h1
  rw [yr] at h
  have e2 : (1 + x) * (y * D + (n + D) * J n y c x 0) / (x + y) = (1 + x) * ((y * D + (n + D) * J n y c x 0) / (x + y)) := by ring
  rw [e2]
  have := mul_nonneg D0 (sq_nonneg (t - t0))
  linarith

/-- The rows at the `r` of a solution, at `v = 0`, and (16) with `p` at `v`. -/
structure AtR (n y D c x t p r v : ℝ) : Prop where
  n0 : 0 < n
  y0 : 0 < y
  y1 : y ≤ 1
  D0 : 0 < D
  x0 : 0 < x
  t0 : 0 < t
  p0 : 0 < p
  r0 : 0 < r
  cn : n < c
  v0 : 0 ≤ v
  vn : v < n
  tr : t < 1 + r
  yr : y * r ≤ D
  bt : (n + D) * t < n
  H1 : x * n + (1 + x) * t < y * (1 + r)
  U0 : 0 < n + D - x
  ba : c + t ≤ 1 + (n + D)
  b1 : 1 ≤ c + t
  tp : t ≤ p * n
  pbeta : p * (n + D) < 1
  pa : (1 + (n + D)) * x / (n + D - x) * p < 1
  v9 : v * ((n + D) * (n + 2 * t) + (c + t) * t) ≤ t * ((c + t) * n - (n + D) * t)
  six : J n y c x r * y * F n D r / (x + y) + (1 + (n + D)) * n * (y * r) ≤ c * n * t - D * t ^ 2
  twelve : Row12 n y D c x r
  sharp : y < 1 → RowS n y D c x r
  c4 : J n y c x r * y * F n D r ≤ x * (1 + (n + D)) * n * (D - y * r)
  eighteen : J n y c x r * (x * n + (1 + x) * t) ≤ (1 + (n + D)) * x * n
  sixteen : t * (n + t) * ((1 + r) * (n + D) - (n - v) - p * v * (n + D))
    ≤ (1 + r - t) * (t + v) * (p * (c + t) * (n - v) - ((1 + r) * (n + D) - (n - v)) - p * t * (n + D))

/-- A solution with `y ≤ 1` gives `AtR`. -/
theorem atR_of_solution (S : Shape) (M0 : Solution S) (y1 : S.y ≤ 1) :
    AtR S.n S.y (S.beta - S.n) (S.b - S.t) S.x S.t S.p S.r M0.v := by
  have five := fiveMore S M0
  have x0 := S.x0
  have B00 := five.B0
  have J00 := five.J0
  have U22 := five.U22
  have v0' := five.v0
  have vn' := five.vn
  have l0' := five.l0
  have h16 := five.sixteen
  obtain ⟨n, y, beta, b, x, t, p, r, j, n0, y0, beta0, t0, p0, r0, pj, jx, pbeta, Rpn, b1, yb, B0, e0, wall, H1', H2, H3, H4⟩ := S
  obtain ⟨q, l, sig, v, q0, l0, sig0, v0, vn, l1, S1, S2, S3, S4, S6, S9⟩ := M0
  dsimp only at *
  obtain ⟨D, hD⟩ : ∃ D, beta = n + D := ⟨beta - n, by ring⟩
  obtain ⟨c, hc⟩ : ∃ c, b = c + t := ⟨b - t, by ring⟩
  have eD : beta - n = D := by rw [hD]; ring
  have ec : b - t = c := by rw [hc]; ring
  rw [eD, ec]
  have D0 : 0 < D := by have := mul_pos y0 r0; linarith
  have yr : y * r ≤ D := by linarith
  have cn : n < c := by linarith
  have bt : (n + D) * t < n := by
    have h1 := mul_le_mul_of_nonneg_left H2 (show 0 ≤ n + D by linarith)
    have h2 := mul_lt_mul_of_pos_right pbeta n0
    rw [hD] at h2
    linarith
  have d0 : 0 < n - v := by linarith
  have eJ : (1 + x) * (b - (n + t)) + (n - x + y * r) = J n y c x r := by unfold J; rw [hc]; ring
  have eF : beta - n + beta * r = F n D r := by unfold F; rw [hD]; ring
  have J0r : 0 < J n y c x r := eJ ▸ J00
  have F0r : 0 < F n D r := by have := mul_pos beta0 r0; rw [← eF]; linarith
  have X0 : 0 < x + y := by linarith
  have b0 : 0 ≤ b := by linarith
  have tr : t < 1 + r := by
    have h1 := mul_le_mul_of_nonneg_right y1 (show 0 ≤ 1 + r by linarith)
    have := mul_pos x0 (show 0 < n + t by linarith)
    linarith
  -- (18)
  have h18 : J n y c x r * (x * n + (1 + x) * t) ≤ (1 + (n + D)) * x * n := by
    have h := (five.eighteen y1).1
    rw [eJ, hD] at h; exact h
  have ca : b ≤ 1 + beta := by
    have h := (five.eighteen y1).2
    have : 0 ≤ x * (beta - n) / (1 + x) := div_nonneg (mul_nonneg x0.le (by linarith)) (by linarith)
    linarith
  -- (6) at `l = 0`, then at `v = 0`
  have s0 : 0 < t + v := by linarith
  have six0 : J n y c x r * (y * F n D r + v * (beta + y)) / (x + y) + (1 + beta) * (n - v) * (v + y * r)
      + (t + v) ^ 2 * beta ≤ b * (t + v) * (n - v) := by
    have h := five.six
    dsimp only at h
    rw [eJ, eF] at h
    exact sixZero (x := y * r) (Y := y * (n - v + (1 + r)) + v) J0r.le X0.le l0
      (add_nonneg (mul_nonneg y0.le (by linarith)) v0) (mul_nonneg (mul_nonneg b0 s0.le) d0.le) h
  have nine : beta * n * v + beta * (2 * t * v + t ^ 2) + (n - v) * ((1 + beta) * (y * r)) ≤ b * t * (n - v) := by
    have h := five.nine y1
    dsimp only at h
    have h2 : 0 ≤ (b - 1) * v ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h4 : 0 ≤ (t + v) ^ 2 * l := mul_nonneg (sq_nonneg _) l0
    have h5 : 0 ≤ (b - 1) * (1 + x) * y * (beta - n + beta * r + (n - v + (1 + r)) * l) / (x + y) := by
      refine div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) y0.le) ?_) X0.le
      exact add_nonneg (eF ▸ F0r.le) (mul_nonneg (by linarith) l0)
    have h7 : 0 ≤ b * t * (n - v) * l := mul_nonneg (mul_nonneg (mul_nonneg b0 t0.le) d0.le) l0
    linarith
  have ayr : (1 + beta) * (y * r) ≤ b * t := by
    have h1 : 0 ≤ beta * n * v := mul_nonneg (mul_nonneg beta0.le n0.le) v0
    have h3 : 0 ≤ beta * (2 * t * v + t ^ 2) := mul_nonneg beta0.le (add_nonneg (mul_nonneg (by linarith) v0) (sq_nonneg _))
    refine le_of_mul_le_mul_left ?_ d0
    linarith
  have v9 : v * (beta * (n + 2 * t) + b * t) ≤ t * (b * n - beta * t) := by
    have : 0 ≤ (n - v) * ((1 + beta) * (y * r)) :=
      mul_nonneg d0.le (mul_nonneg (by linarith) (mul_nonneg y0.le r0.le))
    linarith
  have h6 : J n y c x r * y * F n D r / (x + y) + (1 + (n + D)) * n * (y * r) ≤ c * n * t - D * t ^ 2 := by
    have Jb : (1 + x) * (b - 1) ≤ J n y c x r := by
      have e : J n y c x r - (1 + x) * (b - 1) = (y * (1 + r) - x * (n + t) - t) + (1 - y) := by unfold J; rw [hc]; ring
      linarith
    have h := sixV (J := J n y c x r) (X := x + y) (a := 1 + beta) rfl rfl n0 x0.le y0 y1 beta0.le t0.le b1 v0 Jb (by linarith)
      ayr (by rw [eF]; exact six0)
    rw [eF, hD, hc] at h
    have e : J n y c x r * y * F n D r = J n y c x r * (y * F n D r) := by ring
    rw [e]; linarith
  -- (12) and its sharp form at `v = 0`
  have er : 0 ≤ D - y * r := by linarith
  have eL : min (beta + y) (y * (1 + (1 + r) / n)) = L n y D r := by unfold L; rw [hD]
  have Lr := L_pos n0 y0 D0.le r0.le
  have eU : beta - x = n + D - x := by rw [hD]
  have eB : b - (n + t) = c - n := by rw [hc]; ring
  have eJ' : (1 + x) * (c - n) + (n - x + y * r) = J n y c x r := rfl
  have B1 : 0 ≤ c - n := by linarith
  have h12 : Row12 n y D c x r := by
    have h := five.twelve
    dsimp only at h
    rw [ec, eU, eB, eJ', eF, eL, eD] at h
    rw [hD] at h
    exact twelveV (n := n) x0.le y0.le y1 (show 0 ≤ 1 + (n + D) by linarith) er Lr.le (show n - v ≤ n by linarith) h
  have hS : y < 1 → RowS n y D c x r := fun y2 => by
    have h := five.sharp y2
    dsimp only at h
    rw [ec, eU, eB, eJ', eF, eL, eD] at h
    rw [hD] at h
    exact sharpV x0.le y2 (show 0 ≤ 1 + (n + D) by linarith) er Lr.le B1
      (mul_nonneg (mul_nonneg J0r.le y0.le) F0r.le) d0 (by linarith) h
  have c4 : J n y c x r * y * F n D r ≤ x * (1 + (n + D)) * n * (D - y * r) := by
    have h := five.c4 y1
    dsimp only at h
    rw [eJ, eF, eD, hD] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg x0.le (by linarith))) er)
  -- (16)
  have U0 : 0 < beta - x := (mul_pos (mul_pos (by linarith : 0 < 1 + beta) p0) x0).trans U22
  have h := sixteenZero t0.le n0.le p0.le b0 v0 vn.le l0 tr.le Rpn.le h16
  have k1 : (1 + beta) * x / (beta - x) * p < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one U0]; linarith
  subst hD hc
  exact ⟨n0, y0, y1, D0, x0, t0, p0, r0, cn, v0, vn, tr, yr, bt, by linarith, U0, ca, b1, H2, pbeta, k1, v9, h6, h12, hS, c4,
    h18, h⟩

/-- `AtR` gives `Rows`, and `Reduced` or a point on the wall `H1` with a positive coefficient of `v` in (16). -/
theorem rows_of_atR {n y D c x t p r v : ℝ} (h : AtR n y D c x t p r v) :
    ∃ tau, Rows n y D ((n - x) / D) (c - n) tau ∧ D < 16 / 5 ∧ D ^ 2 < n * (1 + n) ∧ n < 6 ∧
      (Reduced n y D ((n - x) / D) (c - n) tau ∨ WallPoint n y D ((n - x) / D) (c - n) tau t) := by
  obtain ⟨n0, y0, y1, D0, x0, t0, p0, r0, cn, v0, vn, tr, yr, bt, H1, U0, ba, b1, tp, pbeta, pa, v9, h6, h12, hS, hc4, h18, h16⟩ := h
  have nb : n < n + D := by linarith
  have beta0 : 0 < n + D := by linarith
  have b0 : 0 ≤ c + t := by linarith
  have F0r : 0 < n + D - n + (n + D) * r := by have := mul_pos beta0 r0; linarith
  have ka0 : 0 ≤ (1 + (n + D)) * x / (n + D - x) := div_nonneg (mul_nonneg (by linarith) x0.le) U0.le
  have qa := qPos t0 n0.le v0 p0 ka0 pa tr.le F0r h16
  have qb := qPos t0 n0.le v0 p0 beta0.le (by rw [mul_comm]; exact pbeta) tr.le F0r h16
  have xn : x < n := xlt_of_q n0 t0 tr r0.le nb v0 vn ba U0 qa
  have vb : v * (n + D) ≤ t * (c + t) := by
    have h1 : v * ((n + D) * n) ≤ v * ((n + D) * (n + 2 * t) + (c + t) * t) := by
      refine mul_le_mul_of_nonneg_left ?_ v0
      have := mul_nonneg beta0.le t0.le
      have := mul_nonneg b0 t0.le
      linarith
    have h2 : t * ((c + t) * n - (n + D) * t) ≤ t * ((c + t) * n) :=
      mul_le_mul_of_nonneg_left (by have := mul_nonneg beta0.le t0.le; linarith) t0.le
    have h3 : (v * (n + D)) * n ≤ (t * (c + t)) * n := by linarith
    exact le_of_mul_le_mul_right h3 n0
  have DD := D_of_pb (beta := n + D) n0 t0 tr r0.le nb v0 vn.le ba vb qb
  rw [show n + D - n = D by ring] at DD
  obtain ⟨D5, D2⟩ := DD
  obtain ⟨t', t'0, t't, H, k6, k12, kS, k18, -⟩ := rZero n0 y0 y1 D0 cn.le x0 xn.le t0 r0.le yr bt.le H1 h6 h18
  -- the rows at `r = 0`
  obtain ⟨g, hg⟩ : ∃ g, g = (n - x) / D := ⟨_, rfl⟩
  obtain ⟨tau, htau⟩ : ∃ tau, tau = t' / D := ⟨_, rfl⟩
  have ex : x = n - g * D := by rw [hg, div_mul_cancel₀ _ D0.ne']; ring
  have et : t' = tau * D := by rw [htau, div_mul_cancel₀ _ D0.ne']
  have g0 : 0 < g := by rw [hg]; exact div_pos (by linarith) D0
  have eg : n - x = g * D := by linarith
  have eJ0 : J n y c x 0 = (1 + x) * (c - n) + g * D := by unfold J; rw [← eg]; ring
  have eL0 : L n y D 0 = min (n + D + y) (y * (1 + 1 / n)) := by unfold L; rw [add_zero]
  have eF0 : F n D 0 = D := by unfold F; ring
  have eE0 : E n y D c x 0 = D * (x * (1 + (n + D)) * n - J n y c x 0 * y) := by unfold E; rw [eF0]; ring
  have e3 : n + (c - n) = c := by ring
  have J00 : 0 ≤ J n y c x 0 := by
    have := mul_nonneg (show 0 ≤ 1 + x by linarith) (show 0 ≤ c - n by linarith)
    have := mul_nonneg g0.le D0.le
    rw [eJ0]; linarith
  have rows : Rows n y D g (c - n) tau := by
    refine ⟨n0, y0, y1, D0, ex ▸ x0, g0, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htau]; exact div_pos t'0 D0
    · rw [← ex, ← et]; exact H
    · rw [← ex, ← eJ0]
      have e1 : J n y c x 0 * y * D / (x + y) = D * (J n y c x 0 * y / (x + y)) := by ring
      have e2 : c * n * t' - D * t' ^ 2 = D * (c * n * tau - (D * tau) ^ 2) := by rw [et]; ring
      rw [e1, e2] at k6
      rw [e3]
      exact le_of_mul_le_mul_left k6 D0
    · dsimp only
      rw [← ex, ← eJ0, ← eL0]
      have h := k12 h12
      unfold Row12 P at h
      rw [eE0, mul_zero, mul_zero, sub_zero, sub_zero] at h
      have e1 : c * (n + D - x) = c * D + D * (c * g) := by
        have : n + D - x = D + g * D := by linarith
        rw [this]; ring
      have e2 : (D * (x * (1 + (n + D)) * n - J n y c x 0 * y)
            + x * (1 + (n + D)) * max 0 ((c - n) * L n y D 0 - n * (1 - y)) * (D / (1 + x))) / L n y D 0
          = D * ((x * (1 + (n + D)) * n - J n y c x 0 * y
            + x * (1 + (n + D)) * max 0 ((c - n) * L n y D 0 - n * (1 - y)) / (1 + x)) / L n y D 0) := by ring
      rw [e1, e2] at h
      rw [e3]
      refine le_of_mul_le_mul_left ?_ D0
      linarith
    · intro y2
      dsimp only
      rw [← ex, ← eJ0, ← eL0]
      have h := kS y2 (hS y2)
      unfold RowS at h
      rw [eE0, mul_zero, sub_zero] at h
      have e1 : c * (n + D - x) = c * D + D * (c * g) := by
        have : n + D - x = D + g * D := by linarith
        rw [this]; ring
      have e2 : ∀ Z : ℝ, max (D * Z / L n y D 0) ((c - n) * (D * Z) / (n * (1 - y)))
          = D * max (Z / L n y D 0) ((c - n) * Z / (n * (1 - y))) := fun Z => by
        rw [mul_max_of_nonneg _ _ D0.le]; congr 1 <;> ring
      rw [e1, e2] at h
      rw [e3]
      refine le_of_mul_le_mul_left ?_ D0
      linarith
    · rw [← ex, ← eJ0]
      have h2 : J n y c x 0 * y * D ≤ x * (1 + (n + D)) * n * D := by
        have h5 : J n y c x 0 ≤ J n y c x r := by
          have := mul_nonneg y0.le r0.le
          unfold J; linarith
        have h6' : D ≤ F n D r := by
          have := mul_nonneg beta0.le r0.le
          unfold F; linarith
        have h4 : J n y c x 0 * y * D ≤ J n y c x r * y * F n D r :=
          mul_le_mul (mul_le_mul_of_nonneg_right h5 y0.le) h6' D0.le (mul_nonneg (J00.trans h5) y0.le)
        refine h4.trans (hc4.trans ?_)
        exact mul_le_mul_of_nonneg_left (by have := mul_nonneg y0.le r0.le; linarith)
          (mul_nonneg (mul_nonneg x0.le (by linarith)) n0.le)
      exact le_of_mul_le_mul_right h2 D0
    · rw [← ex, ← eJ0, ← et]; exact k18
  have n6 : n < 6 := rows.n_lt_six D5
  -- (16)
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = rw1 n y x t := ⟨_, rfl⟩
  have r10 : 0 ≤ r1 := hr1 ▸ le_max_left _ _
  have r1r : r1 ≤ r := by
    rw [hr1]
    refine max_le r0.le ?_
    rw [div_le_iff₀ y0]; linarith
  have W1 : x * n + (1 + x) * t ≤ y * (1 + r1) := by
    have h : (x * n + (1 + x) * t - y) / y ≤ r1 := hr1 ▸ le_max_right _ _
    rw [div_le_iff₀ y0] at h; linarith
  have yr1 : y * r1 ≤ D := (mul_le_mul_of_nonneg_left r1r y0.le).trans yr
  have tr1 : t < 1 + r1 := by
    have h1 := mul_le_mul_of_nonneg_right y1 (show 0 ≤ 1 + r1 by linarith)
    have := mul_pos x0 (show 0 < n + t by linarith)
    linarith
  have F01 : 0 < n + D - n + (n + D) * r1 := by have := mul_nonneg beta0.le r10; linarith
  have h16' := sixteen_mono beta0.le t0.le v0 vn.le tp (by rw [mul_comm] at pbeta ⊢; exact pbeta.le) tr1 r1r h16
  have qa1 := qPos t0 n0.le v0 p0 ka0 pa tr1.le F01 h16'
  have qb1 := qPos t0 n0.le v0 p0 beta0.le (by rw [mul_comm]; exact pbeta) tr1.le F01 h16'
  have eFr : ∀ q : ℝ, n + D - n + (n + D) * q = F n D q := fun q => by unfold F; ring
  refine ⟨tau, hg ▸ rows, D5, D2, n6, ?_⟩
  rw [← hg]
  by_cases c1 : v = 0 ∨ (1 + r1 - t) * ((c + t) * n - t * (n + D) - (c + t) * t) + t * (n + t) * (n + D)
      - (1 + (n + D)) * x / (n + D - x) * ((1 + r1 + n) * t + (1 + r1 - t) * (n + D - n + (n + D) * r1)) ≤ 0
  · left
    have qm : 0 < Q n (n + D) (c + t) t r1 (max ((1 + (n + D)) * x / (n + D - x)) (n + D)) v := by
      rcases le_total ((1 + (n + D)) * x / (n + D - x)) (n + D) with h | h
      · rw [max_eq_right h]; exact qb1
      · rw [max_eq_left h]; exact qa1
    have W := worst_of t0 n0.le v0 b0 beta0.le tr1.le F01.le qm c1
    unfold Worst at W
    rw [eFr] at W
    have eb : (c + t) * n - t * (n + D) = c * n - t * D := by ring
    rw [eb] at W
    -- `q16` at `r = 0` and `t'`
    have atq : ∀ kap, 0 ≤ kap → kap ≤ max ((1 + (n + D)) * x / (n + D - x)) (n + D) →
        kap * (1 + n) * D < (1 - t') * (c * n - t' * D) := by
      intro kap kap0 kle
      have h1 : kap * (1 + r1 + n) * F n D r1 < (1 + r1 - t) * (c * n - t * D) := by
        refine lt_of_le_of_lt ?_ W
        have F0 : 0 ≤ F n D r1 := by rw [← eFr]; exact F01.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kle (by linarith)) F0
      have finish : ∀ s, t' ≤ s → s < 1 → kap * (1 + n) * D < (1 - s) * (c * n - s * D) →
          kap * (1 + n) * D < (1 - t') * (c * n - t' * D) := by
        intro s ts s1 hs
        have h0 : 0 ≤ kap * (1 + n) * D := mul_nonneg (mul_nonneg kap0 (by linarith)) D0.le
        have hp : 0 ≤ c * n - s * D := (pos_of_mul_pos_right (h0.trans_lt hs) (by linarith)).le
        refine hs.trans_le (mul_le_mul (by linarith) ?_ hp (by linarith))
        have := mul_le_mul_of_nonneg_right ts D0.le
        linarith
      rcases lt_or_ge (x * n + (1 + x) * t) y with h2 | h2
      · have e : r1 = 0 := by
          rw [hr1]; exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) y0.le)
        rw [e] at h1 tr1
        have eF : F n D 0 = D := by unfold F; ring
        rw [eF, add_zero] at h1
        rw [add_zero] at tr1
        exact finish t t't tr1 h1
      · have e : r1 = (x * n + (1 + x) * t - y) / y := by
          rw [hr1]; exact max_eq_right (div_nonneg (by linarith) y0.le)
        have W2 : y * (1 + r1) = x * n + (1 + x) * t := by rw [e]; field_simp; ring
        obtain ⟨s, hs⟩ : ∃ s, s = (y - x * n) / (1 + x) := ⟨_, rfl⟩
        have W0 : y = x * n + (1 + x) * s := by rw [hs]; field_simp; ring
        have xy' : x * n ≤ y := by
          have := mul_nonneg (show 0 ≤ 1 + x by linarith) t'0.le
          linarith
        have st : s ≤ t := by
          have : (1 + x) * s ≤ (1 + x) * t := by linarith
          exact le_of_mul_le_mul_left this (by linarith)
        have ts : t' ≤ s := by
          have : (1 + x) * t' ≤ (1 + x) * s := by linarith
          exact le_of_mul_le_mul_left this (by linarith)
        have s1 : s < 1 := by
          have h3 : (1 + x) * s < (1 + x) * 1 := by have := mul_pos x0 n0; linarith
          exact lt_of_mul_lt_mul_left h3 (by linarith)
        have q := q_slide n0.le y0 y1 D0.le x0.le r10 kap0 xy' W2 W0 tr1 st h1
        exact finish s ts s1 q
    have q1 := atq _ ka0 (le_max_left _ _)
    have q2 := atq (n + D) beta0.le (le_max_right _ _)
    refine ⟨n0, y0, y1, D0, rows.x0, rows.B0, rows.tau0, rows.H1, rows.six, rows.twelve, rows.sharp, rows.c4, rows.eighteen, ?_, ?_⟩
    · rw [← ex, ← et, e3]
      have h := mul_lt_mul_of_pos_right q1 U0
      have e1 : (1 + (n + D)) * x / (n + D - x) * (1 + n) * D * (n + D - x) = D * ((1 + (n + D)) * x * (1 + n)) := by
        field_simp
      have e2 : (1 - t') * (c * n - t' * D) * (n + D - x) = D * ((1 + g) * ((1 - t') * (c * n - t' * D))) := by
        have : n + D - x = (1 + g) * D := by linarith
        rw [this]; ring
      rw [e1, e2] at h
      exact lt_of_mul_lt_mul_left h D0.le
    · rw [← et, e3]; exact q2
  · right
    rw [not_or, not_le] at c1
    obtain ⟨-, c1⟩ := c1
    have J1 : J n y c x r1 ≤ J n y c x r := by
      have := mul_le_mul_of_nonneg_left r1r y0.le
      unfold J; linarith
    have J01 : 0 ≤ J n y c x r1 := by
      have := mul_nonneg y0.le r10
      have e : J n y c x r1 = J n y c x 0 + y * r1 := by unfold J; ring
      linarith
    have F1 : F n D r1 ≤ F n D r := add_le_add_right (mul_le_mul_of_nonneg_left r1r (by linarith)) D
    have F10 : 0 ≤ F n D r1 := by rw [← eFr]; exact F01.le
    have m := rows_mono n0 y0 D0.le cn.le x0.le r10 r1r yr J01
    have six1 : J n y c x r1 * y * F n D r1 / (x + y) + (1 + (n + D)) * n * (y * r1) ≤ c * n * t - D * t ^ 2 := by
      have h1 : J n y c x r1 * y * F n D r1 ≤ J n y c x r * y * F n D r :=
        mul_le_mul (mul_le_mul_of_nonneg_right J1 y0.le) F1 F10 (mul_nonneg (J01.trans J1) y0.le)
      have h2 := div_le_div_of_nonneg_right h1 (show 0 ≤ x + y by linarith)
      have h3 : (1 + (n + D)) * n * (y * r1) ≤ (1 + (n + D)) * n * (y * r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r1r y0.le) (mul_nonneg (by linarith) n0.le)
      linarith
    refine ⟨et ▸ t't, bt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← ex, ← hr1]; exact yr1
    · rw [← ex, ← hr1]; exact W1
    · dsimp only
      rw [← ex, ← hr1, e3]; exact six1
    · rw [← ex, ← hr1, e3]; exact m.1 h12
    · intro y2
      rw [← ex, ← hr1, e3]; exact m.2 y2 (hS y2)
    · dsimp only
      rw [← ex, ← hr1, e3]
      exact (mul_le_mul_of_nonneg_right J1 (add_nonneg (mul_nonneg x0.le n0.le)
        (mul_nonneg (by linarith) t0.le))).trans h18
    · dsimp only
      rw [← ex, e3]
      intro ht
      obtain ⟨s, hs⟩ : ∃ s, s = (y - x * n) / (1 + x) := ⟨_, rfl⟩
      rw [← hs] at ht ⊢
      have h4 : (1 + x) * s = y - x * n := by rw [hs]; field_simp
      have h2 : y ≤ x * n + (1 + x) * t := by
        have := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1 + x by linarith)
        linarith
      have e : r1 = (x * n + (1 + x) * t - y) / y := by
        rw [hr1]; exact max_eq_right (div_nonneg (by linarith) y0.le)
      have W2 : y * r1 = (1 + x) * (t - s) := by
        have h3 : y * r1 = x * n + (1 + x) * t - y := by rw [e]; field_simp
        linarith
      exact upperT n0.le y0 D0.le x0.le r10 W2 six1
    · dsimp only
      rw [← ex, ← hr1, e3]
      have e1 : D + g * D = n + D - x := by linarith
      have e2 : (c + t) * n - t * (n + D) = c * n - t * D := by ring
      rw [e1, ← eFr]
      rw [e2] at c1
      exact c1

/-- **A solution with `y ≤ 1` gives `Reduced`, or a point on the wall `H1` with a positive coefficient of `v` in (16).** -/
theorem reduced_of_solution_v (S : Shape) (M0 : Solution S) (y1 : S.y ≤ 1) :
    let D := S.beta - S.n; let g := (S.n - S.x) / (S.beta - S.n); let B := S.b - (S.n + S.t)
    ∃ tau, Rows S.n S.y D g B tau ∧ D < 16 / 5 ∧ D ^ 2 < S.n * (1 + S.n) ∧ S.n < 6 ∧
      (Reduced S.n S.y D g B tau ∨ WallPoint S.n S.y D g B tau S.t) := by
  have h := rows_of_atR (atR_of_solution S M0 y1)
  have e : S.b - S.t - S.n = S.b - (S.n + S.t) := by ring
  rw [e] at h
  exact h

/-! ## Instances of the hypotheses -/

/-- The hypotheses of `sixteen_mono`. -/
example : ∃ n beta b t p r s v : ℝ, 0 ≤ beta ∧ 0 ≤ t ∧ 0 ≤ v ∧ v ≤ n ∧ t ≤ p * n ∧ p * beta ≤ 1 ∧ t < 1 + s ∧
    s ≤ r ∧ t * (n + t) * ((1 + r) * beta - (n - v) - p * v * beta)
      ≤ (1 + r - t) * (t + v) * (p * b * (n - v) - ((1 + r) * beta - (n - v)) - p * t * beta) :=
  ⟨1, 11/10, 10, 1/10, 1/2, 1/10, 0, 0, by norm_num⟩

/-- The hypotheses of `xlt_of_q` and of `D_of_pb` (at `r = v = 0`). -/
example : 0 < Q 1 (11/10) (13/10) (1/10) 0 ((1 + 11/10) * (1/10) / (11/10 - 1/10)) 0 ∧ 0 < Q 1 (11/10) (13/10) (1/10) 0 (11/10) 0 := by
  norm_num [Q]

/-- The hypotheses of `upperT`. -/
example : (1/2) * 0 = (1 + 1/10) * ((1/10 : ℝ) - 1/10) ∧
    J 1 (21/100) (13/10) (1/10) 0 * (21/100) * F 1 (1/10) 0 / (1/10 + 21/100) + (1 + (1 + 1/10)) * 1 * ((21/100) * 0)
      ≤ (13/10) * 1 * (1/10) - (1/10) * (1/10) ^ 2 ∧ (21/100 : ℝ) * 0 ≤ 1/10 := by
  norm_num [J, F]

end MinimalityExtra.PentagonalBipyramid.SmallY

end
