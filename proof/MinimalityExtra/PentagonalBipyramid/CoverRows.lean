module

public import MinimalityExtra.PentagonalBipyramid.LargeYCore

/-!
# The main case for `y > 1`: the rows for a cover by boxes

* `J_main_of_claim_solution`: the main case follows from a claim about a shape, a solution of its rows and the row of the wall.
* `Raw`: what such a solution gives, in the letters of the shape. `raw_of_solution`.
* `Rows`: the same inequalities divided by `D = beta - n` and by `b`; `RowsG` has the letter `g = (n - x) / D`, `RowsX` the letter `x`.
  In both, `p / D` is replaced by an upper bound `P`.
-/

@[expose] public section

open Finset Filter

namespace MinimalityExtra.PentagonalBipyramid.OpenShape

open MinimalityExtra MinimalityExtra.PentagonalBipyramid MinimalityExtra.PentagonalBipyramid.FiveRows
open MinimalityExtra.FiveWrongOrders (Loc)

/-- **The main case follows from the claim about the solution itself.** -/
theorem J_main_of_claim_solution (claim : ∀ (S : Shape) (M : Solution S), 1 < S.y → WallRow S M.q M.l M.sig M.v → False) :
    JLeafAT fun ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ =>
    ((1 - b) * k + m * (1 - J - c) < 0 ∧ 1 - c - k + J * (m - b) < 0 ∧ b * s0 ≤ H + m ∧ b * (J + c + k - 1) < c * (a - 1 + b - m)) ∧ 0 < b * (1 - i) - d * (a - 1) ∧ J * m < k ∧ (1 - i) * (1 - c - k) < J * (f - d) ∧ 1 ≤ J + c ∧ 1 ≤ b ∧ J * d < c * (1 - i) ∧ 1 < c + k ∧
      (b - m - (1 - c - k) / J) * ((1 - J) * b / c) * ((a - 1) * ((k + c * s1) / (1 - J)) - (m - b * s1)) ≤
        max 1 ((1 - J) * b / c) * (a * (m - b * s1) * (a - 1 - (m - b * s1) - ((k + c * s1) / (1 - J) - 1))) := by
  intro w U V N R L ⟨np, h1, h2, h3, h4, h5, P⟩
  by_cases hN : Loc w
  · exact Loc.rup hN
  obtain ⟨A, K, km, fd, Jc, b1, cj, ck, poly⟩ := P
  have w0 := A.2.2.1
  obtain ⟨S, M, hr, -⟩ := shape_of_open_side_row R L hN A K km fd Jc b1 cj ck w0 (r_lt L b1 A.2.1 A.2.2.2 poly)
  rcases le_or_gt S.y 1 with y1 | y1
  · exact (SmallY.no_solution_le_one S M y1).elim
  · exact (claim S M y1 (hr (wallOrder_of_solution S M y1.le (LargeY.reduced2_of_solution S M y1).n_lt.le))).elim

/-- The twelfth inequality with `q` kept. It needs `1 ≤ y`. -/
theorem twelve_q {n y beta b x r q sig v l t a m d e J F B R c D A L W : ℝ} (ha : a = 1 + beta) (hm : m = n + t) (hB : B = b - m)
    (hc : c = b - t) (hd : d = n - v) (hD : D = beta - n) (hW : W = d * (1 - l)) (hJ : J = (1 + x) * B + (n - x + y * r)) (hR : R = 1 + r)
    (hA : A = y * F + v * (beta + y) + (y * (d + R) + v) * l) (hL : L = min (beta + y) (y * (1 + R / n)))
    (n0 : 0 < n) (x0 : 0 ≤ x) (y1 : 1 ≤ y) (beta0 : 0 ≤ beta) (r0 : 0 ≤ r) (B0 : 0 ≤ B) (J0 : 0 ≤ J)
    (sig0 : 0 ≤ sig) (v0 : 0 ≤ v) (vn : v < n) (l0 : 0 ≤ l)
    (r2 : J * A ≤ x * a * d * (e - (q + beta * sig) + y * (q - sig))) (r3 : W * J ≤ B * x * a * (1 + (q - sig))) :
    c * (n - x) ≤ B * x * D - n * y * r + x * a * B * q + (x * a * d * (e + (y - 1) * q) - J * y * F) / L := by
  have d0 : 0 < d := by linarith
  have a0 : 0 ≤ a := by linarith
  have y0 : 0 < y := by linarith
  have R0 : 0 ≤ R := by linarith
  have L0 : 0 < L := by
    rw [hL]; refine lt_min (by linarith) (mul_pos y0 ?_)
    have := div_nonneg R0 n0.le
    linarith
  obtain ⟨w, hw⟩ : ∃ w, w = n - W := ⟨_, rfl⟩
  have h13 : c * (n - x) ≤ B * x * (D + a * (q - sig)) - n * y * r + J * w := by
    have key : B * x * (D + a * (q - sig)) - n * y * r + J * w - c * (n - x) = B * x * a * (1 + (q - sig)) - W * J := by
      subst hw hJ hD ha hc hB hm; ring
    linarith
  have hAw : y * F + L * w ≤ A := by
    have h1 : L * v ≤ (beta + y) * v := mul_le_mul_of_nonneg_right (hL ▸ min_le_left _ _) v0
    have h2 : L * d ≤ y * (d + R) + v := by
      have h3 : L * d ≤ y * (1 + R / n) * d := mul_le_mul_of_nonneg_right (hL ▸ min_le_right _ _) d0.le
      have h4 : R / n * d ≤ R := by
        rw [div_mul_eq_mul_div, div_le_iff₀ n0]; exact mul_le_mul_of_nonneg_left (by linarith) R0
      have h5 := mul_le_mul_of_nonneg_left h4 y0.le
      linarith
    have h6 := mul_le_mul_of_nonneg_right h2 l0
    have e : L * w = L * v + L * d * l := by subst hw hW hd; ring
    subst hA; linarith
  have h16 : B * x * a * (q - sig) + J * w ≤ x * a * B * q + (x * a * d * (e + (y - 1) * q) - J * y * F) / L := by
    rw [← sub_le_iff_le_add', le_div_iff₀ L0]
    have h1 := (mul_le_mul_of_nonneg_left hAw J0).trans r2
    have h2 : 0 ≤ x * a * (d * (beta + y) * sig + B * L * sig) :=
      mul_nonneg (mul_nonneg x0 a0) (add_nonneg (mul_nonneg (mul_nonneg d0.le (by linarith)) sig0) (mul_nonneg (mul_nonneg B0 L0.le) sig0))
    linarith
  linarith

/-- The hypotheses of `twelve_q` hold together. -/
example := twelve_q (n := 1) (y := 1) (beta := 2) (b := 2) (x := 0) (r := 0) (q := 0) (sig := 0) (v := 0) (l := 1) (t := 0) (e := 0) (F := -3)
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- What a solution with `1 < y` and the row of the wall gives. `a = 1 + beta`, `T = 1 + x`, `m = n + t`, `B = b - m`, `d = n - v`, `R = 1 + r`,
`J = T B + n - x + y r`, `F = beta - n + beta r`, `e = beta - n - y r`. -/
structure Raw (n y beta b x t p r v l q sig : ℝ) : Prop where
  n0 : 1 / 2 < n
  n7 : n < 7
  y1 : 1 < y
  D0 : 0 < beta - n
  D_lt : beta - n < n ^ 2 + n
  b1 : 1 < b
  b_lt : (1 + beta) * b < beta * (1 + n + (1 + beta) * n)
  x0 : 0 < x
  x_lt : x < beta
  x_ge : n ≤ x * (1 + n + (1 + beta) * n)
  gap : n - x ≤ x * (2 + beta) * (beta - n)
  t0 : 0 < t
  t1 : t < 1
  p0 : 0 < p
  r0 : 0 < r
  v0 : 0 ≤ v
  vn : v < n
  l0 : 0 ≤ l
  l1 : l < 1
  q0 : 0 ≤ q
  sig0 : 0 ≤ sig
  e0 : 0 < beta - n - y * r
  Tq : (1 + x) * q ≤ beta - n - y * r
  B0 : 0 < b - (n + t)
  J0 : 0 < (1 + x) * (b - (n + t)) + (n - x + y * r)
  H1 : x * (n + t) + t < y * (1 + r)
  H2 : t ≤ p * n
  pbeta : p * beta < 1
  xpy : p * y < x
  U22 : (1 + beta) * p * x < beta - x
  ten : beta * v ≤ b * t
  hsig : (1 + beta) * sig ≤ 1 + beta - (n + y * (1 + r))
  row14 : (1 + beta) * q + (n + y * (1 + r)) * l
    ≤ (1 + beta - (n + y * (1 + r)) - (1 + beta) * sig) * (beta - n + v + (n - v) * l + n * q)
  r2 : ((1 + x) * (b - (n + t)) + (n - x + y * r)) * (y * (beta - n + beta * r) + v * (beta + y) + (y * ((n - v) + (1 + r)) + v) * l)
    ≤ x * (1 + beta) * (n - v) * ((beta - n - y * r) - (q + beta * sig) + y * (q - sig))
  r3 : (n - v) * (1 - l) * ((1 + x) * (b - (n + t)) + (n - x + y * r)) ≤ (b - (n + t)) * x * (1 + beta) * (1 + (q - sig))
  S4 : (1 + beta) * (n - v) * (beta - (n + t)) + (t + v) * ((n + t) * (beta + l) - (b - 1) * (1 - l) * (n - v))
    ≤ (1 + beta) * (n - v) * (q + beta * sig)
  S6 : t * (n + t) * ((1 + r - p * v) * (beta + l) - (1 - l) * (n - v))
    ≤ (1 + r - t) * (t + v) * ((1 + p * b) * ((1 - l) * (n - v)) - (1 + r + p * t) * (beta + l))
  E16 : (beta - n + beta * r) + v + ((1 + r) + (n - v)) * l ≤ p * (b * ((n - v) * (1 - l)) - t * (beta + l))
  core : ((1 + x) * (b - (n + t)) + (n - x + y * r)) * (y * (beta - n + beta * r)) ≤ x * (1 + beta) * n * (beta - n - y * r + (y - 1) * q)
  Fpbn : beta - n + beta * r < p * b * n
  apn : beta - n + beta * r < (1 + beta) * p * n
  xR : x * (1 + r) < n
  t_ge : y * (x * (b - 1) + (b - y)) * (beta - n) ≤ t * (b * x * (n + y))
  J49 : (1 + x) * (b - (n + t)) + (n - x + y * r) ≤ x * (1 + beta) * n

/-- The sixteenth inequality has a nonnegative left side. -/
theorem sixteen_pos {n beta b t p r v l : ℝ} (n0 : 0 < n) (t0 : 0 < t) (t1 : t < 1) (p0 : 0 < p) (r0 : 0 ≤ r) (v0 : 0 ≤ v) (vn : v < n) (l0 : 0 ≤ l)
    (nb : n < beta) (pbeta : p * beta < 1)
    (S6 : t * (n + t) * ((1 + r - p * v) * (beta + l) - (1 - l) * (n - v))
      ≤ (1 + r - t) * (t + v) * ((1 + p * b) * ((1 - l) * (n - v)) - (1 + r + p * t) * (beta + l))) :
    (beta - n + beta * r) + v + ((1 + r) + (n - v)) * l ≤ p * (b * ((n - v) * (1 - l)) - t * (beta + l)) := by
  have g1 : 0 < (1 + r - p * v) * (beta + l) - (1 - l) * (n - v) := by
    have h1 := mul_nonneg (sub_pos.2 pbeta).le v0
    have h2 : p * v ≤ p * beta := mul_le_mul_of_nonneg_left (by linarith) p0.le
    have h3 := mul_nonneg (show 0 ≤ 1 + r - p * v by linarith) l0
    have h4 := mul_nonneg (sub_pos.2 vn).le l0
    have h5 := mul_nonneg r0 (show 0 ≤ beta by linarith)
    linarith
  have g2 := pos_of_mul_pos_right ((mul_pos (mul_pos t0 (add_pos n0 t0)) g1).trans_le S6) (mul_nonneg (by linarith) (by linarith))
  linarith

/-- The hypotheses of `sixteen_pos` hold together. -/
example := sixteen_pos (n := 1) (beta := 2) (b := 1000) (t := 1 / 10) (p := 1 / 4) (r := 0) (v := 0) (l := 0) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **A solution gives `Raw`.** -/
theorem raw_of_solution (S : Shape) (M : Solution S) (y1 : 1 < S.y) (hr : WallRow S M.q M.l M.sig M.v) :
    Raw S.n S.y S.beta S.b S.x S.t S.p S.r M.v M.l M.q M.sig := by
  have red := LargeY.reduced2_of_solution S M y1
  have La := LargeY.large_of_solution S M y1
  have f := facts S M y1.le red.n_lt.le
  have F5 := fiveRows S M
  have J0 := F5.J0
  have D0 := La.D0
  have e1 : S.n + (S.beta - S.n) = S.beta := by ring
  have e2 : S.n - (S.n - S.x) / (S.beta - S.n) * (S.beta - S.n) = S.x := by rw [div_mul_cancel₀ _ D0.ne']; ring
  have e3 : ∀ X : ℝ, (S.beta - S.n) * (X / (S.beta - S.n)) = X := fun X => mul_div_cancel₀ X D0.ne'
  have b0 : 0 < S.b := by linarith [La.b1]
  have t1 := t_lt S
  obtain ⟨-, r2, -⟩ := solved J0 M.S1 M.S2 M.S4
  obtain ⟨hs, h14⟩ : (1 + S.beta) * M.sig ≤ 1 + S.beta - (S.n + S.y * (1 + S.r)) ∧ _ := by
    obtain ⟨L, L0, h7, row⟩ := hr
    exact BranchRows.wall_sharp S.beta0 S.n0 (add_pos S.n0 (mul_pos S.y0 (by linarith [S.r0]))) M.q0 M.l0 M.l1 M.sig0 M.v0 M.vn (kpos S M) L0 h7 row
  exact {
    n0 := red.n_gt
    n7 := red.n_lt
    y1 := y1
    D0 := D0
    D_lt := red.D_lt
    b1 := La.b1
    b_lt := by have := red.b_lt; rwa [e1] at this
    x0 := S.x0
    x_lt := La.xbeta
    x_ge := (by linarith [F5.B0] : S.n ≤ S.b - S.t).trans (LargeY.x_ge La)
    gap := by have := (LargeY.g_range La).2.1; rwa [div_le_iff₀ D0] at this
    t0 := S.t0
    t1 := t1
    p0 := S.p0
    r0 := S.r0
    v0 := M.v0
    vn := M.vn
    l0 := M.l0
    l1 := M.l1
    q0 := M.q0
    sig0 := M.sig0
    e0 := S.e0
    Tq := q_le S M
    B0 := F5.B0
    J0 := J0
    H1 := S.H1
    H2 := S.H2
    pbeta := S.pbeta
    xpy := F5.xpy
    U22 := F5.U22
    ten := F5.ten
    hsig := hs
    row14 := h14
    r2 := r2
    r3 := by
      have h := M.S3
      rw [div_mul_eq_mul_div, le_div_iff₀ J0] at h
      linarith
    S4 := M.S4
    S6 := M.S6
    E16 := sixteen_pos S.n0 S.t0 t1 S.p0 S.r0.le M.v0 M.vn M.l0 (by linarith) S.pbeta M.S6
    core := row_core S M y1.le
    Fpbn := F5.Fpbn
    apn := f.apn
    xR := f.xR
    t_ge := by
      have h := red.tau_ge
      rw [e2] at h
      unfold LargeY.Cc at h
      rwa [div_le_div_iff₀ (mul_pos (mul_pos b0 S.x0) (add_pos S.n0 S.y0)) D0] at h
    J49 := by
      have h := red.J49
      rw [e2, e1, e3, e3] at h
      exact h }

/-- **The rows, divided by `D` and `b`.** Letters: `y = 1 + w D`, `z = 1 / b`, `beta = n + D`, `t = tau D`, `r = rho D`, `v = nu D`, `l = lam D`, `q = Q D`,
`sig = S D`. `u` stands for `n - x`, `g` for `(n - x) / D`, `P` for an upper bound of `p / D`. -/
structure Rows (n w z D x u g P tau rho nu lam Q S : ℝ) : Prop where
  h0 : let y := 1 + w * D
    0 ≤ 1 - w - y * rho
  row14 : let y := 1 + w * D; let a := 1 + (n + D); let d := n - nu * D; let N := n + y * (1 + rho * D); let h1 := 1 - w - y * rho
    0 ≤ D * (h1 - a * S) * (1 + nu + d * lam + n * Q) - a * Q - N * lam
  hsig : let y := 1 + w * D; let a := 1 + (n + D); let h1 := 1 - w - y * rho
    0 ≤ h1 - a * S
  S2 : let y := 1 + w * D; let be := n + D; let a := 1 + be; let d := n - nu * D; let R := 1 + rho * D; let f := 1 + be * rho
    let E2 := 1 - y * rho + w * D * Q; let Jz := (1 + x) * (1 - (n + tau * D) * z) + (u + y * (rho * D)) * z
    let Ap := y * f + nu * (be + y) + (y * (d + R) + nu * D) * lam
    0 ≤ x * a * d * (E2 - (be + y) * S) * z - Jz * Ap
  S3 : let y := 1 + w * D; let a := 1 + (n + D); let d := n - nu * D; let Bz := 1 - (n + tau * D) * z
    let Jz := (1 + x) * Bz + (u + y * (rho * D)) * z
    0 ≤ Bz * (x * a * (Q - S) - (g - x - nu * (1 + x))) + d * (lam * Jz - (g + y * rho) * z)
  S4 : let be := n + D; let a := 1 + be; let d := n - nu * D; let h := be + lam * D; let m := n + tau * D; let W := d * (1 - lam * D)
    0 ≤ (a * d * (Q + be * S - 1 + tau) - (tau + nu) * m * h) * z + (tau + nu) * (1 - z) * W
  S6 : let be := n + D; let t := tau * D; let v := nu * D; let d := n - v; let R := 1 + rho * D; let h := be + lam * D; let W := d * (1 - lam * D)
    let eb := 1 + be * rho + nu + (R + d) * lam
    0 ≤ (R - t) * (tau + nu) * (P * (W - t * h * z) - eb * z) - tau * (n + t) * (eb - P * v * h) * z
  row12 : let y := 1 + w * D; let be := n + D; let a := 1 + be; let d := n - nu * D; let R := 1 + rho * D; let f := 1 + be * rho
    let E2 := 1 - y * rho + w * D * Q; let Bz := 1 - (n + tau * D) * z; let Jz := (1 + x) * Bz + (u + y * (rho * D)) * z
    0 ≤ Bz * x - (1 - tau * D * z) * g - n * y * rho * z + x * a * Bz * Q + (x * a * d * E2 * z - Jz * y * f) / min (be + y) (y * (1 + R / n))
  H1 : let y := 1 + w * D
    0 ≤ y * (1 + rho * D) - x * (n + tau * D) - tau * D
  H2 : 0 ≤ n * P - tau
  ten : 0 ≤ tau - (n + D) * nu * z
  vn : 0 ≤ n - nu * D
  B0 : 0 ≤ 1 - (n + tau * D) * z
  x0 : 0 ≤ x
  t_ge : let y := 1 + w * D
    0 ≤ tau * (x * (n + y)) - y * (1 + x - (x + y) * z)
  J49 : let y := 1 + w * D; let a := 1 + (n + D); let Jz := (1 + x) * (1 - (n + tau * D) * z) + (u + y * (rho * D)) * z
    0 ≤ x * a * n * z - Jz
  b_lt : let be := n + D; let a := 1 + be
    0 ≤ (n * be * a + be * (1 + n)) * z - a
  core : let y := 1 + w * D; let be := n + D; let a := 1 + be; let f := 1 + be * rho; let E2 := 1 - y * rho + w * D * Q
    0 ≤ x * a * n * E2 * z - y * (1 + x - (x + y) * z) * f
  Fpbn : let be := n + D; let a := 1 + be; let f := 1 + be * rho
    0 ≤ (1 + g) * n - a * x * f * z
  E16 : let be := n + D; let t := tau * D; let d := n - nu * D; let R := 1 + rho * D; let h := be + lam * D; let W := d * (1 - lam * D)
    let eb := 1 + be * rho + nu + (R + d) * lam
    0 ≤ P * (W - t * h * z) - eb * z
  l1 : 0 ≤ 1 - lam * D
  apn : let be := n + D
    0 ≤ (1 + be) * n * P - (1 + be * rho)

/-- **The rows with the letter `g`.** The bound for `p / D` is `(1 + g) / (a x)`. -/
structure RowsG (n w z D g tau rho nu lam Q S : ℝ) : Prop extends
    Rows n w z D (n - g * D) (g * D) g ((1 + g) / ((1 + (n + D)) * (n - g * D))) tau rho nu lam Q S where
  xR : 0 ≤ g - (n - g * D) * rho

/-- **The rows with the letter `x`.** The bound for `p / D` is the least of three. -/
structure RowsX (n w z D x tau rho nu lam Q S : ℝ) : Prop extends
    Rows n w z D x (n - x) ((n - x) / D)
      (min (min ((n + D - x) / (D * (x * (1 + (n + D))))) (1 / (D * (n + D)))) (x / (D * (1 + w * D)))) tau rho nu lam Q S where
  xR : 0 ≤ n - x * (1 + rho * D)

section scaled

variable {n w z D x u g P tau rho nu lam Q S pr b : ℝ}

/-- `Raw` in the letters of `Rows`. -/
abbrev Raw' (n w D x tau rho nu lam Q S pr b : ℝ) : Prop :=
  Raw n (1 + w * D) (n + D) b x (tau * D) (pr * D) (rho * D) (nu * D) (lam * D) (Q * D) (S * D)

theorem c14 (D0 : 0 < D) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    let y := 1 + w * D; let a := 1 + (n + D); let d := n - nu * D; let N := n + y * (1 + rho * D); let h1 := 1 - w - y * rho
    0 ≤ D * (h1 - a * S) * (1 + nu + d * lam + n * Q) - a * Q - N * lam := by
  refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
  linear_combination h.row14

theorem c2 (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (hu : u = n - x) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    let y := 1 + w * D; let be := n + D; let a := 1 + be; let d := n - nu * D; let R := 1 + rho * D; let f := 1 + be * rho
    let E2 := 1 - y * rho + w * D * Q; let Jz := (1 + x) * (1 - (n + tau * D) * z) + (u + y * (rho * D)) * z
    let Ap := y * f + nu * (be + y) + (y * (d + R) + nu * D) * lam
    0 ≤ x * a * d * (E2 - (be + y) * S) * z - Jz * Ap := by
  subst hu
  refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
  linear_combination mul_le_mul_of_nonneg_right h.r2 z0.le - (1 + x) * ((1 + w * D) * (n + D - n + (n + D) * (rho * D)) + nu * D * (n + D + (1 + w * D))
    + ((1 + w * D) * ((n - nu * D) + (1 + rho * D)) + nu * D) * (lam * D)) * hz

theorem c3 (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (hu : u = n - x) (hg : g * D = n - x) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    let y := 1 + w * D; let a := 1 + (n + D); let d := n - nu * D; let Bz := 1 - (n + tau * D) * z
    let Jz := (1 + x) * Bz + (u + y * (rho * D)) * z
    0 ≤ Bz * (x * a * (Q - S) - (g - x - nu * (1 + x))) + d * (lam * Jz - (g + y * rho) * z) := by
  subst hu
  refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
  linear_combination mul_le_mul_of_nonneg_right h.r3 z0.le + (x * (1 + (n + D)) * (1 + (Q * D - S * D)) - (n - nu * D) * (1 - lam * D) * (1 + x)) * hz
    + (1 - (n + tau * D) * z + (n - nu * D) * z) * hg

theorem c4 (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    let be := n + D; let a := 1 + be; let d := n - nu * D; let h := be + lam * D; let m := n + tau * D; let W := d * (1 - lam * D)
    0 ≤ (a * d * (Q + be * S - 1 + tau) - (tau + nu) * m * h) * z + (tau + nu) * (1 - z) * W := by
  refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
  linear_combination mul_le_mul_of_nonneg_right h.S4 z0.le + (tau * D + nu * D) * (1 - lam * D) * (n - nu * D) * hz

/-- The sixteenth inequality with the true `p`. -/
theorem c16 (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    0 ≤ pr * ((n - nu * D) * (1 - lam * D) - tau * D * (n + D + lam * D) * z) - (1 + (n + D) * rho + nu + (1 + rho * D + (n - nu * D)) * lam) * z := by
  refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
  linear_combination mul_le_mul_of_nonneg_right h.E16 z0.le + pr * D * ((n - nu * D) * (1 - lam * D)) * hz

theorem pos' (D0 : 0 < D) {X : ℝ} (h : 0 < X * D) : 0 < X := pos_of_mul_pos_left h D0.le
theorem nonneg' (D0 : 0 < D) {X : ℝ} (h : 0 ≤ X * D) : 0 ≤ X := nonneg_of_mul_nonneg_left h D0

/-- So the factor of `p` is not negative. -/
theorem c16pos (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    0 ≤ (n - nu * D) * (1 - lam * D) - tau * D * (n + D + lam * D) * z := by
  have h1 := c16 D0 z0 hz h
  have rho0 := pos' D0 h.r0
  have nu0 := nonneg' D0 h.v0
  have lam0 := nonneg' D0 h.l0
  have n0 := h.n0
  have g1 := mul_pos (show 0 < n + D by linarith) rho0
  have g2 := mul_nonneg (show 0 ≤ 1 + rho * D + (n - nu * D) by linarith [h.r0, h.vn]) lam0
  have g3 := mul_pos (show 0 < 1 + (n + D) * rho + nu + (1 + rho * D + (n - nu * D)) * lam by linarith) z0
  exact (pos_of_mul_pos_right (by linarith : 0 < pr * _) (pos' D0 h.p0).le).le

theorem c16P (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (hP : pr ≤ P) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    let be := n + D; let t := tau * D; let d := n - nu * D; let R := 1 + rho * D; let h := be + lam * D; let W := d * (1 - lam * D)
    let eb := 1 + be * rho + nu + (R + d) * lam
    0 ≤ P * (W - t * h * z) - eb * z := by
  have := mul_le_mul_of_nonneg_right hP (c16pos D0 z0 hz h)
  have := c16 D0 z0 hz h
  dsimp only
  linarith

theorem c6 (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    0 ≤ (1 + rho * D - tau * D) * (tau + nu) * (pr * ((n - nu * D) * (1 - lam * D) - tau * D * (n + D + lam * D) * z)
        - (1 + (n + D) * rho + nu + (1 + rho * D + (n - nu * D)) * lam) * z)
      - tau * (n + tau * D) * (1 + (n + D) * rho + nu + (1 + rho * D + (n - nu * D)) * lam - pr * (nu * D) * (n + D + lam * D)) * z := by
  refine nonneg_of_mul_nonneg_left (b := D ^ 2) ?_ (pow_pos D0 2)
  linear_combination mul_le_mul_of_nonneg_right h.S6 z0.le
    + (1 + rho * D - tau * D) * (tau * D + nu * D) * (pr * D) * ((1 - lam * D) * (n - nu * D)) * hz

theorem c6P (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (hP : pr ≤ P) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    let be := n + D; let t := tau * D; let v := nu * D; let d := n - v; let R := 1 + rho * D; let h := be + lam * D; let W := d * (1 - lam * D)
    let eb := 1 + be * rho + nu + (R + d) * lam
    0 ≤ (R - t) * (tau + nu) * (P * (W - t * h * z) - eb * z) - tau * (n + t) * (eb - P * v * h) * z := by
  have tau0 := pos' D0 h.t0
  have nu0 := nonneg' D0 h.v0
  have n0 := h.n0
  have P0 := sub_nonneg.2 hP
  have g1 := mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ 1 + rho * D - tau * D by linarith [h.r0, h.t1]) (add_nonneg tau0.le nu0)) P0) (c16pos D0 z0 hz h)
  have g2 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg tau0.le (show 0 ≤ n + tau * D by linarith [h.t0])) P0) h.v0)
    (show 0 ≤ n + D + lam * D by linarith [h.l0])) z0.le
  linear_combination c6 D0 z0 hz h + g1 + g2

theorem c12 (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (hu : u = n - x) (hg : g * D = n - x) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    let y := 1 + w * D; let be := n + D; let a := 1 + be; let d := n - nu * D; let R := 1 + rho * D; let f := 1 + be * rho
    let E2 := 1 - y * rho + w * D * Q; let Bz := 1 - (n + tau * D) * z; let Jz := (1 + x) * Bz + (u + y * (rho * D)) * z
    0 ≤ Bz * x - (1 - tau * D * z) * g - n * y * rho * z + x * a * Bz * Q + (x * a * d * E2 * z - Jz * y * f) / min (be + y) (y * (1 + R / n)) := by
  subst hu
  have n0 := h.n0
  have k := twelve_q (e := n + D - n - (1 + w * D) * (rho * D)) (F := n + D - n + (n + D) * (rho * D)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by linarith) h.x0.le h.y1.le (by linarith) h.r0.le h.B0.le h.J0.le h.sig0 h.v0 h.vn h.l0 h.r2 h.r3
  dsimp only
  generalize min (n + D + (1 + w * D)) ((1 + w * D) * (1 + (1 + rho * D) / n)) = L at k ⊢
  refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
  linear_combination mul_le_mul_of_nonneg_right k z0.le + (x * D + x * (1 + (n + D)) * (Q * D)
    - (1 + x) * (1 + w * D) * (D + (n + D) * (rho * D)) / L - (n - x)) * hz + (1 - tau * D * z) * hg

theorem c49 (z0 : 0 < z) (hz : b * z = 1) (hu : u = n - x) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    let y := 1 + w * D; let a := 1 + (n + D); let Jz := (1 + x) * (1 - (n + tau * D) * z) + (u + y * (rho * D)) * z
    0 ≤ x * a * n * z - Jz := by
  subst hu
  linear_combination mul_le_mul_of_nonneg_right h.J49 z0.le - (1 + x) * hz

theorem cb (z0 : 0 < z) (hz : b * z = 1) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    let be := n + D; let a := 1 + be
    0 ≤ (n * be * a + be * (1 + n)) * z - a := by
  linear_combination mul_le_mul_of_nonneg_right h.b_lt.le z0.le - (1 + (n + D)) * hz

theorem ct (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    let y := 1 + w * D
    0 ≤ tau * (x * (n + y)) - y * (1 + x - (x + y) * z) := by
  refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
  linear_combination mul_le_mul_of_nonneg_right h.t_ge z0.le + (tau * D * (x * (n + (1 + w * D))) - (1 + w * D) * (x + 1) * D) * hz

theorem c2C (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    let y := 1 + w * D; let be := n + D; let a := 1 + be; let f := 1 + be * rho; let E2 := 1 - y * rho + w * D * Q
    0 ≤ x * a * n * E2 * z - y * (1 + x - (x + y) * z) * f := by
  have n0 := h.n0
  have g1 := mul_nonneg (mul_nonneg (sub_pos.2 h.H1).le (mul_nonneg (show 0 ≤ 1 + w * D by linarith [h.y1])
    (add_nonneg D0.le (mul_nonneg (show 0 ≤ n + D by linarith) h.r0.le)))) z0.le
  refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
  linear_combination mul_le_mul_of_nonneg_right h.core z0.le + g1 - (1 + x) * ((1 + w * D) * (D + (n + D) * (rho * D))) * hz

theorem cF (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (hg : g * D = n - x) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    let be := n + D; let a := 1 + be; let f := 1 + be * rho
    0 ≤ (1 + g) * n - a * x * f * z := by
  have n0 := h.n0
  have ax := mul_pos (show 0 < 1 + (n + D) by linarith) h.x0
  have g1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.Fpbn.le z0.le) ax.le
  have g2 := mul_le_mul_of_nonneg_right h.U22.le (show 0 ≤ n by linarith)
  refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
  linear_combination g1 + g2 + (1 + (n + D)) * x * (pr * D) * n * hz - n * hg

/-- **`Raw` gives `Rows`**, for each upper bound `P` of `p / D`. -/
theorem rows_of_raw (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (hu : u = n - x) (hg : g * D = n - x) (hP : pr ≤ P)
    (h : Raw' n w D x tau rho nu lam Q S pr b) : Rows n w z D x u g P tau rho nu lam Q S := by
  have n0 := h.n0
  exact {
    h0 := by
      refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
      have := mul_nonneg (show 0 ≤ 1 + (n + D) by linarith) h.sig0
      linarith [h.hsig]
    row14 := c14 D0 h
    hsig := by
      refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
      linarith [h.hsig]
    S2 := c2 D0 z0 hz hu h
    S3 := c3 D0 z0 hz hu hg h
    S4 := c4 D0 z0 hz h
    S6 := c6P D0 z0 hz hP h
    row12 := c12 D0 z0 hz hu hg h
    H1 := by dsimp only; linarith [h.H1]
    H2 := by
      have g1 := mul_le_mul_of_nonneg_left hP (show 0 ≤ n by linarith)
      have g2 : 0 ≤ n * pr - tau := by
        refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
        linarith [h.H2]
      linarith
    ten := by
      refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
      linear_combination mul_le_mul_of_nonneg_right h.ten z0.le + tau * D * hz
    vn := by linarith [h.vn]
    B0 := by linear_combination mul_le_mul_of_nonneg_right h.B0.le z0.le + hz
    x0 := h.x0.le
    t_ge := ct D0 z0 hz h
    J49 := c49 z0 hz hu h
    b_lt := cb z0 hz h
    core := c2C D0 z0 hz h
    Fpbn := cF D0 z0 hz hg h
    E16 := c16P D0 z0 hz hP h
    l1 := by linarith [h.l1]
    apn := by
      have g1 := mul_le_mul_of_nonneg_left hP (mul_pos (show 0 < 1 + (n + D) by linarith) (show 0 < n by linarith)).le
      have g2 : 0 ≤ (1 + (n + D)) * n * pr - (1 + (n + D) * rho) := by
        refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
        linarith [h.apn]
      dsimp only; linarith }

/-- The first bound for `p / D`. -/
theorem pr_le (D0 : 0 < D) (hg : g * D = n - x) (h : Raw' n w D x tau rho nu lam Q S pr b) : pr ≤ (1 + g) / ((1 + (n + D)) * x) := by
  rw [le_div_iff₀ (mul_pos (by linarith [h.n0]) h.x0)]
  refine le_of_mul_le_mul_right ?_ D0
  linarith [h.U22]

theorem rowsG_of_raw (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (h : Raw' n w D (n - g * D) tau rho nu lam Q S pr b) :
    RowsG n w z D g tau rho nu lam Q S :=
  { rows_of_raw D0 z0 hz (by ring) (by ring) (pr_le D0 (by ring) h) h with
    xR := by
      refine nonneg_of_mul_nonneg_left (b := D) ?_ D0
      linarith [h.xR] }

theorem rowsX_of_raw (D0 : 0 < D) (z0 : 0 < z) (hz : b * z = 1) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    RowsX n w z D x tau rho nu lam Q S := by
  have n0 := h.n0
  have a0 : 0 < 1 + (n + D) := by linarith
  refine { rows_of_raw D0 z0 hz rfl (div_mul_cancel₀ _ D0.ne') (le_min (le_min ?_ ?_) ?_) h with xR := by linarith [h.xR] }
  · rw [le_div_iff₀ (mul_pos D0 (mul_pos h.x0 a0))]; linarith [h.U22]
  · rw [le_div_iff₀ (mul_pos D0 (by linarith))]; linarith [h.pbeta]
  · rw [le_div_iff₀ (mul_pos D0 (by linarith [h.y1]))]; linarith [h.xpy]

end scaled

/-- `Raw` of a solution in the new letters. -/
theorem raw'_of_solution (S : Shape) (M : Solution S) (y1 : 1 < S.y) (hr : WallRow S M.q M.l M.sig M.v) :
    let D := S.beta - S.n
    0 < D ∧ Raw' S.n ((S.y - 1) / D) D S.x (S.t / D) (S.r / D) (M.v / D) (M.l / D) (M.q / D) (M.sig / D) (S.p / D) S.b := by
  have h := raw_of_solution S M y1 hr
  have D0 := h.D0
  have c : ∀ X : ℝ, X / (S.beta - S.n) * (S.beta - S.n) = X := fun X => div_mul_cancel₀ X D0.ne'
  refine ⟨D0, ?_⟩
  unfold Raw'
  simp only [c, add_sub_cancel]
  exact h

end MinimalityExtra.PentagonalBipyramid.OpenShape
