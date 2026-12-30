module

public import MinimalityExtra.PentagonalBipyramid.FiveRows

/-!
# The case `y > 1`: bounds for all the letters

Pure real algebra on the inequalities of `FiveRows`. A solution with `y > 1` has `1/2 < n < 7`, and then every other letter of the shape
is bounded. At the end the inequalities are restated in `n y b D g tau nu rho`, where `D = beta - n`, `g = (n - x) / D`,
`tau = t / D`, `nu = v / D`, `rho = r / D`, with `p` and `l` removed (`Reduced2`); no expression there divides by `D`.

Abbreviations: `a = 1 + beta`, `R = 1 + r`, `N = n + y R`, `F = beta - n + beta r`, `H = y R - x (n + t) - t`, `C = x (b - 1) + (b - y)`,
`J = C + H`, `d = n - v`, `s = t + v`, `W = d (1 - l)`, `h = beta + l`, `A = y F + v (beta + y) + (y (d + R) + v) l`.
-/

@[expose] public section

noncomputable section

namespace MinimalityExtra.PentagonalBipyramid.LargeY

open FiveRows

/-- The inequalities of `Five` together with `y > 1` and the hypotheses of the shape used here. -/
structure Large (n y beta b x t p r v l : ℝ) : Prop extends Five n y beta b x t p r v l where
  n0 : 0 < n
  y1 : 1 < y
  x0 : 0 < x
  t0 : 0 < t
  p0 : 0 < p
  r0 : 0 < r
  yb : y ≤ b
  e0 : 0 < beta - n - y * r
  pbeta : p * beta < 1
  H1 : x * (n + t) + t < y * (1 + r)
  H2 : t ≤ p * n

theorem large_of_solution (S : Shape) (M0 : Solution S) (y1 : 1 < S.y) :
    Large S.n S.y S.beta S.b S.x S.t S.p S.r M0.v M0.l :=
  { toFive := fiveRows S M0, n0 := S.n0, y1 := y1, x0 := S.x0, t0 := S.t0, p0 := S.p0, r0 := S.r0, yb := S.yb, e0 := S.e0,
    pbeta := S.pbeta, H1 := S.H1, H2 := S.H2 }

def Hh (n y x t r : ℝ) : ℝ := y * (1 + r) - x * (n + t) - t
def Jj (n y b x t r : ℝ) : ℝ := (1 + x) * (b - (n + t)) + (n - x + y * r)
def Cc (y b x : ℝ) : ℝ := x * (b - 1) + (b - y)
def Ff (n beta r : ℝ) : ℝ := beta - n + beta * r
def lam (n y b x r : ℝ) : ℝ := y * Cc y b x / (b * x * (n + y * (1 + r)))

theorem J_eq (n y b x t r : ℝ) : Jj n y b x t r = Cc y b x + Hh n y x t r := by
  unfold Jj Cc Hh; ring

/-! ## The identity and the rows in `H` -/

theorem ident46 (n y beta r v l J C H : ℝ) (hJ : J = C + H) :
    n * J * (y * (beta - n + beta * r) + v * (beta + y) + (y * (n - v + (1 + r)) + v) * l)
        - y * (n - v) * H * (beta - n + beta * r + (1 + r + n) * l)
      = n * C * (y * (beta - n + beta * r) + v * (beta + y) + (y * (n - v + (1 + r)) + v) * l)
        + v * H * (beta + l) * (n + y * (1 + r)) := by
  subst hJ; ring

variable {n y beta b x t p r v l : ℝ}

theorem Large.D0 (h : Large n y beta b x t p r v l) : 0 < beta - n := by
  have := mul_pos (lt_trans one_pos h.y1) h.r0; have := h.e0; linarith
theorem Large.beta0 (h : Large n y beta b x t p r v l) : 0 < beta := by linarith [h.D0, h.n0]
theorem Large.b1 (h : Large n y beta b x t p r v l) : 1 < b := lt_of_lt_of_le h.y1 h.yb
theorem Large.F0 (h : Large n y beta b x t p r v l) : 0 < Ff n beta r := by
  have := mul_pos h.beta0 h.r0; have := h.D0; unfold Ff; linarith
theorem Large.N0 (h : Large n y beta b x t p r v l) : 0 < n + y * (1 + r) :=
  add_pos h.n0 (mul_pos (lt_trans one_pos h.y1) (by linarith [h.r0]))
theorem Large.H0 (h : Large n y beta b x t p r v l) : 0 < Hh n y x t r := by
  have := h.H1; unfold Hh; linarith
theorem Large.C0 (h : Large n y beta b x t p r v l) : 0 < Cc y b x := by
  have := mul_pos h.x0 (sub_pos.2 h.b1); have := h.yb; unfold Cc; linarith
theorem Large.xbeta (h : Large n y beta b x t p r v l) : x < beta := by
  have h1 := h.U22
  have : 0 ≤ (1 + beta) * p * x := mul_nonneg (mul_nonneg (by linarith [h.beta0]) h.p0.le) h.x0.le
  linarith
theorem Large.B0' (h : Large n y beta b x t p r v l) : n + t < b := by linarith [h.B0]

/-- (47): the seventh inequality with `J = C + H`. -/
theorem row47 (h : Large n y beta b x t p r v l) :
    n * Cc y b x * (y * Ff n beta r + v * (beta + y) + (y * (n - v + (1 + r)) + v) * l) / (x * (n + y * (1 + r)))
        + v * Hh n y x t r * (beta + l) / x + (1 + beta) * (n - v) * v + (t + v) ^ 2 * (beta + l)
      ≤ b * (t + v) * ((n - v) * (1 - l)) := by
  have h7 := h.seven
  dsimp only at h7
  rw [show (1 + x) * (b - (n + t)) + (n - x + y * r) = Jj n y b x t r from rfl,
    show y * (1 + r) - x * (n + t) - t = Hh n y x t r from rfl,
    ident46 n y beta r v l _ _ _ (J_eq n y b x t r)] at h7
  have N0 := h.N0.ne'
  have x0 := h.x0.ne'
  have e : ∀ X H : ℝ, (X + v * H * (beta + l) * (n + y * (1 + r))) / (x * (n + y * (1 + r)))
      = X / (x * (n + y * (1 + r))) + v * H * (beta + l) / x := fun X H => by field_simp
  rw [e] at h7
  unfold Ff
  exact h7

/-- (48): the shape row. -/
theorem row48 (h : Large n y beta b x t p r v l) :
    y * Cc y b x + Hh n y x t r * (n + y * (1 + r)) / (1 + r + n) + x * (1 + beta) * n * (beta + y) * r / Ff n beta r
      ≤ x * (1 + beta) * n * (1 + (y - 1) / (1 + r + n)) := by
  have h9 := h.s29 h.y1.le
  dsimp only at h9
  rw [show y * (1 + r) - x * (n + t) - t = Hh n y x t r from rfl, show beta - n + beta * r = Ff n beta r from rfl] at h9
  have Rn : 0 < 1 + r + n := by linarith [h.r0, h.n0]
  have F0 := h.F0
  have e1 : y * Cc y b x + Hh n y x t r * (n + y * (1 + r)) / (1 + r + n) + x * (1 + beta) * n * (beta + y) * r / Ff n beta r
      = ((1 + x) * y * (1 + r + n) * (b - y) + (n + y * (1 + r)) * Hh n y x t r
          + x * (1 + beta) * n * (beta + y) * r / (Ff n beta r / (1 + r + n)) + x * y * (y - 1) * (1 + r + n)) / (1 + r + n) := by
    unfold Cc
    field_simp
    ring
  have e2 : x * (1 + beta) * n * (1 + (y - 1) / (1 + r + n)) = x * (1 + beta) * n * (1 + r + n + y - 1) / (1 + r + n) := by
    field_simp
    ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right h9 Rn.le

/-- (49). -/
theorem J49 (h : Large n y beta b x t p r v l) : Jj n y b x t r ≤ x * (1 + beta) * n := by
  have h8 := row48 h
  have Rn : 0 < 1 + r + n := by linarith [h.r0, h.n0]
  have y10 : 0 < y - 1 := by linarith [h.y1]
  have H0 := h.H0
  have C0 := h.C0
  have k0 : 0 < 1 + (y - 1) / (1 + r + n) := by have := div_pos y10 Rn; linarith
  have c1 : 1 + (y - 1) / (1 + r + n) ≤ (n + y * (1 + r)) / (1 + r + n) := by
    rw [le_div_iff₀ Rn, add_mul, div_mul_cancel₀ _ Rn.ne']
    have := mul_nonneg y10.le h.r0.le
    linarith
  have c2 : 1 + (y - 1) / (1 + r + n) ≤ y := by
    have : (y - 1) / (1 + r + n) ≤ y - 1 := by
      rw [div_le_iff₀ Rn]
      have := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + r + n by linarith [h.r0, h.n0]) y10.le
      linarith
    linarith
  have h1 := mul_le_mul_of_nonneg_left c1 H0.le
  have h2 := mul_le_mul_of_nonneg_right c2 C0.le
  have h3 : 0 ≤ x * (1 + beta) * n * (beta + y) * r / Ff n beta r := by
    refine div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h.x0.le ?_) h.n0.le) ?_) h.r0.le) h.F0.le
    · linarith [h.beta0]
    · linarith [h.beta0, h.y1]
  rw [mul_div_assoc] at h8
  refine le_of_mul_le_mul_right ?_ k0
  rw [J_eq, add_mul]
  linarith

/-- (50). -/
theorem b50 (h : Large n y beta b x t p r v l) : (1 + beta) * b < beta * (1 + n + (1 + beta) * n) := by
  have hJ := J49 h
  unfold Jj at hJ
  have beta0 := h.beta0
  have a0 : 0 < 1 + beta := by linarith
  have P0 : 0 < 1 + p := by linarith [h.p0]
  have T0 : 0 < 1 + x := by linarith [h.x0]
  have yr : 0 < y * r := mul_pos (lt_trans one_pos h.y1) h.r0
  have pa : p * (1 + beta) < beta := by
    by_contra hc
    have h1 := h.U22
    have h2 : p < x := by
      have := mul_lt_mul_of_pos_left h.y1 h.p0
      have := h.xpy
      linarith
    have h3 := mul_le_mul_of_nonneg_right (not_lt.1 hc) h.x0.le
    have h4 := mul_lt_mul_of_pos_right h2 (show 0 < 1 + beta by linarith)
    have h5 := not_lt.1 hc
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + n + (1 + beta) * n := ⟨_, rfl⟩
  have M0 : 0 < M := by
    have := mul_pos a0 h.n0
    have := h.n0
    linarith
  have h1 : (1 + x) * (b - t) < x * M := by
    have e : x * M = x * (1 + beta) * n + x * n + x := by subst hM; ring
    linarith
  have h2 : x * ((1 + beta) * (1 + p)) < beta * (1 + x) := by have := h.U22; linarith
  have h3 : (b - t) * ((1 + beta) * (1 + p)) < beta * M := by
    refine lt_of_mul_lt_mul_left (a := 1 + x) ?_ T0.le
    have h4 := mul_lt_mul_of_pos_right h1 (mul_pos a0 P0)
    have h5 := mul_lt_mul_of_pos_right h2 M0
    linarith
  have h6 : (1 + beta) * n * (1 + p) ≤ beta * M := by
    have h7 := mul_le_mul_of_nonneg_right pa.le h.n0.le
    have h8 := mul_nonneg h.n0.le (sq_nonneg beta)
    have := h.D0
    subst hM; linarith
  have h9 := mul_le_mul_of_nonneg_left h6 h.p0.le
  have h10 := mul_le_mul_of_nonneg_left h.H2 (mul_pos a0 P0).le
  rw [← hM]
  refine lt_of_mul_lt_mul_right (a := 1 + p) ?_ P0.le
  linarith

/-- (50), solved for `b`. -/
theorem b50' (h : Large n y beta b x t p r v l) : b < n * beta + beta * (1 + n) / (1 + beta) := by
  have a0 : 0 < 1 + beta := by linarith [h.beta0]
  have e : n * beta + beta * (1 + n) / (1 + beta) = beta * (1 + n + (1 + beta) * n) / (1 + beta) := by
    field_simp; ring
  rw [e, lt_div_iff₀ a0]
  have := b50 h
  linarith

theorem Dpbn (h : Large n y beta b x t p r v l) : beta - n < p * b * n := by
  have := h.Fpbn
  have := mul_pos h.beta0 h.r0
  linarith

/-- (51). -/
theorem D51 (h : Large n y beta b x t p r v l) : beta - n < n ^ 2 + n := by
  have a0 : 0 < 1 + beta := by linarith [h.beta0]
  have b0 : 0 < b := by linarith [h.b1]
  have h1 : (beta - n) * beta < n * b := by
    have h2 := mul_lt_mul_of_pos_right (Dpbn h) h.beta0
    have h3 := mul_lt_mul_of_pos_right h.pbeta (mul_pos b0 h.n0)
    linarith
  have h4 : (beta - n) * (1 + beta) < n * (1 + n + (1 + beta) * n) := by
    refine lt_of_mul_lt_mul_left (a := beta) ?_ h.beta0.le
    have h5 := mul_lt_mul_of_pos_right h1 a0
    have h6 := mul_lt_mul_of_pos_left (b50 h) h.n0
    linarith
  refine lt_of_mul_lt_mul_right (a := 1 + beta) ?_ a0.le
  have h7 := mul_lt_mul_of_pos_left (show 1 + n < 1 + beta by linarith [h.D0]) h.n0
  linarith

theorem beta51 (h : Large n y beta b x t p r v l) : beta < 2 * n + n ^ 2 := by linarith [D51 h]

/-- (52), without quotients. -/
theorem D52 (h : Large n y beta b x t p r v l) :
    (beta - n) * (1 + beta) ^ 2 < n * beta ^ 2 * (n * (1 + beta) + n + 1) := by
  have beta0 := h.beta0
  have a0 : 0 < 1 + beta := by linarith
  have b0 : 0 < b := by linarith [h.b1]
  have pa : p * (1 + beta) < beta := by
    by_contra hc
    have h1 := h.U22
    have h2 : p < x := by
      have := mul_lt_mul_of_pos_left h.y1 h.p0
      have := h.xpy
      linarith
    have h3 := mul_le_mul_of_nonneg_right (not_lt.1 hc) h.x0.le
    have h4 := mul_lt_mul_of_pos_right h2 (show 0 < 1 + beta by linarith)
    have h5 := not_lt.1 hc
    linarith
  have h1 := mul_lt_mul_of_pos_right (Dpbn h) (pow_pos a0 2)
  have h2 : p * (1 + beta) * ((1 + beta) * b) < beta * (beta * (1 + n + (1 + beta) * n)) :=
    mul_lt_mul'' pa (b50 h) (mul_nonneg h.p0.le a0.le) (mul_nonneg a0.le b0.le)
  have h3 := mul_lt_mul_of_pos_right h2 h.n0
  linarith

theorem n_gt (h : Large n y beta b x t p r v l) : 1 / 2 < n := by
  by_contra hc
  have n2 : n ≤ 1 / 2 := not_lt.1 hc
  have beta0 := h.beta0
  have a0 : 0 < 1 + beta := by linarith
  have a2 : 0 < (1 + beta) ^ 2 := pow_pos a0 2
  have h1 : (beta - n) * (1 + beta) ^ 2 < beta ^ 2 * (4 + beta) / 4 := by
    refine (D52 h).trans_le ?_
    have h2 : n * (n * (1 + beta) + n + 1) ≤ (4 + beta) / 4 := by
      have h3 := mul_le_mul_of_nonneg_left n2 h.n0.le
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 2 + beta by linarith)
      have h5 := mul_le_mul_of_nonneg_right n2 (show 0 ≤ (2 + beta) / 2 by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg beta)
    linarith
  have h2 : beta - n < 3 / 8 * beta := by
    refine lt_of_mul_lt_mul_right (a := (1 + beta) ^ 2) (h1.trans_le ?_) a2.le
    have : 0 ≤ beta * (beta ^ 2 - 2 * beta + 3) :=
      mul_nonneg beta0.le (by nlinarith only [sq_nonneg (beta - 1)])
    linarith
  have h3 : beta ≤ 4 / 5 := by linarith
  have h4 : beta - n < 3 / 10 * beta := by
    refine lt_of_mul_lt_mul_right (a := (1 + beta) ^ 2) (h1.trans_le ?_) a2.le
    have : 0 ≤ beta * (beta ^ 2 - 8 * beta + 6) :=
      mul_nonneg beta0.le (by nlinarith only [mul_nonneg beta0.le (sub_nonneg.2 h3), h3, sq_nonneg beta])
    linarith
  have h5 : beta < 5 / 7 := by linarith
  have h6 : 1 + beta < beta * (2 + beta / 2) := by
    have h7 := mul_lt_mul_of_pos_left h.b1 a0
    have h8 := b50 h
    have h9 := mul_le_mul_of_nonneg_left n2 (mul_nonneg beta0.le (show 0 ≤ 2 + beta by linarith))
    linarith
  have h10 := mul_le_mul h5.le h5.le beta0.le (by norm_num : (0 : ℝ) ≤ 5 / 7)
  linarith

/-! ## `n < 7` -/

/-- (53). -/
theorem lam53 (h : Large n y beta b x t p r v l) : b - 1 ≤ lam n y b x r * (n + b * (1 + r)) := by
  have y0 : 0 < y := lt_trans one_pos h.y1
  have R0 : 0 < 1 + r := by linarith [h.r0]
  have b0 : 0 < b := by linarith [h.b1]
  have x0 := h.x0
  have n0 := h.n0
  have den : 0 < b * x * (n + y * (1 + r)) := mul_pos (mul_pos b0 x0) h.N0
  unfold lam
  rw [div_mul_eq_mul_div, le_div_iff₀ den]
  have xn : x * n ≤ y * (1 + r) := by
    have := h.H1
    have := mul_pos x0 h.t0
    have := h.t0
    linarith
  have h1 : x * (b * (n + y * (1 + r)) - y * (1 + r + n)) ≤ y * Cc y b x * (1 + r) := by
    have := mul_le_mul_of_nonneg_left xn (sub_nonneg.2 h.yb)
    unfold Cc; linarith
  refine le_of_mul_le_mul_right ?_ R0
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ n + b * (1 + r) by
    have := mul_pos b0 R0
    linarith)
  have h3 : 0 ≤ x * (1 + r + n) * n * (b - y) :=
    mul_nonneg (mul_nonneg (mul_nonneg x0.le (by linarith)) n0.le) (sub_nonneg.2 h.yb)
  linarith

theorem lam0 (h : Large n y beta b x t p r v l) : 0 < lam n y b x r :=
  div_pos (mul_pos (lt_trans one_pos h.y1) h.C0) (mul_pos (mul_pos (by linarith [h.b1]) h.x0) h.N0)

/-- (53), with `b` removed. -/
theorem lam53' (h : Large n y beta b x t p r v l) : n - 1 ≤ lam n y b x r * (n * (2 + r)) := by
  have R0 : 0 < 1 + r := by linarith [h.r0]
  have b0 : 0 < b := by linarith [h.b1]
  have P0 : 0 < n + b * (1 + r) := add_pos h.n0 (mul_pos b0 R0)
  have nb : n ≤ b := by linarith [h.B0', h.t0]
  refine le_of_mul_le_mul_right ?_ P0
  have h1 := mul_le_mul_of_nonneg_right (lam53 h) (mul_nonneg h.n0.le (show 0 ≤ 2 + r by linarith [h.r0]))
  have h2 : 0 ≤ (b - n) * (n + (1 + r)) := mul_nonneg (sub_nonneg.2 nb) (by linarith [h.n0])
  linarith

/-- (54), with the factor `W / n` kept. -/
theorem row54 (h : Large n y beta b x t p r v l) :
    lam n y b x r * (Ff n beta r + (1 + r + n) * l) + beta * v / b ≤ t * ((n - v) * (1 - l)) / n := by
  have y0 : 0 < y := lt_trans one_pos h.y1
  have b0 : 0 < b := by linarith [h.b1]
  have x0 := h.x0
  have n0 := h.n0
  have N0 := h.N0
  have beta0 := h.beta0
  have v0 := h.v0
  have l0 := h.l0
  have l1 := h.l1
  have D0 := h.D0
  have C0 := h.C0
  have h7 := row47 h
  have hvH : 0 ≤ v * Hh n y x t r * (beta + l) / x :=
    div_nonneg (mul_nonneg (mul_nonneg v0 h.H0.le) (by linarith)) x0.le
  -- the lower bound for the first term
  have h1 : n * y * Cc y b x * (Ff n beta r + (1 + r + n) * l) / (x * (n + y * (1 + r))) + n * (b - 1) * v * (1 - l)
      ≤ n * Cc y b x * (y * Ff n beta r + v * (beta + y) + (y * (n - v + (1 + r)) + v) * l) / (x * (n + y * (1 + r))) := by
    have e : n * y * Cc y b x * (Ff n beta r + (1 + r + n) * l) / (x * (n + y * (1 + r))) + n * (b - 1) * v * (1 - l)
        = (n * y * Cc y b x * (Ff n beta r + (1 + r + n) * l)
            + n * (x * (b - 1)) * (v * ((n + y * (1 + r)) * (1 - l)))) / (x * (n + y * (1 + r))) := by
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg x0.le N0.le)
    have xC : x * (b - 1) ≤ Cc y b x := by have := h.yb; unfold Cc; linarith
    have kap : (n + y * (1 + r)) * (1 - l) ≤ beta + y - (y - 1) * l := by
      have e0 := h.e0
      have h2 := mul_le_mul_of_nonneg_right (show n + y * (1 + r) ≤ beta + y by linarith) (show 0 ≤ 1 - l by linarith)
      have h3 := mul_nonneg l0 (show 0 ≤ beta + 1 by linarith)
      linarith
    have h4 : n * (x * (b - 1)) * (v * ((n + y * (1 + r)) * (1 - l))) ≤ n * Cc y b x * (v * (beta + y - (y - 1) * l)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left xC n0.le) (mul_le_mul_of_nonneg_left kap v0) ?_ (mul_nonneg n0.le C0.le)
      exact mul_nonneg v0 (mul_nonneg N0.le (by linarith))
    linarith
  have key : b * t * ((n - v) * (1 - l)) = b * (t + v) * ((n - v) * (1 - l)) - (1 + beta) * (n - v) * v - (t + v) ^ 2 * (beta + l)
      - n * (b - 1) * v * (1 - l)
      + (beta * n * v + (b - 1) * (1 - l) * v ^ 2 + n * l * v + 2 * (beta + l) * t * v + (beta + l) * t ^ 2) := by ring
  have h5 : 0 ≤ (b - 1) * (1 - l) * v ^ 2 := mul_nonneg (mul_nonneg (by linarith [h.b1]) (by linarith)) (sq_nonneg _)
  have h6 : 0 ≤ n * l * v := mul_nonneg (mul_nonneg n0.le l0) v0
  have h8 : 0 ≤ 2 * (beta + l) * t * v := mul_nonneg (mul_nonneg (by linarith) h.t0.le) v0
  have h9 : 0 ≤ (beta + l) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h10 : n * y * Cc y b x * (Ff n beta r + (1 + r + n) * l) / (x * (n + y * (1 + r))) + beta * n * v
      ≤ b * t * ((n - v) * (1 - l)) := by linarith
  have e : lam n y b x r * (Ff n beta r + (1 + r + n) * l) + beta * v / b
      = (n * y * Cc y b x * (Ff n beta r + (1 + r + n) * l) / (x * (n + y * (1 + r))) + beta * n * v) / (b * n) := by
    unfold lam
    field_simp
  have e' : t * ((n - v) * (1 - l)) / n = b * t * ((n - v) * (1 - l)) / (b * n) := by field_simp
  rw [e, e']
  exact div_le_div_of_nonneg_right h10 (mul_nonneg b0.le n0.le)

/-- (54) as used. -/
theorem row54' (h : Large n y beta b x t p r v l) :
    lam n y b x r * Ff n beta r + lam n y b x r * (1 + r + n) * l + beta * v / b ≤ t := by
  have h1 := row54 h
  have h2 : t * ((n - v) * (1 - l)) / n ≤ t := by
    rw [div_le_iff₀ h.n0]
    refine mul_le_mul_of_nonneg_left ?_ h.t0.le
    have := mul_nonneg (show 0 ≤ n - v by linarith [h.vn]) h.l0
    have := h.v0
    linarith
  linarith

theorem t_lt_one (h : Large n y beta b x t p r v l) : t < 1 := by
  have h1 := mul_le_mul_of_nonneg_right h.H2 h.beta0.le
  have h2 := mul_lt_mul_of_pos_right h.pbeta h.n0
  refine lt_of_mul_lt_mul_right (a := beta) ?_ h.beta0.le
  have := h.D0
  linarith

/-- (55) and the bounds for `r`, `F`, `K`. -/
theorem big55 (h : Large n y beta b x t p r v l) (n7 : 7 ≤ n) :
    r * (n - 2) < 2 ∧ Ff n beta r * (n - 1) ≤ n * (2 + r) * t ∧ 3 * Ff n beta r ≤ 7 * t * (1 + r) ∧
      3 * Ff n beta r ≤ t * (1 + r + n) := by
  have n0 := h.n0
  have r0 := h.r0
  have t0 := h.t0
  have l0 := lam0 h
  have F0 := h.F0
  have h1 : lam n y b x r * Ff n beta r ≤ t := by
    have h2 := row54' h
    have h3 : 0 ≤ lam n y b x r * (1 + r + n) * l := mul_nonneg (mul_nonneg l0.le (by linarith)) h.l0
    have h4 : 0 ≤ beta * v / b := div_nonneg (mul_nonneg h.beta0.le h.v0) (by linarith [h.b1])
    linarith
  have h55 : Ff n beta r * (n - 1) ≤ n * (2 + r) * t := by
    have h2 := mul_le_mul_of_nonneg_left (lam53' h) F0.le
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg n0.le (show 0 ≤ 2 + r by linarith))
    linarith
  have rn : r * (n - 2) < 2 := by
    have h2 : n * r < Ff n beta r := by
      have := h.D0
      have := mul_lt_mul_of_pos_right (show n < beta by linarith) r0
      unfold Ff; linarith
    have h3 := mul_lt_mul_of_pos_right h2 (show 0 < n - 1 by linarith)
    have h4 := mul_lt_mul_of_pos_left (t_lt_one h) (mul_pos n0 (show 0 < 2 + r by linarith))
    have h5 : r * (n - 1) < 2 + r := lt_of_mul_lt_mul_left (a := n) (by linarith) n0.le
    linarith
  refine ⟨rn, h55, ?_, ?_⟩
  · refine le_of_mul_le_mul_right (a := n - 1) ?_ (by linarith)
    have h2 : 3 * n * (2 + r) ≤ 7 * (n - 1) * (1 + r) := by
      have := mul_nonneg r0.le (show 0 ≤ 4 * n - 7 by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left h2 t0.le
    linarith
  · refine le_of_mul_le_mul_right (a := n - 1) ?_ (by linarith)
    have h2 : 3 * n * (2 + r) ≤ (n - 1) * (1 + r + n) := by
      have h3 : r * (2 * n + 1) * (n - 2) ≤ (n ^ 2 - 6 * n - 1) * (n - 2) := by
        have h4 := mul_le_mul_of_nonneg_right rn.le (show 0 ≤ 2 * n + 1 by linarith)
        have h5 : 2 * (2 * n + 1) ≤ (n ^ 2 - 6 * n - 1) * (n - 2) := by
          have : 0 ≤ n * (n - 1) * (n - 7) := mul_nonneg (mul_nonneg n0.le (by linarith)) (by linarith)
          linarith
        linarith
      have h7 := le_of_mul_le_mul_right h3 (show 0 < n - 2 by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left h2 t0.le
    linarith

/-- The bound for `b R` with the term in `r` kept. -/
theorem bR56 (h : Large n y beta b x t p r v l) :
    b * (n + y * (1 + r)) ≤ y * (1 + r + n) + n * (n + y * (1 + r)) * (1 + Ff n beta r / (1 + r + n))
      - (1 + beta) * n * (n + y * (1 + r)) * r * (1 + r) / Ff n beta r := by
  have y0 : 0 < y := lt_trans one_pos h.y1
  have R0 : 0 < 1 + r := by linarith [h.r0]
  have x0 := h.x0
  have n0 := h.n0
  have N0 := h.N0
  have F0 := h.F0
  have beta0 := h.beta0
  have a0 : 0 < 1 + beta := by linarith
  have Rn : 0 < 1 + r + n := by linarith [h.r0]
  obtain ⟨N, hN⟩ : ∃ N, N = n + y * (1 + r) := ⟨_, rfl⟩
  have h8 := row48 h
  rw [← hN] at h8 N0 ⊢
  have h1 : y * Cc y b x + x * (1 + beta) * n * N * r / Ff n beta r ≤ x * (1 + beta) * n * N / (1 + r + n) := by
    have h2 : 0 ≤ Hh n y x t r * N / (1 + r + n) := div_nonneg (mul_nonneg h.H0.le N0.le) Rn.le
    have h3 : x * (1 + beta) * n * N * r / Ff n beta r ≤ x * (1 + beta) * n * (beta + y) * r / Ff n beta r := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ?_) h.r0.le) F0.le
      · have := h.e0; subst hN; linarith
      · exact mul_nonneg (mul_nonneg x0.le a0.le) n0.le
    have h4 : x * (1 + beta) * n * (1 + (y - 1) / (1 + r + n)) ≤ x * (1 + beta) * n * N / (1 + r + n) := by
      rw [mul_div_assoc (x * (1 + beta) * n) N]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg x0.le a0.le) n0.le)
      rw [le_div_iff₀ Rn, add_mul, div_mul_cancel₀ _ Rn.ne']
      have := mul_nonneg (show 0 ≤ y - 1 by linarith [h.y1]) h.r0.le
      subst hN; linarith
    linarith
  have h5 : x * (b * N - y * (1 + r + n)) ≤ y * Cc y b x * (1 + r) := by
    have xn : x * n ≤ y * (1 + r) := by
      have := h.H1
      have := mul_pos x0 h.t0
      have := h.t0
      linarith
    have := mul_le_mul_of_nonneg_left xn (sub_nonneg.2 h.yb)
    subst hN; unfold Cc; linarith
  have h6 := mul_le_mul_of_nonneg_right h1 R0.le
  have h7 : x * (b * N - y * (1 + r + n)) ≤ x * ((1 + beta) * n * N * (1 + r) / (1 + r + n)
      - (1 + beta) * n * N * r * (1 + r) / Ff n beta r) := by
    have e : x * ((1 + beta) * n * N * (1 + r) / (1 + r + n) - (1 + beta) * n * N * r * (1 + r) / Ff n beta r)
        = x * (1 + beta) * n * N / (1 + r + n) * (1 + r) - x * (1 + beta) * n * N * r / Ff n beta r * (1 + r) := by ring
    rw [e]; linarith
  have h9 := le_of_mul_le_mul_left h7 x0
  have e : (1 + beta) * n * N * (1 + r) / (1 + r + n) = n * N * (1 + Ff n beta r / (1 + r + n)) := by
    unfold Ff; field_simp; ring
  rw [e] at h9
  linarith

/-- (57). -/
theorem bR57 (h : Large n y beta b x t p r v l) (n7 : 7 ≤ n) :
    b * (1 + r) ≤ n + n * (Ff n beta r / (1 + r)) / (n + 1) + (n + 1) * (y * (1 + r)) / (n + y * (1 + r)) := by
  have y0 : 0 < y := lt_trans one_pos h.y1
  have R0 : 0 < 1 + r := by linarith [h.r0]
  have n0 := h.n0
  have r0 := h.r0
  have N0 := h.N0
  have F0 := h.F0
  have Rn : 0 < 1 + r + n := by linarith
  obtain ⟨K, hK⟩ : ∃ K, K = Ff n beta r / (1 + r + n) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y * (1 + r) := ⟨_, rfl⟩
  have Y0 : 0 < Y := hY ▸ mul_pos y0 R0
  obtain ⟨_, _, f73, K3⟩ := big55 h n7
  have t1 := t_lt_one h
  have K0 : 0 < K := hK ▸ div_pos F0 Rn
  have Kt : K ≤ 1 / 3 := by
    rw [hK, div_le_iff₀ Rn]
    have := mul_le_mul_of_nonneg_right t1.le Rn.le
    linarith
  have F73 : Ff n beta r ≤ 7 / 3 * (1 + r) := by
    have := mul_le_mul_of_nonneg_right t1.le R0.le
    linarith
  have key : (1 + n + 2 * n * K) * Ff n beta r ≤ (1 + beta) * n * (1 + r) ^ 2 := by
    have h1 : (1 + n + 2 * n * K) ≤ 1 + 5 / 3 * n := by
      have := mul_le_mul_of_nonneg_left Kt n0.le
      linarith
    have h2 : (1 + n + 2 * n * K) * Ff n beta r ≤ (1 + 5 / 3 * n) * (7 / 3 * (1 + r)) :=
      mul_le_mul h1 F73 F0.le (by linarith)
    have h3 : (1 + 5 / 3 * n) * (7 / 3) ≤ (1 + n) * n := by nlinarith only [mul_le_mul_of_nonneg_left n7 n0.le, n7]
    have h4 : (1 + n) * n ≤ (1 + beta) * n * (1 + r) := by
      have h5 : (1 + n) * n ≤ (1 + beta) * n :=
        mul_le_mul_of_nonneg_right (by linarith [h.D0]) n0.le
      have h6 := mul_nonneg (mul_nonneg (show 0 ≤ 1 + beta by linarith [h.beta0]) n0.le) r0.le
      linarith
    have := mul_le_mul_of_nonneg_right (h3.trans h4) R0.le
    linarith
  have pay : (1 + n + 2 * n * K) * r ≤ (1 + beta) * n * r * (1 + r) ^ 2 / Ff n beta r := by
    rw [le_div_iff₀ F0]
    have := mul_le_mul_of_nonneg_right key r0.le
    linarith
  have h56 := bR56 h
  rw [← hK, ← hY] at h56
  have h1 : b * (1 + r) ≤ Y * (1 + r + n) / (n + Y) + n * (1 + r) * (1 + K) - (1 + beta) * n * r * (1 + r) ^ 2 / Ff n beta r := by
    have NY : 0 < n + Y := by linarith
    refine le_of_mul_le_mul_right (a := n + Y) ?_ NY
    have e : (Y * (1 + r + n) / (n + Y) + n * (1 + r) * (1 + K) - (1 + beta) * n * r * (1 + r) ^ 2 / Ff n beta r) * (n + Y)
        = (y * (1 + r + n) + n * (n + Y) * (1 + K) - (1 + beta) * n * (n + Y) * r * (1 + r) / Ff n beta r) * (1 + r) := by
      rw [add_sub_assoc, add_mul, div_mul_cancel₀ _ NY.ne', hY]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right h56 R0.le
    linarith
  have h2 : Y * (1 + r + n) / (n + Y) ≤ (n + 1) * Y / (n + Y) + r := by
    have NY : 0 < n + Y := by linarith
    have e : Y * (1 + r + n) / (n + Y) = (n + 1) * Y / (n + Y) + r * (Y / (n + Y)) := by
      field_simp; ring
    have : Y / (n + Y) ≤ 1 := by rw [div_le_one NY]; linarith
    have := mul_le_mul_of_nonneg_left this r0.le
    linarith
  have h3 : n * (1 + r) * (1 + K) ≤ n + n * r + n * (Ff n beta r / (1 + r)) / (n + 1) + 2 * n * r * K := by
    have eF : Ff n beta r = K * (1 + r + n) := by rw [hK, div_mul_cancel₀ _ Rn.ne']
    have h4 : n * (1 + r) * K ≤ n * (Ff n beta r / (1 + r)) / (n + 1) + 2 * n * r * K := by
      have h5 : (1 + r) * K - 2 * r * K ≤ Ff n beta r / (1 + r) / (n + 1) := by
        rw [div_div, le_div_iff₀ (mul_pos R0 (by linarith : 0 < n + 1)), eF]
        have : 0 ≤ K * r * ((1 + r) * (n + 1) - n) := by
          refine mul_nonneg (mul_nonneg K0.le r0.le) ?_
          have := mul_nonneg r0.le n0.le
          linarith
        nlinarith only [this, mul_nonneg K0.le r0.le]
      have h6 := mul_le_mul_of_nonneg_left h5 n0.le
      rw [mul_div_assoc n]
      linarith
    linarith
  rw [← hY]
  linarith

/-- (58) and the bound `b R < 2 n^2 / (n - 1)`. -/
theorem bR58 (h : Large n y beta b x t p r v l) (n7 : 7 ≤ n) :
    b * (1 + r) < 207 / 100 * n ∧ b * (1 + r) * (n - 1) < 2 * n ^ 2 := by
  have y0 : 0 < y := lt_trans one_pos h.y1
  have R0 : 0 < 1 + r := by linarith [h.r0]
  have n0 := h.n0
  have r0 := h.r0
  have F0 := h.F0
  have n1 : 0 < n - 1 := by linarith
  have n2 : 0 < n ^ 2 - 1 := by nlinarith only [n7]
  obtain ⟨_, f55, _, _⟩ := big55 h n7
  have t1 := t_lt_one h
  obtain ⟨z, hz⟩ : ∃ z, z = b * (1 + r) := ⟨_, rfl⟩
  have z0 : 0 < z := hz ▸ mul_pos (by linarith [h.b1]) R0
  have f2 : Ff n beta r / (1 + r) ≤ 2 * n / (n - 1) := by
    rw [div_le_div_iff₀ R0 n1]
    have h1 := mul_le_mul_of_nonneg_left t1.le (mul_nonneg n0.le (show 0 ≤ 2 + r by linarith))
    have h2 := mul_nonneg n0.le r0.le
    linarith
  obtain ⟨k, hk⟩ : ∃ k, k = n + 2 * n ^ 2 / (n ^ 2 - 1) := ⟨_, rfl⟩
  have h1 : z ≤ k + (n + 1) * z / (n + z) := by
    have h57 := bR57 h n7
    rw [← hz] at h57
    have h2 : n * (Ff n beta r / (1 + r)) / (n + 1) ≤ 2 * n ^ 2 / (n ^ 2 - 1) := by
      have e : 2 * n ^ 2 / (n ^ 2 - 1) = n * (2 * n / (n - 1)) / (n + 1) := by
        have := n1.ne'
        have := n2.ne'
        field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left f2 n0.le) (by linarith)
    have h3 : (n + 1) * (y * (1 + r)) / (n + y * (1 + r)) ≤ (n + 1) * z / (n + z) := by
      rw [div_le_div_iff₀ h.N0 (by linarith)]
      have Yz : y * (1 + r) ≤ z := hz ▸ mul_le_mul_of_nonneg_right h.yb R0.le
      have := mul_le_mul_of_nonneg_left Yz (show 0 ≤ (n + 1) * n from mul_nonneg (by linarith) n0.le)
      linarith
    linarith
  have h4 : z ^ 2 - (k + 1) * z - k * n ≤ 0 := by
    have h5 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ n + z by linarith)
    rw [add_mul, div_mul_cancel₀ _ (show n + z ≠ 0 by linarith)] at h5
    linarith
  have mono : ∀ w : ℝ, k + 1 ≤ w → 0 < w ^ 2 - (k + 1) * w - k * n → z < w := fun w hw hg => by
    by_contra hc
    have hc' : w ≤ z := not_lt.1 hc
    have k0 : 0 ≤ k := by
      rw [hk]; have := div_nonneg (show 0 ≤ 2 * n ^ 2 by positivity) n2.le; linarith
    have := mul_nonneg (sub_nonneg.2 hc') (show 0 ≤ z + w - (k + 1) by linarith)
    nlinarith only [this, h4, hg]
  have kk : k ≤ 31 / 24 * n := by
    have : 2 * n ^ 2 / (n ^ 2 - 1) ≤ 7 / 24 * n := by
      rw [div_le_iff₀ n2]
      have h6 : 0 ≤ n * (7 * n ^ 2 - 48 * n - 7) := by
        refine mul_nonneg n0.le ?_
        nlinarith only [mul_nonneg (sub_nonneg.2 n7) n0.le, n7]
      linarith
    linarith
  constructor
  · rw [← hz]
    refine mono _ (by linarith) ?_
    have h7 := mul_le_mul_of_nonneg_right kk (show 0 ≤ 207 / 100 * n + n by linarith)
    have h8 := mul_le_mul_of_nonneg_left n7 n0.le
    nlinarith only [h7, h8, n7]
  · rw [← hz, ← lt_div_iff₀ n1]
    refine mono _ ?_ ?_
    · rw [le_div_iff₀ n1]
      have := mul_le_mul_of_nonneg_right kk n1.le
      nlinarith only [this, n7, mul_le_mul_of_nonneg_left n7 n0.le]
    · have e : (2 * n ^ 2 / (n - 1)) ^ 2 - (k + 1) * (2 * n ^ 2 / (n - 1)) - k * n
          = n ^ 2 * ((n - 3) * (n + 1) * (n - 1) + 2 * (3 * n - 1)) / ((n - 1) ^ 2 * (n + 1)) := by
        have e2 : n ^ 2 - 1 = (n - 1) * (n + 1) := by ring
        rw [hk, e2]
        have := n1.ne'
        have : n + 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [e]
      have q1 : 0 < n ^ 2 * ((n - 3) * (n + 1) * (n - 1) + 2 * (3 * n - 1)) := by
        refine mul_pos (by positivity) (add_pos (mul_pos (mul_pos ?_ ?_) n1) ?_) <;> linarith
      exact div_pos q1 (mul_pos (pow_pos n1 2) (by linarith))

/-- (59): the common budget of `F / R` and `w = v + d l`. -/
theorem budget59 (h : Large n y beta b x t p r v l) (n7 : 7 ≤ n) :
    Ff n beta r / (1 + r) + (v + (n - v) * l) ≤ 2 * n * t / (n - 1) := by
  have R0 : 0 < 1 + r := by linarith [h.r0]
  have n0 := h.n0
  have r0 := h.r0
  have n1 : 0 < n - 1 := by linarith
  have b0 : 0 < b := by linarith [h.b1]
  have F0 := h.F0
  have v0 := h.v0
  have l0 := h.l0
  have lm := lam0 h
  obtain ⟨rn, _, _, _⟩ := big55 h n7
  have h54 := row54' h
  obtain ⟨c, hc⟩ : ∃ c, c = (n - 1) / (2 * n) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := hc ▸ div_nonneg n1.le (by linarith)
  have ec : c * (2 * n) = n - 1 := by rw [hc, div_mul_cancel₀]; linarith
  have h1 : c * (Ff n beta r / (1 + r)) ≤ lam n y b x r * Ff n beta r := by
    rw [mul_div_assoc', div_le_iff₀ R0]
    have c1 : c ≤ lam n y b x r * (1 + r) := by
      refine le_of_mul_le_mul_right (a := 2 * n) ?_ (by linarith)
      have h2 := lam53' h
      have := mul_nonneg (mul_nonneg lm.le n0.le) r0.le
      linarith
    have := mul_le_mul_of_nonneg_right c1 F0.le
    linarith
  have h3 : c * ((n - v) * l) ≤ lam n y b x r * (1 + r + n) * l := by
    have h4 : c * n ≤ lam n y b x r * (1 + r + n) := by
      have h5 := mul_le_mul_of_nonneg_left (show n * (2 + r) ≤ 2 * (1 + r + n) by linarith) lm.le
      have h6 := lam53' h
      linarith
    have h7 : c * (n - v) ≤ c * n := mul_le_mul_of_nonneg_left (by linarith) c0
    have := mul_le_mul_of_nonneg_right (h7.trans h4) l0
    linarith
  have h8 : c * v ≤ beta * v / b := by
    rw [le_div_iff₀ b0]
    have h9 : c * b ≤ beta := by
      refine le_of_mul_le_mul_right (a := 2 * n) ?_ (by linarith)
      have h10 := (bR58 h n7).2
      have h11 : b * (n - 1) ≤ b * (1 + r) * (n - 1) := by
        have := mul_nonneg (mul_nonneg b0.le r0.le) n1.le
        linarith
      have h12 := mul_le_mul_of_nonneg_right (show n ≤ beta by linarith [h.D0]) (show 0 ≤ 2 * n by linarith)
      have e : c * b * (2 * n) = c * (2 * n) * b := by ring
      rw [e, ec]; linarith
    have := mul_le_mul_of_nonneg_right h9 v0
    linarith
  have h13 : c * (Ff n beta r / (1 + r) + (v + (n - v) * l)) ≤ t := by linarith
  rw [le_div_iff₀ n1]
  have h14 := mul_le_mul_of_nonneg_left h13 (show 0 ≤ 2 * n by linarith)
  have e : 2 * n * (c * (Ff n beta r / (1 + r) + (v + (n - v) * l)))
      = c * (2 * n) * (Ff n beta r / (1 + r) + (v + (n - v) * l)) := by ring
  rw [e, ec] at h14
  linarith

/-- (60), (61): there is no solution with `n ≥ 7`. -/
theorem n_lt (h : Large n y beta b x t p r v l) : n < 7 := by
  by_contra hc
  have n7 : 7 ≤ n := not_lt.1 hc
  have y0 : 0 < y := lt_trans one_pos h.y1
  have R0 : 0 < 1 + r := by linarith [h.r0]
  have n0 := h.n0
  have r0 := h.r0
  have x0 := h.x0
  have t0 := h.t0
  have F0 := h.F0
  have v0 := h.v0
  have l0 := h.l0
  have Rn : 0 < 1 + r + n := by linarith
  have t1 := t_lt_one h
  obtain ⟨rn, _, f73, K3⟩ := big55 h n7
  have z207 := (bR58 h n7).1
  have r25 : r ≤ 2 / 5 := by
    have := mul_le_mul_of_nonneg_left (show 5 ≤ n - 2 by linarith) r0.le
    linarith
  obtain ⟨f, hf⟩ : ∃ f, f = Ff n beta r / (1 + r) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = Ff n beta r / (1 + r + n) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = v + (n - v) * l := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y * (1 + r) := ⟨_, rfl⟩
  have f0 : 0 < f := hf ▸ div_pos F0 R0
  have K0 : 0 < K := hK ▸ div_pos F0 Rn
  have w0 : 0 ≤ w := by
    have := mul_nonneg (show 0 ≤ n - v by linarith [h.vn]) l0
    rw [hw]; linarith
  have eF : Ff n beta r = f * (1 + r) := by rw [hf, div_mul_cancel₀ _ R0.ne']
  have eF' : Ff n beta r = K * (1 + r + n) := by rw [hK, div_mul_cancel₀ _ Rn.ne']
  have f7 : 3 * f ≤ 7 * t := by
    refine le_of_mul_le_mul_right ?_ R0
    linarith
  have Kt : 3 * K ≤ t := by
    refine le_of_mul_le_mul_right ?_ Rn
    linarith
  have fw : f + w ≤ 7 * t / 3 := by
    rw [hf, hw]
    refine (budget59 h n7).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have := mul_nonneg t0.le (show 0 ≤ n - 7 by linarith)
    linarith
  have Yb : Y ≤ b * (1 + r) := hY ▸ mul_le_mul_of_nonneg_right h.yb R0.le
  have xn : x * n ≤ Y := by
    have := h.H1
    have := mul_pos x0 t0
    linarith
  have x207 : x ≤ 207 / 100 := by
    refine le_of_mul_le_mul_right (a := n) ?_ n0
    linarith
  have Bpos : 0 < b - (n + t) := h.B0
  have B107 : b - (n + t) ≤ 107 / 100 * n := by
    have := mul_nonneg (show 0 ≤ b by linarith [h.b1]) r0.le
    linarith
  have Wn : (n - v) * (1 - l) = n - w := by rw [hw]; ring
  have nw : 0 ≤ n - w := by linarith
  have B65 : 65 / 100 * (b - (n + t)) ≤ n - x := by linarith
  have h60 : (n - w) * (165 / 100 + x) ≤ x * (1 + beta) * (1 + K) + Hh n y x t r * (K + l) := by
    have h15 := h.fifteen
    dsimp only at h15
    rw [Wn, show beta - n + beta * r = Ff n beta r from rfl, ← hK, show y * (1 + r) - x * (n + t) - t = Hh n y x t r from rfl] at h15
    have J1 : (b - (n + t)) * (165 / 100 + x) ≤ (1 + x) * (b - (n + t)) + (n - x + y * r) := by
      have := mul_pos y0 r0
      linarith
    have h1 := mul_le_mul_of_nonneg_left J1 nw
    refine le_of_mul_le_mul_left ?_ Bpos
    linarith
  have aK : (1 + beta) * K = f + f * K := by
    have e1 : (1 + beta) * (1 + r) = 1 + r + n + Ff n beta r := by unfold Ff; ring
    refine mul_right_cancel₀ R0.ne' ?_
    have e2 : (1 + beta) * K * (1 + r) = K * ((1 + beta) * (1 + r)) := by ring
    have e3 : (f + f * K) * (1 + r) = f * (1 + r) * (1 + K) := by ring
    rw [e2, e1, e3, ← eF]; rw [eF']; ring
  have Df : beta - n ≤ f := by
    rw [hf, le_div_iff₀ R0]
    have := mul_le_mul_of_nonneg_right (show beta - n ≤ beta by linarith) r0.le
    unfold Ff; linarith
  have lw : l * n ≤ w := by
    have := mul_nonneg v0 (show 0 ≤ 1 - l by linarith [h.l1])
    rw [hw]; linarith
  obtain ⟨al, hal⟩ : ∃ al, al = 1 + 2 * f + f * K + w := ⟨_, rfl⟩
  have al0 : 0 ≤ al := by have := mul_nonneg f0.le K0.le; rw [hal]; linarith
  have h61 : 165 / 100 * n ≤ 165 / 100 * w + x * al + Hh n y x t r * (K + w / n) := by
    have h1 : x * (1 + beta) * (1 + K) ≤ x * (1 + n + 2 * f + f * K) := by
      have e : x * (1 + beta) * (1 + K) = x * (1 + beta + (1 + beta) * K) := by ring
      rw [e, aK]
      exact mul_le_mul_of_nonneg_left (by linarith) x0.le
    have h2 : Hh n y x t r * (K + l) ≤ Hh n y x t r * (K + w / n) := by
      have : l ≤ w / n := by rw [le_div_iff₀ n0]; exact lw
      exact mul_le_mul_of_nonneg_left (by linarith) h.H0.le
    rw [hal]; linarith
  have nK : (n + t) * K ≤ 2 * f := by
    refine le_of_mul_le_mul_right (a := 1 + r) ?_ R0
    have h1 : (n + t) * (1 + r) ≤ 2 * (1 + r + n) := by
      have h2 := mul_le_mul_of_nonneg_right t1.le R0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 K0.le
    have e : K * (2 * (1 + r + n)) = 2 * f * (1 + r) := by
      rw [show K * (2 * (1 + r + n)) = 2 * (K * (1 + r + n)) by ring, ← eF', eF]; ring
    linarith
  have tw : (n + t) * (w / n) ≤ w + 1 / 3 := by
    have e : (n + t) * (w / n) = w + t * w / n := by field_simp
    have : t * w / n ≤ 1 / 3 := by
      rw [div_le_iff₀ n0]
      have h1 := mul_le_mul_of_nonneg_right t1.le w0
      linarith
    linarith
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = (Y - t) / (n + t) := ⟨_, rfl⟩
  have nt : 0 < n + t := by linarith
  have eH : Hh n y x t r = (n + t) * (x1 - x) := by
    have e : (n + t) * x1 = Y - t := by rw [hx1, mul_div_cancel₀ _ nt.ne']
    unfold Hh; rw [mul_sub, e, hY]; ring
  have xx : 0 ≤ x1 - x := by
    refine nonneg_of_mul_nonneg_right (a := n + t) ?_ nt
    rw [← eH]; exact h.H0.le
  have h62 : 165 / 100 * n ≤ 165 / 100 * w + x1 * al := by
    have h1 : (n + t) * (K + w / n) ≤ al := by
      have := mul_nonneg f0.le K0.le
      rw [mul_add, hal]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 xx
    rw [eH] at h61
    linarith
  have fK : f * K ≤ f / 3 := by
    have := mul_le_mul_of_nonneg_left (show K ≤ 1 / 3 by linarith) f0.le
    linarith
  have al2 : al ≤ 1 + 7 / 3 * f + w := by rw [hal]; linarith
  have fin : ∀ X : ℝ, x1 ≤ X → 12375 / 10000 ≤ X → 165 / 100 * n ≤ X * (1 + 49 * t / 9) := fun X h1 h2 => by
    have X0 : 0 ≤ X := by linarith
    have h3 := mul_le_mul h1 al2 al0 X0
    have h4 := mul_le_mul_of_nonneg_right (show 165 / 100 ≤ 4 / 3 * X by linarith) w0
    have h5 := mul_le_mul_of_nonneg_left fw X0
    linarith
  have x1Y : x1 ≤ (207 / 100 * n - t) / (n + t) := by
    rw [hx1]; exact div_le_div_of_nonneg_right (by linarith) nt.le
  rcases le_total n 9 with n9 | n9
  · have h1 : x1 ≤ 207 / 100 - 307 / 1000 * t := by
      refine x1Y.trans ?_
      rw [div_le_iff₀ nt]
      have := mul_nonneg t0.le (show 0 ≤ 10 - (n + t) by linarith)
      linarith
    have h2 := fin _ h1 (by linarith)
    have h3 : (207 / 100 - 307 / 1000 * t) * (1 + 49 * t / 9) ≤ 1137 / 100 := by
      nlinarith only [mul_nonneg (sub_nonneg.2 t1.le) t0.le, t1]
    linarith
  · have h1 : x1 ≤ 207 / 100 := by
      refine x1Y.trans ?_
      rw [div_le_iff₀ nt]
      linarith
    have h2 := fin _ h1 (by norm_num)
    linarith

/-- The cutoffs. -/
theorem cutoffs (h : Large n y beta b x t p r v l) :
    1 / 2 < n ∧ n < 7 ∧ n < beta ∧ beta < 2 * n + n ^ 2 ∧ beta < 63 ∧ 1 < y ∧ y ≤ b ∧
      b < n * beta + beta * (1 + n) / (1 + beta) ∧ b < 449 := by
  have h1 := n_gt h
  have h2 := n_lt h
  have h3 := beta51 h
  have h4 : beta < 63 := by nlinarith only [h3, h2, h.n0]
  have h5 := b50' h
  have h6 : beta * (1 + n) / (1 + beta) < 8 := by
    rw [div_lt_iff₀ (by linarith [h.beta0])]
    have := mul_le_mul_of_nonneg_left (show 1 + n ≤ 8 by linarith) h.beta0.le
    linarith
  have h7 : n * beta ≤ 7 * 63 := mul_le_mul h2.le h4.le h.beta0.le (by norm_num)
  exact ⟨h1, h2, by linarith [h.D0], h3, h4, h.y1, h.yb, h5, by linarith⟩

/-! ## Ranges for the other letters -/

theorem t_ge (h : Large n y beta b x t p r v l) : y * Cc y b x * (beta - n) / (b * x * (n + y)) ≤ t := by
  have y0 : 0 < y := lt_trans one_pos h.y1
  have b0 : 0 < b := by linarith [h.b1]
  have ny : 0 < n + y := by linarith [h.n0]
  have lm := lam0 h
  have h1 : lam n y b x r * Ff n beta r ≤ t := by
    have h2 := row54' h
    have h3 : 0 ≤ lam n y b x r * (1 + r + n) * l := mul_nonneg (mul_nonneg lm.le (by linarith [h.r0, h.n0])) h.l0
    have h4 : 0 ≤ beta * v / b := div_nonneg (mul_nonneg h.beta0.le h.v0) b0.le
    linarith
  refine le_trans ?_ h1
  have h5 : (beta - n) / (n + y) ≤ Ff n beta r / (n + y * (1 + r)) := by
    rw [div_le_div_iff₀ ny h.N0]
    have : 0 ≤ r * (beta * (n + y) - (beta - n) * y) := by
      refine mul_nonneg h.r0.le ?_
      have := mul_nonneg h.beta0.le h.n0.le
      have := mul_nonneg h.n0.le y0.le
      linarith
    unfold Ff; linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ y * Cc y b x / (b * x) from
    div_nonneg (mul_nonneg y0.le h.C0.le) (mul_nonneg b0.le h.x0.le))
  have N0 := h.N0.ne'
  have x0 := h.x0.ne'
  have e1 : y * Cc y b x * (beta - n) / (b * x * (n + y)) = y * Cc y b x / (b * x) * ((beta - n) / (n + y)) := by
    rw [div_mul_div_comm]
  have e2 : lam n y b x r * Ff n beta r = y * Cc y b x / (b * x) * (Ff n beta r / (n + y * (1 + r))) := by
    unfold lam; rw [div_mul_eq_mul_div, div_mul_div_comm]
  rw [e1, e2]; exact h6

/-- `g = (n - x) / (beta - n)`: from the twelfth inequality, `c (n - x) ≤ c x (1 + a) D`. -/
theorem gap_le (h : Large n y beta b x t p r v l) : n - x ≤ x * (2 + beta) * (beta - n) := by
  have y0 : 0 < y := lt_trans one_pos h.y1
  have y10 : 0 < y - 1 := by linarith [h.y1]
  have x0 := h.x0
  have n0 := h.n0
  have beta0 := h.beta0
  have a0 : 0 < 1 + beta := by linarith
  have D0 := h.D0
  have T0 : 0 < 1 + x := by linarith
  have h12 := h.twelve
  dsimp only at h12
  rw [show (1 + x) * (b - (n + t)) + (n - x + y * r) = Jj n y b x t r from rfl,
    show beta - n + beta * r = Ff n beta r from rfl] at h12
  obtain ⟨L, hL⟩ : ∃ L, L = min (beta + y) (y * (1 + (1 + r) / n)) := ⟨_, rfl⟩
  rw [← hL] at h12
  have yL : y ≤ L := by
    rw [hL]; refine le_min (by linarith) ?_
    have := mul_nonneg y0.le (div_nonneg (show 0 ≤ 1 + r by linarith [h.r0]) n0.le)
    linarith
  have L0 : 0 < L := lt_of_lt_of_le y0 yL
  have B0 := h.B0
  have d0 : 0 < n - v := by linarith [h.vn]
  obtain ⟨B, hB⟩ : ∃ B, B = b - (n + t) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = n - v := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = beta - n - y * r := ⟨_, rfl⟩
  rw [← hB, ← hd, ← he] at h12
  rw [← hB] at B0; rw [← hd] at d0
  have e0 : 0 < e := he ▸ h.e0
  have J0 : 0 ≤ Jj n y b x t r := h.J0.le
  have Z0 : 0 ≤ B * L + d * (y - 1) := add_nonneg (mul_nonneg B0.le L0.le) (mul_nonneg d0.le y10.le)
  rw [max_eq_right Z0] at h12
  have h1 : (x * (1 + beta) * d * e - Jj n y b x t r * y * Ff n beta r + x * (1 + beta) * (B * L + d * (y - 1)) * (e / (1 + x))) / L
      ≤ x * (1 + beta) * (n + B) * (beta - n) := by
    rw [div_le_iff₀ L0]
    have h2 : 0 ≤ Jj n y b x t r * y * Ff n beta r := mul_nonneg (mul_nonneg J0 y0.le) h.F0.le
    have h3 : (d * (x + y) + B * L) / (1 + x) ≤ (n + B) * L := by
      rw [div_le_iff₀ T0]
      have h4 : d * (x + y) ≤ n * (L * (1 + x)) := by
        refine mul_le_mul (by rw [hd]; linarith [h.v0]) ?_ (by linarith) n0.le
        have h5 := mul_le_mul_of_nonneg_right yL T0.le
        have := mul_nonneg x0.le (show 0 ≤ y - 1 from y10.le)
        linarith
      have := mul_nonneg (mul_nonneg B0.le L0.le) x0.le
      linarith
    have e1 : x * (1 + beta) * d * e + x * (1 + beta) * (B * L + d * (y - 1)) * (e / (1 + x))
        = x * (1 + beta) * e * ((d * (x + y) + B * L) / (1 + x)) := by
      field_simp; ring
    have h6 : x * (1 + beta) * e * ((d * (x + y) + B * L) / (1 + x)) ≤ x * (1 + beta) * (beta - n) * ((n + B) * L) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (mul_nonneg x0.le a0.le)) h3 ?_ ?_
      · have := mul_pos y0 h.r0; linarith
      · exact div_nonneg (add_nonneg (mul_nonneg d0.le (by linarith)) (mul_nonneg B0.le L0.le)) T0.le
      · exact mul_nonneg (mul_nonneg x0.le a0.le) D0.le
    linarith
  have c0 : 0 < b - t := by linarith
  refine le_of_mul_le_mul_left (a := b - t) ?_ c0
  have h7 : 0 ≤ n * y * r := mul_nonneg (mul_nonneg n0.le y0.le) h.r0.le
  have ec : n + B = b - t := by rw [hB]; ring
  rw [ec] at h1
  have Bc : B ≤ b - t := by linarith
  have h8 := mul_le_mul_of_nonneg_right Bc (mul_nonneg x0.le D0.le)
  linarith

theorem g_range (h : Large n y beta b x t p r v l) :
    -1 < (n - x) / (beta - n) ∧ (n - x) / (beta - n) ≤ x * (2 + beta) ∧ (n - x) / (beta - n) < 4095 := by
  have D0 := h.D0
  have h1 : (n - x) / (beta - n) ≤ x * (2 + beta) := by
    rw [div_le_iff₀ D0]; exact gap_le h
  refine ⟨?_, h1, lt_of_le_of_lt h1 ?_⟩
  · rw [lt_div_iff₀ D0]; linarith [h.xbeta]
  · have h2 := (cutoffs h).2.2.2.2.1
    have := mul_lt_mul'' (h.xbeta.trans h2) (show 2 + beta < 65 by linarith) h.x0.le (by linarith [h.beta0])
    linarith

theorem x_ge (h : Large n y beta b x t p r v l) : b - t ≤ x * (1 + n + (1 + beta) * n) := by
  have h1 := J49 h
  unfold Jj at h1
  have yr : 0 ≤ y * r := mul_nonneg (le_trans zero_le_one h.y1.le) h.r0.le
  have x0 := h.x0
  have h2 : (1 + x) * (b - t) ≤ x * (1 + n + (1 + beta) * n) := by linarith
  have h3 : 0 ≤ x * (b - t) := mul_nonneg x0.le (by linarith [h.B0', h.n0])
  linarith

/-! ## H4 -/

/-- (64): the far cut without a division by `b - y`, in two branches. -/
theorem H4_64 (h : Large n y beta b x t p r v l) :
    let Z := (b - t) * (y - 1) + (b - 1) * y * r
    let D := beta - n; let G := b - y; let a := 1 + beta; let m := n + t
    let A := (1 + r + p * t) / (1 + p * b) - r * (x - p * y) / (p * (1 + x))
    (1 - p * beta) * (Z - D * G) ≤ a * (r + p * D) * G ∨
      0 < m * G + Z - D * G ∧ (A - t) * (Z - D * G) ≤ m * G * (1 + D - A) := by
  intro Z D G a m A
  have eJ : (b - 1) * (y * (1 + r) - t) + (2 * (n + t) - (1 + beta)) * (b - y) = m * G + Z - D * G := by
    simp only [Z, D, G, m]; ring
  have h4 := h.farCut h.y1
  unfold FarCutFails at h4
  dsimp only at h4
  rcases h4 with h4 | ⟨h4, h5⟩
  · left
    have e : (1 - p * beta) * ((b - 1) * (y * (1 + r) - t) + (n + t) * (b - y)) - (1 + beta) * (1 + r - p * n) * (b - y)
        = (1 - p * beta) * (Z - D * G) - a * (r + p * D) * G := by
      simp only [Z, D, G, a]; ring
    linarith
  · right
    rw [eJ] at h4 h5
    refine ⟨h4, ?_⟩
    have b0 : 0 < b := by linarith [h.b1]
    have P0 : 0 < 1 + p * b := by have := mul_pos h.p0 b0; linarith
    have Q0 : 0 < p * (1 + x) := mul_pos h.p0 (by linarith [h.x0])
    have e : p * (1 + x) * (1 + r + p * t - (1 + p * b) * t) - (1 + p * b) * r * (x - p * y)
        = p * (1 + x) * (1 + p * b) * (A - t) := by
      have := h.p0.ne'
      have : 1 + x ≠ 0 := by linarith [h.x0]
      have := P0.ne'
      simp only [A]; field_simp; ring
    rw [e] at h5
    have h6 : (A - t) * (m * G + Z - D * G) ≤ m * (a - m) * G := by
      refine le_of_mul_le_mul_left ?_ (mul_pos Q0 P0)
      simp only [a, m, G] at h5 ⊢
      linarith
    have e2 : a - m = 1 + D - t := by simp only [a, m, D]; ring
    rw [e2] at h6
    linarith

/-! ## The reduced system -/

/-- The bound for `p / D`. -/
def piMax (n y D g : ℝ) : ℝ :=
  (1 + g) / max ((1 + (n + D)) * (n - g * D)) (D * (1 + g) * max (n + D) (max (y / (n - g * D)) (n - g * D)))

/-- `l / D` from the fifteenth inequality, as an equation: the numerator. -/
def lamNum (n y b D g tau nu rho : ℝ) : ℝ :=
  let x := n - g * D; let B := b - n - D * tau; let J := (1 + x) * B + D * (g + y * rho)
  let H := y * (1 + D * rho) - x * (n + D * tau) - D * tau
  g * (n + B * (1 + D)) + n * y * rho - n * B - nu * J
    - B * (1 + (n + D) * rho) * (x * (1 + (n + D)) + H) / (1 + D * rho + n)

/-- The least value of `l / D`. -/
def lamMin (n y b D g tau nu rho : ℝ) : ℝ :=
  let x := n - g * D; let B := b - n - D * tau; let J := (1 + x) * B + D * (g + y * rho)
  let H := y * (1 + D * rho) - x * (n + D * tau) - D * tau
  max 0 (lamNum n y b D g tau nu rho) / ((n - D * nu) * J + B * H)

/-- The inequalities in `n y b D g tau nu rho`. Here `beta = n + D`, `x = n - g D`, `t = D tau`, `v = D nu`, `r = D rho`,
`l = D lam` with `lam` the least value allowed by (15), and `p` has been removed. -/
structure Reduced2 (n y b D g tau nu rho : ℝ) : Prop where
  n_gt : 1 / 2 < n
  n_lt : n < 7
  y1 : 1 < y
  yb : y ≤ b
  D0 : 0 < D
  D_lt : D < n ^ 2 + n
  b_lt : (1 + (n + D)) * b < (n + D) * (1 + n + (1 + (n + D)) * n)
  x0 : 0 < n - g * D
  g_gt : -1 < g
  g_le : g ≤ (n - g * D) * (2 + (n + D))
  tau0 : 0 < tau
  tau_ge : y * Cc y b (n - g * D) / (b * (n - g * D) * (n + y)) ≤ tau
  t1 : D * tau < 1
  B0 : n + D * tau < b
  tau_le : tau ≤ n * piMax n y D g
  nu0 : 0 ≤ nu
  nu_le : nu * (n + D) ≤ b * tau
  d0 : D * nu < n
  rho0 : 0 < rho
  rho_lt : y * rho < 1
  H1 : (n - g * D) * (n + D * tau) + D * tau < y * (1 + D * rho)
  lam1 : D * lamMin n y b D g tau nu rho < 1
  J49 : Jj n y b (n - g * D) (D * tau) (D * rho) ≤ (n - g * D) * (1 + (n + D)) * n
  s29 :
    let x := n - g * D; let beta := n + D; let R := 1 + D * rho
    y * Cc y b x + Hh n y x (D * tau) (D * rho) * (n + y * R) / (R + n) + x * (1 + beta) * n * (beta + y) * (rho / (1 + beta * rho))
      ≤ x * (1 + beta) * n * (1 + (y - 1) / (R + n))
  r7 :
    let x := n - g * D; let beta := n + D; let R := 1 + D * rho; let d := n - D * nu; let lm := lamMin n y b D g tau nu rho
    let W := d * (1 - D * lm); let J := Jj n y b x (D * tau) (D * rho); let H := Hh n y x (D * tau) (D * rho)
    let f1 := 1 + beta * rho; let A1 := y * f1 + nu * (beta + y) + (y * (d + R) + D * nu) * lm
    (n * J * A1 - y * d * H * (f1 + (R + n) * lm)) / (x * (n + y * R)) + (1 + beta) * d * nu + D * (tau + nu) ^ 2 * (beta + D * lm)
      ≤ b * (tau + nu) * W
  r12 :
    let x := n - g * D; let beta := n + D; let R := 1 + D * rho; let d := n - D * nu; let B := b - (n + D * tau); let c := b - D * tau
    let J := Jj n y b x (D * tau) (D * rho); let L := min (beta + y) (y * (1 + R / n))
    c * (1 + g) ≤ c - n * y * rho + B * x
      + (x * (1 + beta) * d * (1 - y * rho) - J * y * (1 + beta * rho) + x * (1 + beta) * (B * L + d * (y - 1)) * ((1 - y * rho) / (1 + x))) / L
  r16 :
    let beta := n + D; let R := 1 + D * rho; let d := n - D * nu; let lm := lamMin n y b D g tau nu rho
    let W := d * (1 - D * lm); let h := beta + D * lm; let E1 := 1 + beta * rho + nu + (R + d) * lm; let q := piMax n y D g
    tau * (n + D * tau) * (E1 - D * q * nu * h) ≤ (R - D * tau) * (tau + nu) * (q * b * W - E1 - D * q * tau * h)
  H4 :
    let x := n - g * D; let beta := n + D; let t := D * tau; let r := D * rho; let P := D * piMax n y D g
    let Z := (b - t) * (y - 1) + (b - 1) * y * r; let G := b - y; let a := 1 + beta; let m := n + t
    let A := (1 + r + P * t) / (1 + P * b) - rho * (x / max ((1 + beta * rho) / (b * n)) (tau / n) - D * y) / (1 + x)
    (1 - P * beta) * (Z - D * G) ≤ a * (r + P * D) * G ∨
      0 < m * G + Z - D * G ∧ (A - t) * (Z - D * G) ≤ m * G * (1 + D - A)

set_option maxHeartbeats 1000000 in
theorem reduced2_of_large {n y b D g tau nu rho p l : ℝ}
    (h : Large n y (n + D) b (n - g * D) (D * tau) p (D * rho) (D * nu) l) : Reduced2 n y b D g tau nu rho := by
  obtain ⟨beta, hbeta⟩ : ∃ beta, beta = n + D := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = n - g * D := ⟨_, rfl⟩
  have eD : n + D - n = D := by ring
  have D0 : 0 < D := eD ▸ h.D0
  have y0 : 0 < y := lt_trans one_pos h.y1
  have n0 := h.n0
  have x0 := h.x0
  have p0 := h.p0
  have beta0 := h.beta0
  have b0 : 0 < b := by linarith [h.b1]
  have tau0 : 0 < tau := pos_of_mul_pos_right h.t0 D0.le
  have rho0 : 0 < rho := pos_of_mul_pos_right h.r0 D0.le
  have nu0 : 0 ≤ nu := nonneg_of_mul_nonneg_right h.v0 D0
  have eU : n + D - (n - g * D) = D * (1 + g) := by ring
  have g1 : 0 < 1 + g := pos_of_mul_pos_right (eU ▸ sub_pos.2 h.xbeta) D0.le
  have rho_lt : y * rho < 1 := by
    have h1 := h.e0
    refine lt_of_mul_lt_mul_left (a := D) ?_ D0.le
    linarith
  -- the bound for `p`
  obtain ⟨q, hq⟩ : ∃ q, q = piMax n y D g := ⟨_, rfl⟩
  have pq : p < D * q := by
    have U22 := h.U22
    have xpy := h.xpy
    have xb := h.xbeta
    have pb := h.pbeta
    rw [eU] at U22
    have den : 0 < max ((1 + (n + D)) * (n - g * D)) (D * (1 + g) * max (n + D) (max (y / (n - g * D)) (n - g * D))) :=
      lt_max_of_lt_left (mul_pos (by linarith) x0)
    have pm : p * max (n + D) (max (y / (n - g * D)) (n - g * D)) < 1 := by
      rw [mul_max_of_nonneg _ _ p0.le, mul_max_of_nonneg _ _ p0.le]
      refine max_lt pb (max_lt ?_ ?_)
      · rw [mul_div_assoc', div_lt_one x0]; exact xpy
      · exact lt_trans (mul_lt_mul_of_pos_left xb p0) pb
    have e : D * q = D * (1 + g) / max ((1 + (n + D)) * (n - g * D)) (D * (1 + g) * max (n + D) (max (y / (n - g * D)) (n - g * D))) := by
      rw [hq]; unfold piMax; rw [mul_div_assoc]
    rw [e, lt_div_iff₀ den, mul_max_of_nonneg _ _ p0.le]
    refine max_lt (by linarith) ?_
    have := mul_lt_mul_of_pos_left pm (mul_pos D0 g1)
    linarith
  obtain ⟨pp, hpp⟩ : ∃ pp, p = D * pp := ⟨p / D, by field_simp⟩
  have pp0 : 0 < pp := pos_of_mul_pos_right (hpp ▸ p0) D0.le
  have ppq : pp < q := lt_of_mul_lt_mul_left (hpp ▸ pq) D0.le
  have tau_n : tau ≤ n * pp := by
    have h1 := h.H2
    rw [hpp] at h1
    refine le_of_mul_le_mul_left ?_ D0
    linarith
  have f1b : 1 + (n + D) * rho < pp * b * n := by
    have h1 := h.Fpbn
    rw [hpp] at h1
    refine lt_of_mul_lt_mul_left (a := D) ?_ D0.le
    linarith
  -- `l`
  have B0 : 0 < b - (n + D * tau) := h.B0
  have d0 : 0 < n - D * nu := sub_pos.2 h.vn
  have H0 := h.H0
  have J0 : 0 < Jj n y b (n - g * D) (D * tau) (D * rho) := h.J0
  have Rn : 0 < 1 + D * rho + n := by linarith [h.r0]
  obtain ⟨lm, hlm⟩ : ∃ lm, lm = lamMin n y b D g tau nu rho := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = Jj n y b (n - g * D) (D * tau) (D * rho) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = Hh n y (n - g * D) (D * tau) (D * rho) := ⟨_, rfl⟩
  have eJ : (1 + (n - g * D)) * (b - n - D * tau) + D * (g + y * rho) = J := by rw [hJ]; unfold Jj; ring
  have eH : y * (1 + D * rho) - (n - g * D) * (n + D * tau) - D * tau = H := by rw [hH]; rfl
  have den : 0 < (n - D * nu) * J + (b - n - D * tau) * H :=
    add_pos (mul_pos d0 (hJ ▸ J0)) (mul_pos (by linarith) (hH ▸ H0))
  have lm0 : 0 ≤ lm := by
    rw [hlm]; unfold lamMin; dsimp only; rw [eJ, eH]
    exact div_nonneg (le_max_left _ _) den.le
  have Dlm : D * lm ≤ l := by
    have h15 := h.fifteen
    dsimp only at h15
    rw [show (1 + (n - g * D)) * (b - (n + D * tau)) + (n - (n - g * D) + y * (D * rho)) = J by rw [hJ]; rfl,
      show y * (1 + D * rho) - (n - g * D) * (n + D * tau) - D * tau = H by rw [hH]; rfl] at h15
    have key : (n - D * nu) * J - (b - n - D * tau) * ((n - g * D) * (1 + (n + D)) * (1 + (n + D - n + (n + D) * (D * rho)) / (1 + D * rho + n))
          + H * ((n + D - n + (n + D) * (D * rho)) / (1 + D * rho + n))) = D * lamNum n y b D g tau nu rho := by
      unfold lamNum; dsimp only; rw [eJ, eH]
      have := Rn.ne'
      field_simp
      rw [← eJ]; ring
    have h1 : D * lamNum n y b D g tau nu rho ≤ l * ((n - D * nu) * J + (b - n - D * tau) * H) := by
      rw [← key]
      rw [show b - (n + D * tau) = b - n - D * tau by ring] at h15
      linarith
    rw [hlm]; unfold lamMin; dsimp only; rw [eJ, eH, mul_div_assoc', div_le_iff₀ den, mul_max_of_nonneg _ _ D0.le, mul_zero]
    exact max_le (mul_nonneg h.l0 den.le) h1
  have l0 := h.l0
  have l1 := h.l1
  refine
    { n_gt := n_gt h, n_lt := n_lt h, y1 := h.y1, yb := h.yb, D0 := D0, D_lt := eD ▸ D51 h, b_lt := b50 h, x0 := x0,
      g_gt := by linarith, g_le := ?_, tau0 := tau0, tau_ge := ?_, t1 := t_lt_one h, B0 := h.B0',
      tau_le := hq ▸ le_trans tau_n (mul_le_mul_of_nonneg_left ppq.le n0.le), nu0 := nu0, nu_le := ?_,
      d0 := h.vn, rho0 := rho0, rho_lt := rho_lt, H1 := h.H1, lam1 := hlm ▸ lt_of_le_of_lt Dlm l1,
      J49 := J49 h, s29 := ?_, r7 := ?_, r12 := ?_, r16 := ?_, H4 := ?_ }
  · have h1 := gap_le h
    rw [eD] at h1
    refine le_of_mul_le_mul_left ?_ D0
    linarith
  · have h1 := t_ge h
    rw [eD] at h1
    have e : y * Cc y b (n - g * D) * D / (b * (n - g * D) * (n + y))
        = D * (y * Cc y b (n - g * D) / (b * (n - g * D) * (n + y))) := by ring
    rw [e] at h1
    exact le_of_mul_le_mul_left h1 D0
  · have h1 := h.ten
    refine le_of_mul_le_mul_left ?_ D0
    linarith
  · intro x' beta' R'
    have h1 := row48 h
    have eF : Ff n (n + D) (D * rho) = D * (1 + (n + D) * rho) := by unfold Ff; ring
    have f10 : 0 < 1 + (n + D) * rho := by have := mul_pos beta0 rho0; linarith
    have e : (n - g * D) * (1 + (n + D)) * n * (n + D + y) * (D * rho) / Ff n (n + D) (D * rho)
        = (n - g * D) * (1 + (n + D)) * n * (n + D + y) * (rho / (1 + (n + D) * rho)) := by
      rw [eF]; have := D0.ne'; have := f10.ne'; field_simp
    rw [e] at h1
    exact h1
  · dsimp only
    rw [← hlm, ← hJ, ← hH]
    have h7 := h.seven
    dsimp only at h7
    rw [show (1 + (n - g * D)) * (b - (n + D * tau)) + (n - (n - g * D) + y * (D * rho)) = J by rw [hJ]; rfl,
      show y * (1 + D * rho) - (n - g * D) * (n + D * tau) - D * tau = H by rw [hH]; rfl,
      show n + D - n + (n + D) * (D * rho) = D * (1 + (n + D) * rho) by ring] at h7
    have HJ : H ≤ J := by
      rw [hH, hJ, J_eq]; have := h.C0; linarith
    have H0' : 0 ≤ H := hH ▸ H0.le
    have N0 := h.N0
    have r0 := h.r0
    -- lower `l` to `D lm`
    have mono : (n * J * (y * (D * (1 + (n + D) * rho)) + D * nu * (n + D + y) + (y * (n - D * nu + (1 + D * rho)) + D * nu) * (D * lm))
            - y * (n - D * nu) * H * (D * (1 + (n + D) * rho) + (1 + D * rho + n) * (D * lm))) / ((n - g * D) * (n + y * (1 + D * rho)))
          + (1 + (n + D)) * (n - D * nu) * (D * nu) + (D * tau + D * nu) ^ 2 * (n + D + D * lm)
        ≤ b * (D * tau + D * nu) * ((n - D * nu) * (1 - D * lm)) := by
      have s0 : 0 ≤ D * tau + D * nu := add_nonneg h.t0.le h.v0
      have c0 : 0 ≤ n * J * (y * (n - D * nu + (1 + D * rho)) + D * nu) - y * (n - D * nu) * H * (1 + D * rho + n) := by
        have h1 : y * (n - D * nu) * H * (1 + D * rho + n) ≤ n * J * (y * (n - D * nu + (1 + D * rho))) := by
          have h2 : (n - D * nu) * (1 + D * rho + n) ≤ n * (n - D * nu + (1 + D * rho)) := by
            have := mul_nonneg h.v0 (show 0 ≤ 1 + D * rho by linarith)
            linarith
          have h3 : H * ((n - D * nu) * (1 + D * rho + n)) ≤ J * (n * (n - D * nu + (1 + D * rho))) :=
            mul_le_mul HJ h2 (mul_nonneg d0.le Rn.le) (H0'.trans HJ)
          have := mul_le_mul_of_nonneg_left h3 y0.le
          linarith
        have := mul_nonneg (mul_nonneg n0.le (H0'.trans HJ)) h.v0
        linarith
      have h1 : (n * J * (y * (D * (1 + (n + D) * rho)) + D * nu * (n + D + y) + (y * (n - D * nu + (1 + D * rho)) + D * nu) * (D * lm))
            - y * (n - D * nu) * H * (D * (1 + (n + D) * rho) + (1 + D * rho + n) * (D * lm))) / ((n - g * D) * (n + y * (1 + D * rho)))
          ≤ (n * J * (y * (D * (1 + (n + D) * rho)) + D * nu * (n + D + y) + (y * (n - D * nu + (1 + D * rho)) + D * nu) * l)
            - y * (n - D * nu) * H * (D * (1 + (n + D) * rho) + (1 + D * rho + n) * l)) / ((n - g * D) * (n + y * (1 + D * rho))) := by
        refine div_le_div_of_nonneg_right ?_ (mul_nonneg x0.le N0.le)
        have := mul_le_mul_of_nonneg_left Dlm c0
        linarith
      have h2 : (D * tau + D * nu) ^ 2 * (n + D + D * lm) ≤ (D * tau + D * nu) ^ 2 * (n + D + l) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have h3 : b * (D * tau + D * nu) * ((n - D * nu) * (1 - l)) ≤ b * (D * tau + D * nu) * ((n - D * nu) * (1 - D * lm)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) d0.le) (mul_nonneg b0.le s0)
      linarith
    refine le_of_mul_le_mul_left ?_ D0
    refine le_trans (le_of_eq ?_) (le_trans mono (le_of_eq ?_))
    · have := N0.ne'
      have := x0.ne'
      field_simp
    · ring
  · intro x' beta' R' d' B' c' J' L'
    have h12 := h.twelve
    dsimp only at h12
    rw [show (1 + (n - g * D)) * (b - (n + D * tau)) + (n - (n - g * D) + y * (D * rho)) = J' from rfl,
      show n + D - n + (n + D) * (D * rho) = D * (1 + (n + D) * rho) by ring,
      show n + D - (n - g * D) = D * (1 + g) by ring, show n + D - n - y * (D * rho) = D * (1 - y * rho) by ring,
      show n + D - n = D by ring] at h12
    rw [show min (n + D + y) (y * (1 + (1 + D * rho) / n)) = L' from rfl,
      show b - (n + D * tau) = B' from rfl, show b - D * tau = c' from rfl, show n - D * nu = d' from rfl] at h12
    have yL : y ≤ L' := by
      refine le_min (by linarith) ?_
      have := mul_nonneg y0.le (div_nonneg (show 0 ≤ 1 + D * rho by linarith [h.r0]) n0.le)
      linarith
    have L0 : 0 < L' := lt_of_lt_of_le y0 yL
    have Z0 : 0 ≤ B' * L' + d' * (y - 1) :=
      add_nonneg (mul_nonneg B0.le L0.le) (mul_nonneg d0.le (by linarith [h.y1]))
    rw [max_eq_right Z0] at h12
    refine le_of_mul_le_mul_left ?_ D0
    refine le_trans (le_of_eq ?_) (le_trans h12 (le_of_eq ?_))
    · ring
    · simp only [x', beta']
      have := L0.ne'
      have : 1 + (n - g * D) ≠ 0 := by linarith
      field_simp
  · intro beta' R' d' lm' W h' E1 q'
    simp only [beta', R', d', lm', W, h', E1, q']
    rw [← hlm, ← hq]
    have h16 := h.sixteen
    dsimp only at h16
    have s0 : 0 < tau + nu := by linarith
    have Rt : 0 < 1 + D * rho - D * tau := by have := t_lt_one h; have := h.r0; linarith
    have tn : 0 ≤ tau * (n + D * tau) := mul_nonneg tau0.le (by have := h.t0; linarith)
    have pv : p * (D * nu) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left (show D * nu ≤ n + D by linarith [h.vn]) p0.le
      linarith [h.pbeta]
    have Dl1 : D * lm ≤ 1 := by linarith
    -- lower `l` to `D lm`
    have low : D * tau * (n + D * tau) * ((1 + D * rho - p * (D * nu)) * (n + D + D * lm) - (n - D * nu) * (1 - D * lm))
        ≤ (1 + D * rho - D * tau) * (D * tau + D * nu) * ((1 + p * b) * ((n - D * nu) * (1 - D * lm))
            - (1 + D * rho + p * (D * tau)) * (n + D + D * lm)) := by
      have h1 : D * tau * (n + D * tau) * ((1 + D * rho - p * (D * nu)) * (n + D + D * lm) - (n - D * nu) * (1 - D * lm))
          ≤ D * tau * (n + D * tau) * ((1 + D * rho - p * (D * nu)) * (n + D + l) - (n - D * nu) * (1 - l)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h.t0.le (by linarith [h.t0]))
        have h2 := mul_le_mul_of_nonneg_left Dlm (show 0 ≤ 1 + D * rho - p * (D * nu) + (n - D * nu) by
          have := h.r0; linarith)
        linarith
      have h3 : (1 + D * rho - D * tau) * (D * tau + D * nu) * ((1 + p * b) * ((n - D * nu) * (1 - l))
            - (1 + D * rho + p * (D * tau)) * (n + D + l))
          ≤ (1 + D * rho - D * tau) * (D * tau + D * nu) * ((1 + p * b) * ((n - D * nu) * (1 - D * lm))
            - (1 + D * rho + p * (D * tau)) * (n + D + D * lm)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg Rt.le (add_nonneg h.t0.le h.v0))
        have h4 := mul_le_mul_of_nonneg_left Dlm (show 0 ≤ (1 + p * b) * (n - D * nu) + (1 + D * rho + p * (D * tau)) by
          have := mul_nonneg (show 0 ≤ 1 + p * b by have := mul_pos p0 b0; linarith) d0.le
          have := mul_pos p0 h.t0
          have := h.r0
          linarith)
        linarith
      have h5 := sixteen (beta := n + D) (l := l) (b := b) (W := (n - D * nu) * (1 - l))
        (E := (1 + D * rho) * (n + D + l) - (n - D * nu) * (1 - l)) (t := D * tau) (p := p) (v := D * nu) (m := n + D * tau)
        (s := D * tau + D * nu) (R := 1 + D * rho) rfl
      have e1 : (1 + D * rho) * (n + D + l) - (n - D * nu) * (1 - l) - p * (D * nu) * (n + D + l)
          = (1 + D * rho - p * (D * nu)) * (n + D + l) - (n - D * nu) * (1 - l) := by ring
      have e2 : p * b * ((n - D * nu) * (1 - l)) - ((1 + D * rho) * (n + D + l) - (n - D * nu) * (1 - l)) - p * (D * tau) * (n + D + l)
          = (1 + p * b) * ((n - D * nu) * (1 - l)) - (1 + D * rho + p * (D * tau)) * (n + D + l) := by ring
      rw [e1, e2] at h16
      linarith
    -- divide by `D ^ 2`
    have base : tau * (n + D * tau) * ((1 + (n + D) * rho + nu + (1 + D * rho + (n - D * nu)) * lm) - D * pp * nu * (n + D + D * lm))
        ≤ (1 + D * rho - D * tau) * (tau + nu) * (pp * b * ((n - D * nu) * (1 - D * lm))
            - (1 + (n + D) * rho + nu + (1 + D * rho + (n - D * nu)) * lm) - D * pp * tau * (n + D + D * lm)) := by
      refine le_of_mul_le_mul_left ?_ (mul_pos D0 D0)
      refine le_trans (le_of_eq ?_) (le_trans low (le_of_eq ?_))
      · rw [hpp]; ring
      · rw [hpp]; ring
    have d1 : 0 < 1 + D * rho + (n - D * nu) := by have := h.r0; linarith
    have E10 : 0 < 1 + (n + D) * rho + nu + (1 + D * rho + (n - D * nu)) * lm := by
      have := mul_pos beta0 rho0
      have := mul_nonneg d1.le lm0
      linarith
    have h0 : 0 ≤ n + D + D * lm := by have := mul_nonneg D0.le lm0; linarith
    have Lpos : 0 ≤ (1 + (n + D) * rho + nu + (1 + D * rho + (n - D * nu)) * lm) - D * pp * nu * (n + D + D * lm) := by
      have e : (1 + (n + D) * rho + nu + (1 + D * rho + (n - D * nu)) * lm) - D * pp * nu * (n + D + D * lm)
          = 1 + (n + D) * rho + nu * (1 - p * (n + D)) + (1 + D * rho - p * (D * nu)) * lm + (n - D * nu) * lm := by
        rw [hpp]; ring
      rw [e]
      have := mul_pos beta0 rho0
      have := mul_nonneg nu0 (show 0 ≤ 1 - p * (n + D) by linarith [h.pbeta])
      have := mul_nonneg (show 0 ≤ 1 + D * rho - p * (D * nu) by have := h.r0; linarith) lm0
      have := mul_nonneg d0.le lm0
      linarith
    have slope : 0 ≤ b * ((n - D * nu) * (1 - D * lm)) - D * tau * (n + D + D * lm) := by
      have h1 := nonneg_of_mul_nonneg_right (le_trans (mul_nonneg tn Lpos) base) (mul_pos Rt s0)
      refine nonneg_of_mul_nonneg_right (a := pp) ?_ pp0
      linarith
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ppq.le slope) (mul_nonneg Rt.le s0.le)
    have h2 : tau * (n + D * tau) * (D * pp * nu * (n + D + D * lm)) ≤ tau * (n + D * tau) * (D * q * nu * (n + D + D * lm)) := by
      refine mul_le_mul_of_nonneg_left ?_ tn
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ppq.le D0.le) nu0) h0
    linarith
  · intro x' beta' t' r' P Z G a m A
    have q0 : 0 < q := pp0.trans ppq
    have h64 := H4_64 h
    dsimp only at h64
    rw [show n + D - n = D by ring] at h64
    have P0 : 0 < P := by simp only [P]; rw [← hq]; exact mul_pos D0 q0
    have pP : p ≤ P := by simp only [P]; rw [← hq]; exact pq.le
    rcases h64 with h1 | ⟨h1, h2⟩
    · left
      have G0 : 0 ≤ G := sub_nonneg.2 h.yb
      have t0 : 0 < t' := h.t0
      have r0 : 0 < r' := h.r0
      have PB : P * beta' ≤ 1 := by
        simp only [P, beta']; rw [← hq]
        have den : 0 < max ((1 + (n + D)) * (n - g * D)) (D * (1 + g) * max (n + D) (max (y / (n - g * D)) (n - g * D))) :=
          lt_max_of_lt_left (mul_pos (by linarith) x0)
        unfold piMax at hq
        rw [hq, mul_div_assoc', div_mul_eq_mul_div, div_le_one den]
        refine le_max_of_le_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg D0.le g1.le))
      have a0 : 0 ≤ a := by simp only [a, beta']; linarith
      have rhs : a * (r' + p * D) * G ≤ a * (r' + P * D) * G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_right pP D0.le; linarith) a0) G0
      rcases le_total (Z - D * G) 0 with hz | hz
      · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 PB) hz) ?_
        exact mul_nonneg (mul_nonneg a0 (add_nonneg r0.le (mul_nonneg P0.le D0.le))) G0
      · have h3 : (1 - P * beta') * (Z - D * G) ≤ (1 - p * beta') * (Z - D * G) :=
          mul_le_mul_of_nonneg_right (by have := mul_le_mul_of_nonneg_right pP beta0.le; simp only [beta']; linarith) hz
        exact le_trans h3 (le_trans h1 rhs)
    · right
      refine ⟨h1, ?_⟩
      obtain ⟨p0', hp0'⟩ : ∃ z, z = max ((1 + (n + D) * rho) / (b * n)) (tau / n) := ⟨_, rfl⟩
      have pp_ge : p0' ≤ pp := by
        rw [hp0']
        refine max_le ?_ ?_
        · rw [div_le_iff₀ (mul_pos b0 n0)]; linarith
        · rw [div_le_iff₀ n0]; linarith
      have p00 : 0 < p0' := by rw [hp0']; exact lt_max_of_lt_right (div_pos tau0 n0)
      have T0 : 0 < 1 + (n - g * D) := by linarith
      have AA : A ≤ (1 + D * rho + p * (D * tau)) / (1 + p * b) - D * rho * ((n - g * D) - p * y) / (p * (1 + (n - g * D))) := by
        have e : D * rho * ((n - g * D) - p * y) / (p * (1 + (n - g * D)))
            = rho * ((n - g * D) / pp - D * y) / (1 + (n - g * D)) := by
          rw [hpp]; have := D0.ne'; have := pp0.ne'; have := T0.ne'; field_simp
        rw [e]
        simp only [A, x', t', r', beta']
        rw [← hp0']
        refine sub_le_sub ?_ ?_
        · have Pp : 0 < 1 + p * b := by have := mul_pos p0 b0; linarith
          have PP : 0 < 1 + P * b := by have := mul_pos P0 b0; linarith
          rw [div_le_div_iff₀ PP Pp]
          have h3 : 0 ≤ (P - p) * (b * (1 + D * rho) - D * tau) := by
            refine mul_nonneg (sub_nonneg.2 pP) ?_
            have h4 : D * tau ≤ b := by linarith [h.B0']
            have := mul_nonneg b0.le h.r0.le
            linarith
          linarith
        · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ rho0.le) T0.le
          have := div_le_div_of_nonneg_left x0.le p00 pp_ge
          linarith
      have h5 := mul_le_mul_of_nonneg_right AA h1.le
      linarith

/-- **A solution with `y > 1` gives `Reduced2`.** -/
theorem reduced2_of_solution (S : Shape) (M0 : Solution S) (y1 : 1 < S.y) :
    Reduced2 S.n S.y S.b (S.beta - S.n) ((S.n - S.x) / (S.beta - S.n)) (S.t / (S.beta - S.n)) (M0.v / (S.beta - S.n))
      (S.r / (S.beta - S.n)) := by
  have h := large_of_solution S M0 y1
  have D0 := h.D0.ne'
  refine reduced2_of_large (p := S.p) (l := M0.l) ?_
  have e1 : S.n + (S.beta - S.n) = S.beta := by ring
  have e2 : S.n - (S.n - S.x) / (S.beta - S.n) * (S.beta - S.n) = S.x := by rw [div_mul_cancel₀ _ D0]; ring
  rw [e1, e2, mul_div_cancel₀ _ D0, mul_div_cancel₀ _ D0, mul_div_cancel₀ _ D0]
  exact h

end MinimalityExtra.PentagonalBipyramid.LargeY
