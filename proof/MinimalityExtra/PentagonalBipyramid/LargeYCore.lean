module

public import MinimalityExtra.PentagonalBipyramid.MainCaseFiveRows
public import MinimalityExtra.PentagonalBipyramid.SmallYNoSolution
public import MinimalityExtra.PentagonalBipyramid.LargeY
public import MinimalityExtra.PentagonalBipyramid.LargeYShape

/-!
# The main case for `1 ≤ y`: the walls have the right order

* `facts`: for a solution with `1 ≤ y` and `n ≤ 7`, the bound for `b - t`, `(t - p v) (beta + l) < W`, `F < a p n` and `x (1 + r) < n`.
* `wallOrder_of_solution`: so `WallOrder` always holds, and with it the row `WallRow` of the views in the plane of a face at an apex.

Abbreviations: `a = 1 + beta`, `R = 1 + r`, `N = n + y R`, `D = beta - n`, `e = D - y r`, `F = D + beta r`, `W = (n - v) (1 - l)`, `J = (1 + x) (b - n - t) + (n - x + y r)`.
-/

@[expose] public section

open Finset Filter

namespace MinimalityExtra.PentagonalBipyramid.OpenShape

open MinimalityExtra MinimalityExtra.PentagonalBipyramid MinimalityExtra.PentagonalBipyramid.FiveRows
open MinimalityExtra.FiveWrongOrders (Loc)

/-- The three facts, with some of their consequences. -/
structure Facts (n y beta b x t p r v l : ℝ) : Prop where
  Jle : (1 + x) * ((1 + x) * (b - (n + t)) + (n - x + y * r)) * (1 + r) ≤ x * (1 + beta) * (1 + r + n)
  bt : (b - t) * (4 * (1 + r) * (1 + r + n)) ≤ (1 + beta) * (n + 2 * (1 + r)) ^ 2
  bt' : (b - t) / (1 + beta) ≤ 1 + (n / (1 + r)) ^ 2 / (4 * (1 + n / (1 + r)))
  Wt : (t - p * v) * (beta + l) < (n - v) * (1 - l)
  apn : beta - n + beta * r < (1 + beta) * p * n
  xR : x * (1 + r) < n
  Z : (1 + p) * (1 + p * b) - p ≤ 849 / 160

theorem kpos (S : Shape) (M : Solution S) : 0 < 1 + M.q - M.sig := by
  have J0 := (fiveRows S M).J0
  have W0 : 0 < (1 - M.l) * (S.n - M.v) := mul_pos (sub_pos.2 M.l1) (sub_pos.2 M.vn)
  have a0 : 0 < 1 + S.beta := by linarith [S.beta0]
  exact pos_of_mul_pos_right (W0.trans_le M.S3) (div_nonneg (mul_nonneg (mul_nonneg a0.le S.x0.le) S.B0) J0.le)

/-- `T q ≤ e`. -/
theorem q_le (S : Shape) (M : Solution S) : (1 + S.x) * M.q ≤ S.beta - S.n - S.y * S.r := by
  have U := (fiveRows S M).U22
  have h := mul_pos (mul_pos (show 0 < 1 + S.beta by linarith [S.beta0]) S.p0) S.x0
  have := mul_nonneg (show 0 ≤ S.beta - S.x by linarith) M.sig0
  linarith [M.S1]

theorem row_core (S : Shape) (M : Solution S) (y1 : 1 ≤ S.y) :
    ((1 + S.x) * (S.b - (S.n + S.t)) + (S.n - S.x + S.y * S.r)) * (S.y * (S.beta - S.n + S.beta * S.r))
      ≤ S.x * (1 + S.beta) * S.n * (S.beta - S.n - S.y * S.r + (S.y - 1) * M.q) := by
  have J0 := (fiveRows S M).J0
  obtain ⟨-, r2, -⟩ := solved J0 M.S1 M.S2 M.S4
  exact BranchRows.J_core y1 S.x0 S.r0.le S.beta0 J0.le M.q0 M.l0 M.sig0 M.v0 M.vn S.e0.le r2

/-- `t < 1`. -/
theorem t_lt (S : Shape) : S.t < 1 := by
  have h := mul_pos S.y0 S.r0
  have h1 := mul_lt_mul_of_pos_left (show S.n < S.beta by linarith [S.e0]) S.p0
  linarith [S.H2, S.pbeta]

/-- **The three facts.** -/
theorem facts (S : Shape) (M : Solution S) (y1 : 1 ≤ S.y) (n7 : S.n ≤ 7) : Facts S.n S.y S.beta S.b S.x S.t S.p S.r M.v M.l := by
  have F5 := fiveRows S M
  have x0 := S.x0
  have n0 := S.n0
  have r0 := S.r0
  have p0 := S.p0
  have t0 := S.t0
  have beta0 := S.beta0
  have R0 : 0 < 1 + S.r := by linarith
  have yr := mul_pos S.y0 r0
  have nb : S.n < S.beta := by linarith [S.e0]
  have F0 : 0 < S.beta - S.n + S.beta * S.r := by have := mul_pos beta0 r0; linarith
  have t1 := t_lt S
  have xn : S.x * S.n ≤ S.y * (1 + S.r) := by have := mul_pos x0 t0; linarith [S.H1]
  have hJ := BranchRows.J_le n0 y1 x0 beta0 R0 r0.le rfl rfl rfl F0 S.e0.le xn (q_le S M) (row_core S M y1)
  have hc := BranchRows.c_le n0 S.y0.le x0 nb.le R0 r0.le rfl hJ
  obtain ⟨k, hk⟩ : ∃ k, k = S.n / (1 + S.r) := ⟨_, rfl⟩
  have kR : k * (1 + S.r) = S.n := by rw [hk, div_mul_cancel₀ _ R0.ne']
  have k0 : 0 < k := hk ▸ div_pos n0 R0
  have kn : k ≤ S.n := by have := mul_pos k0 r0; linarith
  have hck := BranchRows.c_k R0 kR hc
  have px : S.p ≤ S.x := by have := mul_le_mul_of_nonneg_left y1 p0.le; linarith [F5.xpy]
  have pn1 : S.p * S.n < 1 := by have := mul_lt_mul_of_pos_left nb p0; linarith [S.pbeta]
  have kp : k * S.p ≤ 1 := by have := mul_le_mul_of_nonneg_right kn p0.le; linarith
  have p58 := BranchRows.p_lt beta0 p0 px S.pbeta.le F5.U22.le
  have Z := BranchRows.Z_le p0 p58 S.pbeta.le t1.le k0 (kn.trans n7) kp hck
  have S6 : S.t * (S.n + S.t) * ((1 + S.r - S.p * M.v) * (S.beta + M.l) - (S.n - M.v) * (1 - M.l))
      ≤ (1 + S.r - S.t) * (S.t + M.v) * ((1 + S.p * S.b) * ((S.n - M.v) * (1 - M.l)) - (1 + S.r + S.p * S.t) * (S.beta + M.l)) := by
    rw [mul_comm (S.n - M.v) (1 - M.l)]; exact M.S6
  have b0 : 0 < S.b := by linarith [S.b1]
  have c0 : 0 < S.b - S.t := by linarith [F5.B0]
  have bb : 0 < S.beta + S.b := by linarith
  obtain ⟨th, hth⟩ : ∃ th, th = k * S.beta / (S.beta + S.b) := ⟨_, rfl⟩
  have th1 : th * (S.beta + S.b) = k * S.beta := by rw [hth, div_mul_cancel₀ _ bb.ne']
  have th0 : 0 ≤ th := hth ▸ div_nonneg (mul_pos k0 beta0).le bb.le
  have h14 := BranchRows.pcn_ge n0 nb t0 t1 p0 r0.le rfl rfl F0 M.v0 M.vn M.l0 rfl S.pbeta.le F5.ten c0 k0 kR th1 S6
  have apn := BranchRows.apn_gt (kn.trans nb.le) t1 F0 c0 k0 (kn.trans n7) th0 th1 h14 hck
  exact ⟨hJ, hc, BranchRows.c_div n0 beta0 R0 hc, BranchRows.W_gt beta0 t0 t1 p0 b0.le (by linarith) M.v0 M.l0 S.H2 Z S6, apn,
    BranchRows.x_lt n0 x0 beta0 rfl rfl F5.U22.le apn, Z⟩

/-- **The order of the walls always holds.** -/
theorem wallOrder_of_solution (S : Shape) (M : Solution S) (y1 : 1 ≤ S.y) (n7 : S.n ≤ 7) : WallOrder S :=
  BranchRows.wall_order S.n0 S.y0.le S.x0 S.r0.le (fiveRows S M).B0 (facts S M y1 n7).xR

end MinimalityExtra.PentagonalBipyramid.OpenShape
