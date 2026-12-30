module

public import MinimalityExtra.PentagonalBipyramid.CoverRows

/-!
# The main case for `y > 1`: the eleven boxes

* `Box`: bounds for the eleven letters, in units of `2 ^ -24`.
* `boxG_of_raw`, `boxX_of_raw`: the bounds of the letters for `n0 ≤ n ≤ n1` and `d0 ≤ D ≤ d1`.
* `roots`: each solution lies in one of the eleven boxes.
* `J_main_of_boxes`: if no box contains a solution of the rows, the main case holds.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.OpenShape

open MinimalityExtra MinimalityExtra.PentagonalBipyramid MinimalityExtra.PentagonalBipyramid.FiveRows

/-- **A box**, in units of `2 ^ -24`. The letter `g` is `x` in the second form of the rows. The bounds `0 ≤ w, rho, Q, S ≤ 1` and `z ≤ 1` are the same in all boxes. -/
structure Box (n0 n1 z0 D0 D1 g0 g1 tau1 nu1 lam1 : ℝ) (n w z D g tau rho nu lam Q S : ℝ) : Prop where
  n : n0 ≤ n * 16777216 ∧ n * 16777216 ≤ n1
  w : 0 ≤ w * 16777216 ∧ w * 16777216 ≤ 16777216
  z : z0 ≤ z * 16777216 ∧ z * 16777216 ≤ 16777216
  D : D0 ≤ D * 16777216 ∧ D * 16777216 ≤ D1
  g : g0 ≤ g * 16777216 ∧ g * 16777216 ≤ g1
  tau : 0 ≤ tau * 16777216 ∧ tau * 16777216 ≤ tau1
  rho : 0 ≤ rho * 16777216 ∧ rho * 16777216 ≤ 16777216
  nu : 0 ≤ nu * 16777216 ∧ nu * 16777216 ≤ nu1
  lam : 0 ≤ lam * 16777216 ∧ lam * 16777216 ≤ lam1
  Q : 0 ≤ Q * 16777216 ∧ Q * 16777216 ≤ 16777216
  S : 0 ≤ S * 16777216 ∧ S * 16777216 ≤ 16777216

section bounds

variable {n w z D x g tau rho nu lam Q S pr b n0 n1 d0 d1 z0 G1 X0 X1 T1 V1 L1 : ℝ}

theorem w_le (D0 : 0 < D) (h : Raw' n w D x tau rho nu lam Q S pr b) : 0 ≤ w ∧ w ≤ 1 := by
  have n0 := h.n0
  have g1 := mul_nonneg (show 0 ≤ 1 + (n + D) by linarith) h.sig0
  have g2 := mul_nonneg (show 0 ≤ 1 + w * D by linarith [h.y1]) h.r0.le
  refine ⟨nonneg' D0 (by linarith [h.y1]), le_of_mul_le_mul_right ?_ D0⟩
  linarith [h.hsig]

theorem z_le (z0 : 0 < z) (hz : b * z = 1) (h : Raw' n w D x tau rho nu lam Q S pr b) : z ≤ 1 := by
  linarith [mul_le_mul_of_nonneg_right h.b1.le z0.le]

theorem rho_le (D0 : 0 < D) (h : Raw' n w D x tau rho nu lam Q S pr b) : 0 ≤ rho ∧ rho ≤ 1 := by
  refine ⟨nonneg' D0 h.r0.le, le_of_mul_le_mul_right ?_ D0⟩
  have := mul_le_mul_of_nonneg_right h.y1.le h.r0.le
  linarith [h.e0]

theorem Q_le (D0 : 0 < D) (h : Raw' n w D x tau rho nu lam Q S pr b) : 0 ≤ Q ∧ Q ≤ 1 := by
  refine ⟨nonneg' D0 h.q0, le_of_mul_le_mul_right ?_ D0⟩
  have g1 := mul_nonneg h.x0.le h.q0
  have g2 := mul_nonneg (show 0 ≤ 1 + w * D by linarith [h.y1]) h.r0.le
  linarith [h.Tq]

theorem S_le (D0 : 0 < D) (h : Raw' n w D x tau rho nu lam Q S pr b) : 0 ≤ S ∧ S ≤ 1 := by
  have n0 := h.n0
  refine ⟨nonneg' D0 h.sig0, le_of_mul_le_mul_right ?_ D0⟩
  have g1 := mul_nonneg (show 0 ≤ n + D by linarith) h.sig0
  have g2 := mul_nonneg (show 0 ≤ 1 + w * D by linarith [h.y1]) h.r0.le
  linarith [h.hsig, h.y1]

theorem z_ge (z0' : 0 ≤ z0) (zp : 0 < z) (hz : b * z = 1) (hn : n ≤ n1) (hD : D ≤ d1)
    (c : z0 * ((n1 + d1) * (1 + n1) + n1 * (n1 + d1) * (1 + (n1 + d1))) ≤ 1 + (n1 + d1)) (h : Raw' n w D x tau rho nu lam Q S pr b) : z0 ≤ z := by
  have n0 := h.n0
  have D0 := h.D0
  obtain ⟨B, hB⟩ : ∃ B, B = n1 + d1 := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be, be = n + D := ⟨_, rfl⟩
  have hb := h.b_lt
  rw [← hB] at c
  rw [← hbe] at hb
  have be0 : 0 < be := by linarith
  have bB : be ≤ B := by linarith
  have g1 : be * (1 + B) * (1 + n) ≤ B * (1 + be) * (1 + n1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
  have g2 : n * be ≤ n1 * B := mul_le_mul hn bB be0.le (by linarith)
  have g3 := mul_le_mul_of_nonneg_right g2 (mul_nonneg (show 0 ≤ 1 + be by linarith) (show 0 ≤ 1 + B by linarith))
  have g4 := mul_le_mul_of_nonneg_right hb.le (show 0 ≤ 1 + B by linarith)
  have g5 : b * (1 + B) ≤ B * (1 + n1) + n1 * B * (1 + B) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 1 + be by linarith)
    linarith
  have g6 : z0 * b ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 1 + B by linarith)
    linarith [mul_le_mul_of_nonneg_left g5 z0']
  have g7 := mul_le_mul_of_nonneg_right g6 zp.le
  linear_combination g7 - z0 * hz

/-- `(p / D) a n ≤ 2 a n + 2 n + 1`. -/
theorem pra (D0 : 0 < D) (h : Raw' n w D x tau rho nu lam Q S pr b) : pr * n * (1 + (n + D)) ≤ 2 * (1 + (n + D)) * n + 2 * n + 1 := by
  have n0 := h.n0
  refine le_of_mul_le_mul_right ?_ (mul_pos h.x0 D0)
  have g1 := mul_le_mul_of_nonneg_right h.U22.le (show 0 ≤ n by linarith)
  have g2 := mul_le_mul_of_nonneg_right h.gap (show 0 ≤ n by linarith)
  have g3 := mul_le_mul_of_nonneg_right h.x_ge D0.le
  linarith

/-- `(p / D) n ≤ 2 (n + 1)`. -/
theorem prn (D0 : 0 < D) (h : Raw' n w D x tau rho nu lam Q S pr b) : pr * n ≤ 2 * (n + 1) := by
  have n0 := h.n0
  refine le_of_mul_le_mul_right ?_ (show 0 < 1 + (n + D) by linarith)
  linarith [pra D0 h]

theorem tau_le' (D0 : 0 < D) (h : Raw' n w D x tau rho nu lam Q S pr b) : tau ≤ 2 * (n + 1) := by
  refine le_trans (le_of_mul_le_mul_right ?_ D0) (prn D0 h)
  linarith [h.H2]

theorem nu_le' (D0 : 0 < D) (h : Raw' n w D x tau rho nu lam Q S pr b) : nu ≤ (n + 1) * (2 * (n + 1)) := by
  have n0 := h.n0
  have tau0 := pos' D0 h.t0
  have be0 : 0 < n + D := by linarith
  have a0 : 0 < 1 + (n + D) := by linarith
  have g1 : (n + D) * nu ≤ b * tau := le_of_mul_le_mul_right (by linarith [h.ten]) D0
  have g2 := mul_le_mul_of_nonneg_right g1 a0.le
  have g3 := mul_le_mul_of_nonneg_right h.b_lt.le tau0.le
  have g4 : nu ≤ (n + 1) * tau := by
    refine le_of_mul_le_mul_right ?_ (mul_pos be0 a0)
    have := mul_nonneg (mul_nonneg be0.le tau0.le) D0.le
    linarith
  exact g4.trans (mul_le_mul_of_nonneg_left (tau_le' D0 h) (by linarith))

theorem lam_le' (D0 : 0 < D) (h : Raw' n w D x tau rho nu lam Q S pr b) : lam ≤ 2 * b := by
  have n0 := h.n0
  have lam0 := nonneg' D0 h.l0
  have pr0 := pos' D0 h.p0
  have b0 : 0 < b := by linarith [h.b1]
  have pb := mul_pos pr0 b0
  have d0 := sub_pos.2 h.vn
  have g1 : lam * (1 + (n - nu * D)) ≤ pr * b * (n - nu * D) := by
    refine le_of_mul_le_mul_right ?_ D0
    have u1 := mul_nonneg h.p0.le (mul_nonneg b0.le (mul_nonneg d0.le h.l0))
    have u2 := mul_nonneg h.p0.le (mul_nonneg h.t0.le (show 0 ≤ n + D + lam * D by linarith [h.l0]))
    have u3 := mul_nonneg h.r0.le h.l0
    have u4 := mul_nonneg (show 0 ≤ n + D by linarith) h.r0.le
    linarith [h.E16, h.v0]
  have g2 : 0 ≤ pr * b - lam := by
    by_contra! k
    have := mul_nonneg (neg_nonneg.2 k.le) d0.le
    linarith
  have g3 := mul_nonneg g2 h.v0
  refine le_of_mul_le_mul_right ?_ (show 0 < n + 1 by linarith)
  linarith [mul_le_mul_of_nonneg_right (prn D0 h) b0.le]

theorem tau_le (D0 : 0 < D) (hn : n ≤ n1) (hD : d0 ≤ D) (T0 : 0 ≤ T1) (c : 2 * (n1 + 1) ≤ T1 ∨ 1 ≤ T1 * d0)
    (h : Raw' n w D x tau rho nu lam Q S pr b) : 0 ≤ tau ∧ tau ≤ T1 := by
  refine ⟨(pos' D0 h.t0).le, ?_⟩
  rcases c with c | c
  · linarith [tau_le' D0 h]
  · refine le_of_mul_le_mul_right ?_ D0
    linarith [h.t1, mul_le_mul_of_nonneg_left hD T0]

theorem nu_le (D0 : 0 < D) (hn : n ≤ n1) (hD : d0 ≤ D) (V0 : 0 ≤ V1) (c : (n1 + 1) * (2 * (n1 + 1)) ≤ V1 ∨ n1 ≤ V1 * d0)
    (h : Raw' n w D x tau rho nu lam Q S pr b) : 0 ≤ nu ∧ nu ≤ V1 := by
  have n0 := h.n0
  refine ⟨nonneg' D0 h.v0, ?_⟩
  rcases c with c | c
  · have := mul_le_mul (show n + 1 ≤ n1 + 1 by linarith) (show 2 * (n + 1) ≤ 2 * (n1 + 1) by linarith) (by linarith) (by linarith)
    linarith [nu_le' D0 h]
  · refine le_of_mul_le_mul_right ?_ D0
    linarith [h.vn, mul_le_mul_of_nonneg_left hD V0]

theorem lam_le (D0 : 0 < D) (zp : 0 < z) (hz : b * z = 1) (hz0 : z0 ≤ z) (hD : d0 ≤ D) (L0 : 0 ≤ L1) (c : 2 ≤ L1 * z0 ∨ 1 ≤ L1 * d0)
    (h : Raw' n w D x tau rho nu lam Q S pr b) : 0 ≤ lam ∧ lam ≤ L1 := by
  refine ⟨nonneg' D0 h.l0, ?_⟩
  rcases c with c | c
  · refine le_of_mul_le_mul_right ?_ zp
    have g1 := mul_le_mul_of_nonneg_right (lam_le' D0 h) zp.le
    have g2 := mul_le_mul_of_nonneg_left hz0 L0
    linarith
  · refine le_of_mul_le_mul_right ?_ D0
    linarith [h.l1, mul_le_mul_of_nonneg_left hD L0]

theorem g_le (D0 : 0 < D) (hg : x = n - g * D) (hn0 : n0 ≤ n) (n00 : 0 ≤ n0) (hn : n ≤ n1) (d00 : 0 ≤ d0) (hD : d0 ≤ D) (hD1 : D ≤ d1) (G0 : 0 ≤ G1)
    (c : n1 * (2 + (n1 + d1)) ≤ G1 * (1 + d0 * (2 + (n0 + d0)))) (h : Raw' n w D x tau rho nu lam Q S pr b) : -1 ≤ g ∧ g ≤ G1 := by
  have np := h.n0
  subst hg
  refine ⟨le_of_mul_le_mul_right (by linarith [h.x_lt]) D0, ?_⟩
  have g1 : g ≤ (n - g * D) * (2 + (n + D)) := le_of_mul_le_mul_right (by linarith [h.gap]) D0
  have g2 : n * (2 + (n + D)) ≤ n1 * (2 + (n1 + d1)) := mul_le_mul hn (by linarith) (by linarith) (by linarith)
  have g3 : d0 * (2 + (n0 + d0)) ≤ D * (2 + (n + D)) := mul_le_mul hD (by linarith) (by linarith) D0.le
  have g4 := mul_le_mul_of_nonneg_left g3 G0
  refine le_of_mul_le_mul_right ?_ (show 0 < 1 + D * (2 + (n + D)) by have := mul_pos D0 (show 0 < 2 + (n + D) by linarith); linarith)
  linarith

theorem x_le (n00 : 0 < n0) (hn0 : n0 ≤ n) (hn : n ≤ n1) (hD1 : D ≤ d1) (X00 : 0 ≤ X0)
    (c : X0 * (1 + n0 + (1 + (n1 + d1)) * n0) ≤ n0) (c1 : n1 + d1 ≤ X1) (h : Raw' n w D x tau rho nu lam Q S pr b) : X0 ≤ x ∧ x ≤ X1 := by
  have np := h.n0
  have D0 := h.D0
  refine ⟨?_, by linarith [h.x_lt]⟩
  have k0 : 0 < 1 + n + (1 + (n1 + d1)) * n := by have := mul_pos (show 0 < 1 + (n1 + d1) by linarith) (show 0 < n by linarith); linarith
  refine le_of_mul_le_mul_right ?_ k0
  have g1 : X0 * (1 + n + (1 + (n1 + d1)) * n) ≤ n := by
    have u1 : 0 ≤ 1 - X0 * (2 + (n1 + d1)) := by
      refine nonneg_of_mul_nonneg_left (b := n0) ?_ n00
      linarith
    linarith [mul_le_mul_of_nonneg_right hn0 u1]
  have g2 : x * (1 + n + (1 + (n + D)) * n) ≤ x * (1 + n + (1 + (n1 + d1)) * n) := by
    refine mul_le_mul_of_nonneg_left ?_ h.x0.le
    linarith [mul_le_mul_of_nonneg_right (show 1 + (n + D) ≤ 1 + (n1 + d1) by linarith) (show 0 ≤ n by linarith)]
  linarith [h.x_ge]

/-- The unit. -/
theorem unit {X K L : ℝ} (h : K / 16777216 ≤ X ∧ X ≤ L / 16777216) : K ≤ X * 16777216 ∧ X * 16777216 ≤ L := by
  constructor <;> linarith [h.1, h.2]

theorem unit1 {X : ℝ} (h : 0 ≤ X ∧ X ≤ 1) : 0 ≤ X * 16777216 ∧ X * 16777216 ≤ 16777216 := by
  constructor <;> linarith [h.1, h.2]

variable {N0 N1 Z0 K0 K1 Y0 Y1 T V L : ℝ}

/-- **The bounds with the letter `g`.** -/
theorem boxG_of_raw (D0 : 0 < D) (zp : 0 < z) (hz : b * z = 1) (h : Raw' n w D (n - g * D) tau rho nu lam Q S pr b) (d0 d1 : ℝ)
    (hn : N0 / 16777216 ≤ n ∧ n ≤ N1 / 16777216) (hD : d0 ≤ D ∧ D ≤ d1)
    (cK : 0 ≤ N0 ∧ 0 ≤ d0 ∧ K0 ≤ d0 * 16777216 ∧ d1 * 16777216 ≤ K1 ∧ 0 ≤ Z0 / 16777216 ∧ 0 ≤ Y1 / 16777216 ∧ 0 ≤ T / 16777216 ∧ 0 ≤ V / 16777216 ∧ 0 ≤ L / 16777216)
    (cz : Z0 / 16777216 * ((N1 / 16777216 + d1) * (1 + N1 / 16777216) + N1 / 16777216 * (N1 / 16777216 + d1) * (1 + (N1 / 16777216 + d1)))
      ≤ 1 + (N1 / 16777216 + d1))
    (cg : N1 / 16777216 * (2 + (N1 / 16777216 + d1)) ≤ Y1 / 16777216 * (1 + d0 * (2 + (N0 / 16777216 + d0))))
    (ct : 2 * (N1 / 16777216 + 1) ≤ T / 16777216 ∨ 1 ≤ T / 16777216 * d0)
    (cv : (N1 / 16777216 + 1) * (2 * (N1 / 16777216 + 1)) ≤ V / 16777216 ∨ N1 / 16777216 ≤ V / 16777216 * d0)
    (cl : 2 ≤ L / 16777216 * (Z0 / 16777216) ∨ 1 ≤ L / 16777216 * d0) :
    Box N0 N1 Z0 K0 K1 (-16777216) Y1 T V L n w z D g tau rho nu lam Q S := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := cK
  have zz := z_ge k5 zp hz hn.2 hD.2 cz h
  have gg := g_le D0 rfl hn.1 (by linarith) hn.2 k2 hD.1 hD.2 k6 cg h
  exact {
    n := unit hn
    w := unit1 (w_le D0 h)
    z := ⟨by linarith, by linarith [z_le zp hz h]⟩
    D := ⟨by linarith [hD.1], by linarith [hD.2]⟩
    g := ⟨by linarith [gg.1], by linarith [gg.2]⟩
    tau := unit (by rw [zero_div]; exact tau_le D0 hn.2 hD.1 k7 ct h)
    rho := unit1 (rho_le D0 h)
    nu := unit (by rw [zero_div]; exact nu_le D0 hn.2 hD.1 k8 cv h)
    lam := unit (by rw [zero_div]; exact lam_le D0 zp hz zz hD.1 k9 cl h)
    Q := unit1 (Q_le D0 h)
    S := unit1 (S_le D0 h) }

/-- **The bounds with the letter `x`.** -/
theorem boxX_of_raw (D0 : 0 < D) (zp : 0 < z) (hz : b * z = 1) (h : Raw' n w D x tau rho nu lam Q S pr b) (d0 d1 : ℝ)
    (hn : N0 / 16777216 ≤ n ∧ n ≤ N1 / 16777216) (hD : d0 ≤ D ∧ D ≤ d1)
    (cK : 0 < N0 ∧ K0 ≤ d0 * 16777216 ∧ d1 * 16777216 ≤ K1 ∧ 0 ≤ Z0 / 16777216 ∧ 0 ≤ Y0 / 16777216 ∧ 0 ≤ T / 16777216 ∧ 0 ≤ V / 16777216 ∧ 0 ≤ L / 16777216)
    (cz : Z0 / 16777216 * ((N1 / 16777216 + d1) * (1 + N1 / 16777216) + N1 / 16777216 * (N1 / 16777216 + d1) * (1 + (N1 / 16777216 + d1)))
      ≤ 1 + (N1 / 16777216 + d1))
    (cx : Y0 / 16777216 * (1 + N0 / 16777216 + (1 + (N1 / 16777216 + d1)) * (N0 / 16777216)) ≤ N0 / 16777216)
    (cx1 : N1 / 16777216 + d1 ≤ Y1 / 16777216)
    (ct : 2 * (N1 / 16777216 + 1) ≤ T / 16777216 ∨ 1 ≤ T / 16777216 * d0)
    (cv : (N1 / 16777216 + 1) * (2 * (N1 / 16777216 + 1)) ≤ V / 16777216 ∨ N1 / 16777216 ≤ V / 16777216 * d0)
    (cl : 2 ≤ L / 16777216 * (Z0 / 16777216) ∨ 1 ≤ L / 16777216 * d0) :
    Box N0 N1 Z0 K0 K1 Y0 Y1 T V L n w z D x tau rho nu lam Q S := by
  obtain ⟨k1, k3, k4, k5, k6, k7, k8, k9⟩ := cK
  have zz := z_ge k5 zp hz hn.2 hD.2 cz h
  exact {
    n := unit hn
    w := unit1 (w_le D0 h)
    z := ⟨by linarith, by linarith [z_le zp hz h]⟩
    D := ⟨by linarith [hD.1], by linarith [hD.2]⟩
    g := unit (x_le (by linarith) hn.1 hn.2 hD.2 k6 cx cx1 h)
    tau := unit (by rw [zero_div]; exact tau_le D0 hn.2 hD.1 k7 ct h)
    rho := unit1 (rho_le D0 h)
    nu := unit (by rw [zero_div]; exact nu_le D0 hn.2 hD.1 k8 cv h)
    lam := unit (by rw [zero_div]; exact lam_le D0 zp hz zz hD.1 k9 cl h)
    Q := unit1 (Q_le D0 h)
    S := unit1 (S_le D0 h) }

/-- `D ≤ n ^ 2 + n` for `n ≤ n1`. -/
theorem D_le (hn : n ≤ n1) (h : Raw' n w D x tau rho nu lam Q S pr b) : D ≤ n1 ^ 2 + n1 := by
  have := h.n0
  have := mul_self_le_mul_self (show 0 ≤ n by linarith) hn
  linarith [h.D_lt]

/-- **Each solution lies in one of the eleven boxes.** The first six have the letter `g`, the others the letter `x = n - g D`. -/
theorem roots (D0 : 0 < D) (zp : 0 < z) (hz : b * z = 1) (hg : g * D = n - x) (h : Raw' n w D x tau rho nu lam Q S pr b) :
    (Box 8388608 12582912 8650752 0 8388608 (-16777216) 40894464 58720256 102760448 75497472 n w z D g tau rho nu lam Q S ∧ RowsG n w z D g tau rho nu lam Q S) ∨
    (Box 12582912 16777216 6815744 0 5033165 (-16777216) 55574528 67108864 134217728 92274688 n w z D g tau rho nu lam Q S ∧ RowsG n w z D g tau rho nu lam Q S) ∨
    (Box 12582912 16777216 5898240 5033164 10066330 (-16777216) 31981568 56623104 56623104 56623104 n w z D g tau rho nu lam Q S ∧ RowsG n w z D g tau rho nu lam Q S) ∨
    (Box 16777216 25165824 3866624 0 5033165 (-16777216) 96468992 83886080 209715200 192937984 n w z D g tau rho nu lam Q S ∧ RowsG n w z D g tau rho nu lam Q S) ∨
    (Box 16777216 25165824 3407872 5033164 10066330 (-16777216) 52428800 56623104 83886080 56623104 n w z D g tau rho nu lam Q S ∧ RowsG n w z D g tau rho nu lam Q S) ∨
    (Box 25165824 117440512 294912 0 1677722 (-16777216) 1073741824 268435456 2147483648 8187281408 n w z D g tau rho nu lam Q S ∧ RowsG n w z D g tau rho nu lam Q S) ∨
    (Box 8388608 12582912 6029312 8388608 22020096 2752512 34603008 33554432 25165824 33554432 n w z D x tau rho nu lam Q S ∧ RowsX n w z D x tau rho nu lam Q S) ∨
    (Box 12582912 16777216 3670016 10066329 33554432 2621440 50331648 28311552 28311552 28311552 n w z D x tau rho nu lam Q S ∧ RowsX n w z D x tau rho nu lam Q S) ∨
    (Box 16777216 25165824 1671168 10066329 62914560 2031616 88080384 28311552 41943040 28311552 n w z D x tau rho nu lam Q S ∧ RowsX n w z D x tau rho nu lam Q S) ∨
    (Box 25165824 50331648 344064 1677721 201326592 933888 251658240 134217728 503316480 167772160 n w z D x tau rho nu lam Q S ∧ RowsX n w z D x tau rho nu lam Q S) ∨
    (Box 50331648 117440512 36864 1677721 939524096 253952 1056964608 167772160 1174405120 167772160 n w z D x tau rho nu lam Q S ∧ RowsX n w z D x tau rho nu lam Q S) := by
  have hx : x = n - g * D := by linarith
  have h' := h
  rw [hx] at h'
  have rG := rowsG_of_raw D0 zp hz h'
  have rX := rowsX_of_raw D0 zp hz h
  have a0 := h.n0.le
  have a7 := h.n7.le
  rcases le_total n (3 / 4) with a | a
  · rcases le_total D (1 / 2) with e | e
    · exact .inl ⟨boxG_of_raw D0 zp hz h' 0 (1 / 2) ⟨by linarith, by linarith⟩ ⟨D0.le, e⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), rG⟩
    · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨boxX_of_raw D0 zp hz h (1 / 2) (21 / 16) ⟨by linarith, by linarith⟩
        ⟨e, (D_le a h).trans (by norm_num)⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), rX⟩
  rcases le_total n 1 with a1 | a1
  · rcases le_total D (3 / 10) with e | e
    · exact .inr <| .inl ⟨boxG_of_raw D0 zp hz h' 0 (3 / 10) ⟨by linarith, by linarith⟩ ⟨D0.le, e⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), rG⟩
    rcases le_total D (3 / 5) with e1 | e1
    · exact .inr <| .inr <| .inl ⟨boxG_of_raw D0 zp hz h' (3 / 10) (3 / 5) ⟨by linarith, by linarith⟩ ⟨e, e1⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), rG⟩
    · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨boxX_of_raw D0 zp hz h (3 / 5) 2 ⟨by linarith, by linarith⟩
        ⟨e1, (D_le a1 h).trans (by norm_num)⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), rX⟩
  rcases le_total n (3 / 2) with a2 | a2
  · rcases le_total D (3 / 10) with e | e
    · exact .inr <| .inr <| .inr <| .inl ⟨boxG_of_raw D0 zp hz h' 0 (3 / 10) ⟨by linarith, by linarith⟩ ⟨D0.le, e⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), rG⟩
    rcases le_total D (3 / 5) with e1 | e1
    · exact .inr <| .inr <| .inr <| .inr <| .inl ⟨boxG_of_raw D0 zp hz h' (3 / 10) (3 / 5) ⟨by linarith, by linarith⟩ ⟨e, e1⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), rG⟩
    · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨boxX_of_raw D0 zp hz h (3 / 5) (15 / 4) ⟨by linarith, by linarith⟩
        ⟨e1, (D_le a2 h).trans (by norm_num)⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), rX⟩
  rcases le_total D (1 / 10) with e | e
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨boxG_of_raw D0 zp hz h' 0 (1 / 10) ⟨by linarith, by linarith⟩ ⟨D0.le, e⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), rG⟩
  rcases le_total n 3 with a3 | a3
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨boxX_of_raw D0 zp hz h (1 / 10) 12 ⟨by linarith, by linarith⟩
      ⟨e, (D_le a3 h).trans (by norm_num)⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), rX⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr ⟨boxX_of_raw D0 zp hz h (1 / 10) 56 ⟨by linarith, by linarith⟩
      ⟨e, (D_le a7 h).trans (by norm_num)⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), rX⟩

end bounds

/-- **If none of the eleven boxes contains a solution of the rows, the main case holds.** -/
theorem J_main_of_boxes
    (h1 : ∀ n w z D g tau rho nu lam Q S,
      Box 8388608 12582912 8650752 0 8388608 (-16777216) 40894464 58720256 102760448 75497472 n w z D g tau rho nu lam Q S → RowsG n w z D g tau rho nu lam Q S → False)
    (h2 : ∀ n w z D g tau rho nu lam Q S,
      Box 12582912 16777216 6815744 0 5033165 (-16777216) 55574528 67108864 134217728 92274688 n w z D g tau rho nu lam Q S → RowsG n w z D g tau rho nu lam Q S → False)
    (h3 : ∀ n w z D g tau rho nu lam Q S,
      Box 12582912 16777216 5898240 5033164 10066330 (-16777216) 31981568 56623104 56623104 56623104 n w z D g tau rho nu lam Q S → RowsG n w z D g tau rho nu lam Q S → False)
    (h4 : ∀ n w z D g tau rho nu lam Q S,
      Box 16777216 25165824 3866624 0 5033165 (-16777216) 96468992 83886080 209715200 192937984 n w z D g tau rho nu lam Q S → RowsG n w z D g tau rho nu lam Q S → False)
    (h5 : ∀ n w z D g tau rho nu lam Q S,
      Box 16777216 25165824 3407872 5033164 10066330 (-16777216) 52428800 56623104 83886080 56623104 n w z D g tau rho nu lam Q S → RowsG n w z D g tau rho nu lam Q S → False)
    (h6 : ∀ n w z D g tau rho nu lam Q S,
      Box 25165824 117440512 294912 0 1677722 (-16777216) 1073741824 268435456 2147483648 8187281408 n w z D g tau rho nu lam Q S → RowsG n w z D g tau rho nu lam Q S → False)
    (h7 : ∀ n w z D x tau rho nu lam Q S,
      Box 8388608 12582912 6029312 8388608 22020096 2752512 34603008 33554432 25165824 33554432 n w z D x tau rho nu lam Q S → RowsX n w z D x tau rho nu lam Q S → False)
    (h8 : ∀ n w z D x tau rho nu lam Q S,
      Box 12582912 16777216 3670016 10066329 33554432 2621440 50331648 28311552 28311552 28311552 n w z D x tau rho nu lam Q S → RowsX n w z D x tau rho nu lam Q S → False)
    (h9 : ∀ n w z D x tau rho nu lam Q S,
      Box 16777216 25165824 1671168 10066329 62914560 2031616 88080384 28311552 41943040 28311552 n w z D x tau rho nu lam Q S → RowsX n w z D x tau rho nu lam Q S → False)
    (h10 : ∀ n w z D x tau rho nu lam Q S,
      Box 25165824 50331648 344064 1677721 201326592 933888 251658240 134217728 503316480 167772160 n w z D x tau rho nu lam Q S → RowsX n w z D x tau rho nu lam Q S → False)
    (h11 : ∀ n w z D x tau rho nu lam Q S,
      Box 50331648 117440512 36864 1677721 939524096 253952 1056964608 167772160 1174405120 167772160 n w z D x tau rho nu lam Q S → RowsX n w z D x tau rho nu lam Q S → False) :
    JLeafAT fun ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ =>
    ((1 - b) * k + m * (1 - J - c) < 0 ∧ 1 - c - k + J * (m - b) < 0 ∧ b * s0 ≤ H + m ∧ b * (J + c + k - 1) < c * (a - 1 + b - m)) ∧ 0 < b * (1 - i) - d * (a - 1) ∧ J * m < k ∧ (1 - i) * (1 - c - k) < J * (f - d) ∧ 1 ≤ J + c ∧ 1 ≤ b ∧ J * d < c * (1 - i) ∧ 1 < c + k ∧
      (b - m - (1 - c - k) / J) * ((1 - J) * b / c) * ((a - 1) * ((k + c * s1) / (1 - J)) - (m - b * s1)) ≤
        max 1 ((1 - J) * b / c) * (a * (m - b * s1) * (a - 1 - (m - b * s1) - ((k + c * s1) / (1 - J) - 1))) := by
  refine J_main_of_claim_solution fun S M y1 hr => ?_
  obtain ⟨D0, h⟩ := raw'_of_solution S M y1 hr
  have b0 : 0 < S.b := by linarith [h.b1]
  rcases roots D0 (inv_pos.2 b0) (mul_inv_cancel₀ b0.ne') (div_mul_cancel₀ (S.n - S.x) D0.ne') h with
    k | k | k | k | k | k | k | k | k | k | k
  · exact h1 _ _ _ _ _ _ _ _ _ _ _ k.1 k.2
  · exact h2 _ _ _ _ _ _ _ _ _ _ _ k.1 k.2
  · exact h3 _ _ _ _ _ _ _ _ _ _ _ k.1 k.2
  · exact h4 _ _ _ _ _ _ _ _ _ _ _ k.1 k.2
  · exact h5 _ _ _ _ _ _ _ _ _ _ _ k.1 k.2
  · exact h6 _ _ _ _ _ _ _ _ _ _ _ k.1 k.2
  · exact h7 _ _ _ _ _ _ _ _ _ _ _ k.1 k.2
  · exact h8 _ _ _ _ _ _ _ _ _ _ _ k.1 k.2
  · exact h9 _ _ _ _ _ _ _ _ _ _ _ k.1 k.2
  · exact h10 _ _ _ _ _ _ _ _ _ _ _ k.1 k.2
  · exact h11 _ _ _ _ _ _ _ _ _ _ _ k.1 k.2

end MinimalityExtra.PentagonalBipyramid.OpenShape
