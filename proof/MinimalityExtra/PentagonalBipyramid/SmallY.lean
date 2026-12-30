module

public import MinimalityExtra.PentagonalBipyramid.FiveRows

/-!
# The case `y ≤ 1`: eliminations of the letters

Pure real algebra on the inequalities of `FiveRows`. First three more inequalities of a solution: (6), the inequality without `v` and `l`
of the second row (`c4`) and a sharper form of (12) for `y < 1`. Then `l`, `p`, `v` and `r` are removed; `v` under one inequality (`Worst`),
`r` by lowering it at fixed `t` and then sliding along the wall `H1`. What remains are inequalities in `n y D g B` and one number `tau`,
where `D = beta - n`, `g = (n - x) / D`, `B = b - n - t` and `tau = t / D` (`Reduced`), and bounds for these letters.
-/

@[expose] public section

noncomputable section

namespace MinimalityExtra.PentagonalBipyramid.SmallY

open FiveRows

/-! ## Three more inequalities -/

/-- The sharper form of (12): the two cases of the sign of `Z1 k - a d sig`. -/
theorem sharpRow {y beta a x d B L k sig w J E q : ℝ} (ha : a = 1 + beta) (hk : k = q - sig) (x0 : 0 ≤ x) (beta0 : 0 ≤ beta)
    (y0 : 0 ≤ y) (y1 : y < 1) (d0 : 0 < d) (B0 : 0 ≤ B) (L0 : 0 < L) (q0 : 0 ≤ q) (sig0 : 0 ≤ sig)
    (I : L * (B * x * a * k + J * w) ≤ E + x * a * ((B * L - d * (1 - y)) * k - a * d * sig))
    (II : x * a * d * ((1 - y) * k + a * sig) ≤ E) :
    B * x * a * k + J * w ≤ max (E / L) (B * E / (d * (1 - y))) := by
  have a0 : 0 ≤ a := by linarith
  have y10 : 0 < 1 - y := by linarith
  have dy : 0 < d * (1 - y) := mul_pos d0 y10
  rcases le_or_gt ((B * L - d * (1 - y)) * k - a * d * sig) 0 with h | h
  · refine le_trans ?_ (le_max_left _ _)
    rw [le_div_iff₀ L0]
    have := mul_le_mul_of_nonneg_left h (mul_nonneg x0 a0)
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have ads : 0 ≤ a * d * sig := mul_nonneg (mul_nonneg a0 d0.le) sig0
    have Z0 : 0 < B * L - d * (1 - y) := by
      by_contra hZ
      rw [not_lt] at hZ
      have h1 : (B * L - d * (1 - y)) * k ≤ (-(B * L - d * (1 - y))) * sig := by
        have := mul_le_mul_of_nonpos_left (show -sig ≤ k by linarith) hZ
        linarith
      have h2 : -(B * L - d * (1 - y)) ≤ a * d := by
        have h3 := mul_nonneg B0 L0.le
        have h4 := mul_nonneg d0.le y0
        have h5 := mul_nonneg beta0 d0.le
        subst ha; linarith
      have := mul_le_mul_of_nonneg_right h2 sig0
      linarith
    rw [le_div_iff₀ dy]
    have h1 : d * (1 - y) * (x * a * ((B * L - d * (1 - y)) * k - a * d * sig)) ≤ (B * L - d * (1 - y)) * E := by
      have h2 := mul_le_mul_of_nonneg_left II Z0.le
      have h3 : 0 ≤ (B * L - d * (1 - y)) * (x * a * d * (a * sig)) :=
        mul_nonneg Z0.le (mul_nonneg (mul_nonneg (mul_nonneg x0 a0) d0.le) (mul_nonneg a0 sig0))
      have h4 : 0 ≤ d * (1 - y) * (x * a * (a * d * sig)) := mul_nonneg dy.le (mul_nonneg (mul_nonneg x0 a0) ads)
      linarith
    have h5 := mul_le_mul_of_nonneg_left I dy.le
    refine le_of_mul_le_mul_left ?_ L0
    linarith

/-- The inequalities of `Five` and three more. -/
structure FiveMore (n y beta b x t p r v l : ℝ) : Prop extends Five n y beta b x t p r v l where
  six :
    let a := 1 + beta; let R := 1 + r; let d := n - v; let s := t + v; let W := d * (1 - l); let F := beta - n + beta * r
    let J := (1 + x) * (b - (n + t)) + (n - x + y * r); let A := y * F + v * (beta + y) + (y * (d + R) + v) * l
    J * A / (x + y) + a * d * (v + y * r) + s ^ 2 * (beta + l) ≤ b * s * W
  c4 : y ≤ 1 →
    let a := 1 + beta; let d := n - v; let e := beta - n - y * r; let F := beta - n + beta * r
    let J := (1 + x) * (b - (n + t)) + (n - x + y * r)
    J * y * F ≤ x * a * d * e
  sharp : y < 1 →
    let a := 1 + beta; let R := 1 + r; let d := n - v; let B := b - (n + t); let c := b - t; let D := beta - n; let U := beta - x
    let e := beta - n - y * r; let F := beta - n + beta * r; let J := (1 + x) * B + (n - x + y * r)
    let L := min (beta + y) (y * (1 + R / n)); let E := x * a * d * e - J * y * F
    c * U ≤ c * D - n * y * r + B * x * D + max (E / L) (B * E / (d * (1 - y)))

/-- A solution of the six rows gives all these inequalities. -/
theorem fiveMore (S : Shape) (M0 : Solution S) : FiveMore S.n S.y S.beta S.b S.x S.t S.p S.r M0.v M0.l := by
  have five := fiveRows S M0
  have x0 := S.x0
  have B00 := five.B0
  have J00 := five.J0
  obtain ⟨n, y, beta, b, x, t, p, r, j, n0, y0, beta0, t0, p0, r0, pj, jx, pbeta, Rpn, b1, yb, B0, e0, wall, H1', H2, H3, H4⟩ := S
  obtain ⟨q, l, sig, v, q0, l0, sig0, v0, vn, l1, S1, S2, S3, S4, S6, S9⟩ := M0
  dsimp only at *
  obtain ⟨a, ha⟩ : ∃ a, a = 1 + beta := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = n + t := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + r := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = n - v := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = t + v := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = d * (1 - l) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = b - m := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = b - t := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = beta - n := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = beta - x := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = beta - n - y * r := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = n - x + y * r := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = beta - n + beta * r := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = (1 + x) * B + g := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = y * F + v * (beta + y) + (y * (d + R) + v) * l := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = q + beta * sig := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = q - sig := ⟨_, rfl⟩
  have R0 : 0 < R := by linarith
  have a0 : 0 < a := by linarith
  have d0 : 0 < d := by linarith
  have F0 : 0 < F := by have := mul_pos beta0 r0; have := e0; have := mul_pos y0 r0; linarith
  have Bn : 0 ≤ B := by subst hB hm; linarith
  have JBg : (1 + x) * (b - (n + t)) + (n - x + y * r) = J := by rw [hJ, hB, hg, hm]
  have J0 : 0 < J := by linarith
  rw [JBg] at S2 S3
  have r1 : M + x * k ≤ e := row1 hM hk (he ▸ S1)
  have r2 : J * A ≤ x * a * d * (e - M + y * k) := by
    refine row2 (n := n) (beta := beta) (r := r) (q := q) (sig := sig) (D := D) (N := n + y * R) (u := a * x / J) (F := F) hd hD
      (by rw [he, hD]) (by rw [hR]) (by rw [hF, hD]) (by rw [hA, hR]) hM hk (div_mul_cancel₀ _ J0.ne') J0.le ?_
    rw [hd, he, ha, hR]; exact S2
  have r3 : W * J ≤ B * x * a * (1 + k) := by
    refine row3 (C := a * B * x / J) hk (div_mul_cancel₀ _ J0.ne') J0.le ?_
    have e1 : a * B * x / J = (1 + beta) * x * (b - (n + t)) / J := by rw [ha, hB, hm]; ring
    have e2 : W = (1 - l) * (n - v) := by rw [hW, hd]; ring
    rw [e1, e2]; exact S3
  have r4 : a * d * (e - M) ≤ b * s * W - a * d * (v + y * r) - s ^ 2 * (beta + l) := by
    refine row4 (n := n) (t := t) (q := q) (sig := sig) (m := m) ha hm hd hs hW he hM ?_
    rw [ha, hd, hs, hm]; exact S4
  have r6 : J * A / (x + y) + a * d * (v + y * r) + s ^ 2 * (beta + l) ≤ b * s * W :=
    six rfl y0.le (add_pos x0 y0) a0.le d0.le r1 r2 r4
  have Al : y * F ≤ A := by
    have := mul_nonneg v0 (add_nonneg beta0.le y0.le)
    have := mul_nonneg (add_nonneg (mul_nonneg y0.le (add_nonneg d0.le R0.le)) v0) l0
    subst hA; linarith
  have yFA : J * y * F ≤ x * a * d * (e - M + y * k) := by
    have := mul_le_mul_of_nonneg_left Al J0.le
    linarith
  have r19 : y ≤ 1 → J * y * F ≤ x * a * d * e := fun y1 => by
    refine le_trans yFA (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg x0.le a0.le) d0.le))
    have := mul_nonneg (sub_nonneg.2 y1) q0
    have := mul_nonneg (add_nonneg beta0.le y0.le) sig0
    subst hM hk; linarith
  have rs : y < 1 → c * U ≤ c * D - n * y * r + B * x * D
      + max ((x * a * d * e - J * y * F) / min (beta + y) (y * (1 + R / n)))
        (B * (x * a * d * e - J * y * F) / (d * (1 - y))) := fun y1 => by
    obtain ⟨L, hL⟩ : ∃ L, L = min (beta + y) (y * (1 + R / n)) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = n - W := ⟨_, rfl⟩
    have L0 : 0 < L := by
      rw [hL]; refine lt_min (by linarith) (mul_pos y0 ?_)
      have := div_nonneg R0.le n0.le
      linarith
    have h13 : c * (n - x) ≤ B * x * (D + a * k) - n * y * r + J * w := by
      have key : B * x * (D + a * k) - n * y * r + J * w - c * (n - x) = B * x * a * (1 + k) - W * J := by
        rw [hw, hJ, hg, hD, ha, hc, hB, hm]; ring
      linarith
    have hAw : y * F + L * w ≤ A := by
      have h1 : L * v ≤ (beta + y) * v := mul_le_mul_of_nonneg_right (hL ▸ min_le_left _ _) v0
      have h2 : L * d ≤ y * (d + R) + v := by
        have h3 : L * d ≤ y * (1 + R / n) * d := mul_le_mul_of_nonneg_right (hL ▸ min_le_right _ _) d0.le
        have h4 : R / n * d ≤ R := by
          rw [div_mul_eq_mul_div, div_le_iff₀ n0]; exact mul_le_mul_of_nonneg_left (by linarith) R0.le
        have h5 := mul_le_mul_of_nonneg_left h4 y0.le
        linarith
      have h6 := mul_le_mul_of_nonneg_right h2 l0
      have e : L * w = L * v + L * d * l := by rw [hw, hW, hd]; ring
      rw [hA]; linarith
    have I : L * (B * x * a * k + J * w) ≤ (x * a * d * e - J * y * F) + x * a * ((B * L - d * (1 - y)) * k - a * d * sig) := by
      have h1 := le_trans (mul_le_mul_of_nonneg_left hAw J0.le) r2
      have eM : M = k + a * sig := by rw [hM, hk, ha]; ring
      rw [eM] at h1
      linarith
    have II : x * a * d * ((1 - y) * k + a * sig) ≤ x * a * d * e - J * y * F := by
      have eM : M = k + a * sig := by rw [hM, hk, ha]; ring
      rw [eM] at yFA
      linarith
    have h := sharpRow ha hk x0.le beta0.le y0.le y1 d0 Bn L0 q0 sig0 I II
    have e1 : c * U = c * D + c * (n - x) := by rw [hU, hD]; ring
    rw [← hL]; linarith
  subst hA hF hJ hg he hD hU hc hB hW hs hd hR hm ha
  exact ⟨five, r6, r19, rs⟩

/-! ## `l = 0`, and `p` removed -/

/-- (6) at `l = 0`. -/
theorem sixZero {beta x y b v l a d s J X yF Y : ℝ} (J0 : 0 ≤ J) (X0 : 0 ≤ X) (l0 : 0 ≤ l) (m0 : 0 ≤ Y) (bsd : 0 ≤ b * s * d)
    (h : J * (yF + v * (beta + y) + Y * l) / X + a * d * (v + x) + s ^ 2 * (beta + l) ≤ b * s * (d * (1 - l))) :
    J * (yF + v * (beta + y)) / X + a * d * (v + x) + s ^ 2 * beta ≤ b * s * d := by
  have h1 : J * (yF + v * (beta + y)) / X ≤ J * (yF + v * (beta + y) + Y * l) / X := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ J0) X0
    have := mul_nonneg m0 l0
    linarith
  have h2 : 0 ≤ s ^ 2 * l := mul_nonneg (sq_nonneg _) l0
  have h3 : 0 ≤ b * s * d * l := mul_nonneg bsd l0
  linarith

/-- (16) at `l = 0`. -/
theorem sixteenZero {n beta b t p r v l : ℝ} (t0 : 0 ≤ t) (n0 : 0 ≤ n) (p0 : 0 ≤ p) (b0 : 0 ≤ b)
    (v0 : 0 ≤ v) (vn : v ≤ n) (l0 : 0 ≤ l) (tR : t ≤ 1 + r) (pR : p * n ≤ 1 + r)
    (h : t * (n + t) * ((1 + r) * (beta + l) - (n - v) * (1 - l) - p * v * (beta + l))
      ≤ (1 + r - t) * (t + v)
        * (p * b * ((n - v) * (1 - l)) - ((1 + r) * (beta + l) - (n - v) * (1 - l)) - p * t * (beta + l))) :
    t * (n + t) * ((1 + r) * beta - (n - v) - p * v * beta)
      ≤ (1 + r - t) * (t + v) * (p * b * (n - v) - ((1 + r) * beta - (n - v)) - p * t * beta) := by
  have pv : p * v ≤ 1 + r := (mul_le_mul_of_nonneg_left vn p0).trans pR
  have R0 : 0 ≤ 1 + r := t0.trans tR
  have h1 : t * (n + t) * ((1 + r) * beta - (n - v) - p * v * beta)
      ≤ t * (n + t) * ((1 + r) * (beta + l) - (n - v) * (1 - l) - p * v * (beta + l)) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg t0 (by linarith))
    have := mul_nonneg l0 (show 0 ≤ 1 + r - p * v + (n - v) by linarith)
    linarith
  have h2 : (1 + r - t) * (t + v) * (p * b * ((n - v) * (1 - l)) - ((1 + r) * (beta + l) - (n - v) * (1 - l)) - p * t * (beta + l))
      ≤ (1 + r - t) * (t + v) * (p * b * (n - v) - ((1 + r) * beta - (n - v)) - p * t * beta) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (by linarith))
    have := mul_nonneg l0 (show 0 ≤ p * b * (n - v) + (1 + r) + (n - v) + p * t by
      have := mul_nonneg (mul_nonneg p0 b0) (sub_nonneg.2 vn)
      have := mul_nonneg p0 t0
      linarith)
    linarith
  linarith

/-- The difference of the two sides of (16) with `p` replaced by `1 / kap`, times `kap`, at `l = 0`. For `kap = a x / U` this is
`Q16 / U`, for `kap = beta` the companion with `p beta < 1`. -/
def Q (n beta b t r kap v : ℝ) : ℝ :=
  (1 + r - t) * (t + v) * (b * (n - v) - t * beta) + t * (n + t) * v * beta
    - kap * ((1 + r + n) * t + (1 + r - t) * v) * (beta - n + beta * r + v)

/-- `p` removed from (16). -/
theorem qPos {n beta b t p r v kap : ℝ} (t0 : 0 < t) (n0 : 0 ≤ n) (v0 : 0 ≤ v) (p0 : 0 < p) (kap0 : 0 ≤ kap) (kp : kap * p < 1)
    (tR : t ≤ 1 + r) (F0 : 0 < beta - n + beta * r)
    (h : t * (n + t) * ((1 + r) * beta - (n - v) - p * v * beta)
      ≤ (1 + r - t) * (t + v) * (p * b * (n - v) - ((1 + r) * beta - (n - v)) - p * t * beta)) :
    0 < Q n beta b t r kap v := by
  obtain ⟨G, hG⟩ : ∃ G, G = ((1 + r + n) * t + (1 + r - t) * v) * (beta - n + beta * r + v) := ⟨_, rfl⟩
  obtain ⟨Dp, hDp⟩ : ∃ Dp, Dp = (1 + r - t) * (t + v) * (b * (n - v) - t * beta) + t * (n + t) * v * beta := ⟨_, rfl⟩
  have G0 : 0 < G := by
    rw [hG]
    refine mul_pos (add_pos_of_pos_of_nonneg (mul_pos (by linarith) t0) (mul_nonneg (by linarith) v0)) (by linarith)
  have h1 : G ≤ p * Dp := by rw [hG, hDp]; linarith
  have Dp0 : 0 < Dp := pos_of_mul_pos_right (G0.trans_le h1) p0.le
  have h2 := mul_le_mul_of_nonneg_left h1 kap0
  have h3 := mul_lt_mul_of_pos_right kp Dp0
  have e : Q n beta b t r kap v = Dp - kap * G := by unfold Q; rw [hDp, hG]; ring
  rw [e]; linarith

/-- `Q` is a concave quadratic in `v`. -/
theorem qExpand (n beta b t r kap v : ℝ) : Q n beta b t r kap v
    = t * ((1 + r - t) * (b * n - t * beta) - kap * (1 + r + n) * (beta - n + beta * r))
      + ((1 + r - t) * (b * n - t * beta - b * t) + t * (n + t) * beta
          - kap * ((1 + r + n) * t + (1 + r - t) * (beta - n + beta * r))) * v
      - (1 + r - t) * (b + kap) * v ^ 2 := by
  unfold Q; ring

/-- The one hypothesis under which `v` is removed: (16) with `p` at its bound, at `v = 0`. -/
def Worst (n beta b x t r : ℝ) : Prop :=
  max ((1 + beta) * x / (beta - x)) beta * (1 + r + n) * (beta - n + beta * r) < (1 + r - t) * (b * n - t * beta)

/-- `Worst` holds for `v = 0`, and also if the coefficient of `v` in `Q16` is not positive. -/
theorem worst_of {n beta b x t r v : ℝ} (t0 : 0 < t) (n0 : 0 ≤ n) (v0 : 0 ≤ v) (b0 : 0 ≤ b) (beta0 : 0 ≤ beta) (tR : t ≤ 1 + r)
    (F0 : 0 ≤ beta - n + beta * r)
    (h : 0 < Q n beta b t r (max ((1 + beta) * x / (beta - x)) beta) v)
    (c1 : v = 0 ∨ (1 + r - t) * (b * n - t * beta - b * t) + t * (n + t) * beta
        - (1 + beta) * x / (beta - x) * ((1 + r + n) * t + (1 + r - t) * (beta - n + beta * r)) ≤ 0) :
    Worst n beta b x t r := by
  unfold Worst
  have le1 := le_max_left ((1 + beta) * x / (beta - x)) beta
  have le2 := le_max_right ((1 + beta) * x / (beta - x)) beta
  obtain ⟨kap, hkap⟩ : ∃ kap, kap = max ((1 + beta) * x / (beta - x)) beta := ⟨_, rfl⟩
  rw [← hkap] at h le1 le2 ⊢
  have kap0 : 0 ≤ kap := beta0.trans le2
  rw [qExpand] at h
  have h2 : 0 ≤ (1 + r - t) * (b + kap) * v ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have h3 : ((1 + r - t) * (b * n - t * beta - b * t) + t * (n + t) * beta
      - kap * ((1 + r + n) * t + (1 + r - t) * (beta - n + beta * r))) * v ≤ 0 := by
    rcases c1 with c1 | c1
    · rw [c1, mul_zero]
    · refine mul_nonpos_of_nonpos_of_nonneg ?_ v0
      have := mul_le_mul_of_nonneg_right le1
        (show 0 ≤ (1 + r + n) * t + (1 + r - t) * (beta - n + beta * r) from
          add_nonneg (mul_nonneg (by linarith) t0.le) (mul_nonneg (by linarith) F0))
      linarith
  have h4 : 0 < t * ((1 + r - t) * (b * n - t * beta) - kap * (1 + r + n) * (beta - n + beta * r)) := by linarith
  have := pos_of_mul_pos_right h4 t0.le
  linarith

/-! ## `v = 0` -/

/-- (6) at `v = 0`: the difference is convex in `v`, and increasing at `0`. -/
theorem sixV {n y beta b x t r v a J X : ℝ} (ha : a = 1 + beta) (hX : X = x + y) (n0 : 0 < n) (x0 : 0 ≤ x) (y0 : 0 < y) (y1 : y ≤ 1)
    (beta0 : 0 ≤ beta) (t0 : 0 ≤ t) (b1 : 1 ≤ b) (v0 : 0 ≤ v) (Jb : (1 + x) * (b - 1) ≤ J) (nx : n ≤ beta) (yr : a * (y * r) ≤ b * t)
    (h : J * (y * (beta - n + beta * r) + v * (beta + y)) / X + a * (n - v) * (v + y * r) + (t + v) ^ 2 * beta
      ≤ b * (t + v) * (n - v)) :
    J * (y * (beta - n + beta * r)) / X + a * n * (y * r) + t ^ 2 * beta ≤ b * t * n := by
  have X0 : 0 < X := by linarith
  have h1 : (b - 1) * n ≤ J * (beta + y) / X := by
    rw [le_div_iff₀ X0]
    have h2 := mul_le_mul_of_nonneg_right Jb (show 0 ≤ beta + y by linarith)
    have h3 : n * X ≤ (1 + x) * (beta + y) := by
      have e : (1 + x) * (beta + y) - n * X = (beta - n) * (1 + x) + n * (1 - y) + y * (1 + x) := by rw [hX]; ring
      have := mul_nonneg (sub_nonneg.2 nx) (show 0 ≤ 1 + x by linarith)
      have := mul_nonneg n0.le (sub_nonneg.2 y1)
      have := mul_nonneg y0.le (show 0 ≤ 1 + x by linarith)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 b1)
    linarith
  have d1 : 0 ≤ J * (beta + y) / X + a * (n - y * r) + 2 * beta * t + b * t - b * n := by
    have e : a * (n - y * r) = n + beta * n - a * (y * r) := by rw [ha]; ring
    have := mul_nonneg beta0 n0.le
    have := mul_nonneg beta0 t0
    linarith
  have e : J * (y * (beta - n + beta * r) + v * (beta + y)) / X
      = J * (y * (beta - n + beta * r)) / X + J * (beta + y) / X * v := by ring
  have e2 : a * (n - v) * (v + y * r) + (t + v) ^ 2 * beta - b * (t + v) * (n - v)
      = a * n * (y * r) + t ^ 2 * beta - b * t * n + (a * (n - y * r) + 2 * beta * t + b * t - b * n) * v + (b - 1) * v ^ 2 := by
    rw [ha]; ring
  have h5 := mul_nonneg d1 v0
  have h6 := mul_nonneg (sub_nonneg.2 b1) (sq_nonneg v)
  linarith

/-- (12) at `v = 0`: the right side increases with `d`. -/
theorem twelveV {x y a d n e B L U c K Z : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (y1 : y ≤ 1) (a0 : 0 ≤ a) (e0 : 0 ≤ e) (L0 : 0 ≤ L)
    (dn : d ≤ n) (h : c * U ≤ K + (x * a * d * e - Z + x * a * max 0 (B * L + d * (y - 1)) * (e / (1 + x))) / L) :
    c * U ≤ K + (x * a * n * e - Z + x * a * max 0 (B * L - n * (1 - y)) * (e / (1 + x))) / L := by
  refine h.trans (add_le_add_right (div_le_div_of_nonneg_right ?_ L0) K)
  have T0 : 0 < 1 + x := by linarith
  have key : d * (1 + x) + max 0 (B * L + d * (y - 1)) ≤ n * (1 + x) + max 0 (B * L - n * (1 - y)) := by
    have h1 := mul_le_mul_of_nonneg_right dn T0.le
    have h2 : max 0 (B * L + d * (y - 1)) ≤ max 0 (B * L - n * (1 - y)) + (n - d) * (1 - y) := by
      have h3 := mul_nonneg (sub_nonneg.2 dn) (sub_nonneg.2 y1)
      refine max_le (by have := le_max_left 0 (B * L - n * (1 - y)); linarith) ?_
      have := le_max_right 0 (B * L - n * (1 - y))
      linarith
    have h4 := mul_nonneg (sub_nonneg.2 dn) (add_nonneg x0 y0)
    linarith
  have h5 := mul_le_mul_of_nonneg_left key (mul_nonneg (mul_nonneg x0 a0) (div_nonneg e0 T0.le))
  have c : e / (1 + x) * (1 + x) = e := div_mul_cancel₀ _ T0.ne'
  have l : ∀ z w : ℝ, x * a * (e / (1 + x)) * (z * (1 + x) + w) = x * a * z * e + x * a * w * (e / (1 + x)) := fun z w => by
    linear_combination (x * a * z) * c
  rw [l, l] at h5
  linarith

/-- The sharp form at `v = 0`. -/
theorem sharpV {x y a d n e B L c K U Z : ℝ} (x0 : 0 ≤ x) (y1 : y < 1) (a0 : 0 ≤ a) (e0 : 0 ≤ e) (L0 : 0 ≤ L) (B0 : 0 ≤ B)
    (Z0 : 0 ≤ Z) (d0 : 0 < d) (dn : d ≤ n)
    (h : c * U ≤ K + max ((x * a * d * e - Z) / L) (B * (x * a * d * e - Z) / (d * (1 - y)))) :
    c * U ≤ K + max ((x * a * n * e - Z) / L) (B * (x * a * n * e - Z) / (n * (1 - y))) := by
  refine h.trans (add_le_add_right (max_le_max ?_ ?_) K)
  · refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ Z) L0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dn (mul_nonneg x0 a0)) e0
  · have y10 : 0 < 1 - y := by linarith
    have n0 : 0 < n := d0.trans_le dn
    rw [div_le_div_iff₀ (mul_pos d0 y10) (mul_pos n0 y10)]
    have h1 := mul_le_mul_of_nonneg_left dn (mul_nonneg (mul_nonneg B0 Z0) y10.le)
    linarith

/-! ## `r = 0`

The letters are `n y D c x t r`, with `beta = n + D`, `c = b - t`. -/

def J (n y c x r : ℝ) : ℝ := (1 + x) * (c - n) + (n - x + y * r)
def F (n D r : ℝ) : ℝ := D + (n + D) * r
def L (n y D r : ℝ) : ℝ := min (n + D + y) (y * (1 + (1 + r) / n))
/-- `x a n e - J y F`. -/
def E (n y D c x r : ℝ) : ℝ := x * (1 + (n + D)) * n * (D - y * r) - J n y c x r * y * F n D r
/-- The numerator of the last term of (12). -/
def P (n y D c x r : ℝ) : ℝ :=
  E n y D c x r + x * (1 + (n + D)) * max 0 ((c - n) * L n y D r - n * (1 - y)) * ((D - y * r) / (1 + x))
/-- (12) at `v = 0`. -/
def Row12 (n y D c x r : ℝ) : Prop :=
  c * (n + D - x) ≤ c * D - n * y * r + (c - n) * x * D + P n y D c x r / L n y D r
/-- The sharp form of (12) at `v = 0`. -/
def RowS (n y D c x r : ℝ) : Prop :=
  c * (n + D - x) ≤ c * D - n * y * r + (c - n) * x * D
    + max (E n y D c x r / L n y D r) ((c - n) * E n y D c x r / (n * (1 - y)))

theorem L_pos {n y D r : ℝ} (n0 : 0 < n) (y0 : 0 < y) (D0 : 0 ≤ D) (r0 : 0 ≤ r) : 0 < L n y D r := by
  refine lt_min (by linarith) (mul_pos y0 ?_)
  have := div_nonneg (show 0 ≤ 1 + r by linarith) n0.le
  linarith

theorem L_mono {n y D r s : ℝ} (n0 : 0 < n) (y0 : 0 ≤ y) (rs : r ≤ s) : L n y D r ≤ L n y D s := by
  refine min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ y0)
  have := div_le_div_of_nonneg_right (show 1 + r ≤ 1 + s by linarith) n0.le
  linarith

/-- `F / L` increases with `r`. -/
theorem FL_mono {n y D r s : ℝ} (n0 : 0 < n) (y0 : 0 < y) (D0 : 0 ≤ D) (r0 : 0 ≤ r) (rs : r ≤ s) :
    F n D r / L n y D r ≤ F n D s / L n y D s := by
  have s0 : 0 ≤ s := r0.trans rs
  rw [div_le_div_iff₀ (L_pos n0 y0 D0 r0) (L_pos n0 y0 D0 s0)]
  have F0 : 0 ≤ F n D r := add_nonneg D0 (mul_nonneg (by linarith) r0)
  have FF : F n D r ≤ F n D s := add_le_add_right (mul_le_mul_of_nonneg_left rs (by linarith)) D
  have key : F n D r * (y * (1 + (1 + s) / n)) ≤ F n D s * (y * (1 + (1 + r) / n)) := by
    have e : F n D s * (y * (1 + (1 + r) / n)) - F n D r * (y * (1 + (1 + s) / n))
        = y * ((s - r) * ((n + D) * (n + 1) - D)) / n := by unfold F; field_simp; ring
    have : 0 ≤ y * ((s - r) * ((n + D) * (n + 1) - D)) / n := by
      refine div_nonneg (mul_nonneg y0.le (mul_nonneg (by linarith) ?_)) n0.le
      have := mul_nonneg (add_nonneg n0.le D0) n0.le
      linarith
    linarith
  unfold L
  rw [mul_min_of_nonneg _ _ F0, mul_min_of_nonneg _ _ (F0.trans FF)]
  exact le_min ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right FF (by linarith))) ((min_le_right _ _).trans key)

theorem maxTerm {n y x B L M : ℝ} (n0 : 0 ≤ n) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (L0 : 0 < L) (LM : L ≤ M) :
    (n * (1 + x) + max 0 (B * M - n * (1 - y))) / M ≤ (n * (1 + x) + max 0 (B * L - n * (1 - y))) / L := by
  rw [div_le_div_iff₀ (L0.trans_le LM) L0]
  have h0 := le_max_left 0 (B * L - n * (1 - y))
  have h1 := le_max_right 0 (B * L - n * (1 - y))
  have n1 : 0 ≤ n * (1 + x) := mul_nonneg n0 (by linarith)
  rcases le_total (B * M - n * (1 - y)) 0 with h | h
  · rw [max_eq_left h]
    have := mul_le_mul_of_nonneg_left LM n1
    have := mul_nonneg h0 (L0.trans_le LM).le
    linarith
  · rw [max_eq_right h]
    have h2 := mul_le_mul_of_nonneg_right h1 (L0.trans_le LM).le
    have h3 := mul_nonneg (mul_nonneg n0 (sub_nonneg.2 LM)) (add_nonneg x0 y0)
    linarith

/-- `E / L` and `P / L` decrease with `r`. -/
theorem EP_mono {n y D c x r s : ℝ} (n0 : 0 < n) (y0 : 0 < y) (D0 : 0 ≤ D) (x0 : 0 ≤ x) (r0 : 0 ≤ r)
    (rs : r ≤ s) (ys : y * s ≤ D) (J0 : 0 ≤ J n y c x r) :
    E n y D c x s / L n y D s ≤ E n y D c x r / L n y D r ∧ P n y D c x s / L n y D s ≤ P n y D c x r / L n y D r ∧
      E n y D c x s ≤ E n y D c x r := by
  have s0 : 0 ≤ s := r0.trans rs
  have Lr := L_pos n0 y0 D0 r0
  have Ls := L_pos n0 y0 D0 s0
  have LL : L n y D r ≤ L n y D s := L_mono n0 y0.le rs
  have JJ : J n y c x r ≤ J n y c x s := by
    have := mul_le_mul_of_nonneg_left rs y0.le
    unfold J; linarith
  have es : 0 ≤ D - y * s := by linarith
  have ee : D - y * s ≤ D - y * r := by have := mul_le_mul_of_nonneg_left rs y0.le; linarith
  have T0 : 0 < 1 + x := by linarith
  have A0 : 0 ≤ x * (1 + (n + D)) := mul_nonneg x0 (by linarith)
  have F0 : 0 ≤ F n D r := add_nonneg D0 (mul_nonneg (by linarith) r0)
  have FF : F n D r ≤ F n D s := add_le_add_right (mul_le_mul_of_nonneg_left rs (by linarith)) D
  have Z : J n y c x r * y * (F n D r / L n y D r) ≤ J n y c x s * y * (F n D s / L n y D s) :=
    mul_le_mul (mul_le_mul_of_nonneg_right JJ y0.le) (FL_mono n0 y0 D0 r0 rs) (div_nonneg F0 Lr.le)
      (mul_nonneg (J0.trans JJ) y0.le)
  have h1 : x * (1 + (n + D)) * n * (D - y * s) / L n y D s ≤ x * (1 + (n + D)) * n * (D - y * r) / L n y D r :=
    div_le_div₀ (mul_nonneg (mul_nonneg A0 n0.le) (es.trans ee)) (mul_le_mul_of_nonneg_left ee (mul_nonneg A0 n0.le)) Lr LL
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ q : ℝ, E n y D c x q / L n y D q
        = x * (1 + (n + D)) * n * (D - y * q) / L n y D q - J n y c x q * y * (F n D q / L n y D q) := fun q => by
      unfold E; ring
    rw [e, e]; linarith
  · have e : ∀ q : ℝ, P n y D c x q / L n y D q
        = x * (1 + (n + D)) * ((D - y * q) / (1 + x))
            * ((n * (1 + x) + max 0 ((c - n) * L n y D q - n * (1 - y))) / L n y D q)
          - J n y c x q * y * (F n D q / L n y D q) := fun q => by
      have h : (D - y * q) / (1 + x) * (1 + x) = D - y * q := div_mul_cancel₀ _ T0.ne'
      unfold P E
      linear_combination (-(x * (1 + (n + D)) * n / L n y D q)) * h
    rw [e, e]
    have h2 := maxTerm (B := c - n) n0.le x0 y0.le Lr LL
    have h3 : x * (1 + (n + D)) * ((D - y * s) / (1 + x)) ≤ x * (1 + (n + D)) * ((D - y * r) / (1 + x)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ee T0.le) A0
    have h4 := mul_le_mul h3 h2
      (div_nonneg (add_nonneg (mul_nonneg n0.le T0.le) (le_max_left _ _)) Ls.le)
      (mul_nonneg A0 (div_nonneg (es.trans ee) T0.le))
    linarith
  · unfold E
    have h2 : J n y c x r * y * F n D r ≤ J n y c x s * y * F n D s :=
      mul_le_mul (mul_le_mul_of_nonneg_right JJ y0.le) FF F0 (mul_nonneg (J0.trans JJ) y0.le)
    have := mul_le_mul_of_nonneg_left ee (mul_nonneg A0 n0.le)
    linarith

/-- (12) and its sharp form may be moved to a smaller `r`. -/
theorem rows_mono {n y D c x r s : ℝ} (n0 : 0 < n) (y0 : 0 < y) (D0 : 0 ≤ D) (cn : n ≤ c) (x0 : 0 ≤ x) (r0 : 0 ≤ r)
    (rs : r ≤ s) (ys : y * s ≤ D) (J0 : 0 ≤ J n y c x r) :
    (Row12 n y D c x s → Row12 n y D c x r) ∧ (y < 1 → RowS n y D c x s → RowS n y D c x r) := by
  obtain ⟨h1, h2, h3⟩ := EP_mono n0 y0 D0 x0 r0 rs ys J0
  have h4 : n * y * r ≤ n * y * s := mul_le_mul_of_nonneg_left rs (mul_nonneg n0.le y0.le)
  refine ⟨fun h => ?_, fun y2 h => ?_⟩
  · unfold Row12 at h ⊢; linarith
  · unfold RowS at h ⊢
    have h5 : (c - n) * E n y D c x s / (n * (1 - y)) ≤ (c - n) * E n y D c x r / (n * (1 - y)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by linarith)) (mul_nonneg n0.le (by linarith))
    have := max_le_max h1 h5
    linarith

/-- (16) with `p` at a bound may be moved to a smaller `r`, at fixed `t`. -/
theorem q_mono {n D c t r s kap : ℝ} (n0 : 0 ≤ n) (D0 : 0 ≤ D) (t0 : 0 ≤ t) (tr : t < 1 + r) (rs : r ≤ s) (bt : (n + D) * t ≤ n)
    (kap0 : 0 ≤ kap) (h : kap * (1 + s + n) * F n D s < (1 + s - t) * (c * n - t * D)) :
    kap * (1 + r + n) * F n D r < (1 + r - t) * (c * n - t * D) := by
  have R1 : 0 < 1 + r - t := by linarith
  have S1 : 0 < 1 + s - t := by linarith
  have key : (1 + r + n) * F n D r * (1 + s - t) ≤ (1 + s + n) * F n D s * (1 + r - t) := by
    have e : (1 + s + n) * F n D s * (1 + r - t) - (1 + r + n) * F n D r * (1 + s - t)
        = (s - r) * ((n + D) * ((1 + r - t) * (1 + s - t)) + (n + t) * (n - (n + D) * t)) := by unfold F; ring
    have : 0 ≤ (s - r) * ((n + D) * ((1 + r - t) * (1 + s - t)) + (n + t) * (n - (n + D) * t)) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (mul_pos R1 S1).le)
        (mul_nonneg (by linarith) (by linarith)))
    linarith
  refine lt_of_mul_lt_mul_right ?_ S1.le
  have h1 := mul_le_mul_of_nonneg_left key kap0
  have h2 := mul_lt_mul_of_pos_right h R1
  linarith

/-- The slide along the wall `H1`, for (16): from `(t, r)` on the wall to `(t0, 0)`. -/
theorem q_slide {n y D c x t t0 r kap : ℝ} (n0 : 0 ≤ n) (y0 : 0 < y) (y1 : y ≤ 1) (D0 : 0 ≤ D) (x0 : 0 ≤ x) (r0 : 0 ≤ r)
    (kap0 : 0 ≤ kap) (xy : x * n ≤ y) (W : y * (1 + r) = x * n + (1 + x) * t) (W0 : y = x * n + (1 + x) * t0) (tr : t < 1 + r)
    (tt : t0 ≤ t) (h : kap * (1 + r + n) * F n D r < (1 + r - t) * (c * n - t * D)) :
    kap * (1 + n) * D < (1 - t0) * (c * n - t0 * D) := by
  have R1 : 0 < 1 + r - t := by linarith
  have F0 : 0 ≤ F n D r := add_nonneg D0 (mul_nonneg (by linarith) r0)
  have t1 : t0 < 1 := by
    by_contra h1
    rw [not_lt] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + x by linarith)
    have h3 := mul_nonneg x0 n0
    rcases le_or_gt x 0 with h4 | h4
    · have : x = 0 := le_antisymm h4 x0
      subst this
      have h5 : t0 = 1 := by linarith
      have h6 : y = 1 := by linarith
      have h7 : t = 1 + r := by rw [h6] at W; linarith
      linarith
    · linarith
  have T1 : 0 < 1 - t0 := by linarith
  have yr : y * r = (1 + x) * (t - t0) := by linarith
  have key : (1 + n) * D * (1 + r - t) ≤ (1 + r + n) * F n D r * (1 - t0) := by
    have e : y * ((1 + r + n) * F n D r * (1 - t0) - (1 + n) * D * (1 + r - t))
        = (t - t0) * ((n + D) * ((1 + x) * (1 - t0)) * (1 + r + n) - D * (n * (1 - y))) := by
      unfold F
      linear_combination ((n + D) * (1 - t0) * (1 + r + n) - D * (n + t0)) * yr + (D * (t - t0)) * W0
    have h1 : D * (n * (1 - y)) ≤ (n + D) * ((1 + x) * (1 - t0)) * (1 + r + n) := by
      have h2 : 1 - y ≤ (1 + x) * (1 - t0) := by
        have := mul_nonneg x0 n0
        linarith
      have h3 : D * (1 - y) ≤ (n + D) * ((1 + x) * (1 - t0)) :=
        mul_le_mul (by linarith) h2 (by linarith) (by linarith)
      have h4 := mul_le_mul h3 (show n ≤ 1 + r + n by linarith) n0
        (mul_nonneg (by linarith) (mul_nonneg (by linarith) T1.le))
      linarith
    have h5 := mul_nonneg (sub_nonneg.2 tt) (sub_nonneg.2 h1)
    rw [← e] at h5
    have := nonneg_of_mul_nonneg_right h5 y0
    linarith
  have c0 : c * n - t * D ≤ c * n - t0 * D := by
    have := mul_le_mul_of_nonneg_right tt D0
    linarith
  have h1 : kap * (1 + n) * D * (1 + r - t) < (1 - t0) * (c * n - t * D) * (1 + r - t) := by
    have h2 := mul_le_mul_of_nonneg_left key kap0
    have h3 := mul_lt_mul_of_pos_right h T1
    linarith
  exact (lt_of_mul_lt_mul_right h1 R1.le).trans_le (mul_le_mul_of_nonneg_left c0 T1.le)

/-- **`r = 0` is the worst case.** (6), (12), its sharp form, (18), and (16) with `p` at any bound, at `r` with `H1`, hold at `r = 0`
with a number `t'` not above `t` and with `H1` not strict. -/
theorem rZero {n y D c x t r : ℝ} (n0 : 0 < n) (y0 : 0 < y) (y1 : y ≤ 1) (D0 : 0 < D) (cn : n ≤ c) (x0 : 0 < x) (xn : x ≤ n) (t0 : 0 < t)
    (r0 : 0 ≤ r) (yr : y * r ≤ D) (bt : (n + D) * t ≤ n) (H1 : x * n + (1 + x) * t < y * (1 + r))
    (h6 : J n y c x r * y * F n D r / (x + y) + (1 + (n + D)) * n * (y * r) ≤ c * n * t - D * t ^ 2)
    (h18 : J n y c x r * (x * n + (1 + x) * t) ≤ (1 + (n + D)) * x * n) :
    ∃ t', 0 < t' ∧ t' ≤ t ∧ x * n + (1 + x) * t' ≤ y ∧
      J n y c x 0 * y * D / (x + y) ≤ c * n * t' - D * t' ^ 2 ∧
      (Row12 n y D c x r → Row12 n y D c x 0) ∧ (y < 1 → RowS n y D c x r → RowS n y D c x 0) ∧
      J n y c x 0 * (x * n + (1 + x) * t') ≤ (1 + (n + D)) * x * n ∧
      ∀ kap, 0 ≤ kap → kap * (1 + r + n) * F n D r < (1 + r - t) * (c * n - t * D) →
        kap * (1 + n) * D < (1 - t') * (c * n - t' * D) := by
  have T0 : 0 < 1 + x := by linarith
  have X0 : 0 < x + y := by linarith
  have yr0 : 0 ≤ y * r := mul_nonneg y0.le r0
  have J0le : ∀ q, 0 ≤ q → J n y c x 0 ≤ J n y c x q := fun q q0 => by
    have := mul_nonneg y0.le q0
    unfold J; linarith
  have H1w : x * (n + t) + t ≤ y * (1 + r) := by linarith
  have cb := eighteenB (n := n) (beta := n + D) (y := y) (b := c + t) (x := x) (t := t) (r := r) (a := 1 + (n + D)) (J := J n y c x r)
    (D := D) rfl (by ring) (by unfold J; ring) x0 n0 t0.le y0.le y1 r0 yr H1w h18
  have xD : 0 ≤ x * D / (1 + x) := div_nonneg (mul_nonneg x0.le D0.le) T0.le
  have ca : c ≤ 1 + (n + D) := by linarith
  have J00 : 0 ≤ J n y c x 0 := by
    have h1 := mul_nonneg T0.le (sub_nonneg.2 cn)
    have h2 : 0 ≤ n - x := sub_nonneg.2 xn
    unfold J; linarith
  have F0 : ∀ q, 0 ≤ q → D ≤ F n D q := fun q q0 => by
    have := mul_nonneg (show 0 ≤ n + D by linarith) q0
    unfold F; linarith
  have JF : ∀ q, 0 ≤ q → J n y c x 0 * y * D ≤ J n y c x q * y * F n D q := fun q q0 =>
    mul_le_mul (mul_le_mul_of_nonneg_right (J0le q q0) y0.le) (F0 q q0) D0.le
      (mul_nonneg (J00.trans (J0le q q0)) y0.le)
  have yrt : y * r < t := by
    have h1 : 0 ≤ J n y c x r * y * F n D r / (x + y) :=
      div_nonneg ((mul_nonneg (mul_nonneg J00 y0.le) D0.le).trans (JF r r0)) X0.le
    have h2 : c * n * t ≤ (1 + (n + D)) * n * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ca n0.le) t0.le
    have h3 : 0 < D * t ^ 2 := mul_pos D0 (pow_pos t0 2)
    have h4 : (1 + (n + D)) * n * (y * r) < (1 + (n + D)) * n * t := by linarith
    exact lt_of_mul_lt_mul_left h4 (mul_nonneg (by linarith) n0.le)
  have xmy : x * (n + t) < y := by linarith
  have xny : x * n < y := by have := mul_pos x0 t0; linarith
  have tr : t < 1 + r := by
    have h1 : t ≤ y * (1 + r) := by
      have := mul_nonneg x0.le (show 0 ≤ n + t by linarith)
      linarith
    have h2 := mul_le_mul_of_nonneg_right y1 (show 0 ≤ 1 + r by linarith)
    have := mul_pos x0 (show 0 < n + t by linarith)
    linarith
  -- lowering `r` at fixed `t`
  have low : ∀ q, 0 ≤ q → q ≤ r →
      J n y c x q * y * F n D q / (x + y) + (1 + (n + D)) * n * (y * q) ≤ c * n * t - D * t ^ 2 ∧
      (Row12 n y D c x r → Row12 n y D c x q) ∧ (y < 1 → RowS n y D c x r → RowS n y D c x q) ∧
      J n y c x q * (x * n + (1 + x) * t) ≤ (1 + (n + D)) * x * n := by
    intro q q0 qr
    have JJ : J n y c x q ≤ J n y c x r := by
      have := mul_le_mul_of_nonneg_left qr y0.le
      unfold J; linarith
    have FF : F n D q ≤ F n D r := add_le_add_right (mul_le_mul_of_nonneg_left qr (by linarith)) D
    have Jq : 0 ≤ J n y c x q := J00.trans (J0le q q0)
    have m := rows_mono n0 y0 D0.le cn x0.le q0 qr yr Jq
    refine ⟨?_, m.1, m.2, ?_⟩
    · have h1 : J n y c x q * y * F n D q ≤ J n y c x r * y * F n D r :=
        mul_le_mul (mul_le_mul_of_nonneg_right JJ y0.le) FF (D0.le.trans (F0 q q0)) (mul_nonneg (Jq.trans JJ) y0.le)
      have h2 := div_le_div_of_nonneg_right h1 X0.le
      have h3 : (1 + (n + D)) * n * (y * q) ≤ (1 + (n + D)) * n * (y * r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left qr y0.le) (mul_nonneg (by linarith) n0.le)
      linarith
    · exact (mul_le_mul_of_nonneg_right JJ (add_nonneg (mul_nonneg x0.le n0.le) (mul_nonneg T0.le t0.le))).trans h18
  rcases lt_or_ge (x * n + (1 + x) * t) y with h | h
  · obtain ⟨l6, l12, lS, l18⟩ := low 0 le_rfl r0
    refine ⟨t, t0, le_rfl, h.le, ?_, l12, lS, l18, fun kap kap0 hq => ?_⟩
    · have e : F n D 0 = D := by unfold F; ring
      rw [e, mul_zero, mul_zero, add_zero] at l6
      exact l6
    · have h1 := q_mono (s := r) (r := 0) n0.le D0.le t0.le (by
        have : (1 + x) * t < 1 := by have := mul_pos x0 n0; linarith
        have := mul_pos x0 t0
        linarith) r0 bt kap0 hq
      have e : F n D 0 = D := by unfold F; ring
      rw [e, add_zero] at h1
      exact h1
  · obtain ⟨r1, hr1⟩ : ∃ r1, r1 = (x * n + (1 + x) * t - y) / y := ⟨_, rfl⟩
    have W : y * (1 + r1) = x * n + (1 + x) * t := by rw [hr1]; field_simp; ring
    have r10 : 0 ≤ r1 := by rw [hr1]; exact div_nonneg (by linarith) y0.le
    have r1r : r1 ≤ r := by
      have h1 : y * r1 ≤ y * r := by linarith
      exact le_of_mul_le_mul_left h1 y0
    obtain ⟨t1, ht1⟩ : ∃ t1, t1 = (y - x * n) / (1 + x) := ⟨_, rfl⟩
    have W0 : y = x * n + (1 + x) * t1 := by rw [ht1]; field_simp; ring
    have t10 : 0 < t1 := by rw [ht1]; exact div_pos (by linarith) T0
    have t1t : t1 ≤ t := by
      have h1 : (1 + x) * t1 ≤ (1 + x) * t := by linarith
      exact le_of_mul_le_mul_left h1 T0
    have tr1 : t < 1 + r1 := by
      have h1 : t ≤ y * (1 + r1) := by
        have := mul_nonneg x0.le (show 0 ≤ n + t by linarith)
        linarith
      have h2 := mul_le_mul_of_nonneg_right y1 (show 0 ≤ 1 + r1 by linarith)
      have := mul_pos x0 (show 0 < n + t by linarith)
      linarith
    obtain ⟨l6, l12, lS, l18⟩ := low r1 r10 r1r
    have yr1 : y * r1 ≤ D := (mul_le_mul_of_nonneg_left r1r y0.le).trans yr
    have m := rows_mono n0 y0 D0.le cn x0.le le_rfl r10 yr1 J00
    refine ⟨t1, t10, t1t, W0.ge, ?_, fun h => m.1 (l12 h), fun y2 h => m.2 y2 (lS y2 h), ?_, fun kap kap0 hq => ?_⟩
    · have h1 := div_le_div_of_nonneg_right (JF r1 r10) X0.le
      have yr' : y * r1 = (1 + x) * (t - t1) := by linarith
      have h2 : 0 ≤ (t - t1) * ((1 + (n + D)) * n * (1 + x) + D * (t + t1) - c * n) := by
        refine mul_nonneg (by linarith) ?_
        have h3 : c * n ≤ (1 + (n + D)) * n := mul_le_mul_of_nonneg_right ca n0.le
        have h4 := mul_nonneg (mul_nonneg (show 0 ≤ 1 + (n + D) by linarith) n0.le) x0.le
        have h5 := mul_nonneg D0.le (show 0 ≤ t + t1 by linarith)
        linarith
      rw [yr'] at l6
      linarith
    · exact mul_le_mul (J0le r1 r10) (by linarith) (add_nonneg (mul_nonneg x0.le n0.le) (mul_nonneg T0.le t10.le))
        (J00.trans (J0le r1 r10)) |>.trans l18
    · exact q_slide n0.le y0 y1 D0.le x0.le r10 kap0 xny.le W W0 tr1 t1t
        (q_mono n0.le D0.le t0.le tr1 r1r bt kap0 hq)

/-! ## What remains -/

/-- The inequalities left for `y ≤ 1`, in `n y D g B` and `tau`, with `x = n - g D`, `t = tau D`, `c = n + B`. All rows that have the
factor `D` are divided by it. -/
structure Reduced (n y D g B tau : ℝ) : Prop where
  n0 : 0 < n
  y0 : 0 < y
  y1 : y ≤ 1
  D0 : 0 < D
  x0 : 0 < n - g * D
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
  q16 : (1 + (n + D)) * (n - g * D) * (1 + n) < (1 + g) * ((1 - tau * D) * ((n + B) * n - tau * D * D))
  pb : (n + D) * (1 + n) * D < (1 - tau * D) * ((n + B) * n - tau * D * D)

/-- **A solution with `y ≤ 1` and `Worst` gives `Reduced`.** -/
theorem reduced_of_solution (S : Shape) (M0 : Solution S) (y1 : S.y ≤ 1) (worst : Worst S.n S.beta S.b S.x S.t S.r) :
    ∃ tau, Reduced S.n S.y (S.beta - S.n) ((S.n - S.x) / (S.beta - S.n)) (S.b - (S.n + S.t)) tau := by
  have five := fiveMore S M0
  have x0 := S.x0
  have B00 := five.B0
  have J00 := five.J0
  have U22 := five.U22
  obtain ⟨n, y, beta, b, x, t, p, r, j, n0, y0, beta0, t0, p0, r0, pj, jx, pbeta, Rpn, b1, yb, B0, e0, wall, H1', H2, H3, H4⟩ := S
  obtain ⟨q, l, sig, v, q0, l0, sig0, v0, vn, l1, S1, S2, S3, S4, S6, S9⟩ := M0
  dsimp only at *
  obtain ⟨D, hD⟩ : ∃ D, beta = n + D := ⟨beta - n, by ring⟩
  obtain ⟨c, hc⟩ : ∃ c, b = c + t := ⟨b - t, by ring⟩
  have eD : beta - n = D := by rw [hD]; ring
  have D0 : 0 < D := by have := mul_pos y0 r0; linarith
  have yr : y * r ≤ D := by linarith
  have cn : n ≤ c := by linarith
  have bt : (n + D) * t ≤ n := by
    have h1 := mul_le_mul_of_nonneg_left H2 (show 0 ≤ n + D by linarith)
    have h2 := mul_le_mul_of_nonneg_right pbeta.le n0.le
    rw [hD] at h2
    linarith
  have d0 : 0 < n - v := by linarith
  have eJ : (1 + x) * (b - (n + t)) + (n - x + y * r) = J n y c x r := by unfold J; rw [hc]; ring
  have eF : beta - n + beta * r = F n D r := by unfold F; rw [hD]; ring
  have J0r : 0 < J n y c x r := eJ ▸ J00
  have F0r : 0 < F n D r := by have := mul_pos beta0 r0; rw [← eF]; linarith
  have X0 : 0 < x + y := by linarith
  have b0 : 0 ≤ b := by linarith
  -- (18)
  have h18 : J n y c x r * (x * n + (1 + x) * t) ≤ (1 + (n + D)) * x * n := by
    have h := (five.eighteen y1).1
    rw [eJ, hD] at h; exact h
  -- (6) at `l = 0`, then at `v = 0`
  have s0 : 0 < t + v := by linarith
  have six0 : J n y c x r * (y * F n D r + v * (beta + y)) / (x + y) + (1 + beta) * (n - v) * (v + y * r)
      + (t + v) ^ 2 * beta ≤ b * (t + v) * (n - v) := by
    have h := five.six
    dsimp only at h
    rw [eJ, eF] at h
    exact sixZero (x := y * r) (Y := y * (n - v + (1 + r)) + v) J0r.le X0.le l0
      (add_nonneg (mul_nonneg y0.le (by linarith)) v0) (mul_nonneg (mul_nonneg b0 s0.le) d0.le) h
  have ayr : (1 + beta) * (y * r) ≤ b * t := by
    have h := five.nine y1
    dsimp only at h
    have h1 : 0 ≤ beta * n * v := mul_nonneg (mul_nonneg beta0.le n0.le) v0
    have h2 : 0 ≤ (b - 1) * v ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ beta * (2 * t * v + t ^ 2) := mul_nonneg beta0.le (add_nonneg (mul_nonneg (by linarith) v0) (sq_nonneg _))
    have h4 : 0 ≤ (t + v) ^ 2 * l := mul_nonneg (sq_nonneg _) l0
    have h5 : 0 ≤ (b - 1) * (1 + x) * y * (beta - n + beta * r + (n - v + (1 + r)) * l) / (x + y) := by
      refine div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) y0.le) ?_) X0.le
      exact add_nonneg (eF ▸ F0r.le) (mul_nonneg (by linarith) l0)
    have h6 : (n - v) * ((1 + beta) * (y * r)) ≤ b * t * ((n - v) * (1 - l)) := by linarith
    have h7 : 0 ≤ b * t * (n - v) * l := mul_nonneg (mul_nonneg (mul_nonneg b0 t0.le) d0.le) l0
    refine le_of_mul_le_mul_left ?_ d0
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
  have ebt : b - t = c := by rw [hc]; ring
  have eJ' : (1 + x) * (c - n) + (n - x + y * r) = J n y c x r := rfl
  have B1 : 0 ≤ c - n := by linarith
  have h12 : Row12 n y D c x r := by
    have h := five.twelve
    dsimp only at h
    rw [ebt, eU, eB, eJ', eF, eL, eD] at h
    rw [hD] at h
    have h' := twelveV (n := n) x0.le y0.le y1 (show 0 ≤ 1 + (n + D) by linarith) er Lr.le (show n - v ≤ n by linarith) h
    exact h'
  have hS : y < 1 → RowS n y D c x r := fun y2 => by
    have h := five.sharp y2
    dsimp only at h
    rw [ebt, eU, eB, eJ', eF, eL, eD] at h
    rw [hD] at h
    exact sharpV x0.le y2 (show 0 ≤ 1 + (n + D) by linarith) er Lr.le B1
      (mul_nonneg (mul_nonneg J0r.le y0.le) F0r.le) d0 (by linarith) h
  have U0 : 0 < beta - x := (mul_pos (mul_pos (by linarith : 0 < 1 + beta) p0) x0).trans U22
  have w1 := le_max_left ((1 + beta) * x / (beta - x)) beta
  have w2 := le_max_right ((1 + beta) * x / (beta - x)) beta
  have atR : ∀ kap, kap ≤ max ((1 + beta) * x / (beta - x)) beta → kap * (1 + r + n) * F n D r < (1 + r - t) * (c * n - t * D) := by
    intro kap kle
    have h := worst
    unfold Worst at h
    rw [eF] at h
    have e : b * n - t * beta = c * n - t * D := by rw [hc, hD]; ring
    rw [e] at h
    refine lt_of_le_of_lt ?_ h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kle (by linarith)) F0r.le
  have ca : c ≤ 1 + (n + D) := by
    have h := (five.eighteen y1).2
    have : 0 ≤ x * (beta - n) / (1 + x) := div_nonneg (mul_nonneg x0.le (by linarith)) (by linarith)
    linarith
  -- `x < n`
  have xn : x < n := by
    by_contra hx
    rw [not_lt] at hx
    have h := mul_lt_mul_of_pos_right (atR _ w1) U0
    have e : (1 + beta) * x / (beta - x) * (1 + r + n) * F n D r * (beta - x) = (1 + beta) * x * (1 + r + n) * F n D r := by
      field_simp
    rw [e] at h
    have tr : t < 1 + r := by
      have h1 : t ≤ y * (1 + r) := by
        have := mul_nonneg x0.le (show 0 ≤ n + t by linarith)
        linarith
      have h2 := mul_le_mul_of_nonneg_right y1 (show 0 ≤ 1 + r by linarith)
      have := mul_pos x0 (show 0 < n + t by linarith)
      linarith
    have UF : beta - x ≤ F n D r := by
      have := mul_nonneg (show 0 ≤ n + D by linarith) r0.le
      unfold F; linarith
    have h1 : (1 + r - t) * (c * n - t * D) ≤ (1 + r + n) * ((1 + beta) * x) := by
      have h2 : c * n - t * D ≤ (1 + beta) * x := by
        have h3 := mul_le_mul (show c ≤ 1 + beta by linarith) hx n0.le (by linarith)
        have := mul_nonneg t0.le D0.le
        linarith
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + r - t by linarith)
      have h5 := mul_le_mul_of_nonneg_right (show 1 + r - t ≤ 1 + r + n by linarith)
        (show 0 ≤ (1 + beta) * x from mul_nonneg (by linarith) x0.le)
      linarith
    have h6 := mul_le_mul h1 UF U0.le (mul_nonneg (by linarith) (mul_nonneg (by linarith) x0.le))
    linarith
  -- `r = 0`
  have H1'' : x * n + (1 + x) * t < y * (1 + r) := by linarith
  obtain ⟨t', t'0, t't, H, k6, k12, kS, k18, kq⟩ := rZero n0 y0 y1 D0 cn x0 xn.le t0 r0.le yr bt H1'' h6 h18
  have hw : ∀ kap, 0 ≤ kap → kap ≤ max ((1 + beta) * x / (beta - x)) beta → kap * (1 + n) * D < (1 - t') * (c * n - t' * D) :=
    fun kap kap0 kle => kq kap kap0 (atR kap kle)
  have q1 := hw _ (div_nonneg (mul_nonneg (show 0 ≤ 1 + beta by linarith) x0.le) U0.le) w1
  have q2 := hw beta beta0.le w2
  obtain ⟨g, hg⟩ : ∃ g, g = (n - x) / D := ⟨_, rfl⟩
  obtain ⟨tau, htau⟩ : ∃ tau, tau = t' / D := ⟨_, rfl⟩
  have ex : x = n - g * D := by rw [hg, div_mul_cancel₀ _ D0.ne']; ring
  have et : t' = tau * D := by rw [htau, div_mul_cancel₀ _ D0.ne']
  have eg : n - x = g * D := by linarith
  have eJ0 : J n y c x 0 = (1 + x) * (c - n) + g * D := by unfold J; rw [← eg]; ring
  have eL0 : L n y D 0 = min (n + D + y) (y * (1 + 1 / n)) := by unfold L; rw [add_zero]
  have eF0 : F n D 0 = D := by unfold F; ring
  have eE0 : E n y D c x 0 = D * (x * (1 + (n + D)) * n - J n y c x 0 * y) := by unfold E; rw [eF0]; ring
  refine ⟨tau, ?_⟩
  rw [eD, eB, ← hg]
  have T0 : 0 < 1 + x := by linarith
  refine ⟨n0, y0, y1, D0, ex ▸ x0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · rw [htau]; exact div_pos t'0 D0
  · rw [← ex, ← et]; exact H
  · rw [← ex, ← eJ0]
    have e1 : J n y c x 0 * y * D / (x + y) = D * (J n y c x 0 * y / (x + y)) := by ring
    have e2 : c * n * t' - D * t' ^ 2 = D * (c * n * tau - (D * tau) ^ 2) := by rw [et]; ring
    rw [e1, e2] at k6
    have e3 : n + (c - n) = c := by ring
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
    have e3 : n + (c - n) = c := by ring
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
    have e3 : n + (c - n) = c := by ring
    rw [e3]
    refine le_of_mul_le_mul_left ?_ D0
    linarith
  · rw [← ex, ← eJ0]
    have h := k12
    have h2 : J n y c x 0 * y * D ≤ x * (1 + (n + D)) * n * D := by
      have h3 := (five.c4 y1)
      dsimp only at h3
      rw [eJ, eF, eD, hD] at h3
      have h4 : J n y c x 0 * y * D ≤ J n y c x r * y * F n D r := by
        have h5 : J n y c x 0 ≤ J n y c x r := by
          have := mul_nonneg y0.le r0.le
          unfold J; linarith
        have h6 : D ≤ F n D r := by
          have := mul_nonneg (show 0 ≤ n + D by linarith) r0.le
          unfold F; linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right h5 y0.le) h6 D0.le (mul_nonneg J0r.le y0.le)
      refine h4.trans (h3.trans ?_)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg x0.le (by linarith))) (by
        have := mul_nonneg y0.le r0.le
        linarith) er (mul_nonneg (mul_nonneg x0.le (by linarith)) n0.le)
    exact le_of_mul_le_mul_right h2 D0
  · rw [← ex, ← eJ0, ← et]; exact k18
  · rw [← ex, ← et]
    have e3 : n + (c - n) = c := by ring
    rw [e3]
    have h := mul_lt_mul_of_pos_right q1 U0
    have e1 : (1 + beta) * x / (beta - x) * (1 + n) * D * (beta - x) = D * ((1 + beta) * x * (1 + n)) := by
      field_simp
    have e2 : (1 - t') * (c * n - t' * D) * (beta - x) = D * ((1 + g) * ((1 - t') * (c * n - t' * D))) := by
      have : beta - x = (1 + g) * D := by rw [hD]; linarith
      rw [this]; ring
    rw [e1, e2, hD] at h
    exact lt_of_mul_lt_mul_left h D0.le
  · rw [← et]
    have e3 : n + (c - n) = c := by ring
    rw [e3, ← hD]
    exact q2

/-! ## The ranges of the letters -/

namespace Reduced

variable {n y D g B tau : ℝ} (h : Reduced n y D g B tau)
include h

theorem t_lt_one : tau * D < 1 := by
  have h1 := h.H1
  have h2 := mul_pos h.x0 h.n0
  have h3 := mul_pos h.x0 (mul_pos h.tau0 h.D0)
  have := h.y1
  linarith

theorem xn_le : (n - g * D) * n ≤ y := by
  have h1 := h.H1
  have h2 := mul_nonneg (show 0 ≤ 1 + (n - g * D) by linarith [h.x0]) (mul_pos h.tau0 h.D0).le
  linarith

theorem B_lt : B < 1 + D := by
  have x0 := h.x0
  have D0 := h.D0
  have t0 := mul_pos h.tau0 h.D0
  have H := h.H1
  have c := eighteenB (n := n) (beta := n + D) (y := y) (b := n + B + tau * D) (x := n - g * D) (t := tau * D) (r := 0)
    (a := 1 + (n + D)) (J := (1 + (n - g * D)) * B + g * D) (D := D) rfl (by ring) (by ring) x0 h.n0 t0.le h.y0.le h.y1 le_rfl
    (by rw [mul_zero]; exact D0.le) (by linarith) h.eighteen
  have : 0 ≤ (n - g * D) * D / (1 + (n - g * D)) := div_nonneg (mul_nonneg x0.le D0.le) (by linarith)
  linarith

theorem D_lt_one : D < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have n0 := h.n0
  have B1 := h.B_lt
  have t0 := mul_pos h.tau0 h.D0
  have t1 := h.t_lt_one
  have h1 := h.pb
  have h2 : (1 - tau * D) * ((n + B) * n - tau * D * D) ≤ (n + 1 + D) * n := by
    have h3 : (n + B) * n - tau * D * D ≤ (n + 1 + D) * n := by
      have := mul_le_mul_of_nonneg_right (show n + B ≤ n + 1 + D by linarith) n0.le
      have := mul_nonneg t0.le h.D0.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - tau * D by linarith)
    have h5 := mul_nonneg t0.le (mul_nonneg (show 0 ≤ n + 1 + D by linarith [h.D0]) n0.le)
    linarith
  have h6 : (n + D) * (1 + n) * 1 ≤ (n + D) * (1 + n) * D :=
    mul_le_mul_of_nonneg_left hc (mul_nonneg (by linarith) (by linarith))
  linarith

theorem B_lt_two : B < 2 := by linarith [h.B_lt, h.D_lt_one]

theorem x_lt_n : n - g * D < n := by
  by_contra hc
  rw [not_lt] at hc
  have n0 := h.n0
  have D0 := h.D0
  have B1 := h.B_lt
  have t0 := mul_pos h.tau0 h.D0
  have t1 := h.t_lt_one
  have g0 : g ≤ 0 := by
    have : g * D ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_left this D0
  have pos : 0 < (1 - tau * D) * ((n + B) * n - tau * D * D) :=
    lt_trans (mul_pos (mul_pos (by linarith) (by linarith)) D0) h.pb
  have h1 : (1 + g) * ((1 - tau * D) * ((n + B) * n - tau * D * D)) ≤ (1 + (n + D)) * n := by
    have h2 := mul_le_mul_of_nonneg_right (show 1 + g ≤ 1 by linarith) pos.le
    have h3 : (n + B) * n - tau * D * D ≤ (1 + (n + D)) * n := by
      have := mul_le_mul_of_nonneg_right (show n + B ≤ 1 + (n + D) by linarith) n0.le
      have := mul_nonneg t0.le D0.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - tau * D by linarith)
    have h5 := mul_nonneg t0.le (mul_nonneg (show 0 ≤ 1 + (n + D) by linarith) n0.le)
    linarith
  have h6 : (1 + (n + D)) * n * (1 + n) ≤ (1 + (n + D)) * (n - g * D) * (1 + n) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith)) (by linarith)
  have h7 := mul_pos (mul_pos (show 0 < 1 + (n + D) by linarith) n0) n0
  linarith [h.q16]

theorem g_pos : 0 < g := by
  have h1 := h.x_lt_n
  have : 0 < g * D := by linarith
  exact pos_of_mul_pos_left this h.D0.le

/-- The bound of the right side of (12) without `J` and without the maximum. -/
theorem twelve_le : (n + B) * g ≤ B * (n - g * D)
    + (n - g * D) * (1 + (n + D)) * n / min (n + D + y) (y * (1 + 1 / n))
    + (n - g * D) * (1 + (n + D)) * B / (1 + (n - g * D)) := by
  have n0 := h.n0
  have x0 := h.x0
  have y0 := h.y0
  have y1 := h.y1
  have D0 := h.D0
  have B0 := h.B0
  have gD : 0 ≤ g * D := (mul_pos h.g_pos D0).le
  have h1 := h.twelve
  dsimp only at h1
  obtain ⟨x, hx⟩ : ∃ x, x = n - g * D := ⟨_, rfl⟩
  obtain ⟨Lv, hL⟩ : ∃ Lv, Lv = min (n + D + y) (y * (1 + 1 / n)) := ⟨_, rfl⟩
  rw [← hx, ← hL] at h1
  rw [← hx] at x0
  rw [← hx, ← hL]
  have L0 : 0 < Lv := by
    rw [hL]; exact lt_min (by linarith) (mul_pos y0 (add_pos one_pos (div_pos one_pos n0)))
  have T0 : 0 < 1 + x := by linarith
  have A0 : 0 ≤ x * (1 + (n + D)) := mul_nonneg x0.le (by linarith)
  have m : max 0 (B * Lv - n * (1 - y)) ≤ B * Lv :=
    max_le (mul_pos B0 L0).le (by have := mul_nonneg n0.le (sub_nonneg.2 y1); linarith)
  have J0 : 0 ≤ ((1 + x) * B + g * D) * y := mul_nonneg (add_nonneg (mul_pos T0 B0).le gD) y0.le
  have h2 : (x * (1 + (n + D)) * n - ((1 + x) * B + g * D) * y
        + x * (1 + (n + D)) * max 0 (B * Lv - n * (1 - y)) / (1 + x)) / Lv
      ≤ (x * (1 + (n + D)) * n + x * (1 + (n + D)) * (B * Lv) / (1 + x)) / Lv := by
    refine div_le_div_of_nonneg_right ?_ L0.le
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left m A0) T0.le
    linarith
  have e : (x * (1 + (n + D)) * n + x * (1 + (n + D)) * (B * Lv) / (1 + x)) / Lv
      = x * (1 + (n + D)) * n / Lv + x * (1 + (n + D)) * B / (1 + x) := by
    field_simp
  linarith

theorem n_lt : n < 9 / 4 := by
  by_contra hc
  rw [not_lt] at hc
  have n0 := h.n0
  have x0 := h.x0
  have y0 := h.y0
  have y1 := h.y1
  have D0 := h.D0
  have D1 := h.D_lt_one
  have B0 := h.B0
  have g0 := h.g_pos
  have xn := h.xn_le
  have h1 := h.twelve_le
  have gx : n - (n - g * D) ≤ g := by
    have := mul_le_mul_of_nonneg_left D1.le g0.le
    linarith
  obtain ⟨x, hx⟩ : ∃ x, x = n - g * D := ⟨_, rfl⟩
  rw [← hx] at h1 gx x0 xn
  have m : min (n + D + y) (y * (1 + 1 / n)) = y * (1 + 1 / n) := by
    refine min_eq_right ?_
    have h2 : y * (1 / n) ≤ 1 := by
      rw [mul_one_div, div_le_one n0]; linarith
    linarith
  rw [m] at h1
  have xn1 : x * n ≤ 1 := xn.trans y1
  have A : x * (1 + (n + D)) * n / (y * (1 + 1 / n)) ≤ n * (n + 2) / (n + 1) := by
    rw [div_le_div_iff₀ (mul_pos y0 (add_pos one_pos (div_pos one_pos n0))) (by linarith)]
    have e : n * (n + 2) * (y * (1 + 1 / n)) = (n + 2) * y * (n + 1) := by field_simp
    rw [e]
    have h2 : (1 + (n + D)) * (x * n) ≤ (n + 2) * y := mul_le_mul (by linarith) xn (mul_pos x0 n0).le (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ n + 1 by linarith)
    linarith
  have C : x * (1 + (n + D)) * B / (1 + x) ≤ B * (n + 2) / (n + 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h2 : (1 + (n + D)) * (x * (n + 1)) ≤ (n + 2) * (1 + x) :=
      mul_le_mul (by linarith) (by linarith) (mul_nonneg x0.le (by linarith)) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 B0.le
    linarith
  have xi : x ≤ 1 / n := by rw [le_div_iff₀ n0]; exact xn1
  have h4 : (n + B) * (n - 1 / n) ≤ (n + B) * g :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : B * x ≤ B * (1 / n) := mul_le_mul_of_nonneg_left xi B0.le
  have e : (n + B) * (n - 1 / n) - (B * (1 / n) + n * (n + 2) / (n + 1) + B * (n + 2) / (n + 1))
      = (n * (n ^ 3 - 3 * n - 1) + B * (n ^ 3 - 4 * n - 2)) / (n * (n + 1)) := by
    field_simp; ring
  have n2 : (81 : ℝ) / 16 ≤ n ^ 2 := by
    have := mul_le_mul hc hc (by norm_num) n0.le
    linarith
  have n3 : 81 / 16 * n ≤ n ^ 3 := by
    have := mul_le_mul_of_nonneg_right n2 n0.le
    linarith
  have p1 : 0 < n * (n ^ 3 - 3 * n - 1) := mul_pos n0 (by linarith)
  have p2 : 0 ≤ B * (n ^ 3 - 4 * n - 2) := mul_nonneg B0.le (by linarith)
  have p3 : 0 < (n * (n ^ 3 - 3 * n - 1) + B * (n ^ 3 - 4 * n - 2)) / (n * (n + 1)) :=
    div_pos (by linarith) (mul_pos n0 (by linarith))
  linarith

theorem g_lt : g < 41 / 8 := by
  have n0 := h.n0
  have x0 := h.x0
  have y0 := h.y0
  have D0 := h.D0
  have D1 := h.D_lt_one
  have B0 := h.B0
  have n1 := h.n_lt
  have xn := h.xn_le.trans h.y1
  have xy := h.xn_le
  have xlt := h.x_lt_n
  have h1 := h.twelve_le
  obtain ⟨x, hx⟩ : ∃ x, x = n - g * D := ⟨_, rfl⟩
  rw [← hx] at h1 x0 xn xy xlt
  have x1 : x ≤ 1 := by
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul hc (show 1 ≤ n by linarith) one_pos x0.le
    linarith
  have A : x * (1 + (n + D)) * n / min (n + D + y) (y * (1 + 1 / n)) ≤ 2 * n := by
    have L0 : 0 < min (n + D + y) (y * (1 + 1 / n)) :=
      lt_min (by linarith) (mul_pos y0 (add_pos one_pos (div_pos one_pos n0)))
    rw [div_le_iff₀ L0, mul_min_of_nonneg _ _ (show 0 ≤ 2 * n by linarith)]
    refine le_min ?_ ?_
    · have h2 : x * (n + D) ≤ 1 * (n + D) := mul_le_mul_of_nonneg_right x1 (by linarith)
      have h3 : x * (1 + (n + D)) ≤ 2 * (n + D + y) := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 n0.le
      linarith
    · have e : 2 * n * (y * (1 + 1 / n)) = 2 * y * (n + 1) := by field_simp
      rw [e]
      have h2 : (x * n) * (1 + (n + D)) ≤ y * (2 * (n + 1)) := mul_le_mul xy (by linarith) (by linarith) y0.le
      linarith
  have C : x * (1 + (n + D)) * B / (1 + x) ≤ 17 / 8 * B := by
    rw [div_le_iff₀ (by linarith)]
    have h2 : x * (1 + (n + D)) ≤ x * (17 / 4) := mul_le_mul_of_nonneg_left (by linarith) x0.le
    have h3 : x * (1 + (n + D)) ≤ 17 / 8 * (1 + x) := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 B0.le
    linarith
  have h5 : B * x ≤ B * 1 := mul_le_mul_of_nonneg_left x1 B0.le
  have h6 : (n + B) * g < (n + B) * (41 / 8) := by linarith
  exact lt_of_mul_lt_mul_left h6 (by linarith)

end Reduced

/-! ## Instances of the hypotheses -/

/-- The hypotheses of `rZero`. -/
example : ∃ n y D c x t r : ℝ, 0 < n ∧ 0 < y ∧ y ≤ 1 ∧ 0 < D ∧ n ≤ c ∧ 0 < x ∧ x ≤ n ∧ 0 < t ∧ 0 ≤ r ∧ y * r ≤ D ∧ (n + D) * t ≤ n ∧
    x * n + (1 + x) * t < y * (1 + r) ∧ J n y c x r * y * F n D r / (x + y) + (1 + (n + D)) * n * (y * r) ≤ c * n * t - D * t ^ 2 ∧
    J n y c x r * (x * n + (1 + x) * t) ≤ (1 + (n + D)) * x * n :=
  ⟨1, 1, 1/100, 13/10, 1/2, 1/10, 1/1000, by norm_num [J, F]⟩

end MinimalityExtra.PentagonalBipyramid.SmallY

end
