module

public import Minimality.A97
public import Minimality.A96
public import Minimality.A101S6a
public import Minimality.A101S6s

@[expose] public section

set_option autoImplicit false

/-!
# A101: wall leaf `A92.ResRefl6` -- skeleton from Astra A98 sec. 3 (+ scalar parts of the `[proved]` 3b items)

`resRefl6_of (h : ResRefl7) : A92.ResRefl6`.  Every lemma below is one bullet of A98 sec. 3.
`ResRefl7` is the residue Astra marks `[hypothesis]`.

Conventions: `S = sdOf x`; `eta = 1 - S.lam`; `M = x4 - x0`, `N = x5 - x0`; `z_l(M) = <x l, M>`;
`V3 x F = <N3, x6 - x1>` has the sign of Astra's `V` (`n3(A) = <N3, x0 - x1> > 0`); `V - U ~ <N3, x6 - x2>`;
`e = oblX2 x 5`, `q = oblX2 x 3`; `a <= 1` is `oblX0 x 4 <= 1` (equivalently `p <= v`).
-/

namespace Minimality.A101

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ## Scalar lemmas: A89 1c gaps for `p >= ηv` (new: `sc_11v`, `sc_11e`, `sc_14'`, `gaps_eta`) -/

section Scalars
variable {p m h κ u v R lam θ d0 Q B0 v0 D H R0 P L : ℝ}

set_option maxHeartbeats 1600000 in
/-- (11) for `v >= p` (A89 1c chain with the strictness case analysis). -/
theorem sc_11v (hp : 0 < p) (hm : 0 < m) (hh : 0 < h) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0)
    (hR0 : 0 ≤ R0) (hκ : 0 ≤ κ) (hl1 : lam < 1) (hl0 : 0 < lam) (hhη : h ≤ 1 - lam)
    (hu1 : 1 ≤ u) (hv0 : 0 < v0) (hvp : p ≤ v)
    (e1 : (1 - lam) / u + lam / v0 = 1) (e2 : R = v0 * (1 + κ / u)) (eR : R = v + κ)
    (eP : P = R0 + θ * (1 - θ)) (eQ : Q = p * d0 * P) (eB0 : B0 = v * (1 - θ) + κ)
    (k1 : R ≤ p + m) (k3 : m * u ≤ p * d0 * (R0 + (1 - θ))) (k4 : h * R ≤ p * d0 * (R0 + θ))
    (c3 : p * d0 * R0 ≤ m * h) (q1 : Q ≤ u * lam * θ) (q2 : Q ≤ (1 - lam) * B0) :
    (v - p) * Q < p * d0 * θ * B0 := by
  have hu : 0 < u := by linarith
  have hη : 0 < 1 - lam := by linarith
  have hσ : 0 < 1 - θ := by linarith
  have e1' : (1 - lam) * v0 + lam * u = u * v0 := by field_simp at e1; linarith
  have e2' : u * R = v0 * (u + κ) := by rw [e2]; field_simp
  have hRv : v0 ≤ R := by
    rw [e2]
    exact le_mul_of_one_le_right hv0.le (by linarith only [div_nonneg hκ hu.le])
  have hQe : Q = p * d0 * (R0 + θ * (1 - θ)) := by rw [eQ, eP]
  have hB0 : B0 = R * (1 - θ) + κ * θ := by rw [eB0, eR]; ring
  have hul : u * lam = v0 * (u - (1 - lam)) := by linarith
  have hulpos : 0 < u * lam * θ := by positivity
  by_contra hcon
  push Not at hcon
  -- slacks
  have T1 : 0 ≤ (v - p) * (u * lam * θ - Q) := mul_nonneg (by linarith) (by linarith)
  have T2 : 0 ≤ (p + m - R) * (u * lam * θ) := mul_nonneg (by linarith) hulpos.le
  have a3 : 0 ≤ m * (1 - lam - h) := mul_nonneg hm.le (by linarith)
  have a4 : 0 ≤ κ * (u - (1 - lam)) := mul_nonneg hκ (by linarith)
  have T3 : 0 ≤ v0 * θ * (m * (1 - lam - h) + κ * (u - (1 - lam))) :=
    mul_nonneg (mul_nonneg hv0.le hθ0.le) (add_nonneg a3 a4)
  have s3a : 0 ≤ p * d0 * (R0 + (1 - θ)) - m * u := by linarith
  have s3b : 0 ≤ m * h - p * d0 * R0 := by linarith
  have T4 : 0 ≤ v0 * θ * ((p * d0 * (R0 + (1 - θ)) - m * u) + (m * h - p * d0 * R0)) :=
    mul_nonneg (mul_nonneg hv0.le hθ0.le) (add_nonneg s3a s3b)
  have b5 : 0 ≤ (R - v0) * (1 - θ) + κ * θ := add_nonneg (mul_nonneg (by linarith) hσ.le) (mul_nonneg hκ hθ0.le)
  have T5 : 0 ≤ p * d0 * θ * ((R - v0) * (1 - θ) + κ * θ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hp.le hd0.le) hθ0.le) b5
  have key : p * d0 * θ * B0 - (v - p) * Q =
      (v - p) * (u * lam * θ - Q) + (p + m - R) * (u * lam * θ) +
      v0 * θ * (m * (1 - lam - h) + κ * (u - (1 - lam))) +
      v0 * θ * ((p * d0 * (R0 + (1 - θ)) - m * u) + (m * h - p * d0 * R0)) +
      p * d0 * θ * ((R - v0) * (1 - θ) + κ * θ) := by
    have hv : v = R - κ := by linarith
    rw [hB0]
    rw [hv]
    linear_combination (-(m - κ) * θ) * hul
  have hsum : p * d0 * θ * B0 - (v - p) * Q ≤ 0 := sub_nonpos.2 hcon
  -- all slacks vanish
  have z2 : (p + m - R) * (u * lam * θ) = 0 := by linarith only [key, hsum, T1, T2, T3, T4, T5]
  have hR : R = p + m := by
    have := mul_eq_zero.1 z2
    rcases this with h0 | h0
    · linarith
    · exact absurd h0 hulpos.ne'
  have z3 : v0 * θ * (m * (1 - lam - h) + κ * (u - (1 - lam))) = 0 := by linarith only [key, hsum, T1, T2, T3, T4, T5]
  have hvθ : 0 < v0 * θ := mul_pos hv0 hθ0
  have z3' : m * (1 - lam - h) + κ * (u - (1 - lam)) = 0 := by
    rcases mul_eq_zero.1 z3 with h0 | h0
    · exact absurd h0 hvθ.ne'
    · exact h0
  have hh' : h = 1 - lam := by
    have : m * (1 - lam - h) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  have hκ0 : κ = 0 := by
    have : κ * (u - (1 - lam)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · linarith
  have z4 : v0 * θ * ((p * d0 * (R0 + (1 - θ)) - m * u) + (m * h - p * d0 * R0)) = 0 := by linarith only [key, hsum, T1, T2, T3, T4, T5]
  have z4' : (p * d0 * (R0 + (1 - θ)) - m * u) + (m * h - p * d0 * R0) = 0 := by
    rcases mul_eq_zero.1 z4 with h0 | h0
    · exact absurd h0 hvθ.ne'
    · exact h0
  have hc3 : p * d0 * R0 = m * h := by linarith
  -- contradiction with q2
  have hk4 : h * (p + m) ≤ p * d0 * (R0 + θ) := by rw [← hR]; exact k4
  have hhd : h ≤ d0 * θ := by
    have e1 : h * (p + m) = h * p + m * h := by ring
    have e2 : p * d0 * (R0 + θ) = p * d0 * R0 + p * d0 * θ := by ring
    have : p * h ≤ p * (d0 * θ) := by linarith [e1, e2, hk4, hc3]
    exact le_of_mul_le_mul_left this hp
  have hQ : Q ≥ m * h + p * h * (1 - θ) := by
    have := mul_le_mul_of_nonneg_left hhd (mul_nonneg hp.le hσ.le)
    have e3 : p * d0 * (R0 + θ * (1 - θ)) = p * d0 * R0 + p * (1 - θ) * (d0 * θ) := by ring
    rw [hQe, e3]
    linarith only [hc3, this]
  have hB : B0 = (p + m) * (1 - θ) := by rw [hB0, hR, hκ0]; ring
  rw [hB, ← hh'] at q2
  linarith only [hQ, q2, mul_pos (mul_pos hm hh) hθ0]

/-- (14) with the hypothesis `p >= η v` (instead of `v < p`) -/
theorem sc_14' (hp : 0 < p) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0) (hR0 : 0 ≤ R0) (hκ : 0 ≤ κ)
    (hv : 0 < v) (hpη : (1 - lam) * v ≤ p) (hu1 : 1 ≤ u) (hvu : v ≤ u)
    (eP : P = R0 + θ * (1 - θ)) (eQ : Q = p * d0 * P) (eR : R = v + κ)
    (eB0 : B0 = v * (1 - θ) + κ) (eL : L = v * R0 - κ * θ)
    (I1 : v * (u - (1 - lam)) = lam * u - κ * (u - 1))
    (h13 : Q ≤ u * θ * B0) (q2 : Q ≤ (1 - lam) * B0) (hD0 : 0 ≤ D) (hDd : D ≤ d0) :
    Q * (v + D) ≤ u * (Q - D * L + R * B0) := by
  have hP : 0 < P := by rw [eP]; nlinarith [mul_pos hθ0 (sub_pos.2 hθ1)]
  have hQ : 0 < Q := by rw [eQ]; positivity
  have hB : 0 < B0 := by rw [eB0]; nlinarith [mul_pos hv (sub_pos.2 hθ1)]
  have hL : L = v * P - θ * B0 := by rw [eL, eP, eB0]; ring
  have hR : 0 < R := by rw [eR]; linarith
  have f0 : Q * v ≤ u * (Q + R * B0) := by nlinarith [mul_nonneg (sub_nonneg.2 hvu) hQ.le, mul_nonneg (by linarith : (0:ℝ) ≤ u) (mul_pos hR hB).le]
  have fd : Q * (v + d0) ≤ u * (Q - d0 * L + R * B0) := by
    have key : p * (u * (Q - d0 * L + R * B0) - Q * (v + d0)) =
        u * p * R * B0 + (u * p * d0 * θ * B0 - p * d0 * Q) + Q * (u * p - u * v - p * v) := by
      rw [hL, eQ]; ring
    have t1 : p * d0 * Q ≤ u * p * d0 * θ * B0 := by nlinarith [mul_le_mul_of_nonneg_left h13 (mul_pos hp hd0).le]
    have t2 : 0 ≤ u * p * R * B0 + Q * (u * p - u * v - p * v) := by
      by_cases hc : 0 ≤ u * p - u * v - p * v
      · nlinarith [mul_pos (mul_pos (by linarith : (0:ℝ) < u) hp) (mul_pos hR hB), mul_nonneg hQ.le hc]
      · push Not at hc
        have a1 : (1 - lam) * B0 * (u * p - u * v - p * v) ≤ Q * (u * p - u * v - p * v) :=
          mul_le_mul_of_nonpos_right q2 hc.le
        have a2 : u * p * R + (1 - lam) * (u * p - u * v - p * v) = p * κ + u * (p - (1 - lam) * v) := by
          have : u * p * R + (1 - lam) * (u * p - u * v - p * v) - (p * κ + u * (p - (1 - lam) * v)) = p * (v * (u - (1 - lam)) + κ * (u - 1) - lam * u) := by
            rw [eR]; ring
          have h0 : p * (v * (u - (1 - lam)) + κ * (u - 1) - lam * u) = 0 := by rw [I1]; ring
          linarith
        have w : 0 ≤ p - (1 - lam) * v := by linarith
        have a3 : 0 ≤ p * κ + u * (p - (1 - lam) * v) :=
          add_nonneg (mul_nonneg hp.le hκ) (mul_nonneg (by linarith : (0:ℝ) ≤ u) w)
        have a4 := mul_nonneg hB.le a3
        rw [← a2] at a4
        linarith [mul_nonneg hQ.le hQ.le]
    have : 0 ≤ p * (u * (Q - d0 * L + R * B0) - Q * (v + d0)) := by rw [key]; linarith
    have := nonneg_of_mul_nonneg_right this hp
    linarith
  have : d0 * (u * (Q - D * L + R * B0) - Q * (v + D)) =
      (d0 - D) * (u * (Q + R * B0) - Q * v) + D * (u * (Q - d0 * L + R * B0) - Q * (v + d0)) := by ring
  have h2 : 0 ≤ d0 * (u * (Q - D * L + R * B0) - Q * (v + D)) := by
    rw [this]; nlinarith [mul_nonneg (sub_nonneg.2 hDd) (sub_nonneg.2 f0), mul_nonneg hD0 (sub_nonneg.2 fd)]
  have := nonneg_of_mul_nonneg_right h2 hd0
  linarith


/-- (11) for all `v > 0` (no hypothesis relating `p` and `v`): `Q - D L > 0` on `(0, d0]`. -/
theorem sc_11e (hp : 0 < p) (hm : 0 < m) (hh : 0 < h) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0)
    (hR0 : 0 ≤ R0) (hκ : 0 ≤ κ) (hl1 : lam < 1) (hl0 : 0 < lam) (hhη : h ≤ 1 - lam)
    (hu1 : 1 ≤ u) (hv0 : 0 < v0) (hv : 0 < v)
    (e1 : (1 - lam) / u + lam / v0 = 1) (e2 : R = v0 * (1 + κ / u)) (eR : R = v + κ)
    (eP : P = R0 + θ * (1 - θ)) (eQ : Q = p * d0 * P) (eB0 : B0 = v * (1 - θ) + κ)
    (eL : L = v * R0 - κ * θ)
    (k1 : R ≤ p + m) (k3 : m * u ≤ p * d0 * (R0 + (1 - θ))) (k4 : h * R ≤ p * d0 * (R0 + θ))
    (c3 : p * d0 * R0 ≤ m * h) (q1 : Q ≤ u * lam * θ) (q2 : Q ≤ (1 - lam) * B0)
    (hD0 : 0 < D) (hDd : D ≤ d0) : 0 < Q - D * L := by
  rcases lt_or_ge v p with hvp | hvp
  · exact A92.sc_11 hp hθ0 hθ1 hd0 hR0 hκ hv hvp eP eQ eB0 eL hD0 hDd
  · have hP : 0 < P := by rw [eP]; nlinarith [mul_pos hθ0 (sub_pos.2 hθ1)]
    have hQ : 0 < Q := by rw [eQ]; positivity
    have hB : 0 < B0 := by rw [eB0]; nlinarith [mul_pos hv (sub_pos.2 hθ1)]
    have hL : L = v * P - θ * B0 := by rw [eL, eP, eB0]; ring
    have key := sc_11v hp hm hh hθ0 hθ1 hd0 hR0 hκ hl1 hl0 hhη hu1 hv0 hvp e1 e2 eR eP eQ eB0 k1 k3 k4 c3 q1 q2
    have hd : 0 < Q - d0 * L := by
      have h1 : (v - p) * P < θ * B0 := by
        have : p * d0 * ((v - p) * P) < p * d0 * (θ * B0) := by rw [eQ] at key; nlinarith [key]
        exact lt_of_mul_lt_mul_left this (mul_pos hp hd0).le
      have : Q - d0 * L = d0 * ((p - v) * P + θ * B0) := by rw [hL, eQ]; ring
      rw [this]; exact mul_pos hd0 (by linarith)
    have : d0 * (Q - D * L) = (d0 - D) * Q + D * (Q - d0 * L) := by ring
    have h2 : 0 < d0 * (Q - D * L) := by
      rw [this]; nlinarith [mul_nonneg (sub_nonneg.2 hDd) hQ.le, mul_pos hD0 hd]
    exact pos_of_mul_pos_right h2 hd0.le

set_option maxHeartbeats 800000 in
/-- the three depth gaps at `M` in scalar form for `p >= η v` (A89 (10)-(14)); the old `A92.gaps_vu` had `v < p`. -/
theorem gaps_eta (D5 D4 : ℝ) (hp : 0 < p) (hm : 0 < m) (hh : 0 < h) (hκ : 0 ≤ κ) (hκm : κ < m) (hmL : m ≤ lam)
    (hhη : h ≤ 1 - lam) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0) (hR0 : 0 ≤ R0)
    (hv : 0 < v) (hpη : (1 - lam) * v ≤ p) (hu1 : 1 ≤ u) (hvu : v ≤ u) (hl1 : lam < 1)
    (hv0 : 0 < v0) (hv01 : v0 ≤ 1)
    (e1 : (1 - lam) / u + lam / v0 = 1) (e2 : R = v0 * (1 + κ / u))
    (eP : P = R0 + θ * (1 - θ)) (eQ : Q = p * d0 * P) (eR : R = v + κ)
    (eB0 : B0 = v * (1 - θ) + κ) (eL : L = v * R0 - κ * θ)
    (q1 : Q ≤ u * lam * θ) (q2 : Q ≤ (1 - lam) * B0)
    (k1 : R ≤ p + m) (k3 : m * u ≤ p * d0 * (R0 + (1 - θ))) (k4 : h * R ≤ p * d0 * (R0 + θ))
    (c3 : p * d0 * R0 ≤ m * h)
    (hD5 : 0 < D5) (hD5d : D5 ≤ d0) (hD4 : 0 < D4) (hD4d : D4 ≤ d0) :
    0 < Q - D5 * L ∧ (Q - D5 * L) / (u + D5) < B0 ∧
      (Q - D5 * L) / (u + D5) < (Q - D4 * L + R * B0) / (v + D4) := by
  have hl0 : 0 < lam := lt_of_lt_of_le hm hmL
  have hu : 0 < u := by linarith
  have I1 := A92.sc_I1 hu hv0 e1 e2 eR
  have h13 := A92.sc_13 hu1 hv0 hv01 hθ0 hθ1 hl0 hl1 hκ e1 e2 (by rw [eB0, eR]; ring) q1 q2
  have hP : 0 < P := by rw [eP]; exact add_pos_of_nonneg_of_pos hR0 (mul_pos hθ0 (sub_pos.2 hθ1))
  have hQ : 0 < Q := by rw [eQ]; positivity
  have hB : 0 < B0 := by rw [eB0]; exact add_pos_of_pos_of_nonneg (mul_pos hv (sub_pos.2 hθ1)) hκ
  have g1 := sc_11e hp hm hh hθ0 hθ1 hd0 hR0 hκ hl1 hl0 hhη hu1 hv0 hv e1 e2 eR eP eQ eB0 eL k1 k3 k4 c3 q1 q2 hD5 hD5d
  have g4 := sc_14' hp hθ0 hθ1 hd0 hR0 hκ hv hpη hu1 hvu eP eQ eR eB0 eL I1 h13 q2 hD4.le hD4d
  have h7 : m * u * θ ≤ Q := by
    rw [eQ, eP]
    have := mul_le_mul_of_nonneg_right k3 hθ0.le
    linarith only [this, mul_nonneg (mul_pos hp hd0).le (mul_nonneg hR0 (sub_pos.2 hθ1).le)]
  have hQuL : 0 < Q + u * L := by
    rw [eL]
    linarith only [h7, mul_nonneg (mul_nonneg hu.le hv.le) hR0, mul_pos (mul_pos hu hθ0) (sub_pos.2 hκm)]
  have hu5 : 0 < u + D5 := by linarith
  have hv4 : 0 < v + D4 := by linarith
  have c5Q : (Q - D5 * L) / (u + D5) < Q / u := by
    rw [div_lt_div_iff₀ hu5 hu]; linarith [mul_pos hD5 hQuL]
  have cQ : Q / u ≤ (Q - D4 * L + R * B0) / (v + D4) := by
    rw [div_le_div_iff₀ hu hv4]; linarith [g4]
  have cB : Q / u < B0 := by
    rw [div_lt_iff₀ hu]
    have hη1 : (1 - lam) * B0 < B0 := by linarith only [mul_pos hl0 hB]
    linarith only [q2, hη1, mul_le_mul_of_nonneg_right hu1 hB.le]
  exact ⟨g1, c5Q.trans cB, c5Q.trans_le cQ⟩


/-- `Q + u L > 0` (A89 1c, last display of (12)): `z5 - z0 = F4 DD F5 (Q + u L)`. -/
theorem QuL_pos101b (hp : 0 < p) (hm : 0 < m) (hκm : κ < m) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0)
    (hR0 : 0 ≤ R0) (hv : 0 < v) (hu : 0 < u)
    (eP : P = R0 + θ * (1 - θ)) (eQ : Q = p * d0 * P) (eL : L = v * R0 - κ * θ)
    (k3 : m * u ≤ p * d0 * (R0 + (1 - θ))) : 0 < Q + u * L := by
  have h7 : m * u * θ ≤ Q := by
    rw [eQ, eP]
    have := mul_le_mul_of_nonneg_right k3 hθ0.le
    nlinarith [mul_nonneg (mul_pos hp hd0).le (mul_nonneg hR0 hθ0.le)]
  rw [eL]
  nlinarith [mul_nonneg (mul_nonneg hu.le hv.le) hR0, mul_pos (mul_pos hu hθ0) (sub_pos.2 hκm)]

end Scalars

open Minimality.WallEdges (chi dlt lam F4 F5 L4 L5 K4 mm hh)

/-! ## Scalar definitions (A92 2c, A98 sec. 2) -/

/-- `L0 = (λ - m) / (p (λ - κ))`. -/
noncomputable def L0T (S : SD) : ℝ := (S.lam - S.m) / (S.p * (S.lam - S.κ))

/-- `Z z2` at `Tw(L0)` (A92 (19)): `p R0 - h σ + L0 [Q - κ (p θ + h)]`; positive endpoint iff `> 0`. -/
noncomputable def z2end (S : SD) : ℝ :=
  S.p * S.R0 - S.h * (1 - S.θ) + L0T S * (S.Q - S.κ * (S.p * S.θ + S.h))

/-- the scalar test (2): `Rσ - D4 R0 + L0 [Q + κ (R + D4 θ)] > 0` is `0 < G4 S`. -/
noncomputable def G4 (S : SD) : ℝ :=
  S.R * (1 - S.θ) - S.D4 * S.R0 + L0T S * (S.Q + S.κ * (S.R + S.D4 * S.θ))

/-! ## The wall context without the `s, t < 1`, `a > 1` hypotheses -/

structure WCtx (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  N : N2Hyp x F s t
  C : Cover11 (B5 x) (B4 x) (pp x) (ys F)
  R : Residue12 (QQ x) (WallEdges.dlt x) (PP x) (pp x) (ys F) (D5 x) (WallEdges.lam x) (e5 x) (D4 x)
        (1 - WallEdges.lam x) (e4 x)
  d : ⟪x 0, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫
  χ : WallEdges.chi x ≤ ⟪x 0 - x 2, x 0 - x 2⟫
  hV : ⟪F.N 3, x 6 - x 2⟫ ≤ 0

/-- `V3 = <N3, x6 - x1>` has the sign of Astra's `V`. -/
noncomputable def V3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : ℝ := ⟪F.N 3, x 6 - x 1⟫

/-- depth at `M = x4 - x0` -/
noncomputable def zM (x : Fin 7 → ℝ³) (l : Fin 7) : ℝ := ⟪x l, x 4 - x 0⟫

/-! scalar helpers in the `V <= U` regime (`Reg2`) -/

theorem hηu_c {S : SD} (a : ScA S) (b : A92.Reg2 S) : 1 - S.lam < S.u := by
  have := b.hu1; have : 0 < S.lam := by linarith [a.hm, a.hmL]
  linarith

theorem lam_lt_v0_c {S : SD} (a : ScA S) (b : A92.Reg2 S) : S.lam < S.v0 := by
  have hu : 0 < S.u := by linarith [b.hu1]
  have hl : 0 < S.lam := by linarith [a.hm, a.hmL]
  have h1 : 0 < (1 - S.lam) / S.u := div_pos (by linarith [a.hl1]) hu
  have h2 : S.lam / S.v0 < 1 := by linarith [b.e1]
  rw [div_lt_one b.hv0] at h2; exact h2

theorem R_gt_lam_c {S : SD} (a : ScA S) (b : A92.Reg2 S) : S.lam < S.R := by
  have hu : 0 < S.u := by linarith [b.hu1]
  have h := lam_lt_v0_c a b
  have h2 : 0 ≤ S.κ / S.u := div_nonneg a.hκ0 hu.le
  rw [b.e2]; nlinarith [b.hv0]

theorem B0_pos_c {S : SD} (a : ScA S) (b : A92.Reg2 S) : 0 < S.B0 := by
  rw [a.eB0]; nlinarith [b.hv, a.hθ1, a.hκ0, mul_pos b.hv (show 0 < 1 - S.θ by linarith [a.hθ1])]

theorem Qmu_c {S : SD} (a : ScA S) (k3 : S.m * S.u ≤ S.p * S.d0 * (S.R0 + (1 - S.θ))) :
    S.m * S.u * S.θ ≤ S.Q := by
  have hpd : 0 < S.p * S.d0 := mul_pos a.hp a.hd0
  have h1 := mul_le_mul_of_nonneg_left k3 a.hθ0.le
  have h2 : S.θ * (S.R0 + (1 - S.θ)) ≤ S.P := by
    rw [a.eP]; nlinarith [mul_nonneg a.hR0 (show 0 ≤ 1 - S.θ by linarith [a.hθ1])]
  have h3 : S.p * S.d0 * (S.θ * (S.R0 + (1 - S.θ))) ≤ S.p * S.d0 * S.P := mul_le_mul_of_nonneg_left h2 hpd.le
  rw [a.eQ]; nlinarith [h1, h3]

theorem Qh_c {S : SD} (a : ScA S) (k4 : S.h * S.R ≤ S.p * S.d0 * (S.R0 + S.θ)) :
    S.h * S.R * (1 - S.θ) ≤ S.Q := by
  have hσ : 0 ≤ 1 - S.θ := by linarith [a.hθ1]
  have hpd : 0 < S.p * S.d0 := mul_pos a.hp a.hd0
  have h1 := mul_le_mul_of_nonneg_left k4 hσ
  have h2 : (1 - S.θ) * (S.R0 + S.θ) ≤ S.P := by
    rw [a.eP]; nlinarith [mul_nonneg a.hR0 a.hθ0.le]
  have h3 : S.p * S.d0 * ((1 - S.θ) * (S.R0 + S.θ)) ≤ S.p * S.d0 * S.P := mul_le_mul_of_nonneg_left h2 hpd.le
  rw [a.eQ]; nlinarith [h1, h3]

theorem posQ_c {S : SD} (a : ScA S) (hRl : S.lam < S.R) (k4 : S.h * S.R ≤ S.p * S.d0 * (S.R0 + S.θ)) :
    0 < S.Q + S.lam * (S.m * S.θ - S.h * (1 - S.θ)) := by
  have hσ : 0 < 1 - S.θ := by linarith [a.hθ1]
  have hl : 0 < S.lam := by linarith [a.hm, a.hmL]
  have h1 := Qh_c a k4
  have h2 := mul_pos (mul_pos a.hh hσ) (sub_pos.2 hRl)
  have h3 := mul_pos (mul_pos hl a.hm) a.hθ0
  nlinarith [h1, h2, h3]

theorem guard_c {S : SD} (a : ScA S) (hηu : 1 - S.lam < S.u) (k3 : S.m * S.u ≤ S.p * S.d0 * (S.R0 + (1 - S.θ)))
    (hQ : S.Q ≤ S.lam * (S.θ - S.lam)) :
    0 < S.Q + (1 - S.lam) * (S.θ - S.lam) ∧
    0 < S.Q + (S.lam - 1) * (S.m * S.θ - S.h * (1 - S.θ)) := by
  have hl : 0 < S.lam := by linarith [a.hm, a.hmL]
  have hη : 0 < 1 - S.lam := by linarith [a.hl1]
  have hσ : 0 < 1 - S.θ := by linarith [a.hθ1]
  have hmu := Qmu_c a k3
  have hu : 0 < S.u := by linarith
  have hQpos : 0 < S.Q := lt_of_lt_of_le (mul_pos (mul_pos a.hm hu) a.hθ0) hmu
  have hθl : 0 < S.θ - S.lam := by
    by_contra h; push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hl.le h]
  constructor
  · nlinarith [mul_pos hη hθl]
  · nlinarith [mul_pos (mul_pos a.hm a.hθ0) (sub_pos.2 hηu), mul_pos (mul_pos hη a.hh) hσ]

/-! ## ported from A92 (WCtx) / A83 to WCtx (only N, R, d, chi, hV used) -/

theorem dlt_zero_c (c : WCtx x F s t) : dlt x = 0 := by
  have h := c.d
  have e : Tie236.Vv x = -WallEdges.Wv x := WallEdges.Vv_eq_neg x
  rw [e] at h
  simp only [inner_neg_right] at h
  have hd : dlt x = -⟪x 0 - x 2, WallEdges.Wv x⟫ := rfl
  rw [hd]
  have : ⟪x 0 - x 2, WallEdges.Wv x⟫ = ⟪x 0, WallEdges.Wv x⟫ - ⟪x 2, WallEdges.Wv x⟫ := inner_sub_left _ _ _
  linarith

theorem PP_pos_c (c : WCtx x F s t) : 0 < PP x := by
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have h1 : pp x ≤ ys F := c.R.1
  rcases (PP_nonneg (x := x)).lt_or_eq with h | h
  · exact h
  · exfalso
    have hJ : Jv x = 0 := inner_self_eq_zero.1 h.symm
    have : ys F = 0 := by unfold ys s3; rw [hJ]; simp
    linarith

theorem kap_lt_c (c : WCtx x F s t) : enKa x < WallEdges.mm x := by
  have W := A54.wd_of A54.psiPos c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hbb : oblX2 x 4 = WallEdges.F4 x * (WallEdges.mm x - enKa x) := by
    unfold enKa WallEdges.K4; field_simp; ring
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hF4.le (sub_nonneg.2 hc)]

theorem scA_of_c (c : WCtx x F s t) : ScA (sdOf x) := by
  have W := A54.wd_of A54.psiPos c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hD := DD_pos F
  have hp0 : 0 < pp x := T.X0_pos (v := 3) (by decide)
  have hP := PP_pos_c c
  have hQ : 0 < QQ x := W.H.Qp
  have hdl := dlt_zero_c c
  have hc : chi x = th x * DD x := by unfold th; field_simp
  have hth : th x = chi x / DD x := rfl
  have hI : 0 < ⟪x 0 - x 2, x 0 - x 2⟫ := by
    have hx := Minimality.H24.SAT.inj_of_fac F
    exact real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hAA := en_AA F
  refine ⟨hp0, WallEdges.mm_pos F W.H.hO W.H.hR, div_nonneg (WallEdges.K4_nonneg F W.H.hO W.H.hR W.H.hC W.H.h4) hF4.le,
    kap_lt_c c, ?_, WallEdges.hh_pos F W.H.hO W.H.hR, ?_, A54.th_pos W, A54.th_lt W, W.H.lam1, ?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · show WallEdges.mm x ≤ WallEdges.lam x
    have := W.H.hq; unfold WallEdges.mm; linarith
  · show WallEdges.hh x ≤ 1 - WallEdges.lam x
    have := W.H.hr; unfold WallEdges.hh; linarith
  · show 0 < enD0 x
    unfold enD0; rw [hdl]; simp only [zero_add, mul_zero, add_zero]
    exact div_pos hQ (mul_pos hp0 hP)
  · exact div_pos hI hD
  · show 0 ≤ ⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x
    rw [hth, ← sub_div]; exact div_nonneg (by have := c.χ; linarith) hD.le
  · show PP x / DD x = (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) + th x * (1 - th x)
    rw [hAA, hc]; field_simp; ring
  · show QQ x / DD x = pp x * enD0 x * (PP x / DD x)
    unfold enD0; rw [hdl]; simp only [zero_add, mul_zero, add_zero]
    field_simp

theorem vecM_c (c : WCtx x F s t) : x 4 - x 0 = WallEdges.F4 x • WallEdges.Wv x + (WallEdges.L4 x - 1) • (x 0 - x 2) +
    (WallEdges.K4 x - WallEdges.L4 x + 1) • (x 6 - x 2) := by
  have W := A54.wd_of A54.psiPos c.N
  have := WallEdges.id4 F W.H.hO W.H.hR
  rw [show x 4 - x 0 = (x 4 - x 6) + (x 6 - x 2) - (x 0 - x 2) by abel, this]
  module

theorem vec4_c (c : WCtx x F s t) : x 4 - x 2 = WallEdges.F4 x • WallEdges.Wv x + WallEdges.L4 x • (x 0 - x 2) +
    (WallEdges.K4 x - WallEdges.L4 x + 1) • (x 6 - x 2) := by
  have W := A54.wd_of A54.psiPos c.N
  have := WallEdges.id4 F W.H.hO W.H.hR
  rw [show x 4 - x 2 = (x 4 - x 6) + (x 6 - x 2) by abel, this]
  module

theorem vec5_c (c : WCtx x F s t) : x 5 - x 2 = WallEdges.F5 x • WallEdges.Wv x + WallEdges.L5 x • (x 0 - x 2) +
    (0:ℝ) • (x 6 - x 2) := by
  have W := A54.wd_of A54.psiPos c.N
  rw [WallEdges.id3 F W.H.hhp W.H.hwall]; simp

/-- `z5 - z2 = F4 * DD * F5 (Q - D5 L)` at `M`; `z6 - z2 = F4 DD B0`; `z4 - z2 = F4 DD F4 (Q - D4 L + R B0)` -/
theorem bridge52_c (c : WCtx x F s t) :
    ⟪x 5 - x 2, x 4 - x 0⟫ = WallEdges.F4 x * DD x * (WallEdges.F5 x * ((sdOf x).Q - (sdOf x).D5 * (sdOf x).L)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hF5 := (WallEdges.F5_pos F W.H.hhp).ne'
  have hD := (DD_pos F).ne'
  rw [vec5_c c, vecM_c c, gI F, dlt_zero_c c]
  have hc : chi x = th x * DD x := by unfold th; field_simp
  simp only [sdOf, enV4, enKa, A54.D5, en_AA F, hc]
  field_simp
  ring

theorem bridge62_c (c : WCtx x F s t) :
    ⟪x 6 - x 2, x 4 - x 0⟫ = WallEdges.F4 x * DD x * (sdOf x).B0 := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hD := (DD_pos F).ne'
  rw [vec6, vecM_c c, gI F, dlt_zero_c c]
  have hc : chi x = th x * DD x := by unfold th; field_simp
  simp only [sdOf, enV4, enKa, hc]
  field_simp
  ring

theorem bridge42_c (c : WCtx x F s t) :
    ⟪x 4 - x 2, x 4 - x 0⟫ = WallEdges.F4 x * DD x *
      (WallEdges.F4 x * ((sdOf x).Q - (sdOf x).D4 * (sdOf x).L + (sdOf x).R * (sdOf x).B0)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hD := (DD_pos F).ne'
  rw [vec4_c c, vecM_c c, gI F, dlt_zero_c c]
  have hc : chi x = th x * DD x := by unfold th; field_simp
  simp only [sdOf, enV4, enKa, A54.D4, enRR, en_AA F, hc]
  field_simp
  ring
theorem F5_eq_c (c : WCtx x F s t) : WallEdges.F5 x = 1 / ((sdOf x).u + (sdOf x).D5) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF := (WallEdges.F5_pos F W.H.hhp).ne'
  simp only [sdOf, enU, A54.D5]
  field_simp
  ring
theorem F4_eq_c (c : WCtx x F s t) : WallEdges.F4 x = 1 / ((sdOf x).v + (sdOf x).D4) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  simp only [sdOf, enV4, A54.D4]
  field_simp
  ring

theorem reg2_of_c (c : WCtx x F s t) : A92.Reg2 (sdOf x) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have A := scA_of_c c
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have he : ⟪F.N 3, x 6 - x 2⟫ ≤ 0 := c.hV
  have hom := en_om F
  have hua := en_ua W
  have hRa := en_Ra W
  have hl0 := W.H.lamp
  have hl1 := W.H.lam1
  have hκ0 : 0 ≤ enKa x := A.hκ0
  have hκm : enKa x < WallEdges.mm x := A.hκm
  have hmL : WallEdges.mm x ≤ WallEdges.lam x := A.hmL
  set a := ⟪F.N 3, x 0 - x 2⟫ with ha_def
  set e := ⟪F.N 3, x 6 - x 2⟫ with he_def
  have hu : enU x = (a - lam x * e) / a := by
    rw [eq_div_iff ha.ne']; rw [hom] at hua; linarith
  have hae' : 0 < a - e := by linarith
  have hae2 : 0 < a - lam x * e := by nlinarith [mul_nonneg hl0.le (neg_nonneg.2 he)]
  have hd : enU x - (1 - lam x) = lam x * (a - e) / a := by rw [hu]; field_simp; ring
  have hdpos : 0 < enU x - (1 - lam x) := by rw [hd]; positivity
  have hv0 : lam x * enU x / (enU x - (1 - lam x)) = (a - lam x * e) / (a - e) := by
    rw [hd, hu]
    field_simp
  have hu1 : 1 ≤ enU x := by
    rw [hu, le_div_iff₀ ha]; nlinarith [mul_nonneg hl0.le (neg_nonneg.2 he)]
  have hu0 : 0 < enU x := by linarith
  have hR : enRR x = ((a - lam x * e) + enKa x * a) / (a - e) := by
    rw [eq_div_iff hae'.ne']; rw [hom] at hRa; linarith
  have hv01 : (a - lam x * e) / (a - e) ≤ 1 := by
    rw [div_le_one hae']; nlinarith [mul_nonneg (sub_nonneg.2 hl1.le) (neg_nonneg.2 he)]
  have hvpos : 0 < enV4 x := by
    have : enV4 x = enRR x - enKa x := by unfold enRR; ring
    rw [this, hR, sub_pos, lt_div_iff₀ hae']
    nlinarith [mul_nonneg (sub_nonneg.2 (hκm.trans_le hmL).le) (neg_nonneg.2 he)]
  have e2 : enRR x = lam x * enU x / (enU x - (1 - lam x)) * (1 + enKa x / enU x) := by
    rw [hv0]
    have : enRR x = ((a - lam x * e) + enKa x * a) / (a - e) := hR
    rw [this, hu]; field_simp
  refine ⟨hu1, ?_, ?_, hvpos, ?_, ?_, e2⟩
  · show 0 < lam x * enU x / (enU x - (1 - lam x))
    rw [hv0]; positivity
  · show lam x * enU x / (enU x - (1 - lam x)) ≤ 1
    rw [hv0]; exact hv01
  · show enV4 x ≤ lam x * enU x / (enU x - (1 - lam x))
    have h1 : enKa x / enU x ≤ enKa x := div_le_self hκ0 hu1
    have h2 : lam x * enU x / (enU x - (1 - lam x)) * (enKa x / enU x) ≤ 1 * enKa x :=
      mul_le_mul (by rw [hv0]; exact hv01) h1 (div_nonneg hκ0 hu0.le) zero_le_one
    have hR2 : enRR x = enV4 x + enKa x := rfl
    rw [e2] at hR2
    nlinarith [h2]
  · show (1 - lam x) / enU x + lam x / (lam x * enU x / (enU x - (1 - lam x))) = 1
    field_simp
    linarith

theorem gm_pos83_c (c : WCtx x F s t) : 0 < q83A x * q83B x - q83AB x ^ 2 ∧ 0 < q83A x * q83C x - q83AC x ^ 2 ∧
    q83AB x ≤ 0 ∧ q83AC x ≤ 0 ∧ q83BC x ≤ 0 ∧ 0 < q83A x ∧ 0 < q83B x ∧ 0 < q83C x := by
  have W := A54.wd_of A54.psiPos c.N
  have hO := W.H.hO
  have nA1 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; ring
  have nB1 : ⟪F.N 1, x 2 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 1 2 1, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
  have nA0 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 0 0 1, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
  have nC0 : ⟪F.N 0, x 6 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 0 6 1, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  have nA5 : ⟪F.N 5, x 0 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nA5 (by rw [h0, inner_zero_right]))
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nB1 (by rw [h0, inner_zero_right]))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nC0 (by rw [h0, inner_zero_right]))
  have cAB := cs_strict nA1 nB1 hg
  have cAC := cs_strict nA0 nC0 hg
  refine ⟨?_, ?_, ?_, ?_, ?_, hg, hX, hY⟩
  · unfold q83A q83B q83AB; linarith
  · unfold q83A q83C q83AC; linarith
  · exact hO.1
  · exact hO.2.1
  · exact hO.2.2
theorem gram_data_c (c : WCtx x F s t) :
    pp x * q83AC x + mm x * q83BC x + hh x * q83C x = pp x * q83AB x + mm x * q83B x + hh x * q83BC x ∧
    pp x * q83A x + mm x * q83AB x + hh x * q83AC x = pp x * q83AB x + mm x * q83B x + hh x * q83BC x ∧
    DD x = q83C x - 2 * q83BC x + q83B x ∧
    ⟪x 0 - x 2, x 0 - x 2⟫ = q83A x - 2 * q83AB x + q83B x ∧
    chi x = q83AC x - q83BC x - q83AB x + q83B x ∧
    pp x * enD0 x * PP x = (pp x + mm x + hh x) * (pp x * q83AB x + mm x * q83B x + hh x * q83BC x) ∧
    PP x = ⟪x 0 - x 2, x 0 - x 2⟫ - 2 * th x * chi x + th x ^ 2 * DD x := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hP := PP_pos_c c
  have hWB : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 6 - x 1, x 2 - x 1⟫ := by
    unfold enWB; rw [WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hWC : pp x * ⟪x 0 - x 1, x 6 - x 1⟫ + mm x * ⟪x 2 - x 1, x 6 - x 1⟫ + hh x * ⟪x 6 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← en_WC F, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hcb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hE : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have hA2 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have gD : ∀ C B : ℝ³, ⟪C - B, C - B⟫ = ⟪C, C⟫ - 2 * ⟪B, C⟫ + ⟪B, B⟫ := by
    intro C B; simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm B C]; ring
  have gχ : ∀ A B C : ℝ³, ⟪C - B, A - B⟫ = ⟪A, C⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪B, B⟫ := by
    intro A B C; simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm A C, real_inner_comm B C, real_inner_comm A B]; ring
  have hDD : DD x = ⟪x 6 - x 1, x 6 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold DD; rw [hE]; exact gD _ _
  have hχ : chi x = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
      ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold chi; rw [hE, hA2]; exact gχ _ _ _
  have hWA : ⟪WallEdges.Wv x, x 0 - x 1⟫ = enWB x := by
    have h0 : ⟪WallEdges.Wv x, x 0 - x 2⟫ = 0 := by
      rw [real_inner_comm, WallEdges.haW x, dlt_zero_c c]; simp
    rw [hA2, inner_sub_right] at h0; unfold enWB; linarith
  have hWA2 : pp x * ⟪x 0 - x 1, x 0 - x 1⟫ + mm x * ⟪x 0 - x 1, x 2 - x 1⟫ + hh x * ⟪x 0 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← hWA, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1)]
  have hI2 : ⟪x 0 - x 2, x 0 - x 2⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - 2 * ⟪x 0 - x 1, x 2 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    rw [hA2, gD]; have := real_inner_comm (x 0 - x 1) (x 2 - x 1); linarith
  have hd : enD0 x = QQ x / (pp x * PP x) := by unfold enD0; rw [dlt_zero_c c]; simp
  have hQP := en_QP F
  rw [dlt_zero_c c] at hQP
  have hQ : pp x * enD0 x * PP x = QQ x := by rw [hd]; field_simp
  have hPP : PP x = ⟪x 0 - x 2, x 0 - x 2⟫ - 2 * th x * chi x + th x ^ 2 * DD x := by
    have hAE : ⟪x 0 - x 2, x 6 - x 2⟫ = chi x := by rw [real_inner_comm]; exact WallEdges.haE x
    have hEA : ⟪x 6 - x 2, x 0 - x 2⟫ = chi x := WallEdges.haE x
    have hDDe : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
    have key : ∀ A E : ℝ³, ⟪A - th x • E, A - th x • E⟫ = ⟪A, A⟫ - 2 * th x * ⟪E, A⟫ + th x ^ 2 * ⟪E, E⟫ := by
      intro A E
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm A E]; ring
    unfold PP Jv sJ
    rw [key, hEA, hDDe]
  refine ⟨?_, ?_, hDD, hI2, hχ, ?_, hPP⟩
  · show _ = _; unfold q83AC q83BC q83C q83AB q83B; rw [hWC, hWB, hcb]
  · unfold q83A q83AB q83AC q83B q83BC; rw [hWA2, hWB, hcb]
  · rw [hQ]; rw [hWB, hcb] at hQP; unfold q83AB q83B q83BC; linarith [hQP]
  
theorem sc10_k3_c (c : WCtx x F s t) :
    (sdOf x).m * (sdOf x).u ≤ (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (1 - (sdOf x).θ)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hRup := G10DUWire.notRupert_of_coreRest c.N.1
  have cap := A57.en_refCap c.N hRup
  obtain ⟨-, hM3, -, hAC, hBC, hA, -, hC⟩ := gm_pos83_c c
  obtain ⟨R1, R2, hDD, hI2, hχ, hQ, hPP⟩ := gram_data_c c
  have hD := DD_pos F
  have hP := PP_pos_c c
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hhp := W.H.hhp
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have a := scA_of_c c
  have b := reg2_of_c c
  have hθ : th x * DD x = chi x := (gram F).hθ
  have hμM : enMu' x * (q83A x * q83C x - q83AC x ^ 2) =
      (q83C x - q83AC x) * (-q83AB x) + (q83A x - q83AC x) * (-q83BC x) := by
    unfold enMu'; exact div_mul_cancel₀ _ hM3.ne'
  have hAB := (gm_pos83_c c).2.2.1
  have hμ0 : 0 ≤ enMu' x := by
    have e : enMu' x = ((q83C x - q83AC x) * (-q83AB x) + (q83A x - q83AC x) * (-q83BC x)) /
        (q83A x * q83C x - q83AC x ^ 2) := rfl
    rw [e]
    apply div_nonneg _ hM3.le
    have h1 : 0 ≤ q83C x - q83AC x := by linarith
    have h2 : 0 ≤ q83A x - q83AC x := by linarith
    exact add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg h2 (by linarith))
  have K := k3_alg (pp x) (mm x) (hh x) (q83A x) (q83AB x) (q83AC x) (q83BC x) (q83B x) (q83C x) (enMu' x)
    R1 R2 hμM hM3
  have hΦ : PP x * DD x = (q83A x - 2 * q83AB x + q83B x) * (q83C x - 2 * q83BC x + q83B x) -
      (q83AC x - q83BC x - q83AB x + q83B x) ^ 2 := by
    rw [← hDD, ← hχ, ← hI2, hPP]; linear_combination (th x * DD x - chi x) * hθ
  rw [← hΦ, ← hQ, ← hI2, ← hDD, ← hχ] at K
  have K2 : PP x * (mm x * (pp x + hh x - mm x * enMu' x) * DD x -
      pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ + DD x - 2 * chi x)) = 0 := by
    linear_combination K
  have K3 := (mul_eq_zero.1 K2).resolve_left hP.ne'
  have hHd : ⟪x 0 - x 2, x 0 - x 2⟫ / DD x * DD x = ⟪x 0 - x 2, x 0 - x 2⟫ := div_mul_cancel₀ _ hD.ne'
  have K4 : mm x * (pp x + hh x - mm x * enMu' x) =
      pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x + 1 - 2 * th x) := by
    have : DD x * (mm x * (pp x + hh x - mm x * enMu' x) -
        pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x + 1 - 2 * th x)) = 0 := by
      linear_combination K3 - (pp x * enD0 x * (1 + enMu' x)) * hHd +
        2 * (pp x * enD0 x * (1 + enMu' x)) * hθ
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hD.ne')
  have hu : 0 < enU x := lt_of_lt_of_le one_pos b.hu1
  have h1 := mul_le_mul_of_nonneg_left cap hm.le
  have hmm := mul_nonneg hm.le hμ0
  show mm x * enU x ≤ pp x * enD0 x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x + (1 - th x))
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 1 + enMu' x)
  linarith [h1, K4]
theorem sc_q2_c (c : WCtx x F s t) : QQ x / DD x ≤ enU x * lam x * th x ∧
    QQ x / DD x ≤ (1 - lam x) * (enV4 x * (1 - th x) + enKa x) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hD := DD_pos F
  have hdl := dlt_zero_c c
  have b := reg2_of_c c
  have a := scA_of_c c
  have hth0 := A54.th_pos W
  have hth1 := A54.th_lt W
  have hc : chi x = th x * DD x := by unfold th; field_simp
  obtain ⟨-, -, -, -, h5, h6⟩ := c.N.2.2.2.2.2.2.2.2
  have hx32 : x 3 - x 2 = WallEdges.Wv x + lam x • (x 6 - x 2) := by unfold WallEdges.Wv; abel
  have hx36 : x 3 - x 6 = WallEdges.Wv x + (lam x - 1) • (x 6 - x 2) := by unfold WallEdges.Wv; module
  have iWE : ⟪WallEdges.Wv x, x 6 - x 2⟫ = 0 := WallEdges.hWE F
  have iEW : ⟪x 6 - x 2, WallEdges.Wv x⟫ = 0 := WallEdges.hWE' F
  have iIW : ⟪x 0 - x 2, WallEdges.Wv x⟫ = 0 := by rw [WallEdges.haW x, hdl]; simp
  have iWI : ⟪WallEdges.Wv x, x 0 - x 2⟫ = 0 := by rw [real_inner_comm]; exact iIW
  have iIE : ⟪x 0 - x 2, x 6 - x 2⟫ = th x * DD x := by rw [real_inner_comm, WallEdges.haE x, hc]
  have iEE : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
  have iWW : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = QQ x := rfl
  have e5 : L5 x - 1 = -(F5 x * enU x) := by unfold enU; field_simp; ring
  have e4a : L4 x - 1 = -(F4 x * enV4 x) := by unfold enV4; field_simp; ring
  have e4b : K4 x + 1 - L4 x = F4 x * enRR x := by unfold enRR enV4 enKa; field_simp; ring
  have hv : 0 < enV4 x := b.hv
  have hκ0 : 0 ≤ enKa x := a.hκ0
  refine ⟨?_, ?_⟩
  · rw [vecN2 W, hx32] at h5
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, iWE, iEW, iIW, iWI,
      iIE, iWW, e5] at h5
    rw [div_le_iff₀ hD]
    have : F5 x * (QQ x - enU x * lam x * th x * DD x) ≤ 0 := by nlinarith [h5]
    by_contra hcon; push Not at hcon
    nlinarith [mul_pos hF5 (sub_pos.2 hcon)]
  · rcases h6 with h6 | ⟨h6, -⟩
    · rw [vecM2 W, hx36] at h6
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        iWE, iEW, iIW, iWI, iIE, iEE, iWW, e4a, e4b] at h6
      rw [div_le_iff₀ hD]
      have : F4 x * (QQ x - (1 - lam x) * (enV4 x * (1 - th x) + enKa x) * DD x) ≤ 0 := by
        have hR : enRR x = enV4 x + enKa x := rfl
        rw [hR] at h6; nlinarith [h6]
      by_contra hcon; push Not at hcon
      nlinarith [mul_pos hF4 (sub_pos.2 hcon)]
    · exfalso
      rw [vecM2 W] at h6
      simp only [inner_add_left, real_inner_smul_left, iEW, iIE, iEE, e4a, e4b] at h6
      have hR : enRR x = enV4 x + enKa x := rfl
      rw [hR] at h6
      have : 0 < F4 x * DD x * (enKa x + enV4 x * (1 - th x)) := by
        apply mul_pos (mul_pos hF4 hD); nlinarith
      nlinarith [this]

theorem sc_θd_c (c : WCtx x F s t) : th x * enD0 x ≤ WallEdges.hh x := by
  have W := A54.wd_of A54.psiPos c.N
  have hl : 0 < enL0 x := by
    have hp0' : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
    have hZ' : 0 < pp x + mm x + hh x := by linarith [WallEdges.mm_pos F W.H.hO W.H.hR, W.H.hhp]
    have hden := en_dP F
    rw [dlt_zero_c c, zero_add] at hden
    have := mul_pos hp0' (PP_pos_c c)
    unfold PP at this
    have : 0 < (pp x + mm x + hh x) * enL0 x := by rw [← hden]; exact this
    exact pos_of_mul_pos_right this hZ'.le
  have hO := W.H.hO
  have hD := WallEdges.D_pos F
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hZ : 0 < pp x + mm x + hh x := by linarith [WallEdges.mm_pos F W.H.hO W.H.hR, W.H.hhp]
  have e : enD0 x * enL0 x = enWB x := by
    unfold enD0; rw [en_QP F, en_dP F]; field_simp
  -- Gram scalars
  have hWB : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 6 - x 1, x 2 - x 1⟫ := by
    unfold enWB; rw [WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hWC : pp x * ⟪x 0 - x 1, x 6 - x 1⟫ + mm x * ⟪x 2 - x 1, x 6 - x 1⟫ + hh x * ⟪x 6 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← en_WC F, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hcb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hE : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have hA2 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have gD : ∀ C B : ℝ³, ⟪C - B, C - B⟫ = ⟪C, C⟫ - 2 * ⟪B, C⟫ + ⟪B, B⟫ := by
    intro C B; simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm B C]; ring
  have gχ : ∀ A B C : ℝ³, ⟪C - B, A - B⟫ = ⟪A, C⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪B, B⟫ := by
    intro A B C; simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm A C, real_inner_comm B C, real_inner_comm A B]; ring
  have gl : ∀ (A B C : ℝ³) (θ : ℝ), -⟪(A - B) - θ • (C - B), B⟫ = -(⟪A, B⟫ - ⟪B, B⟫) + θ * (⟪B, C⟫ - ⟪B, B⟫) := by
    intro A B C θ; simp only [inner_sub_left, real_inner_smul_left]; rw [real_inner_comm B C]; ring
  have hDD : DD x = ⟪x 6 - x 1, x 6 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold DD; rw [hE]; exact gD _ _
  have hχ : chi x = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
      ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold chi; rw [hE, hA2]; exact gχ _ _ _
  have hl0 : enL0 x = -(⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) +
      th x * (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) := by
    unfold enL0 Jv sJ; rw [hE, hA2]; exact gl _ _ _ _
  have hθ : th x * DD x = chi x := (gram F).hθ
  rw [hDD, hχ] at hθ
  have key := en_algb ⟪x 0 - x 1, x 2 - x 1⟫ ⟪x 0 - x 1, x 6 - x 1⟫ ⟪x 2 - x 1, x 6 - x 1⟫
    ⟪x 2 - x 1, x 2 - x 1⟫ ⟪x 6 - x 1, x 6 - x 1⟫ (pp x) (mm x) (hh x) (th x)
    (by rw [hWC, hWB, hcb]) hθ
  rw [← hl0, ← hcb, ← hWB, hcb, ← hDD] at key
  have hX : 0 ≤ ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_nonneg
  have hΔ : ⟪x 0 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
    rw [hE, inner_sub_right]
  have hpos : 0 ≤ (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) * (-⟪x 0 - x 1, x 6 - x 1⟫) +
      (⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) * (-⟪x 2 - x 1, x 6 - x 1⟫) := by
    nlinarith [mul_nonneg hX (neg_nonneg.2 hO.2.1), mul_nonneg (neg_nonneg.2 hO.1) (neg_nonneg.2 hO.2.2)]
  have h2 : 0 ≤ DD x * (hh x * enL0 x - th x * enWB x) := by rw [key]; exact mul_nonneg hZ.le hpos
  have h3 : 0 ≤ hh x * enL0 x - th x * enWB x := by
    have hD' : 0 < DD x := by unfold DD; exact hD
    by_contra hc; push Not at hc; nlinarith [mul_neg_of_pos_of_neg hD' hc]
  rw [← e] at h3
  have h4 : 0 ≤ enL0 x * (hh x - th x * enD0 x) := by
    have : enL0 x * (hh x - th x * enD0 x) = hh x * enL0 x - th x * (enD0 x * enL0 x) := by ring
    rw [this]; exact h3
  have h5 : 0 ≤ hh x - th x * enD0 x := by
    by_contra hc; push Not at hc; nlinarith [mul_neg_of_pos_of_neg hl hc]
  linarith

theorem sc10_k4k12_c (c : WCtx x F s t) : (sdOf x).h * (sdOf x).R ≤ (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (sdOf x).θ) ∧
    (sdOf x).θ * (sdOf x).R ≤ (sdOf x).p * (sdOf x).H := by
  have W := A54.wd_of A54.psiPos c.N
  obtain ⟨hμ0, -, hcap⟩ := A57.en_capR c.N
  obtain ⟨hM4, -, -, -, -, -, -, -⟩ := gm_pos83_c c
  obtain ⟨R1, R2, hDD, hI2, hχ, hQ, hPP⟩ := gram_data_c c
  have hD := DD_pos F
  have hP := PP_pos_c c
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hhp := W.H.hhp
  have a := scA_of_c c
  have hd0 : 0 < enD0 x := a.hd0
  have hθ : th x * DD x = chi x := (gram F).hθ
  have hμM : mu012 x * (q83A x * q83B x - q83AB x ^ 2) =
      (q83B x - q83AB x) * (-q83AC x) + (q83A x - q83AB x) * (-q83BC x) := by
    have := FootView012.mu012_eq x
    have e : mu012 x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
        (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) := by
      rw [this]; exact div_mul_cancel₀ _ (by exact hM4.ne')
    exact e
  have K := k4_alg (pp x) (mm x) (hh x) (q83A x) (q83AB x) (q83AC x) (q83BC x) (q83B x) (q83C x) (mu012 x)
    R1 R2 hμM hM4
  have hΦ : PP x * DD x = (q83A x - 2 * q83AB x + q83B x) * (q83C x - 2 * q83BC x + q83B x) -
      (q83AC x - q83BC x - q83AB x + q83B x) ^ 2 := by
    rw [← hDD, ← hχ, ← hI2, hPP]; linear_combination (th x * DD x - chi x) * hθ
  rw [← hΦ, ← hQ, ← hI2] at K
  have K2 : PP x * (hh x * (pp x + mm x - hh x * mu012 x) * DD x -
      pp x * enD0 x * (1 + mu012 x) * ⟪x 0 - x 2, x 0 - x 2⟫) = 0 := by linear_combination K
  have K3 := (mul_eq_zero.1 K2).resolve_left hP.ne'
  have hHd : ⟪x 0 - x 2, x 0 - x 2⟫ / DD x * DD x = ⟪x 0 - x 2, x 0 - x 2⟫ := div_mul_cancel₀ _ hD.ne'
  have K4 : hh x * (pp x + mm x - hh x * mu012 x) =
      pp x * enD0 x * (1 + mu012 x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x) := by
    have : DD x * (hh x * (pp x + mm x - hh x * mu012 x) -
        pp x * enD0 x * (1 + mu012 x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x)) = 0 := by
      linear_combination K3 - (pp x * enD0 x * (1 + mu012 x)) * hHd
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hD.ne')
  have b := reg2_of_c c
  have hv : 0 < enV4 x := b.hv
  have hR : 0 < enRR x := by
    have : 0 ≤ enKa x := a.hκ0
    unfold enRR; linarith
  have h1 := mul_le_mul_of_nonneg_left hcap hhp.le
  have hk4 : hh x * enRR x ≤ pp x * enD0 x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x) := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1 + mu012 x)
    linarith [h1, K4]
  have hθd := sc_θd_c c
  refine ⟨?_, ?_⟩
  · show hh x * enRR x ≤ pp x * enD0 x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x + th x)
    rw [sub_add_cancel]; exact hk4
  · show th x * enRR x ≤ pp x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x)
    apply le_of_mul_le_mul_right _ hd0
    linarith [mul_le_mul_of_nonneg_right hθd hR.le, hk4]

/-- (10), (12) -/

theorem z_facts_c (c : WCtx x F s t) (k : ℝ) :
    ⟪x 3 - x 0, WallEdges.Wv x + k • (x 6 - x 2)⟫ = QQ x + WallEdges.lam x * k * DD x - k * WallEdges.chi x ∧
    (pp x + WallEdges.mm x + WallEdges.hh x) * ⟪x 0 - x 1, WallEdges.Wv x + k • (x 6 - x 2)⟫ =
      QQ x + k * (WallEdges.mm x * WallEdges.chi x - WallEdges.hh x * (DD x - WallEdges.chi x)) ∧
    ⟪x 6 - x 0, WallEdges.Wv x + k • (x 6 - x 2)⟫ = k * (DD x - WallEdges.chi x) := by
  have hWE := WallEdges.hWE F
  have haW : ⟪x 0 - x 2, WallEdges.Wv x⟫ = 0 := by
    have := dlt_zero_c c; unfold WallEdges.dlt at this; linarith
  have hchi : ⟪x 0 - x 2, x 6 - x 2⟫ = WallEdges.chi x := by unfold WallEdges.chi; exact real_inner_comm _ _
  have hT : x 3 - x 0 = (WallEdges.Wv x + WallEdges.lam x • (x 6 - x 2)) - (x 0 - x 2) := by
    unfold WallEdges.Wv; module
  have h60 : x 6 - x 0 = (x 6 - x 2) - (x 0 - x 2) := by abel
  have p1 := A90.ipB (WallEdges.Wv x) (x 6 - x 2) (x 0 - x 2) (WallEdges.lam x) k hWE haW
  have p3 := A90.ipC (WallEdges.Wv x) (x 6 - x 2) (x 0 - x 2) k hWE haW
  have hQQ : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = QQ x := rfl
  have hDD : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
  rw [hchi, hQQ, hDD] at p1
  rw [hchi, hDD] at p3
  have hxi := Minimality.A88.a88_xi_eq F 3
  have hZ : (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) • (x 0 - x 1) =
      Yf x 3 1 • (x 0 - x 2) + Yf x 3 2 • ((x 0 - x 2) - (x 6 - x 2)) + (x 3 - x 0) := by
    rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel,
      show x 3 - x 0 = (x 3 - x 1) - (x 0 - x 1) by abel, hxi]
    module
  have p2 := A90.ipA (WallEdges.Wv x) (x 6 - x 2) (x 0 - x 2) (x 3 - x 0) (Yf x 3 1) (Yf x 3 2) k hWE haW
  rw [hchi, hDD] at p2
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hZ' : Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1 = pp x + WallEdges.mm x + WallEdges.hh x := by
    rw [y30, y31, y32]; unfold pp WallEdges.mm WallEdges.hh; ring
  have hq1 : Yf x 3 1 = WallEdges.mm x + 1 - WallEdges.lam x := by rw [y31]; unfold WallEdges.mm; ring
  have hr1 : Yf x 3 2 = WallEdges.hh x + WallEdges.lam x := by rw [y32]; unfold WallEdges.hh; ring
  have part1 : ⟪x 3 - x 0, WallEdges.Wv x + k • (x 6 - x 2)⟫ = QQ x + WallEdges.lam x * k * DD x - k * WallEdges.chi x := by
    rw [hT]; linarith [p1]
  refine ⟨part1, ?_, ?_⟩
  · rw [← hZ', ← real_inner_smul_left, hZ, p2, part1, hq1, hr1]; ring
  · rw [h60]; linarith [p3]

theorem Qh_alg {S : SD} (a : ScA S) (k : Sc10 S) : S.h * S.R * (1 - S.θ) ≤ S.Q := by
  have hσ : 0 ≤ 1 - S.θ := by linarith [a.hθ1]
  have hpd : 0 < S.p * S.d0 := mul_pos a.hp a.hd0
  have h1 := mul_le_mul_of_nonneg_left k.k4 hσ
  have h2 : (1 - S.θ) * (S.R0 + S.θ) ≤ S.P := by
    rw [a.eP]; nlinarith [mul_nonneg a.hR0 a.hθ0.le]
  have h3 : S.p * S.d0 * ((1 - S.θ) * (S.R0 + S.θ)) ≤ S.p * S.d0 * S.P := mul_le_mul_of_nonneg_left h2 hpd.le
  rw [a.eQ]; nlinarith [h1, h3]
theorem z_x20_c (c : WCtx x F s t) (k : ℝ) :
    ⟪x 2 - x 0, WallEdges.Wv x + k • (x 6 - x 2)⟫ = -k * WallEdges.chi x := by
  have haW : ⟪x 0 - x 2, WallEdges.Wv x⟫ = 0 := by
    have := dlt_zero_c c; unfold WallEdges.dlt at this; linarith
  have hchi : ⟪x 0 - x 2, x 6 - x 2⟫ = WallEdges.chi x := by unfold WallEdges.chi; exact real_inner_comm _ _
  rw [show x 2 - x 0 = -(x 0 - x 2) by abel, inner_neg_left, inner_add_right, real_inner_smul_right, haW, hchi]
  ring
theorem M_E_pos_c (c : WCtx x F s t) : 0 < ⟪x 4 - x 0, x 6 - x 2⟫ := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hDD := DD_pos F
  have hDD0 : DD x ≠ 0 := hDD.ne'
  have hF40 := hF4.ne'
  have h2 : WallEdges.F4 x * enKa x = WallEdges.K4 x := by unfold enKa; field_simp
  have h3 : WallEdges.F4 x * enV4 x = 1 - WallEdges.L4 x := by unfold enV4; field_simp
  have hB0 : 0 < (sdOf x).B0 := B0_pos_c (scA_of_c c) (reg2_of_c c)
  have hB0' : 0 < enV4 x * (1 - th x) + enKa x := hB0
  have hchsd : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have hWE := WallEdges.hWE F
  have hchi : ⟪x 0 - x 2, x 6 - x 2⟫ = WallEdges.chi x := by unfold WallEdges.chi; exact real_inner_comm _ _
  have hDD' : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
  have e : ⟪x 4 - x 0, x 6 - x 2⟫ =
      (WallEdges.L4 x - 1) * WallEdges.chi x + (WallEdges.K4 x - WallEdges.L4 x + 1) * DD x := by
    rw [vecM_c c, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hWE, hchi, hDD']
    ring
  rw [e, hchsd]
  have : (WallEdges.L4 x - 1) * (th x * DD x) + (WallEdges.K4 x - WallEdges.L4 x + 1) * DD x =
      DD x * (WallEdges.F4 x * (enV4 x * (1 - th x) + enKa x)) := by
    linear_combination (-(DD x * (1 - th x))) * h3 + (-(DD x)) * h2
  rw [this]
  exact mul_pos hDD (mul_pos hF4 hB0')

theorem hsBlock_c (c : WCtx x F s t) (hs : 1 ≤ s)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) : False := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have k3 := sc10_k3_c c
  have k4 := (sc10_k4k12_c c).1
  obtain ⟨hCR, hq, hr, -, -, -, -, -, hE⟩ := c.N
  have hJ : A59.J8 F < 0 := by
    by_contra hh; push Not at hh
    have := A59.s_lt_one F hCR hq hr hh; linarith
  have hP4 : P4 x ≤ 0 := by
    rcases hE.2.2.2.2.2 with h | ⟨h, -⟩
    · exact h
    · exact absurd h (not_lt.2 (M_E_pos_c c).le)
  have hDD := DD_pos F
  have hDD0 : DD x ≠ 0 := hDD.ne'
  have hchsd : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have hQsd : QQ x = QQ x / DD x * DD x := by field_simp
  obtain ⟨zA, zB, -⟩ := z_facts_c c (WallEdges.lam x - 1)
  have hZpos : 0 < pp x + WallEdges.mm x + WallEdges.hh x := by
    have := a.hp; have := a.hm; have := a.hh
    show 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h; linarith
  obtain ⟨g1, g2⟩ := guard_c a (hηu_c a b) k3 hQ
  have g1' : 0 < QQ x / DD x + (1 - WallEdges.lam x) * (th x - WallEdges.lam x) := g1
  have g2' : 0 < QQ x / DD x + (WallEdges.lam x - 1) *
      (WallEdges.mm x * th x - WallEdges.hh x * (1 - th x)) := g2
  have h30 : 0 < ⟪x 3 - x 0, x 3 - x 6⟫ := by
    rw [A90.hT4, zA, hchsd]
    have e : QQ x + WallEdges.lam x * (WallEdges.lam x - 1) * DD x - (WallEdges.lam x - 1) * (th x * DD x) =
        DD x * (QQ x / DD x + (1 - WallEdges.lam x) * (th x - WallEdges.lam x)) := by
      field_simp; ring
    rw [e]; exact mul_pos hDD g1'
  have hz : 0 < ⟪x 0 - x 1, WallEdges.Wv x + (WallEdges.lam x - 1) • (x 6 - x 2)⟫ := by
    have : 0 < (pp x + WallEdges.mm x + WallEdges.hh x) *
        ⟪x 0 - x 1, WallEdges.Wv x + (WallEdges.lam x - 1) • (x 6 - x 2)⟫ := by
      rw [zB, hchsd]
      have e : QQ x + (WallEdges.lam x - 1) * (WallEdges.mm x * (th x * DD x) -
          WallEdges.hh x * (DD x - th x * DD x)) = DD x * (QQ x / DD x + (WallEdges.lam x - 1) *
            (WallEdges.mm x * th x - WallEdges.hh x * (1 - th x))) := by
        field_simp
      rw [e]; exact mul_pos hDD g2'
    exact (mul_pos_iff_of_pos_left hZpos).1 this
  have hG0 : ⟪x 0, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ := by rw [inner_sub_left] at h30; linarith
  have hG1 : ⟪x 1, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ := by
    have e : x 3 - x 1 = (x 3 - x 0) + (x 0 - x 1) := by abel
    have h30' : 0 < ⟪x 3 - x 0, WallEdges.Wv x + (WallEdges.lam x - 1) • (x 6 - x 2)⟫ := by
      rw [← A90.hT4]; exact h30
    have : 0 < ⟪x 3 - x 1, x 3 - x 6⟫ := by
      rw [e, inner_add_left, A90.hT4]; linarith [h30', hz]
    rw [inner_sub_left] at this; linarith
  have hθpos : 0 < th x := a.hθ0
  have h02 : ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := by
    have hl1 : 0 < 1 - WallEdges.lam x := by have := a.hl1; show 0 < 1 - (sdOf x).lam; linarith
    have : 0 < ⟪x 2 - x 0, x 3 - x 6⟫ := by
      rw [A90.hT4, z_x20_c c, hchsd]
      nlinarith [mul_pos hl1 (mul_pos hθpos hDD)]
    rw [inner_sub_left] at this; linarith
  exact A48b.noSplit_of_dom F hCR (A90.j8_split' F hCR hq hr h02 hP4 hJ (Or.inr ⟨hG0, hG1⟩))

theorem caseBig_c (c : WCtx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam) < (sdOf x).Q) : False := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have k3 := sc10_k3_c c
  have k4 := (sc10_k4k12_c c).1
  obtain ⟨hCR, hq, hr, -, -, -, -, -, hE⟩ := c.N
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hP5 : P5 x ≤ 0 := hE.2.2.2.2.1
  have hJ : A59.J8 (Sym.sym24 F) < 0 := by
    by_contra hh; push Not at hh
    have := A59.t_lt_one' F hCR hq hr hh; linarith
  have hDD := DD_pos F
  have hDD0 : DD x ≠ 0 := hDD.ne'
  have hchsd : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  obtain ⟨zA, zB, zC⟩ := z_facts_c c (WallEdges.lam x)
  have hl : 0 < WallEdges.lam x := by have := a.hm; have := a.hmL; show 0 < (sdOf x).lam; linarith
  have hσ : 0 < 1 - th x := by have := a.hθ1; show 0 < 1 - (sdOf x).θ; linarith
  -- z3 - z0 > 0
  have h30 : 0 < ⟪x 3 - x 0, x 3 - x 2⟫ := by
    rw [A90.hT5, zA, hchsd]
    have hQ' : WallEdges.lam x * (th x - WallEdges.lam x) < QQ x / DD x := hQ
    rw [lt_div_iff₀ hDD] at hQ'
    nlinarith [hQ']
  -- z0 - z1 > 0 in the sense (Z) z > 0
  have hpos : 0 < QQ x / DD x + WallEdges.lam x * (WallEdges.mm x * th x - WallEdges.hh x * (1 - th x)) :=
    posQ_c a (R_gt_lam_c a b) k4
  have hZpos : 0 < pp x + WallEdges.mm x + WallEdges.hh x := by
    have := a.hp; have := a.hm; have := a.hh
    show 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h; linarith
  have hz : 0 < ⟪x 0 - x 1, WallEdges.Wv x + WallEdges.lam x • (x 6 - x 2)⟫ := by
    have : 0 < (pp x + WallEdges.mm x + WallEdges.hh x) *
        ⟪x 0 - x 1, WallEdges.Wv x + WallEdges.lam x • (x 6 - x 2)⟫ := by
      rw [zB, hchsd]
      have e : QQ x + WallEdges.lam x * (WallEdges.mm x * (th x * DD x) - WallEdges.hh x * (DD x - th x * DD x)) =
          DD x * (QQ x / DD x + WallEdges.lam x * (WallEdges.mm x * th x - WallEdges.hh x * (1 - th x))) := by
        field_simp
      rw [e]; exact mul_pos hDD hpos
    exact (mul_pos_iff_of_pos_left hZpos).1 this
  have hG0 : ⟪x 0, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by rw [inner_sub_left] at h30; linarith
  have hG1 : ⟪x 1, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
    have e : x 3 - x 1 = (x 3 - x 0) + (x 0 - x 1) := by abel
    have : 0 < ⟪x 3 - x 1, x 3 - x 2⟫ := by
      have h30' : 0 < ⟪x 3 - x 0, WallEdges.Wv x + WallEdges.lam x • (x 6 - x 2)⟫ := by rw [← A90.hT5]; exact h30
      rw [e, inner_add_left, A90.hT5]; linarith [h30', hz]
    rw [inner_sub_left] at this; linarith
  have h02 : ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ := by
    have : 0 < ⟪x 6 - x 0, x 3 - x 2⟫ := by
      rw [A90.hT5, zC, hchsd]
      have : 0 < DD x * (1 - th x) := mul_pos hDD hσ
      nlinarith [mul_pos hl this]
    rw [inner_sub_left] at this; linarith
  have hS := A90.j8_mirror' F hCR hq hr h02 hP5 hJ (Or.inr ⟨hG0, hG1⟩)
  exact A48b.noSplit_of_dom (Sym.sym24 F) hCR' hS

/-- guard reduction (A92 1b): `t >= 1` forces `s < 1`. -/
theorem s_lt_of_t_ge' (c : WCtx x F s t) (ht : 1 ≤ t) : s < 1 := by
  by_contra hs; push Not at hs
  by_cases hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)
  · exact hsBlock_c c hs hQ
  · exact caseBig_c c ht (not_le.1 hQ)

/-! ## 3a. Large parameters -/

/-- guard reduction (A92 1b): `s >= 1` forces `t < 1` (`s >= 1 -> θ < λ`, `t >= 1 -> θ > λ`). -/
theorem t_lt_of_s_ge (c : WCtx x F s t) (hs : 1 ≤ s) : t < 1 := by
  by_contra ht; push Not at ht
  exact absurd (s_lt_of_t_ge' c ht) (not_lt.2 hs)

/-- A94 1b: `t >= 1` forces `s < 1`. -/
theorem s_lt_of_t_ge (c : WCtx x F s t) (ht : 1 ≤ t) : s < 1 := s_lt_of_t_ge' c ht

/-! ## branch_s_ge (A92 sec. 1c, 2a, 2b), job a101f -/

open Minimality.A91 (IsAff Hneg Hneg_open Hneg_convex aff_neg_fst aff_neg_snd aff_neg_inner inner_Tp_aff Tp g_nonneg
  robUniLex_five robUniLex_four)

theorem hsBlock_g101f (c : WCtx x F s t) (hs : 1 ≤ s)
    (g1 : 0 < (sdOf x).Q + (1 - (sdOf x).lam) * ((sdOf x).θ - (sdOf x).lam)) : False := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have k3 := sc10_k3_c c
  have k4 := (sc10_k4k12_c c).1
  obtain ⟨hCR, hq, hr, -, -, -, -, -, hE⟩ := c.N
  have hJ : A59.J8 F < 0 := by
    by_contra hh; push Not at hh
    have := A59.s_lt_one F hCR hq hr hh; linarith
  have hP4 : P4 x ≤ 0 := by
    rcases hE.2.2.2.2.2 with h | ⟨h, -⟩
    · exact h
    · exact absurd h (not_lt.2 (M_E_pos_c c).le)
  have hDD := DD_pos F
  have hDD0 : DD x ≠ 0 := hDD.ne'
  have hchsd : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have hQsd : QQ x = QQ x / DD x * DD x := by field_simp
  obtain ⟨zA, zB, -⟩ := z_facts_c c (WallEdges.lam x - 1)
  have hZpos : 0 < pp x + WallEdges.mm x + WallEdges.hh x := by
    have := a.hp; have := a.hm; have := a.hh
    show 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h; linarith
  have g2 : 0 < (sdOf x).Q + ((sdOf x).lam - 1) * ((sdOf x).m * (sdOf x).θ - (sdOf x).h * (1 - (sdOf x).θ)) := by
    have hmu := Qmu_c a k3
    have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
    have hσ : 0 < 1 - (sdOf x).θ := by linarith [a.hθ1]
    nlinarith [mul_pos (mul_pos a.hm a.hθ0) (sub_pos.2 (hηu_c a b)), mul_pos (mul_pos hη a.hh) hσ]
  have g1' : 0 < QQ x / DD x + (1 - WallEdges.lam x) * (th x - WallEdges.lam x) := g1
  have g2' : 0 < QQ x / DD x + (WallEdges.lam x - 1) *
      (WallEdges.mm x * th x - WallEdges.hh x * (1 - th x)) := g2
  have h30 : 0 < ⟪x 3 - x 0, x 3 - x 6⟫ := by
    rw [A90.hT4, zA, hchsd]
    have e : QQ x + WallEdges.lam x * (WallEdges.lam x - 1) * DD x - (WallEdges.lam x - 1) * (th x * DD x) =
        DD x * (QQ x / DD x + (1 - WallEdges.lam x) * (th x - WallEdges.lam x)) := by
      field_simp; ring
    rw [e]; exact mul_pos hDD g1'
  have hz : 0 < ⟪x 0 - x 1, WallEdges.Wv x + (WallEdges.lam x - 1) • (x 6 - x 2)⟫ := by
    have : 0 < (pp x + WallEdges.mm x + WallEdges.hh x) *
        ⟪x 0 - x 1, WallEdges.Wv x + (WallEdges.lam x - 1) • (x 6 - x 2)⟫ := by
      rw [zB, hchsd]
      have e : QQ x + (WallEdges.lam x - 1) * (WallEdges.mm x * (th x * DD x) -
          WallEdges.hh x * (DD x - th x * DD x)) = DD x * (QQ x / DD x + (WallEdges.lam x - 1) *
            (WallEdges.mm x * th x - WallEdges.hh x * (1 - th x))) := by
        field_simp
      rw [e]; exact mul_pos hDD g2'
    exact (mul_pos_iff_of_pos_left hZpos).1 this
  have hG0 : ⟪x 0, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ := by rw [inner_sub_left] at h30; linarith
  have hG1 : ⟪x 1, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ := by
    have e : x 3 - x 1 = (x 3 - x 0) + (x 0 - x 1) := by abel
    have h30' : 0 < ⟪x 3 - x 0, WallEdges.Wv x + (WallEdges.lam x - 1) • (x 6 - x 2)⟫ := by
      rw [← A90.hT4]; exact h30
    have : 0 < ⟪x 3 - x 1, x 3 - x 6⟫ := by
      rw [e, inner_add_left, A90.hT4]; linarith [h30', hz]
    rw [inner_sub_left] at this; linarith
  have hθpos : 0 < th x := a.hθ0
  have h02 : ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := by
    have hl1 : 0 < 1 - WallEdges.lam x := by have := a.hl1; show 0 < 1 - (sdOf x).lam; linarith
    have : 0 < ⟪x 2 - x 0, x 3 - x 6⟫ := by
      rw [A90.hT4, z_x20_c c, hchsd]
      nlinarith [mul_pos hl1 (mul_pos hθpos hDD)]
    rw [inner_sub_left] at this; linarith
  exact A48b.noSplit_of_dom F hCR (A90.j8_split' F hCR hq hr h02 hP4 hJ (Or.inr ⟨hG0, hG1⟩))

/-- A92 (9): `s >= 1` forces `Q <= η (λ - θ)` (`η = 1 - λ`). -/
theorem guardS_101f (c : WCtx x F s t) (hs : 1 ≤ s) :
    (sdOf x).Q ≤ (1 - (sdOf x).lam) * ((sdOf x).lam - (sdOf x).θ) := by
  by_contra h; push Not at h
  exact hsBlock_g101f c hs (by nlinarith)

/-- Q > 0 -/
theorem Qpos_101f (c : WCtx x F s t) : 0 < (sdOf x).Q := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have hmu := Qmu_c a (sc10_k3_c c)
  have hu : 0 < (sdOf x).u := by linarith [b.hu1]
  exact lt_of_lt_of_le (mul_pos (mul_pos a.hm hu) a.hθ0) hmu

/-- A92 (9): `θ < λ` on `s >= 1`. -/
theorem theta_lt_lamS_101f (c : WCtx x F s t) (hs : 1 ≤ s) : (sdOf x).θ < (sdOf x).lam := by
  have a := scA_of_c c
  have h := guardS_101f c hs
  have hQ := Qpos_101f c
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  by_contra hh; push Not at hh
  nlinarith [mul_nonneg hη.le (sub_nonneg.2 hh)]

/-- A92 (11): `h < η` on `s >= 1` (from `h R σ <= Q <= η (λ - θ)`, `λ - θ < λ σ < R σ`). -/
theorem h_lt_etaS_101f (c : WCtx x F s t) (hs : 1 ≤ s) : (sdOf x).h < 1 - (sdOf x).lam := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have h := guardS_101f c hs
  have k4 := (sc10_k4k12_c c).1
  have hQh := Qh_c a k4
  have hRl := R_gt_lam_c a b
  have hσ : 0 < 1 - (sdOf x).θ := by linarith [a.hθ1]
  have hl : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have hθl := theta_lt_lamS_101f c hs
  -- λ - θ < R σ
  have h1 : (sdOf x).lam - (sdOf x).θ < (sdOf x).R * (1 - (sdOf x).θ) := by
    nlinarith [mul_pos hl (sub_pos.2 a.hl1), mul_pos (sub_pos.2 hRl) hσ, mul_pos hl a.hθ0]
  have h2 : (sdOf x).h * ((sdOf x).R * (1 - (sdOf x).θ)) <
      (1 - (sdOf x).lam) * ((sdOf x).R * (1 - (sdOf x).θ)) := by
    nlinarith [mul_pos hη (sub_pos.2 h1)]
  have hRσ : 0 < (sdOf x).R * (1 - (sdOf x).θ) := by nlinarith
  exact lt_of_mul_lt_mul_right h2 hRσ.le

/-- `l = (η - h)/p` (A92 2a) -/
noncomputable def lS101f (x : Fin 7 → ℝ³) : ℝ := ((1 - (sdOf x).lam) - (sdOf x).h) / (sdOf x).p

theorem lS_pos_101f (c : WCtx x F s t) (hs : 1 ≤ s) : 0 < lS101f x := by
  have a := scA_of_c c
  have := h_lt_etaS_101f c hs
  unfold lS101f
  exact div_pos (by linarith) a.hp

/-- `D = m θ - p R0` (A92 2a). -/
noncomputable def DS101f (x : Fin 7 → ℝ³) : ℝ := (sdOf x).m * (sdOf x).θ - (sdOf x).p * (sdOf x).R0

/-- `L0 = (η - h)/(p η)` (A92 2b). -/
noncomputable def L0S101f (x : Fin 7 → ℝ³) : ℝ :=
  ((1 - (sdOf x).lam) - (sdOf x).h) / ((sdOf x).p * (1 - (sdOf x).lam))

/-- `Z z6` at the pencil endpoint `T(L0)` (A92 (15)): `L0 Q + p R0 - m θ`. -/
noncomputable def z6endS101f (x : Fin 7 → ℝ³) : ℝ :=
  L0S101f x * (sdOf x).Q + (sdOf x).p * (sdOf x).R0 - (sdOf x).m * (sdOf x).θ

theorem L0S_pos_101f (c : WCtx x F s t) (hs : 1 ≤ s) : 0 < L0S101f x := by
  have a := scA_of_c c
  have := h_lt_etaS_101f c hs
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  unfold L0S101f
  exact div_pos (by linarith) (mul_pos a.hp hη)

/-- A92 2b: `z6 <= 0` at the endpoint forces `D >= L0 Q > 0`. -/
theorem DS_pos_of_z6_101f (c : WCtx x F s t) (hs : 1 ≤ s) (hz : z6endS101f x ≤ 0) :
    L0S101f x * (sdOf x).Q ≤ DS101f x ∧ 0 < DS101f x := by
  have hL := L0S_pos_101f c hs
  have hQ := Qpos_101f c
  unfold z6endS101f at hz; unfold DS101f
  refine ⟨by linarith, by nlinarith [mul_pos hL hQ]⟩

/-! the open convex region of A92 2a (views `T = -A + x B + y C`, `q = (x, y)`): `0 < x`, `0 < y < l`,
`n2, n3, n4, n8 < 0`, `z6 < 0 < z2` (facets 0, 1 negative and 5, 7 positive are automatic). -/

theorem aff_snd_sub101f (l : ℝ) : IsAff (fun q : ℝ × ℝ => q.2 - l) := ⟨-l, 0, 1, fun q => by ring⟩

noncomputable def OmS101f (F : S0xFac 9 s0x_S24 x) : Set (ℝ × ℝ) :=
  Hneg (fun q => -q.1) ∩ Hneg (fun q => -q.2) ∩ Hneg (fun q => q.2 - lS101f x) ∩
  Hneg (fun q => ⟪F.N 2, Tp x q⟫) ∩ Hneg (fun q => ⟪F.N 3, Tp x q⟫) ∩ Hneg (fun q => ⟪F.N 4, Tp x q⟫) ∩
  Hneg (fun q => ⟪F.N 8, Tp x q⟫) ∩ Hneg (fun q => -⟪x 2 - x 1, Tp x q⟫) ∩ Hneg (fun q => ⟪x 6 - x 1, Tp x q⟫)

theorem OmS_open101f (F : S0xFac 9 s0x_S24 x) : IsOpen (OmS101f F) :=
  Hneg_open aff_neg_fst |>.inter (Hneg_open aff_neg_snd) |>.inter (Hneg_open (aff_snd_sub101f (lS101f x)))
    |>.inter (Hneg_open (inner_Tp_aff _ x)) |>.inter (Hneg_open (inner_Tp_aff _ x))
    |>.inter (Hneg_open (inner_Tp_aff _ x)) |>.inter (Hneg_open (inner_Tp_aff _ x))
    |>.inter (Hneg_open (aff_neg_inner _ x)) |>.inter (Hneg_open (inner_Tp_aff _ x))

theorem OmS_convex101f (F : S0xFac 9 s0x_S24 x) : Convex ℝ (OmS101f F) :=
  Hneg_convex aff_neg_fst |>.inter (Hneg_convex aff_neg_snd) |>.inter (Hneg_convex (aff_snd_sub101f (lS101f x)))
    |>.inter (Hneg_convex (inner_Tp_aff _ x)) |>.inter (Hneg_convex (inner_Tp_aff _ x))
    |>.inter (Hneg_convex (inner_Tp_aff _ x)) |>.inter (Hneg_convex (inner_Tp_aff _ x))
    |>.inter (Hneg_convex (aff_neg_inner _ x)) |>.inter (Hneg_convex (inner_Tp_aff _ x))

/-- rim 1-2-5-3-6 (depth chain `3 < 6 < 1 < 2` at positions `3,4,0,1`; `5` unconstrained) -/
def rim12536_101f : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
theorem rim12536_inj101f : Function.Injective rim12536_101f := by decide
/-- rim 1-2-3-6 (minimum `6` at position 3) -/
def rim1236_101f : ZMod 4 → Fin 7 := ![1, 2, 3, 6]
theorem rim1236_inj101f : Function.Injective rim1236_101f := by decide

/-- closer (a) (A92 2a, rim 12536): `n6 > 0`, `z3 < z6`; up `{5,6,7}`, down `{0,1,2,3,4,8}` -/
theorem closer_aS101f (c : WCtx x F s t) (q : ℝ × ℝ) (hq : q ∈ OmS101f F)
    (hf : 0 < ⟪F.N 6, Tp x q⟫) (hg : ⟪x 3 - x 6, Tp x q⟫ < 0) : Gen.LexAny F := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hX, hY⟩, -⟩, n2⟩, n3⟩, n4⟩, n8⟩, z2⟩, z6⟩ := hq
  simp only [Hneg, Set.mem_ofPred_eq] at hX hY n2 n3 n4 n8 z2 z6
  have hW : Tp x q = -(1:ℝ) • (x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1) := by simp [Tp]
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F one_pos (by linarith) (by linarith)
    (A581.n7_tilt F (B17Bridge.w_pos c.N.1)) hW
  refine ⟨5, inferInstance, rim12536_101f, {5, 6, 7}, {0, 1, 2, 3, 4, 8}, Tp x q, 0, 0, by norm_num,
    rim12536_inj101f, by decide, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl n5
    · exact Or.inl hf
    · exact Or.inl n7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by linarith)
  · have := robUniLex_five (fun i => ⟪x (rim12536_101f i), Tp x q⟫) ?_ ?_ ?_
    · simpa using this
    · simp only [inner_sub_left] at hg
      show ⟪x 3, Tp x q⟫ < ⟪x 6, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z6
      show ⟪x 6, Tp x q⟫ < ⟪x 1, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z2
      show ⟪x 1, Tp x q⟫ < ⟪x 2, Tp x q⟫
      linarith

/-- closer (b) (A92 2a, rim 1236): `n6 < 0`, `z3 > z6`; up `{5,7}`, down `{0,1,2,3,4,6,8}` -/
theorem closer_bS101f (c : WCtx x F s t) (q : ℝ × ℝ) (hq : q ∈ OmS101f F)
    (hf : ⟪F.N 6, Tp x q⟫ < 0) (hg : 0 < ⟪x 3 - x 6, Tp x q⟫) : Gen.LexAny F := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hX, hY⟩, -⟩, n2⟩, n3⟩, n4⟩, n8⟩, z2⟩, z6⟩ := hq
  simp only [Hneg, Set.mem_ofPred_eq] at hX hY n2 n3 n4 n8 z2 z6
  have hW : Tp x q = -(1:ℝ) • (x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1) := by simp [Tp]
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F one_pos (by linarith) (by linarith)
    (A581.n7_tilt F (B17Bridge.w_pos c.N.1)) hW
  refine ⟨4, inferInstance, rim1236_101f, {5, 7}, {0, 1, 2, 3, 4, 6, 8}, Tp x q, 0, 0, by norm_num,
    rim1236_inj101f, by decide, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl n5
    · exact Or.inl n7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by linarith)
  · have := robUniLex_four (fun i => ⟪x (rim1236_101f i), Tp x q⟫) ?_ ?_ ?_
    · simpa using this
    · simp only [inner_sub_left] at z6
      show ⟪x 6, Tp x q⟫ < ⟪x 1, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z2
      show ⟪x 1, Tp x q⟫ < ⟪x 2, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at hg
      show ⟪x 6, Tp x q⟫ < ⟪x 3, Tp x q⟫
      linarith

/-- (12): `n6 (z3 - z6) >= 0` on `OmS` when `¬LexAny` -/
theorem sign_prodS101f (c : WCtx x F s t) (hL : ¬ Gen.LexAny F) :
    ∀ q ∈ OmS101f F, 0 ≤ ⟪F.N 6, Tp x q⟫ * ⟪x 3 - x 6, Tp x q⟫ := by
  intro q hq
  by_contra h
  push Not at h
  rcases lt_trichotomy (⟪F.N 6, Tp x q⟫) 0 with h1 | h1 | h1
  · exact hL (closer_bS101f c q hq h1 (by nlinarith [mul_pos_of_neg_of_neg h1 h1]))
  · rw [h1] at h; simp at h
  · exact hL (closer_aS101f c q hq h1 (by by_contra h2; push Not at h2; nlinarith))

/-! ### remaining gaps (statements; proofs open) -/

/-! ### a101i: helpers for S1-S4 (WCtx ports of A89/A91 facts at the view `T(1,0) = x2 - x0`) -/

theorem Tn2_101i (c : WCtx x F s t) (L : ℝ) : ⟪F.N 2, A89.Tv x L⟫ = 0 := by
  have W := A54.wd_of A54.psiPos c.N
  unfold A89.Tv
  rw [inner_sub_right, real_inner_smul_right, WallEdges.nW2 F W.H.h2, WallEdges.n2_a2 F]; ring

theorem nI3_101i (c : WCtx x F s t) : ⟪F.N 3, Tp x (1, 0)⟫ < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have h1 := en_ua W
  have ha := en_a3 F
  rw [A91.Tp_one_zero]
  unfold A89.Tv
  rw [inner_sub_right, real_inner_smul_right, ← h1]
  nlinarith

theorem Tn6_101i (c : WCtx x F s t) (L : ℝ) (hL : 0 ≤ L) : 0 < ⟪F.N 6, A89.Tv x L⟫ := by
  have W := A54.wd_of A54.psiPos c.N
  have hL5 := WallEdges.L5_pos F W.H.hhp W.H.hwall
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hn := WallEdges.nW6 F W.H.hS
  have h5 : WallEdges.F5 x * ⟪F.N 6, WallEdges.Wv x⟫ + WallEdges.L5 x * ⟪F.N 6, x 0 - x 2⟫ = 0 := by
    have := congrArg (fun v => ⟪F.N 6, v⟫) (WallEdges.id3 F W.H.hhp W.H.hwall)
    simp only [inner_add_right, real_inner_smul_right] at this
    rw [F.inner_sub 6 5 2, F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at this; linarith
  have hI : ⟪F.N 6, x 0 - x 2⟫ = -(WallEdges.F5 x * ⟪F.N 6, WallEdges.Wv x⟫) / WallEdges.L5 x := by
    field_simp; linarith
  unfold A89.Tv
  rw [inner_sub_right, real_inner_smul_right, hI]
  have : L * ⟪F.N 6, WallEdges.Wv x⟫ - -(WallEdges.F5 x * ⟪F.N 6, WallEdges.Wv x⟫) / WallEdges.L5 x =
      L * ⟪F.N 6, WallEdges.Wv x⟫ + WallEdges.F5 x * ⟪F.N 6, WallEdges.Wv x⟫ / WallEdges.L5 x := by ring
  rw [this]; positivity

theorem nI6_101i (c : WCtx x F s t) : 0 < ⟪F.N 6, Tp x (1, 0)⟫ := by
  rw [A91.Tp_one_zero]; exact Tn6_101i c 0 le_rfl

theorem Tz6_101i (c : WCtx x F s t) (L : ℝ) :
    ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 6 - x 1, A89.Tv x L⟫ =
      DD x * (L * (sdOf x).Q + (sdOf x).p * (sdOf x).R0 - (sdOf x).m * (sdOf x).θ) := by
  have hD := (DD_pos F).ne'
  have hT : A89.Tv x L = L • WallEdges.Wv x + (-1:ℝ) • (x 0 - x 2) + (0:ℝ) • (x 6 - x 2) := by
    unfold A89.Tv; module
  have hv : ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 6 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + ((sdOf x).p + (sdOf x).m) • (x 6 - x 2) := by
    rw [WallEdges.Wv_rep F]; simp only [sdOf, pp]; module
  have hc : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  have hH : PP x + th x * WallEdges.chi x = (sdOf x).H * DD x := by
    rw [← en_AA F]; simp only [sdOf]; field_simp
  rw [← real_inner_smul_left, hv, hT, gI F, dlt_zero_c c, hH, hQ, hc]
  have hR0 : (sdOf x).R0 = (sdOf x).H - (sdOf x).θ := rfl
  rw [hR0]
  simp only [sdOf]; ring

theorem Tz3_101i (c : WCtx x F s t) (L : ℝ) :
    ⟪x 3 - x 6, A89.Tv x L⟫ = DD x * (L * (sdOf x).Q + (1 - (sdOf x).lam) * (sdOf x).θ) := by
  have hD := (DD_pos F).ne'
  have hT : A89.Tv x L = L • WallEdges.Wv x + (-1:ℝ) • (x 0 - x 2) + (0:ℝ) • (x 6 - x 2) := by
    unfold A89.Tv; module
  have hv : x 3 - x 6 = (1:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (WallEdges.lam x - 1) • (x 6 - x 2) := by
    unfold WallEdges.Wv; module
  have hc : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  rw [hv, hT, gI F, dlt_zero_c c, hc, hQ]
  simp only [sdOf]; ring

theorem J8neg_101i (c : WCtx x F s t) (hs : 1 ≤ s) : A59.J8 F < 0 := by
  obtain ⟨hCR, hq, hr, -, -, -, -, -, hE⟩ := c.N
  by_contra hh; push Not at hh
  have := A59.s_lt_one F hCR hq hr hh; linarith

theorem n8A_pos_101i (c : WCtx x F s t) (hs : 1 ≤ s) : 0 < ⟪F.N 8, x 0 - x 1⟫ := by
  have a := scA_of_c c
  have e := A91.n8_rel F
  have hB := (A59.j8_neg_iff F).1 (J8neg_101i c hs)
  have hC := A91.n8C_pos F
  have hhη := (h_lt_etaS_101f c hs).le
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg a.hp.le (neg_nonneg.2 hn), mul_nonneg (sub_nonneg.2 hhη) hC.le,
    mul_pos (show 0 < (1 - (sdOf x).lam) + (sdOf x).m by linarith [a.hm]) (neg_pos.2 hB)]

theorem nI8_101i (c : WCtx x F s t) (hs : 1 ≤ s) : ⟪F.N 8, Tp x (1, 0)⟫ < 0 := by
  have a := scA_of_c c
  have e := A91.n8_rel F
  have hB := (A59.j8_neg_iff F).1 (J8neg_101i c hs)
  have hC := A91.n8C_pos F
  have hhη := (h_lt_etaS_101f c hs).le
  rw [A91.tp_inner]
  by_contra hn
  push Not at hn
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  nlinarith [mul_nonneg a.hp.le hn, mul_nonneg (sub_nonneg.2 hhη) hC.le,
    mul_pos (show 0 < (1 - (sdOf x).lam) + (sdOf x).m + (sdOf x).p by linarith [a.hm, a.hp]) (neg_pos.2 hB)]

theorem n2C_neg_101i (c : WCtx x F s t) : ⟪F.N 2, x 6 - x 1⟫ < 0 := by
  have a := scA_of_c c
  have h1 := Tn2_101i c 1
  unfold A89.Tv at h1
  rw [one_smul, inner_sub_right, WallEdges.Wv_rep F] at h1
  have e02 : ⟪F.N 2, x 0 - x 2⟫ = ⟪F.N 2, x 0 - x 1⟫ - ⟪F.N 2, x 2 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  simp only [inner_add_right, real_inner_smul_right] at h1
  rw [e02, A91.n2B_eq F] at h1
  have hA := A91.n2A_pos F
  have hp : 0 < oblX0 x 3 := a.hp
  have hm : 0 < WallEdges.mm x := a.hm
  have hh : 0 < WallEdges.hh x := a.hh
  by_contra hn; push Not at hn
  nlinarith [mul_pos hp hA, mul_pos hm hA, mul_nonneg hh.le hn]

theorem z6I_101i (c : WCtx x F s t) (hD : 0 < DS101f x) : ⟪x 6 - x 1, Tp x (1, 0)⟫ < 0 := by
  have a := scA_of_c c
  have hDD := DD_pos F
  have h := Tz6_101i c 0
  rw [← A91.Tp_one_zero] at h
  have hS : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  unfold DS101f at hD
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hS.le hn, mul_pos hDD hD]

theorem z2I_101i (c : WCtx x F s t) : 0 < ⟪x 2 - x 1, Tp x (1, 0)⟫ := by
  obtain ⟨-, -, hab, -, -, -, hb, -⟩ := gm_pos83_c c
  rw [A91.z2_gram]
  dsimp only
  nlinarith

theorem B3I_101i (c : WCtx x F s t) : 0 < ⟪x 3 - x 6, Tp x (1, 0)⟫ := by
  have a := scA_of_c c
  have hD := DD_pos F
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  rw [A91.Tp_one_zero, Tz3_101i c 0]
  exact mul_pos hD (by nlinarith [mul_pos hη a.hθ0])

/-- `(x3 - x6).(x3 - x2) = DD (Q - λη) < 0` on `s >= 1` (from `Q <= η (λ - θ)`) -/
theorem g_neg_101i (c : WCtx x F s t) (hs : 1 ≤ s) : ⟪x 3 - x 6, x 3 - x 2⟫ < 0 := by
  have a := scA_of_c c
  have hD := DD_pos F
  have hg := A90.gI' F 1 0 (WallEdges.lam x - 1) 1 0 (WallEdges.lam x) (u := x 3 - x 6) (v := x 3 - x 2)
    (by rw [A90.hT4 (x := x)]; module) (by rw [A90.hT5 (x := x)]; module)
  have hgd : QQ x / DD x ≤ (1 - WallEdges.lam x) * (WallEdges.lam x - th x) := guardS_101f c hs
  have hθ : 0 < th x := a.hθ0
  have hη : 0 < 1 - WallEdges.lam x := by have := a.hl1; show 0 < 1 - (sdOf x).lam; linarith
  have h1 : QQ x = QQ x / DD x * DD x := by field_simp
  rw [hg]
  nlinarith [mul_le_mul_of_nonneg_right hgd hD.le, mul_pos (mul_pos hη hθ) hD]

/-- GAP S1 (A92 2a, start): for `D > 0` (i.e. `k > j`) the region contains a point near `(1, 0)` with `n6 > 0`
and `z3 - z6 > 0` (the two factors of (12) are positive near `(x,y) = (1,0)`).  Model: `A96.start96`. -/
theorem startS101f (c : WCtx x F s t) (hs : 1 ≤ s) (hD : 0 < DS101f x) :
    ∃ p0 ∈ OmS101f F, 0 < ⟪F.N 6, Tp x p0⟫ ∧ 0 < ⟪x 3 - x 6, Tp x p0⟫ := by
  have hl := lS_pos_101f c hs
  have hγ : Continuous fun e : ℝ => ((1:ℝ), e) := by fun_prop
  have hpos : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ∈ Set.Ioi (0:ℝ) := eventually_mem_nhdsWithin
  have eL : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e - lS101f x < 0 :=
    A91.ev_lt91 (aff_snd_sub101f _) (γ := fun e : ℝ => ((1:ℝ), e)) hγ
      (by show (0:ℝ) - lS101f x < 0; linarith)
  have e3 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 3, Tp x (1, e)⟫ < 0 :=
    A91.ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (nI3_101i c)
  have e4 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 4, Tp x (1, e)⟫ < 0 :=
    A91.ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (A91.nI4 (F := F))
  have e8 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 8, Tp x (1, e)⟫ < 0 :=
    A91.ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (nI8_101i c hs)
  have e6 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪x 6 - x 1, Tp x (1, e)⟫ < 0 :=
    A91.ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (z6I_101i c hD)
  have e2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪x 2 - x 1, Tp x (1, e)⟫ < 0 :=
    A91.ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (by
      show -⟪x 2 - x 1, Tp x (1, 0)⟫ < 0; linarith [z2I_101i c])
  have en6 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪F.N 6, Tp x (1, e)⟫ < 0 :=
    A91.ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (by
      show -⟪F.N 6, Tp x (1, 0)⟫ < 0; linarith [nI6_101i c])
  have eB : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪x 3 - x 6, Tp x (1, e)⟫ < 0 :=
    A91.ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (by
      show -⟪x 3 - x 6, Tp x (1, 0)⟫ < 0; linarith [B3I_101i c])
  have hev : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ((1:ℝ), e) ∈ OmS101f F ∧
      0 < ⟪F.N 6, Tp x (1, e)⟫ ∧ 0 < ⟪x 3 - x 6, Tp x (1, e)⟫ := by
    filter_upwards [hpos, eL, e3, e4, e8, e6, e2, en6, eB] with e he hL h3 h4 h8 h6 h2 hn6 hB
    have he' : 0 < e := he
    have hn2 : ⟪F.N 2, Tp x (1, e)⟫ < 0 := by
      rw [A91.tp_inner, A91.n2B_eq F]
      have := n2C_neg_101i c
      show -⟪F.N 2, x 0 - x 1⟫ + 1 * ⟪F.N 2, x 0 - x 1⟫ + e * ⟪F.N 2, x 6 - x 1⟫ < 0
      nlinarith [mul_neg_of_pos_of_neg he' this]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hL⟩, hn2⟩, h3⟩, h4⟩, h8⟩, h2⟩, h6⟩, ?_, ?_⟩
    · show -(1:ℝ) < 0; norm_num
    · show -e < 0; linarith
    · linarith
    · linarith
  obtain ⟨e, he⟩ := hev.exists
  exact ⟨(1, e), he⟩

/-- GAP S2 (A92 2a): the limit point `(<A,C>/<B,C>, 0)` (`x = j/k`, `y = 0`, `z6 = 0`) is in the closure of
the region.  Model: `A96.limit_mem96`. -/
theorem limit_memS101f (c : WCtx x F s t) (hs : 1 ≤ s) (hD : 0 < DS101f x) :
    (⟪x 0 - x 1, x 6 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫, (0 : ℝ)) ∈ closure (OmS101f F) := by
  obtain ⟨-, -, hAB, hAC, -, -, hB, hCC⟩ := gm_pos83_c c
  have hl := lS_pos_101f c hs
  have hz := z6I_101i c hD
  rw [A91.z6_gram] at hz
  dsimp only at hz
  have hBC : q83BC x < 0 := by nlinarith
  show (q83AC x / q83BC x, (0:ℝ)) ∈ closure (OmS101f F)
  set X := q83AC x / q83BC x with hXdef
  have hX0 : 0 ≤ X := div_nonneg_of_nonpos hAC hBC.le
  have hX1 : X < 1 := (div_lt_one_of_neg hBC).2 (by nlinarith)
  have hXBC : X * q83BC x = q83AC x := div_mul_cancel₀ _ hBC.ne
  have s2 : ⟪F.N 2, Tp x (X, 0)⟫ < 0 := A91.facet_P _ x hX0 hX1 (A91.n2A_pos F)
    (by rw [A91.Tp_one_zero, Tn2_101i c 0])
  have s3 : ⟪F.N 3, Tp x (X, 0)⟫ < 0 := A91.facet_P _ x hX0 hX1 (A91.n3A_pos91 F) (nI3_101i c).le
  have s4 : ⟪F.N 4, Tp x (X, 0)⟫ < 0 := A91.facet_P _ x hX0 hX1 (A91.n4A_pos F) (A91.nI4 (F := F)).le
  have s8 : ⟪F.N 8, Tp x (X, 0)⟫ < 0 :=
    A91.facet_P _ x hX0 hX1 (n8A_pos_101i c hs) (nI8_101i c hs).le
  have hγ : Continuous fun e : ℝ => (X + e, (e ^ 2 : ℝ)) := by fun_prop
  have hpos : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ∈ Set.Ioi (0:ℝ) := eventually_mem_nhdsWithin
  have eL : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ^ 2 - lS101f x < 0 :=
    A96.ev_lt0 (g := fun e : ℝ => e ^ 2 - lS101f x) (by fun_prop) (by norm_num; exact hl)
  have e2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 2, Tp x (X + e, e ^ 2)⟫ < 0 :=
    A91.ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => (X + e, (e ^ 2 : ℝ))) hγ (by simpa using s2)
  have e3 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 3, Tp x (X + e, e ^ 2)⟫ < 0 :=
    A91.ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => (X + e, (e ^ 2 : ℝ))) hγ (by simpa using s3)
  have e4 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 4, Tp x (X + e, e ^ 2)⟫ < 0 :=
    A91.ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => (X + e, (e ^ 2 : ℝ))) hγ (by simpa using s4)
  have e8 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 8, Tp x (X + e, e ^ 2)⟫ < 0 :=
    A91.ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => (X + e, (e ^ 2 : ℝ))) hγ (by simpa using s8)
  have g1 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < q83B x + q83BC x * e :=
    A96.ev_gt96 (g := fun e : ℝ => q83B x + q83BC x * e) (by fun_prop) (by simpa using hB)
  have g2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), q83BC x + q83C x * e < 0 :=
    A96.ev_lt0 (g := fun e : ℝ => q83BC x + q83C x * e) (by fun_prop) (by simpa using hBC)
  have hev : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), (X + e, (e ^ 2 : ℝ)) ∈ OmS101f F := by
    filter_upwards [hpos, eL, e2, e3, e4, e8, g1, g2] with e he hL h2 h3 h4 h8 hg1 hg2
    have he' : 0 < e := he
    have hz2 : -⟪x 2 - x 1, Tp x (X + e, e ^ 2)⟫ < 0 := by
      rw [A91.z2_gram]
      show -(-q83AB x + (X + e) * q83B x + e ^ 2 * q83BC x) < 0
      nlinarith [mul_pos he' hg1, mul_nonneg hX0 hB.le]
    have hz6 : ⟪x 6 - x 1, Tp x (X + e, e ^ 2)⟫ < 0 := by
      rw [A91.z6_gram]
      show -q83AC x + (X + e) * q83BC x + e ^ 2 * q83C x < 0
      nlinarith [mul_neg_of_pos_of_neg he' hg2]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hL⟩, h2⟩, h3⟩, h4⟩, h8⟩, hz2⟩, hz6⟩
    · show -(X + e) < 0; linarith
    · show -(e ^ 2) < 0; nlinarith [pow_pos he' 2]
  refine mem_closure_of_tendsto (b := nhdsWithin (0:ℝ) (Set.Ioi 0))
    (f := fun e : ℝ => (X + e, (e ^ 2 : ℝ))) ?_ hev
  have := (hγ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  simpa using this

/-- GAP S3 (A92 2a, no coincidence): the affine zero lines of `n6(T)` and `z3 - z6` do not coincide
(`Q < ηλ`, i.e. `(x3-C).(x3-B) <> 0`).  Model: `A96.no_coincide96`. -/
theorem no_coincideS101f (c : WCtx x F s t) (hs : 1 ≤ s) :
    ∀ k : ℝ, k ≠ 0 → ∃ q : ℝ × ℝ, ⟪x 3 - x 6, Tp x q⟫ ≠ k * ⟪F.N 6, Tp x q⟫ := by
  intro k _
  by_contra hall
  push Not at hall
  have tp : ∀ (v : ℝ³) (q : ℝ × ℝ), ⟪v, Tp x q⟫ =
      -⟪v, x 0 - x 1⟫ + q.1 * ⟪v, x 2 - x 1⟫ + q.2 * ⟪v, x 6 - x 1⟫ := by
    intro v q
    simp only [Tp, inner_add_right, real_inner_smul_right, inner_neg_right]
  have l0 := hall (0, 0)
  have l1 := hall (1, 0)
  have l2 := hall (0, 1)
  rw [tp, tp] at l0 l1 l2
  simp only [zero_mul, add_zero, one_mul] at l0 l1 l2
  have hA : ⟪x 3 - x 6, x 0 - x 1⟫ = k * ⟪F.N 6, x 0 - x 1⟫ := by linarith
  have hB : ⟪x 3 - x 6, x 2 - x 1⟫ = k * ⟪F.N 6, x 2 - x 1⟫ := by linarith
  have hC : ⟪x 3 - x 6, x 6 - x 1⟫ = k * ⟪F.N 6, x 6 - x 1⟫ := by linarith
  have hv : ∀ v : Fin 7, ⟪x 3 - x 6, x v - x 1⟫ = k * (F.f 6 (x v) - F.f 6 (x 1)) := by
    intro v
    rw [← F.inner_sub, Cell2LC.hrep x F v]
    simp only [inner_add_right, real_inner_smul_right, hA, hB, hC]; ring
  have f2 := F.zero 6 2 (by decide)
  have f3 := F.zero 6 3 (by decide)
  have h2 := hv 2
  have h3 := hv 3
  have : ⟪x 3 - x 6, x 3 - x 2⟫ = ⟪x 3 - x 6, x 3 - x 1⟫ - ⟪x 3 - x 6, x 2 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [h3, h2, f3, f2] at this
  have := g_neg_101i c hs
  linarith

/-- A92 2a limit: `g3 = z3 - z6 >= 0` at the limit point (needs S1, S2, S3, the sign product and `g_nonneg`). -/
theorem limitS101f (c : WCtx x F s t) (hs : 1 ≤ s) (hL : ¬ Gen.LexAny F) (hD : 0 < DS101f x) :
    0 ≤ ⟪x 3 - x 6, Tp x (⟪x 0 - x 1, x 6 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫, (0 : ℝ))⟫ := by
  obtain ⟨p0, hp0, hf0, hg0⟩ := startS101f c hs hD
  have hnn := g_nonneg (OmS_open101f F) (OmS_convex101f F) (inner_Tp_aff (F.N 6) x)
    (inner_Tp_aff (x 3 - x 6) x) (sign_prodS101f c hL) hp0 hf0 hg0
    (no_coincideS101f c hs)
  have hcl : closure (OmS101f F) ⊆ {q | 0 ≤ ⟪x 3 - x 6, Tp x q⟫} :=
    closure_minimal (fun q hq => hnn q hq) (isClosed_le continuous_const (inner_Tp_aff (x 3 - x 6) x).cont)
  exact hcl (limit_memS101f c hs hD)

/-- GAP S4 (A92 (13)): `D <= η (h/d0 - θ)` when `D > 0`, `¬LexAny` (elimination of `J.T` between `z6 = 0`
and `T_C = 0` at the limit point, using `z2 > 0` there).  Model: `A96.D_bound96`. -/
theorem D_boundS101f (c : WCtx x F s t) (hs : 1 ≤ s) (hL : ¬ Gen.LexAny F) (hD : 0 < DS101f x) :
    DS101f x ≤ (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ) := by
  have a := scA_of_c c
  have hDD := DD_pos F
  have hO := (A54.wd_of A54.psiPos c.N).H.hO
  have hAB : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hO.1
  have hAC : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.1
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hBB : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hZp : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  have hz6 := z6I_101i c hD
  have hBCneg : ⟪x 2 - x 1, x 6 - x 1⟫ < 0 := by
    rw [A91.z6_gram] at hz6
    dsimp only at hz6
    have h1 : q83BC x < 0 := by
      have : q83AC x = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
      nlinarith
    exact h1
  set r := ⟪x 0 - x 1, x 6 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫ with hr
  have hr0 : 0 ≤ r := div_nonneg_of_nonpos hAC hBCneg.le
  have hg3 := limitS101f c hs hL hD
  rw [← hr] at hg3
  have hT : Tp x (r, 0) = -(x 0 - x 1) + r • (x 2 - x 1) := by simp only [Tp]; module
  have hrb : r * ⟪x 2 - x 1, x 6 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [hr]; exact div_mul_cancel₀ _ hBCneg.ne
  have hz6T : ⟪x 6 - x 1, Tp x (r, 0)⟫ = 0 := by
    rw [hT, inner_add_right, inner_neg_right, real_inner_smul_right,
      real_inner_comm (x 0 - x 1) (x 6 - x 1), real_inner_comm (x 2 - x 1) (x 6 - x 1), hrb]
    ring
  have hx36 : x 3 - x 6 = (sdOf x).p • (x 0 - x 1) + ((sdOf x).m - (sdOf x).lam + 1) • (x 2 - x 1) +
      ((sdOf x).h + (sdOf x).lam - 1) • (x 6 - x 1) := by
    rw [A90.hT4 (x := x), WallEdges.Wv_rep F]; simp only [sdOf, pp]; module
  have hAA' : ⟪x 0 - x 1, x 3 - x 6⟫ = (sdOf x).p * ⟪x 0 - x 1, x 0 - x 1⟫ +
      ((sdOf x).m - (sdOf x).lam + 1) * ⟪x 0 - x 1, x 2 - x 1⟫ +
      ((sdOf x).h + (sdOf x).lam - 1) * ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [hx36]; simp only [inner_add_right, real_inner_smul_right]
  have he0 : 0 < ⟪x 2 - x 1, Tp x (r, 0)⟫ := by
    rw [hT, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_comm (x 0 - x 1) (x 2 - x 1)]
    by_contra hn
    push Not at hn
    have hrB := mul_nonneg hr0 hBB.le
    have h1 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0 := by linarith
    have h2 : r * ⟪x 2 - x 1, x 2 - x 1⟫ = 0 := by linarith
    have h3 : r = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h hBB.ne'
    have h4 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0 := by rw [← hrb, h3]; ring
    have hg3' : ⟪x 3 - x 6, Tp x (r, 0)⟫ = -(⟪x 0 - x 1, x 3 - x 6⟫) + r * ⟪x 3 - x 6, x 2 - x 1⟫ := by
      rw [hT, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_comm (x 0 - x 1) (x 3 - x 6)]
    have : ⟪x 3 - x 6, Tp x (r, 0)⟫ = -((sdOf x).p * ⟪x 0 - x 1, x 0 - x 1⟫) := by
      rw [hg3', h3, hAA', h1, h4]; ring
    have := mul_pos a.hp hg
    linarith
  -- the frame computation
  have hB := (show ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module)
  have hC' := (show ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 6 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + ((sdOf x).p + (sdOf x).m) • (x 6 - x 2) by
    rw [WallEdges.Wv_rep F]; simp only [sdOf, pp]; module)
  have hrep : ((sdOf x).p + (sdOf x).m + (sdOf x).h) • Tp x (r, 0) =
      (r - 1) • WallEdges.Wv x + (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p)) • (x 0 - x 2) +
        (-((r - 1) * (sdOf x).h)) • (x 6 - x 2) := by
    have e : Tp x (r, 0) = -(x 0 - x 2) + (r - 1) • (x 2 - x 1) := by simp only [Tp]; module
    rw [e, smul_add, smul_comm _ (r - 1) (x 2 - x 1), hB]
    module
  have hx3 : x 3 - x 6 = (1:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + ((sdOf x).lam - 1) • (x 6 - x 2) := by
    have := A90.hT4 (x := x)
    simp only [sdOf]
    rw [this]; module
  have he2 : x 6 - x 2 = (0:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (1:ℝ) • (x 6 - x 2) := by module
  have gC := A90.gI' F 1 (-(sdOf x).p) ((sdOf x).p + (sdOf x).m) (r - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p)) (-((r - 1) * (sdOf x).h)) hC' hrep
  have gG := A90.gI' F 1 0 ((sdOf x).lam - 1) (r - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p)) (-((r - 1) * (sdOf x).h)) hx3 hrep
  have gE := A90.gI' F 0 0 1 (r - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p)) (-((r - 1) * (sdOf x).h)) he2 hrep
  have hs6 : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  simp only [real_inner_smul_left, real_inner_smul_right, hz6T] at gC gG
  rw [real_inner_smul_right, hs6, inner_sub_left, hz6T] at gE
  have hdl := dlt_zero_c c
  have hDne := hDD.ne'
  have hch : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have hth : th x = (sdOf x).θ := rfl
  rw [hdl, hch, hth] at gC gG gE
  have eQ := a.eQ
  have eP := a.eP
  have hQd : QQ x = (sdOf x).p * (sdOf x).d0 * PP x := by
    have h1 : (sdOf x).Q = QQ x / DD x := rfl
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [h1, h2] at eQ
    field_simp at eQ; linarith
  have hPP : PP x = (sdOf x).P * DD x := by
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [h2]; field_simp
  have hDdef : DS101f x * DD x = (sdOf x).m * (sdOf x).θ * DD x -
      (sdOf x).p * (PP x - (sdOf x).θ * (1 - (sdOf x).θ) * DD x) := by
    unfold DS101f
    have : (sdOf x).R0 = (sdOf x).P - (sdOf x).θ * (1 - (sdOf x).θ) := by linarith
    rw [this, hPP]; ring
  have hd0 := a.hd0
  have hθd : (sdOf x).θ * (sdOf x).d0 ≤ (sdOf x).h := sc_θd_c c
  have hE : ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 2 - x 1, Tp x (r, 0)⟫ =
      DD x * ((((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p) * (sdOf x).θ + (r - 1) * (sdOf x).h) := by
    linear_combination (-1 : ℝ) * gE
  have hK : ((sdOf x).h - (sdOf x).θ * (sdOf x).d0) * (r - 1) * QQ x +
      (sdOf x).d0 * DS101f x * (((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 2 - x 1, Tp x (r, 0)⟫) = 0 := by
    linear_combination (((sdOf x).h - (sdOf x).θ * (sdOf x).d0) * (r - 1) + (sdOf x).θ * (sdOf x).d0 * (r - 1)) * hQd
      + ((sdOf x).d0 * DS101f x) * hE
      + ((sdOf x).d0 * ((((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p) * (sdOf x).θ + (r - 1) * (sdOf x).h)) * hDdef
      + ((sdOf x).θ * (sdOf x).d0) * gC
  have R2 : ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 3 - x 6, Tp x (r, 0)⟫ =
      (r - 1) * QQ x + (1 - (sdOf x).lam) * (((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 2 - x 1, Tp x (r, 0)⟫) := by
    linear_combination gG - ((sdOf x).lam - 1) * gE
  have hu : 0 ≤ (sdOf x).h - (sdOf x).θ * (sdOf x).d0 := by linarith
  have hZe : 0 < ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 2 - x 1, Tp x (r, 0)⟫ := mul_pos hZp he0
  have h5 : 0 ≤ ((sdOf x).h - (sdOf x).θ * (sdOf x).d0) *
      (((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 3 - x 6, Tp x (r, 0)⟫) :=
    mul_nonneg hu (mul_nonneg hZp.le hg3)
  have h6 : 0 ≤ (((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 2 - x 1, Tp x (r, 0)⟫) *
      ((1 - (sdOf x).lam) * ((sdOf x).h - (sdOf x).θ * (sdOf x).d0) - (sdOf x).d0 * DS101f x) := by
    have : (((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 2 - x 1, Tp x (r, 0)⟫) *
        ((1 - (sdOf x).lam) * ((sdOf x).h - (sdOf x).θ * (sdOf x).d0) - (sdOf x).d0 * DS101f x) =
        ((sdOf x).h - (sdOf x).θ * (sdOf x).d0) *
          (((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 3 - x 6, Tp x (r, 0)⟫) := by
      linear_combination (-1 : ℝ) * hK - ((sdOf x).h - (sdOf x).θ * (sdOf x).d0) * R2
    rw [this]; exact h5
  have h7 := (mul_nonneg_iff_of_pos_left hZe).1 h6
  rw [show (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ) =
      (1 - (sdOf x).lam) * ((sdOf x).h - (sdOf x).θ * (sdOf x).d0) / (sdOf x).d0 by field_simp,
    le_div_iff₀ hd0]
  linarith

theorem sc10_k2_101k (c : WCtx x F s t) : (sdOf x).u ≤ (sdOf x).p + (sdOf x).h := by
  have W := A54.wd_of A54.psiPos c.N
  have hRup := G10DUWire.notRupert_of_coreRest c.N.1
  have cap := A57.en_refCap c.N hRup
  obtain ⟨-, hM3, -, hAC, hBC, hA, -, hC⟩ := gm_pos83_c c
  obtain ⟨R1, R2, hDD, hI2, hχ, hQ, hPP⟩ := gram_data_c c
  have hD := DD_pos F
  have hP := PP_pos_c c
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hhp := W.H.hhp
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have a := scA_of_c c
  have b := reg2_of_c c
  have hθ : th x * DD x = chi x := (gram F).hθ
  have hμM : enMu' x * (q83A x * q83C x - q83AC x ^ 2) =
      (q83C x - q83AC x) * (-q83AB x) + (q83A x - q83AC x) * (-q83BC x) := by
    unfold enMu'; exact div_mul_cancel₀ _ hM3.ne'
  have hAB := (gm_pos83_c c).2.2.1
  have hμ0 : 0 ≤ enMu' x := by
    have e : enMu' x = ((q83C x - q83AC x) * (-q83AB x) + (q83A x - q83AC x) * (-q83BC x)) /
        (q83A x * q83C x - q83AC x ^ 2) := rfl
    rw [e]
    apply div_nonneg _ hM3.le
    have h1 : 0 ≤ q83C x - q83AC x := by linarith
    have h2 : 0 ≤ q83A x - q83AC x := by linarith
    exact add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg h2 (by linarith))
  have K := k3_alg (pp x) (mm x) (hh x) (q83A x) (q83AB x) (q83AC x) (q83BC x) (q83B x) (q83C x) (enMu' x)
    R1 R2 hμM hM3
  have hΦ : PP x * DD x = (q83A x - 2 * q83AB x + q83B x) * (q83C x - 2 * q83BC x + q83B x) -
      (q83AC x - q83BC x - q83AB x + q83B x) ^ 2 := by
    rw [← hDD, ← hχ, ← hI2, hPP]; linear_combination (th x * DD x - chi x) * hθ
  rw [← hΦ, ← hQ, ← hI2, ← hDD, ← hχ] at K
  have K2 : PP x * (mm x * (pp x + hh x - mm x * enMu' x) * DD x -
      pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ + DD x - 2 * chi x)) = 0 := by
    linear_combination K
  have K3 := (mul_eq_zero.1 K2).resolve_left hP.ne'
  have hHd : ⟪x 0 - x 2, x 0 - x 2⟫ / DD x * DD x = ⟪x 0 - x 2, x 0 - x 2⟫ := div_mul_cancel₀ _ hD.ne'
  have K4 : mm x * (pp x + hh x - mm x * enMu' x) =
      pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x + 1 - 2 * th x) := by
    have : DD x * (mm x * (pp x + hh x - mm x * enMu' x) -
        pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x + 1 - 2 * th x)) = 0 := by
      linear_combination K3 - (pp x * enD0 x * (1 + enMu' x)) * hHd +
        2 * (pp x * enD0 x * (1 + enMu' x)) * hθ
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hD.ne')
  have hu : 0 < enU x := lt_of_lt_of_le one_pos b.hu1
  have h1 := mul_le_mul_of_nonneg_left cap hm.le
  have hmm := mul_nonneg hm.le hμ0
  show enU x ≤ pp x + hh x
  nlinarith [mul_nonneg hu.le hμ0, mul_nonneg hm.le hμ0]

theorem scD_vec_101k (c : WCtx x F s t) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ Tv x (ys F) = α • (x 4 - x 0) + β • (x 5 - x 0) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have hae : ⟪F.N 3, x 6 - x 2⟫ < ⟪F.N 3, x 0 - x 2⟫ := en_a3e F
  have he : ⟪F.N 3, x 6 - x 2⟫ ≤ 0 := c.hV
  have hom := en_om F
  have hua := en_ua W
  have hRa := en_Ra W
  have hl0 := W.H.lamp
  have hl1 := W.H.lam1
  have hκ0 : 0 ≤ enKa x := div_nonneg (WallEdges.K4_nonneg F W.H.hO W.H.hR W.H.hC W.H.h4) hF4.le
  have hth0 := A54.th_pos W
  have hth1 := A54.th_lt W
  set a := ⟪F.N 3, x 0 - x 2⟫ with ha_def
  set e := ⟪F.N 3, x 6 - x 2⟫ with he_def
  have hu : enU x = (a - lam x * e) / a := by
    rw [eq_div_iff ha.ne']; rw [hom] at hua; linarith
  have hae2 : 0 < a - lam x * e := by nlinarith [mul_nonneg hl0.le (neg_nonneg.2 he)]
  have hae3 : 0 < a - th x * e := by nlinarith [mul_nonneg hth0.le (neg_nonneg.2 he)]
  have hae' : 0 < a - e := by linarith
  have hys : ys F = (a - lam x * e) / (a - th x * e) := by
    unfold ys s3 Jv sJ
    rw [inner_sub_right, real_inner_smul_right, hom]
  have hR : enRR x = ((a - lam x * e) + enKa x * a) / (a - e) := by
    rw [eq_div_iff hae'.ne']; rw [hom] at hRa; linarith
  have hRp : 0 < enRR x := by rw [hR]; positivity
  have hyp : 0 < ys F := by rw [hys]; positivity
  have hyθ : ys F * th x < enRR x := by
    rw [hys, hR, div_mul_eq_mul_div, div_lt_div_iff₀ hae3 hae']
    nlinarith [mul_pos (mul_pos hae2 ha) (sub_pos.2 hth1), mul_nonneg (mul_nonneg hκ0 ha.le) hae3.le]
  have key : ys F * th x * (enRR x - enKa x - enU x) + enU x * enRR x = ys F * enRR x := by
    have hy : ys F * (a - th x * e) = a - lam x * e := by rw [hys]; exact div_mul_cancel₀ _ hae3.ne'
    have n2 : a ≠ 0 := ha.ne'
    have n3 : a - e ≠ 0 := hae'.ne'
    rw [hu, hR]; field_simp
    linear_combination (-(a - lam x * e + a * enKa x)) * hy
  have h1 : F4 x * enRR x = 1 - L4 x + K4 x := by unfold enRR enV4 enKa; field_simp
  have h2 : F4 x * enKa x = K4 x := by unfold enKa; field_simp
  have h3 : F4 x * enV4 x = 1 - L4 x := by unfold enV4; field_simp
  have h4 : F5 x * enU x = 1 - L5 x := by unfold enU; field_simp
  refine ⟨ys F * th x / (F4 x * enRR x), (1 - ys F * th x / enRR x) / F5 x, by positivity, ?_, ?_⟩
  · have : 0 < 1 - ys F * th x / enRR x := by
      rw [sub_pos, div_lt_one hRp]; exact hyθ
    positivity
  have hM : x 4 - x 0 = F4 x • WallEdges.Wv x + (L4 x - 1) • (x 0 - x 2) + (K4 x + 1 - L4 x) • (x 6 - x 2) := by
    have := WallEdges.id4 F W.H.hO W.H.hR
    rw [show x 4 - x 0 = (x 4 - x 6) - (x 0 - x 6) by abel, this]
    rw [show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel]; module
  have hN : x 5 - x 0 = F5 x • WallEdges.Wv x + (L5 x - 1) • (x 0 - x 2) := by
    have := WallEdges.id3 F W.H.hhp W.H.hwall
    rw [show x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) by abel, this]; module
  have hF4' := hF4.ne'
  have hF5' := hF5.ne'
  have hR' := hRp.ne'
  have c1 : ys F * th x / (F4 x * enRR x) * F4 x + (1 - ys F * th x / enRR x) / F5 x * F5 x = 1 := by
    field_simp; ring
  have c3 : ys F * th x / (F4 x * enRR x) * (K4 x + 1 - L4 x) = ys F * th x := by
    have : K4 x + 1 - L4 x = F4 x * enRR x := by linarith
    rw [this]; field_simp
  have c2 : ys F * th x / (F4 x * enRR x) * (L4 x - 1) + (1 - ys F * th x / enRR x) / F5 x * (L5 x - 1) =
      -ys F := by
    have e4 : L4 x - 1 = -(F4 x * enV4 x) := by linarith
    have e5 : L5 x - 1 = -(F5 x * enU x) := by linarith
    have ev : enV4 x = enRR x - enKa x := by unfold enRR; ring
    rw [e4, e5, ev]
    field_simp
    linear_combination (-1 : ℝ) * key
  have hTv : Tv x (ys F) = WallEdges.Wv x - ys F • ((x 0 - x 2) - th x • (x 6 - x 2)) := rfl
  set α := ys F * th x / (F4 x * enRR x)
  set β := (1 - ys F * th x / enRR x) / F5 x
  rw [hM, hN, hTv]
  calc _ = (1 : ℝ) • WallEdges.Wv x + (-ys F) • (x 0 - x 2) + (ys F * th x) • (x 6 - x 2) := by module
    _ = (α * F4 x + β * F5 x) • WallEdges.Wv x + (α * (L4 x - 1) + β * (L5 x - 1)) • (x 0 - x 2) +
        (α * (K4 x + 1 - L4 x)) • (x 6 - x 2) := by rw [c1, c2, c3]
    _ = _ := by module


theorem facM6_101k (c : WCtx x F s t) (ht1 : t < 1) : 0 < ⟪F.N 6, x 4 - x 0⟫ := by
  have hCR := c.N.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have e := congrArg (fun w => ⟪F.N 6, w⟫) hx3
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub 6 3 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at e
  have hn := F.neg 6 0 (by decide)
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hs.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 ht1) (neg_pos.2 hn)]

theorem scD_n6_101k (c : WCtx x F s t) (ht : t < 1) : 0 < C5 x (ys F) := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hy0 : 0 < ys F := lt_of_lt_of_le hp0 c.R.1
  obtain ⟨α, β, hα, hβ, hT⟩ := scD_vec_101k c
  have hM6 := facM6_101k c ht
  have hN6 : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
    rw [F.inner_sub 6 5 0, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have hE6 : ⟪F.N 6, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub 6 6 2, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
  have h1 : 0 < ⟪F.N 6, Tv x (ys F)⟫ := by
    rw [hT, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_pos (mul_pos hα hM6) (mul_pos hβ hN6)
  have h2 := en_Tθ W
  rw [← h2, real_inner_smul_right, en_n6 W] at h1
  have hr := en_r0θ W
  have e : C5 x (ys F) = ys F * (enR0 F (th x) * lam x + lam x / D5 x - th x) := by
    unfold C5 e5; linear_combination (-lam x) * hr
  rw [e]
  by_contra hc; push Not at hc
  have := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.2 hE6.le) hc
  have e2 : ys F * ((-⟪F.N 6, x 6 - x 2⟫) * (enR0 F (th x) * lam x + lam x / D5 x - th x)) =
      (-⟪F.N 6, x 6 - x 2⟫) * (ys F * (enR0 F (th x) * lam x + lam x / D5 x - th x)) := by ring
  linarith


theorem D5_le_101k (c : WCtx x F s t) (ht : t < 1) : 0 < (sdOf x).D5 ∧ (sdOf x).D5 ≤ (sdOf x).d0 := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hdl := dlt_zero_c c
  have hP := PP_pos_c c
  have hys : pp x ≤ ys F := c.R.1
  have hd0 : enD0 x = QQ x / (pp x * PP x) := by unfold enD0; rw [hdl]; simp
  have g5 := good_side (c := lam x) (e := e5 x) (Q' := QQ x - D5 x * dlt x) (S := D5 x * PP x - dlt x)
    (q5_pos W) W.H.lamp hp0 hys (by have := scD_n6_101k c ht; unfold C5 at this; linarith)
    (fun y hy hyp => (c.C.avoid y hy hyp (lt_of_lt_of_le hyp hys)).1)
  rw [hdl] at g5
  refine ⟨?_, ?_⟩
  · exact div_pos (WallEdges.L5_pos F W.H.hhp W.H.hwall) (WallEdges.F5_pos F W.H.hhp)
  · show D5 x ≤ enD0 x
    rw [hd0, le_div_iff₀ (mul_pos hp0 hP)]; nlinarith [g5]

theorem Tv_frame_101k (c : WCtx x F s t) (L : ℝ) :
    A89.Tv x L = -(1 - (sdOf x).p * L) • (x 0 - x 1) + (1 + (sdOf x).m * L) • (x 2 - x 1) +
      ((sdOf x).h * L) • (x 6 - x 1) := by
  unfold A89.Tv
  rw [WallEdges.Wv_rep F]
  simp only [sdOf, pp]
  module

theorem Tn3_101k (c : WCtx x F s t) (L : ℝ) (hL : L * enU x < 1) : ⟪F.N 3, A89.Tv x L⟫ < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have h1 := en_ua W
  have ha := en_a3 F
  unfold A89.Tv
  rw [inner_sub_right, real_inner_smul_right, ← h1]
  nlinarith

theorem Tn4_101k (c : WCtx x F s t) (L : ℝ) (hL : 0 < L) : ⟪F.N 4, A89.Tv x L⟫ < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have h1 := WallEdges.nW4_le F W.H.h4
  have h2 : 0 < ⟪F.N 4, x 0 - x 2⟫ := by
    rw [F.inner_sub 4 0 2, F.zero 4 0 (by decide)]; linarith [F.neg 4 2 (by decide)]
  unfold A89.Tv
  rw [inner_sub_right, real_inner_smul_right]
  nlinarith [mul_nonneg hL.le (neg_nonneg.2 h1)]

theorem Tn8_101k (c : WCtx x F s t) (L : ℝ)
    (hL : oblX0 x 3 * L * (1 - WallEdges.lam x) = (1 - WallEdges.lam x) - WallEdges.hh x) :
    oblX0 x 3 * ⟪F.N 8, A89.Tv x L⟫ =
      (oblX0 x 3 + WallEdges.mm x + WallEdges.hh x) * ⟪F.N 8, x 2 - x 1⟫ := by
  have hW : ⟪F.N 8, WallEdges.Wv x⟫ = (1 - WallEdges.lam x) * ⟪F.N 8, x 6 - x 2⟫ := by
    rw [WallEdges.nW_eq F 8, F.inner_sub 8 3 2, F.inner_sub 8 6 2, F.zero 8 3 (by decide),
      F.zero 8 6 (by decide)]; ring
  have e1 : ⟪F.N 8, WallEdges.Wv x⟫ = oblX0 x 3 * ⟪F.N 8, x 0 - x 1⟫ + WallEdges.mm x * ⟪F.N 8, x 2 - x 1⟫ +
      WallEdges.hh x * ⟪F.N 8, x 6 - x 1⟫ := by
    rw [WallEdges.Wv_rep F]; simp only [inner_add_right, real_inner_smul_right]
  have e62 : ⟪F.N 8, x 6 - x 2⟫ = ⟪F.N 8, x 6 - x 1⟫ - ⟪F.N 8, x 2 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have e02 : ⟪F.N 8, x 0 - x 2⟫ = ⟪F.N 8, x 0 - x 1⟫ - ⟪F.N 8, x 2 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [e62] at hW
  unfold A89.Tv
  rw [inner_sub_right, real_inner_smul_right, e02]
  linear_combination (oblX0 x 3 * L - 1) * hW + (⟪F.N 8, x 6 - x 1⟫ - ⟪F.N 8, x 2 - x 1⟫) * hL + e1

theorem Tz2_101k (c : WCtx x F s t) (L : ℝ) : ⟪x 2 - x 6, A89.Tv x L⟫ = DD x * (sdOf x).θ := by
  have hD := (DD_pos F).ne'
  have hT : A89.Tv x L = L • WallEdges.Wv x + (-1:ℝ) • (x 0 - x 2) + (0:ℝ) • (x 6 - x 2) := by
    unfold A89.Tv; module
  have hv : x 2 - x 6 = (0:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (-1:ℝ) • (x 6 - x 2) := by module
  have hc : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  rw [hv, hT, gI F, dlt_zero_c c, hc]
  simp only [sdOf]; ring

theorem Tz5_101k (c : WCtx x F s t) (L : ℝ) :
    ⟪x 5 - x 6, A89.Tv x L⟫ = DD x * (WallEdges.F5 x * (L * (sdOf x).Q + (sdOf x).u * (sdOf x).θ -
      (sdOf x).D5 * (sdOf x).R0)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hD := (DD_pos F).ne'
  have hF5 := (WallEdges.F5_pos F W.H.hhp).ne'
  have hT : A89.Tv x L = L • WallEdges.Wv x + (-1:ℝ) • (x 0 - x 2) + (0:ℝ) • (x 6 - x 2) := by
    unfold A89.Tv; module
  have hv : x 5 - x 6 = WallEdges.F5 x • WallEdges.Wv x + WallEdges.L5 x • (x 0 - x 2) + (-1:ℝ) • (x 6 - x 2) := by
    have := vec5_c c
    rw [show x 5 - x 6 = (x 5 - x 2) - (x 6 - x 2) by abel, this]; module
  have hc : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  have hH : PP x + th x * WallEdges.chi x = (sdOf x).H * DD x := by
    rw [← en_AA F]; simp only [sdOf]; field_simp
  have hFu : WallEdges.F5 x * (sdOf x).u + WallEdges.L5 x = 1 := by
    simp only [sdOf, enU]; field_simp; ring
  have hLD : WallEdges.L5 x = WallEdges.F5 x * (sdOf x).D5 := by
    simp only [sdOf, A54.D5]; field_simp
  have hR0 : (sdOf x).R0 = (sdOf x).H - (sdOf x).θ := rfl
  have hθ : th x = (sdOf x).θ := rfl
  rw [hθ] at hc
  rw [hv, hT, gI F, dlt_zero_c c]
  rw [hH, hQ, hc, hR0]
  linear_combination ((-(sdOf x).H + (sdOf x).θ) * DD x) * hLD + (-(sdOf x).θ * DD x) * hFu

theorem Tdet53_101k (c : WCtx x F s t) (L : ℝ) :
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) (A89.Tv x L) =
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) *
        ((oblX0 x 3 - oblX0 x 5) * (WallEdges.hh x * L) +
          (oblX6 x 3 - oblX6 x 5) * (1 - oblX0 x 3 * L)) := by
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have E53 : x 3 - x 5 = (oblX0 x 3 - oblX0 x 5) • (x 0 - x 1) + (oblX2 x 3 - oblX2 x 5) • (x 2 - x 1) +
      (oblX6 x 3 - oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, coord_eq F 3, coord_eq F 5]; module
  rw [det3_cc E53 hB (Tv_frame_101k c L)]
  simp only [sdOf, pp]; ring

theorem Tdet36_101k (c : WCtx x F s t) (L : ℝ) :
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) (A89.Tv x L) =
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) *
        ((-oblX0 x 3) * (WallEdges.hh x * L) + (1 - oblX6 x 3) * (1 - oblX0 x 3 * L)) := by
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have E36 : x 6 - x 3 = (-oblX0 x 3) • (x 0 - x 1) + (-oblX2 x 3) • (x 2 - x 1) +
      (1 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, coord_eq F 3]; module
  rw [det3_cc E36 hB (Tv_frame_101k c L)]
  simp only [sdOf, pp]; ring

theorem Tdet36A_101k (c : WCtx x F s t) :
    0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) (-(x 0 - x 1)) ↔
      0 < (1 - oblX6 x 3) := by
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hnA : -(x 0 - x 1) = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have E36 : x 6 - x 3 = (-oblX0 x 3) • (x 0 - x 1) + (-oblX2 x 3) • (x 2 - x 1) +
      (1 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, coord_eq F 3]; module
  have hdd2 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  have key : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) (-(x 0 - x 1)) =
      (1 - oblX6 x 3) * (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) := by
    rw [det3_cc E36 hB hnA]; ring
  rw [key]
  exact ⟨fun h => (mul_pos_iff_of_pos_right hdd2).1 h, fun h => mul_pos h hdd2⟩


theorem L0facts_101k (c : WCtx x F s t) (hs : 1 ≤ s) :
    L0S101f x * (sdOf x).u < 1 ∧ (sdOf x).p * L0S101f x < 1 := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have k2 := sc10_k2_101k c
  have hh := h_lt_etaS_101f c hs
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have hp := a.hp
  have hpη : 0 < (sdOf x).p * (1 - (sdOf x).lam) := mul_pos hp hη
  have hu := hηu_c a b
  unfold L0S101f
  constructor
  · rw [div_mul_eq_mul_div, div_lt_one hpη]
    nlinarith [mul_pos a.hh (sub_pos.2 hu), mul_nonneg hη.le (sub_nonneg.2 k2)]
  · rw [mul_div_assoc', div_lt_one hpη]
    nlinarith [mul_pos hp a.hh]

theorem gap5_101k (c : WCtx x F s t) (hs : 1 ≤ s) (hd5d : (sdOf x).D5 ≤ (sdOf x).d0) :
    0 < L0S101f x * (sdOf x).Q + (sdOf x).u * (sdOf x).θ - (sdOf x).D5 * (sdOf x).R0 := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have k2 := sc10_k2_101k c
  have hh := h_lt_etaS_101f c hs
  have q1 : (sdOf x).Q ≤ (sdOf x).u * (sdOf x).lam * (sdOf x).θ := (sc_q2_c c).1
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have hp := a.hp
  have hθ := a.hθ0
  have hσ : 0 < 1 - (sdOf x).θ := by linarith [a.hθ1]
  have hl : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
  have hu1 := b.hu1
  have hpl : (sdOf x).lam ≤ (sdOf x).p := by linarith
  have hu : 0 < (sdOf x).u := by linarith
  have hpη : 0 < (sdOf x).p * (1 - (sdOf x).lam) := mul_pos hp hη
  have hL : L0S101f x * ((sdOf x).p * (1 - (sdOf x).lam)) = (1 - (sdOf x).lam) - (sdOf x).h := by
    unfold L0S101f; field_simp
  have e2 : (sdOf x).Q = (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (sdOf x).θ * (1 - (sdOf x).θ)) := by
    rw [a.eQ, a.eP]
  have key : (sdOf x).p * (1 - (sdOf x).lam) * (L0S101f x * (sdOf x).Q + (sdOf x).u * (sdOf x).θ -
      (sdOf x).d0 * (sdOf x).R0) = (sdOf x).p * (1 - (sdOf x).lam) * (sdOf x).u * (sdOf x).θ +
      (sdOf x).p * (1 - (sdOf x).lam) * (sdOf x).d0 * ((sdOf x).θ * (1 - (sdOf x).θ)) - (sdOf x).h * (sdOf x).Q := by
    linear_combination (sdOf x).Q * hL + (1 - (sdOf x).lam) * e2
  have hQh : (sdOf x).h * (sdOf x).Q ≤ (sdOf x).h * ((sdOf x).u * (sdOf x).lam * (sdOf x).θ) :=
    mul_le_mul_of_nonneg_left q1 a.hh.le
  have hulθ : 0 < (sdOf x).u * (sdOf x).lam * (sdOf x).θ := by positivity
  have s1 : (sdOf x).h * ((sdOf x).u * (sdOf x).lam * (sdOf x).θ) <
      (1 - (sdOf x).lam) * ((sdOf x).u * (sdOf x).lam * (sdOf x).θ) := mul_lt_mul_of_pos_right hh hulθ
  have s2 : (1 - (sdOf x).lam) * ((sdOf x).u * (sdOf x).lam * (sdOf x).θ) ≤
      (1 - (sdOf x).lam) * ((sdOf x).u * (sdOf x).p * (sdOf x).θ) := by
    apply mul_le_mul_of_nonneg_left _ hη.le
    have := mul_le_mul_of_nonneg_left hpl (mul_pos hu hθ).le
    nlinarith
  have hd0 := a.hd0
  have t3 : 0 ≤ (sdOf x).p * (1 - (sdOf x).lam) * (sdOf x).d0 * ((sdOf x).θ * (1 - (sdOf x).θ)) := by positivity
  have hsum : 0 < (sdOf x).p * (1 - (sdOf x).lam) * (L0S101f x * (sdOf x).Q + (sdOf x).u * (sdOf x).θ -
      (sdOf x).d0 * (sdOf x).R0) := by
    rw [key]; nlinarith
  have h1 := pos_of_mul_pos_right hsum hpη.le
  have h2 : (sdOf x).D5 * (sdOf x).R0 ≤ (sdOf x).d0 * (sdOf x).R0 := mul_le_mul_of_nonneg_right hd5d a.hR0
  linarith

theorem g53_101k (c : WCtx x F s t) (hs : 1 ≤ s) (hD5 : 0 < (sdOf x).D5) :
    0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) (A89.Tv x (L0S101f x)) := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have W := A54.wd_of A54.psiPos c.N
  have hL0 := L0S_pos_101f c hs
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have hp := a.hp
  have hh := a.hh
  have hm := a.hm
  have hLe : oblX0 x 3 * L0S101f x * (1 - WallEdges.lam x) = (1 - WallEdges.lam x) - WallEdges.hh x := by
    have : (sdOf x).p * L0S101f x * (1 - (sdOf x).lam) = (1 - (sdOf x).lam) - (sdOf x).h := by
      unfold L0S101f; field_simp
    exact this
  have hdd2 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  rw [Tdet53_101k c]
  apply mul_pos hdd2
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hX05 : oblX0 x 5 = WallEdges.L5 x + oblX0 x 3 * WallEdges.F5 x := by unfold WallEdges.L5; ring
  have hX65 : oblX6 x 5 = WallEdges.F5 x * WallEdges.hh x := by
    have hh0 : WallEdges.hh x ≠ 0 := hh.ne'
    unfold WallEdges.F5; field_simp
  have hX63 : oblX6 x 3 = WallEdges.hh x + WallEdges.lam x := by unfold WallEdges.hh; ring
  have hFu : WallEdges.F5 x * enU x + WallEdges.L5 x = 1 := by
    simp only [enU]; field_simp; ring
  have hLD : WallEdges.L5 x = WallEdges.F5 x * A54.D5 x := by
    simp only [A54.D5]; field_simp
  have key := A89.S53_alg (oblX0 x 3) (WallEdges.hh x) (WallEdges.lam x) (WallEdges.L5 x) (WallEdges.F5 x)
    (A54.D5 x) (enU x) (L0S101f x) hLe hFu hLD
  rw [hX05, hX65, hX63]
  have hk2 := sc10_k2_101k c
  have hηu := hηu_c a b
  have hD5' : 0 < A54.D5 x := hD5
  have hrhs : 0 < WallEdges.hh x * WallEdges.F5 x * ((oblX0 x 3 + WallEdges.hh x - (1 - WallEdges.lam x)) *
      A54.D5 x + oblX0 x 3 * (enU x - (1 - WallEdges.lam x))) := by
    have h1 : 0 < oblX0 x 3 + WallEdges.hh x - (1 - WallEdges.lam x) := by
      have := h_lt_etaS_101f c hs
      have hu1 := b.hu1
      simp only [sdOf, pp] at hk2 hηu this hu1 ⊢; linarith
    have h2 : 0 < enU x - (1 - WallEdges.lam x) := by simp only [sdOf] at hηu ⊢; linarith
    have hh' : 0 < WallEdges.hh x := hh
    have hp' : 0 < oblX0 x 3 := hp
    positivity
  have hη' : 0 < 1 - WallEdges.lam x := hη
  have hp' : 0 < oblX0 x 3 := hp
  have : 0 < (1 - WallEdges.lam x) * oblX0 x 3 * ((oblX0 x 3 - (WallEdges.L5 x + oblX0 x 3 * WallEdges.F5 x)) *
      (WallEdges.hh x * L0S101f x) + ((WallEdges.hh x + WallEdges.lam x) - WallEdges.F5 x * WallEdges.hh x) *
      (1 - oblX0 x 3 * L0S101f x)) := by rw [key]; exact hrhs
  exact pos_of_mul_pos_right this (mul_pos hη' hp').le

/-- S5 (A92 2b, `z6 > 0` at `T(L0)`): port of `A91.wall_s_ge'`'s split at the pencil endpoint. -/
theorem split_z6posS101f (c : WCtx x F s t) (hs : 1 ≤ s) (hz : 0 < z6endS101f x) : Gen.SplitAny F := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have ht := t_lt_of_s_ge c hs
  obtain ⟨hD5, hD5d⟩ := D5_le_101k c ht
  have hhη := h_lt_etaS_101f c hs
  have hL0 := L0S_pos_101f c hs
  obtain ⟨hLu, hpL⟩ := L0facts_101k c hs
  have hD := DD_pos F
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have hp0 := a.hp
  have hLe : oblX0 x 3 * L0S101f x * (1 - WallEdges.lam x) = (1 - WallEdges.lam x) - WallEdges.hh x := by
    have : (sdOf x).p * L0S101f x * (1 - (sdOf x).lam) = (1 - (sdOf x).lam) - (sdOf x).h := by
      unfold L0S101f; field_simp
    exact this
  have hxs : 0 < 1 - (sdOf x).p * L0S101f x := by linarith
  have hy : 0 < 1 + (sdOf x).m * L0S101f x := by have := a.hm; positivity
  have hf : 0 < (sdOf x).h * L0S101f x := by have := a.hh; positivity
  have n2 := Tn2_101i c (L0S101f x)
  have n3 := Tn3_101k c (L0S101f x) hLu
  have n4 := Tn4_101k c (L0S101f x) hL0
  have n6 := Tn6_101i c (L0S101f x) hL0.le
  have n8 : ⟪F.N 8, A89.Tv x (L0S101f x)⟫ < 0 := by
    have h := Tn8_101k c _ hLe
    have hb := (A59.j8_neg_iff F).1 (J8neg_101i c hs)
    have hZ : 0 < oblX0 x 3 + WallEdges.mm x + WallEdges.hh x := by
      have := a.hp; have := a.hm; have := a.hh
      simp only [sdOf, pp] at *; linarith
    have hp' : 0 < oblX0 x 3 := a.hp
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hp'.le hn, mul_neg_of_pos_of_neg hZ hb]
  have g53 := g53_101k c hs hD5
  have g36 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) (A89.Tv x (L0S101f x)) = 0 := by
    rw [Tdet36_101k c, show (-oblX0 x 3) * (WallEdges.hh x * L0S101f x) +
        (1 - oblX6 x 3) * (1 - oblX0 x 3 * L0S101f x) = 0 from ?_]
    · ring
    · have hs' : oblX6 x 3 = WallEdges.hh x + WallEdges.lam x := by unfold WallEdges.hh; ring
      have hη' : (1 - WallEdges.lam x) ≠ 0 := hη.ne'
      apply mul_left_cancel₀ hη'
      rw [hs']
      linear_combination (-(1 - WallEdges.lam x)) * hLe
  have z2 : 0 < ⟪x 2 - x 6, A89.Tv x (L0S101f x)⟫ := by
    rw [Tz2_101k c]; exact mul_pos hD a.hθ0
  have z5 : 0 < ⟪x 5 - x 6, A89.Tv x (L0S101f x)⟫ := by
    rw [Tz5_101k c]
    exact mul_pos hD (mul_pos (WallEdges.F5_pos F (A54.wd_of A54.psiPos c.N).H.hhp) (gap5_101k c hs hD5d))
  have z3 : 0 < ⟪x 3 - x 6, A89.Tv x (L0S101f x)⟫ := by
    rw [Tz3_101i c]
    have hQ := Qpos_101f c
    exact mul_pos hD (by nlinarith [mul_pos hη a.hθ0, mul_pos hL0 hQ])
  have z1 : 0 < ⟪x 6 - x 1, A89.Tv x (L0S101f x)⟫ := by
    have h := Tz6_101i c (L0S101f x)
    have hZ : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
    have h2 : 0 < DD x * (L0S101f x * (sdOf x).Q + (sdOf x).p * (sdOf x).R0 - (sdOf x).m * (sdOf x).θ) :=
      mul_pos hD hz
    rw [← h] at h2
    exact pos_of_mul_pos_right h2 hZ.le
  refine A86.shiftSplitLex12536 F c.N.1 hxs hy hf (Tv_frame_101k c (L0S101f x)) ?_ n3 n4 n6
    (Or.inl (neg_pos.2 n8)) g53 (Or.inr ⟨g36, Or.inl ?_⟩) z2 z5 z3 z1
  · refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [n2]; simp
    · rw [inner_neg_right, F.inner_sub, F.zero 2 0 (by decide)]
      linarith [F.neg 2 1 (by decide)]
  · refine (Tdet36A_101k c).2 ?_
    have hs' : oblX6 x 3 = WallEdges.hh x + WallEdges.lam x := by unfold WallEdges.hh; ring
    rw [hs']
    have := hhη
    simp only [sdOf] at this
    linarith


open Minimality.A90 (Tw Tw_eq nTw L0')

/-! ## a101g: `t >= 1` helpers (A90 ports to `WCtx`) -/

theorem sc10_k1_g (c : WCtx x F s t) : (sdOf x).R ≤ (sdOf x).p + (sdOf x).m := by
  have W := A54.wd_of A54.psiPos c.N
  obtain ⟨hμ0, -, hcap⟩ := A57.en_capR c.N
  have b := reg2_of_c c
  have a := scA_of_c c
  have hv : 0 < enV4 x := b.hv
  have hR : 0 < enRR x := by
    have : 0 ≤ enKa x := a.hκ0
    unfold enRR; linarith
  have hh := W.H.hhp
  show enRR x ≤ pp x + WallEdges.mm x
  nlinarith [mul_nonneg hR.le hμ0, mul_nonneg hh.le hμ0]

theorem m_lt_lam_g {S : SD} (a : ScA S) (b : A92.Reg2 S) (hQ : S.Q ≤ S.lam * (S.θ - S.lam))
    (hQmu : S.θ * (S.m * S.u) ≤ S.Q) : S.m < S.lam := by
  have hl : 0 < S.lam := by linarith [a.hmL, a.hm]
  by_contra hge; push Not at hge
  nlinarith [mul_nonneg a.hθ0.le (sub_nonneg.2 hge), mul_nonneg (mul_nonneg a.hθ0.le a.hm.le) (sub_nonneg.2 b.hu1)]

theorem Q_mu_g {S : SD} (a : ScA S) (k3 : S.m * S.u ≤ S.p * S.d0 * (S.R0 + (1 - S.θ))) :
    S.θ * (S.m * S.u) ≤ S.Q := by
  have hp := a.hp; have hd0 := a.hd0; have hθ := a.hθ0; have hR0 := a.hR0
  rw [a.eQ, a.eP]
  nlinarith [mul_le_mul_of_nonneg_left k3 hθ.le,
    mul_nonneg (mul_pos hp hd0).le (mul_nonneg hR0 (sub_nonneg.2 a.hθ1.le))]

theorem L0'_lt_g {S : SD} (a : ScA S) (b : A92.Reg2 S) (hk1 : S.R ≤ S.p + S.m)
    (hl : S.lam - S.m < S.p) : L0' S < 1 / S.v := by
  have hv : 0 < S.v := b.hv
  have hd : 0 < S.lam - S.κ := by have := a.hκm; have := a.hmL; linarith
  have hden : 0 < S.p * (S.lam - S.κ) := mul_pos a.hp hd
  unfold L0'
  rw [div_lt_div_iff₀ hden hv]
  have e1 := hk1; have e2 := a.eR
  have h1 : (S.v - S.p) * (S.lam - S.m) ≤ (S.m - S.κ) * (S.lam - S.m) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith [a.hmL])
  have h2 : 0 < (S.m - S.κ) * (S.p - (S.lam - S.m)) := mul_pos (by linarith [a.hκm]) (by linarith)
  nlinarith


/-- `λ - m < p` from `A11.pq_pr_gt` -/
theorem lam_sub_m_lt_p_g (c : WCtx x F s t) : (sdOf x).lam - (sdOf x).m < (sdOf x).p := by
  have h := (A11.pq_pr_gt c.N.1 c.N.2.1 c.N.2.2.1).1
  have e1 : (sdOf x).lam - (sdOf x).m = 1 - oblX2 x 3 := by
    show WallEdges.lam x - WallEdges.mm x = _
    unfold WallEdges.mm; ring
  have hob := T24.TailCerts.frameY_eq_obl (T24.TailCerts.frameE_det_ne_of_fac F) 3
  have e2 : (sdOf x).p = Yf x 3 0 := by simp [sdOf, pp, Yf, hob]
  have e3 : oblX2 x 3 = Yf x 3 1 := by simp [Yf, hob]
  rw [e1, e2, e3]; linarith

theorem Tw_frame_g (c : WCtx x F s t) (L : ℝ) :
    Tw x L = -(1 - (sdOf x).p * L) • (x 0 - x 1) + (((sdOf x).m - (sdOf x).κ) * L) • (x 2 - x 1) +
      (1 + ((sdOf x).h + (sdOf x).κ) * L) • (x 6 - x 1) := by
  unfold Tw
  rw [WallEdges.Wv_rep F]
  simp only [sdOf, pp]
  module

theorem n2Tw_g (c : WCtx x F s t) {L : ℝ} (hL : 0 ≤ L) : ⟪F.N 2, Tw x L⟫ < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have a := scA_of_c c
  have hk : (0:ℝ) ≤ (sdOf x).κ := a.hκ0
  have e : ⟪F.N 2, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub 2 6 2, F.zero 2 2 (by decide)]; linarith [F.neg 2 6 (by decide)]
  have h1 : (0:ℝ) < 1 + L * (sdOf x).κ := by nlinarith [mul_nonneg hL hk]
  rw [nTw, WallEdges.nW2 F W.H.h2, WallEdges.n2_a2 F]
  nlinarith [mul_neg_of_pos_of_neg h1 e]

theorem n8Tw_g (c : WCtx x F s t) {L : ℝ} (hL : 0 ≤ L) : 0 < ⟪F.N 8, Tw x L⟫ := by
  have a := scA_of_c c
  have hk : (0:ℝ) ≤ (sdOf x).κ := a.hκ0
  have hl1 : WallEdges.lam x < 1 := a.hl1
  have hE : 0 < ⟪F.N 8, x 6 - x 2⟫ := by
    rw [F.inner_sub 8 6 2, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)]
  have hW : ⟪F.N 8, WallEdges.Wv x⟫ = (1 - WallEdges.lam x) * ⟪F.N 8, x 6 - x 2⟫ := by
    rw [WallEdges.nW_eq F 8, F.inner_sub 8 3 2, F.inner_sub 8 6 2, F.zero 8 3 (by decide),
      F.zero 8 6 (by decide)]; ring
  have h0 : 0 < ⟪F.N 8, x 6 - x 0⟫ := by
    rw [F.inner_sub 8 6 0, F.zero 8 6 (by decide)]; linarith [F.neg 8 0 (by decide)]
  have e62 : ⟪F.N 8, x 0 - x 2⟫ = ⟪F.N 8, x 6 - x 2⟫ - ⟪F.N 8, x 6 - x 0⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [nTw, hW, e62]
  nlinarith [mul_nonneg hL (mul_nonneg (sub_pos.2 hl1).le hE.le), mul_nonneg (mul_nonneg hL hk) hE.le]

theorem n4Tw_g (c : WCtx x F s t) (L : ℝ) : ⟪F.N 4, Tw x L⟫ = 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have h := congrArg (fun v => ⟪F.N 4, v⟫) (WallEdges.id4 F W.H.hO W.H.hR)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [F.inner_sub 4 4 6, F.inner_sub 4 0 6, F.zero 4 4 (by decide), F.zero 4 6 (by decide),
    F.zero 4 0 (by decide)] at h
  have hI : ⟪F.N 4, x 0 - x 2⟫ = ⟪F.N 4, x 6 - x 2⟫ := by
    rw [F.inner_sub 4 0 2, F.inner_sub 4 6 2, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
  have hk : (sdOf x).κ * WallEdges.F4 x = WallEdges.K4 x := by
    show enKa x * WallEdges.F4 x = _; unfold enKa; field_simp
  rw [nTw, hI]
  have : WallEdges.F4 x * (L * ⟪F.N 4, WallEdges.Wv x⟫ + L * (sdOf x).κ * ⟪F.N 4, x 6 - x 2⟫) = 0 := by
    rw [← hk] at h
    linear_combination L * (-h)
  have h2 := (mul_eq_zero.1 this).resolve_left hF4.ne'
  linarith

theorem M6_nonpos_g (c : WCtx x F s t) (h1t : 1 ≤ t) : ⟪F.N 6, x 4 - x 0⟫ ≤ 0 := by
  have hCR := c.N.1
  have hs0 : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have e := congrArg (fun w => ⟪F.N 6, w⟫) hx3
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub 6 3 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at e
  have hn := F.neg 6 0 (by decide)
  by_contra hc; push Not at hc
  nlinarith [mul_pos hs0 hc, mul_nonneg (sub_nonneg.2 h1t) (neg_nonneg.2 hn.le)]

theorem n6Tw_g (c : WCtx x F s t) (h1t : 1 ≤ t) {L : ℝ} (hL : L * (sdOf x).v < 1) :
    ⟪F.N 6, Tw x L⟫ < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have a := scA_of_c c
  have b := reg2_of_c c
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hε : ⟪F.N 6, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub 6 6 2, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
  have hW6 : ⟪F.N 6, WallEdges.Wv x⟫ = -WallEdges.lam x * ⟪F.N 6, x 6 - x 2⟫ := by
    rw [WallEdges.nW_eq F 6, F.inner_sub 6 3 2, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]; ring
  have hM := M6_nonpos_g c h1t
  have hvM := congrArg (fun w => ⟪F.N 6, w⟫) (vecM_c c)
  simp only [inner_add_right, real_inner_smul_right] at hvM
  have h3 : WallEdges.F4 x * (sdOf x).v = 1 - WallEdges.L4 x := by
    show _ * enV4 x = _; unfold enV4; field_simp
  have h1 : WallEdges.F4 x * (sdOf x).R = WallEdges.K4 x - WallEdges.L4 x + 1 := by
    show _ * enRR x = _; unfold enRR enV4 enKa; field_simp; ring
  have hMq : WallEdges.F4 x * (⟪F.N 6, WallEdges.Wv x⟫ - (sdOf x).v * ⟪F.N 6, x 0 - x 2⟫ +
      (sdOf x).R * ⟪F.N 6, x 6 - x 2⟫) ≤ 0 := by
    have : WallEdges.F4 x * (⟪F.N 6, WallEdges.Wv x⟫ - (sdOf x).v * ⟪F.N 6, x 0 - x 2⟫ +
        (sdOf x).R * ⟪F.N 6, x 6 - x 2⟫) = ⟪F.N 6, x 4 - x 0⟫ := by
      rw [hvM]
      linear_combination (-⟪F.N 6, x 0 - x 2⟫) * h3 + ⟪F.N 6, x 6 - x 2⟫ * h1
    rw [this]; exact hM
  have hMq' : ⟪F.N 6, WallEdges.Wv x⟫ - (sdOf x).v * ⟪F.N 6, x 0 - x 2⟫ +
      (sdOf x).R * ⟪F.N 6, x 6 - x 2⟫ ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_pos hF4 hc]
  have hv : 0 < (sdOf x).v := b.hv
  have hμ : (sdOf x).κ < (sdOf x).lam := lt_of_lt_of_le a.hκm a.hmL
  rw [nTw]
  exact A90.n6_alg _ _ _ _ _ _ _ _ hε hW6 hMq' a.eR hv hL hμ

theorem hcDD_g (c : WCtx x F s t) : WallEdges.chi x = th x * DD x := by
  have hD := (DD_pos F).ne'
  unfold th; field_simp

theorem d6Tw_g (c : WCtx x F s t) (L : ℝ) :
    ⟪x 6 - x 2, Tw x L⟫ = DD x * (1 + L * (sdOf x).κ - (sdOf x).θ) := by
  have hv : x 6 - x 2 = (0:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (1:ℝ) • (x 6 - x 2) := by module
  rw [hv, Tw_eq, gI F, dlt_zero_c c, hcDD_g c]
  simp only [sdOf]; ring

theorem d3Tw_g (c : WCtx x F s t) (L : ℝ) :
    ⟪x 3 - x 2, Tw x L⟫ = DD x * (L * (sdOf x).Q + (sdOf x).lam * (1 + L * (sdOf x).κ - (sdOf x).θ)) := by
  have hv : x 3 - x 2 = (1:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (WallEdges.lam x) • (x 6 - x 2) := by
    unfold WallEdges.Wv; module
  have hD := (DD_pos F).ne'
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  rw [hv, Tw_eq, gI F, dlt_zero_c c, hcDD_g c, hQ]
  simp only [sdOf]; ring

theorem d4Tw_g (c : WCtx x F s t) (L : ℝ) :
    ⟪x 4 - x 2, Tw x L⟫ = DD x * WallEdges.F4 x * ((sdOf x).R * (1 - (sdOf x).θ) - (sdOf x).D4 * (sdOf x).R0 +
      L * ((sdOf x).Q + (sdOf x).κ * ((sdOf x).R + (sdOf x).D4 * (sdOf x).θ))) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hD := (DD_pos F).ne'
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  have hH : PP x + th x * WallEdges.chi x = (sdOf x).H * DD x := by
    rw [← en_AA F]; simp only [sdOf]; field_simp
  have hFv : WallEdges.F4 x * ((sdOf x).v + (sdOf x).D4) = 1 := by
    have hp := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
    have hvD : (sdOf x).v + (sdOf x).D4 ≠ 0 := by
      rw [F4_eq_c c] at hp; exact (one_div_pos.1 hp).ne'
    rw [F4_eq_c c]; field_simp
  have hL4 : WallEdges.L4 x = (sdOf x).D4 * WallEdges.F4 x := by
    show _ = A54.D4 x * _; unfold A54.D4; field_simp
  have hK4 : WallEdges.K4 x = (sdOf x).κ * WallEdges.F4 x := by
    show _ = enKa x * _; unfold enKa; field_simp
  have hRv : (sdOf x).R = (sdOf x).v + (sdOf x).κ := rfl
  have hR0 : (sdOf x).R0 = (sdOf x).H - (sdOf x).θ := rfl
  rw [vec4_c c, Tw_eq, gI F, dlt_zero_c c, hH, hQ, hcDD_g c, hL4, hK4, hRv, hR0]
  have hθ : th x = (sdOf x).θ := rfl
  rw [hθ]
  linear_combination (-(1 - (sdOf x).θ + L * (sdOf x).κ) * DD x) * hFv

theorem lm_pos_g (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    0 < (sdOf x).lam - (sdOf x).m :=
  sub_pos.2 (m_lt_lam_g (scA_of_c c) (reg2_of_c c) hQ (Q_mu_g (scA_of_c c) (sc10_k3_c c)))

theorem L0_pos_g (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    0 < L0' (sdOf x) := by
  have a := scA_of_c c
  have hμ : (sdOf x).κ < (sdOf x).lam := lt_of_lt_of_le a.hκm a.hmL
  exact div_pos (lm_pos_g c hQ) (mul_pos a.hp (sub_pos.2 hμ))


theorem L0'_lt_of_g (c : WCtx x F s t) : L0' (sdOf x) < 1 / (sdOf x).v :=
  L0'_lt_g (scA_of_c c) (reg2_of_c c) (sc10_k1_g c) (lam_sub_m_lt_p_g c)

theorem n3Tw_g (c : WCtx x F s t) {L : ℝ} (hL : L * (sdOf x).v < 1) : ⟪F.N 3, Tw x L⟫ < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have a := scA_of_c c
  have b := reg2_of_c c
  have ha := en_a3 F
  have hua := en_ua W
  have hRa := en_Ra W
  have hR : (sdOf x).R = (sdOf x).v + (sdOf x).κ := a.eR
  have hRpos : 0 < (sdOf x).R := by
    rw [hR]; linarith [b.hv, a.hκ0]
  have hu : 0 < (sdOf x).u := by linarith [b.hu1]
  have key := A90.n3Tw_alg ⟪F.N 3, x 0 - x 2⟫ ⟪F.N 3, x 6 - x 2⟫ ⟪F.N 3, WallEdges.Wv x⟫ (sdOf x).u (sdOf x).v
    (sdOf x).κ L (sdOf x).R hR hua hRa
  rw [nTw]
  by_contra hn; push Not at hn
  have h1 := mul_nonneg hRpos.le hn
  have h2 : 0 < ⟪F.N 3, x 0 - x 2⟫ * ((sdOf x).u + (sdOf x).κ) * (1 - L * (sdOf x).v) :=
    mul_pos (mul_pos ha (by have := a.hκ0; linarith)) (by linarith)
  nlinarith
theorem Lv_lt_g (c : WCtx x F s t) : L0' (sdOf x) * (sdOf x).v < 1 := by
  have b := reg2_of_c c
  have hv : 0 < (sdOf x).v := b.hv
  exact (lt_div_iff₀ hv).1 (L0'_lt_of_g c)


/-- strict signs at `Tw L0`: n2 < 0, n3,n4,n6 < 0 (n4 = 0), n8 > 0 and depth gaps (15) `z6>z2`, `z3>z2`, `z4>z2`
(uses `eq11` for the last). -/
theorem endpoint_signs_g (c : WCtx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hG : 0 < G4 (sdOf x)) :
    ⟪F.N 3, Tw x (L0' (sdOf x))⟫ < 0 ∧ ⟪F.N 4, Tw x (L0' (sdOf x))⟫ = 0 ∧ ⟪F.N 6, Tw x (L0' (sdOf x))⟫ < 0 ∧
    ⟪x 6 - x 2, Tw x (L0' (sdOf x))⟫ > 0 ∧ ⟪x 3 - x 2, Tw x (L0' (sdOf x))⟫ > 0 ∧
    ⟪x 4 - x 2, Tw x (L0' (sdOf x))⟫ > 0 ∧ ⟪F.N 2, Tw x (L0' (sdOf x))⟫ < 0 ∧ 0 < ⟪F.N 8, Tw x (L0' (sdOf x))⟫ := by
  have W := A54.wd_of A54.psiPos c.N
  have a := scA_of_c c
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hD := DD_pos F
  have hLp := L0_pos_g c hQ
  have hLv := Lv_lt_g c
  have hQn := sc_Q_nn a
  have hl0 : 0 < (sdOf x).lam := lt_of_lt_of_le a.hm a.hmL
  have hσ : 0 < 1 - (sdOf x).θ := by have := a.hθ1; linarith
  have hRpos : 0 < (sdOf x).R := by
    have b := reg2_of_c c
    rw [a.eR]; linarith [b.hv, a.hκ0]
  have hD4 : 0 < (sdOf x).D4 :=
    div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) hF4
  have hk := a.hκ0
  have hg : 0 < 1 + L0' (sdOf x) * (sdOf x).κ - (sdOf x).θ := by nlinarith [mul_nonneg hLp.le hk]
  refine ⟨n3Tw_g c hLv, n4Tw_g c _, n6Tw_g c h1t hLv, ?_, ?_, ?_, n2Tw_g c hLp.le, n8Tw_g c hLp.le⟩
  · rw [d6Tw_g c]; exact mul_pos hD hg
  · rw [d3Tw_g c]
    exact mul_pos hD (by nlinarith [mul_nonneg hLp.le hQn, mul_pos hl0 hg])
  · rw [d4Tw_g c]
    exact mul_pos (mul_pos hD hF4) hG



theorem split_z2pos_g (c : WCtx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hG : 0 < G4 (sdOf x))
    (hz : 0 < ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫) : Gen.SplitAny F := by
  have W := A54.wd_of A54.psiPos c.N
  have a := scA_of_c c
  have b := reg2_of_c c
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  obtain ⟨hn3, hn4, hn6, hd6, hd3, hd4, hn2, hn8⟩ := endpoint_signs_g c h1t hQ hG
  have hLp := L0_pos_g c hQ
  have hlm := lm_pos_g c hQ
  have hμ : (sdOf x).κ < (sdOf x).lam := lt_of_lt_of_le a.hκm a.hmL
  have hLc : (sdOf x).p * L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) = (sdOf x).lam - (sdOf x).m := by
    have : (sdOf x).lam - (sdOf x).κ ≠ 0 := (sub_pos.2 hμ).ne'
    have := a.hp.ne'
    unfold L0'; field_simp
  have hxs : 0 < 1 - (sdOf x).p * L0' (sdOf x) := by
    by_contra h; push Not at h
    have h1 : (sdOf x).lam - (sdOf x).κ ≤ (sdOf x).p * L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) := by
      nlinarith [sub_pos.2 hμ]
    nlinarith [a.hκm]
  have hy : 0 < ((sdOf x).m - (sdOf x).κ) * L0' (sdOf x) := mul_pos (sub_pos.2 a.hκm) hLp
  have hf : 0 < 1 + ((sdOf x).h + (sdOf x).κ) * L0' (sdOf x) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (add_nonneg a.hh.le a.hκ0) hLp.le)
  obtain ⟨y30, y31, -⟩ := Minimality.TailK1aClose.yf_obl F 3
  obtain ⟨y40, y41, -⟩ := Minimality.TailK1aClose.yf_obl F 4
  have hq3 : Yf x 3 1 = 1 - ((sdOf x).lam - (sdOf x).m) := by
    rw [y31]; show oblX2 x 3 = 1 - (WallEdges.lam x - WallEdges.mm x); unfold WallEdges.mm; ring
  have hp3 : Yf x 3 0 = (sdOf x).p := by rw [y30]; rfl
  have hL4 : WallEdges.L4 x = (sdOf x).D4 * WallEdges.F4 x := by
    show _ = A54.D4 x * _; unfold A54.D4; field_simp
  have hK4 : WallEdges.K4 x = (sdOf x).κ * WallEdges.F4 x := by
    show _ = enKa x * _; unfold enKa; field_simp
  have ha4 : Yf x 4 0 = WallEdges.F4 x * ((sdOf x).p + (sdOf x).D4) := by
    rw [y40]
    have : oblX0 x 4 = WallEdges.F4 x * oblX0 x 3 + WallEdges.L4 x := by unfold WallEdges.L4; ring
    rw [this, hL4]; show _ = _ * (oblX0 x 3 + _); ring
  have hb4 : Yf x 4 1 = WallEdges.F4 x * ((sdOf x).m - (sdOf x).κ) := by
    rw [y41]
    have : oblX2 x 4 = WallEdges.F4 x * WallEdges.mm x - WallEdges.K4 x := by unfold WallEdges.K4; ring
    rw [this, hK4]; show _ = _ * (WallEdges.mm x - _); ring
  have hFv : WallEdges.F4 x * ((sdOf x).v + (sdOf x).D4) = 1 := by
    have hp := hF4
    have hvD : (sdOf x).v + (sdOf x).D4 ≠ 0 := by
      rw [F4_eq_c c] at hp; exact (one_div_pos.1 hp).ne'
    rw [F4_eq_c c]; field_simp
  have hvD : 0 < (sdOf x).v + (sdOf x).D4 := by
    have hp := hF4
    rw [F4_eq_c c] at hp; exact one_div_pos.1 hp
  have hD4 : 0 < (sdOf x).D4 := div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) hF4
  have hRl : (sdOf x).lam < (sdOf x).v + (sdOf x).κ := by
    have := R_gt_lam_c a b; have := a.eR; linarith
  have key := A90.r34_alg (sdOf x).p (sdOf x).m (sdOf x).κ (sdOf x).lam (sdOf x).v (sdOf x).D4
    (L0' (sdOf x)) (WallEdges.F4 x) a.hp a.hκm hμ hD4 hFv hLc hRl (lam_sub_m_lt_p_g c) hvD
  refine A90.split12346 F c.N.1 hxs hy hf (Tw_frame_g c _) hn2 hn3 hn4 hn6 hn8 hz hd3 hd4 hd6 ?_ ?_ ?_
  · rw [hp3, hq3]; apply le_of_eq; linear_combination hLc
  · rw [hq3]; linarith
  · rw [ha4, hb4, hp3, hq3]
    nlinarith [hLc, key]



theorem z2Tw_g (c : WCtx x F s t) (L : ℝ) :
    ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 2 - x 1, Tw x L⟫ =
      DD x * (L * ((sdOf x).Q - (sdOf x).κ * ((sdOf x).p * (sdOf x).θ + (sdOf x).h)) +
        (sdOf x).p * (sdOf x).R0 - (sdOf x).h * (1 - (sdOf x).θ)) := by
  have hv : ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) := by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module
  have hD := (DD_pos F).ne'
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  have hH : PP x + th x * WallEdges.chi x = (sdOf x).H * DD x := by
    rw [← en_AA F]; simp only [sdOf]; field_simp
  rw [← real_inner_smul_left, hv, Tw_eq, gI F, dlt_zero_c c, hH, hQ, hcDD_g c]
  have hR0 : (sdOf x).R0 = (sdOf x).H - (sdOf x).θ := rfl
  have hθ : th x = (sdOf x).θ := rfl
  rw [hR0, hθ]; ring

/-- `z2end` is `Z z2 / DD` at `Tw (L0)` -/
theorem z2end_pos_g (c : WCtx x F s t) (hz : 0 < z2end (sdOf x)) :
    0 < ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫ := by
  have a := scA_of_c c
  have h := z2Tw_g c (L0' (sdOf x))
  have hp : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  have e : DD x * (L0' (sdOf x) * ((sdOf x).Q - (sdOf x).κ * ((sdOf x).p * (sdOf x).θ + (sdOf x).h)) +
        (sdOf x).p * (sdOf x).R0 - (sdOf x).h * (1 - (sdOf x).θ)) = DD x * z2end (sdOf x) := by
    unfold z2end L0T L0'; ring
  rw [e] at h
  have : 0 < DD x * z2end (sdOf x) := mul_pos (DD_pos F) hz
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hp.le (neg_nonneg.2 hn)]

/-- `t >= 1` forces `Q <= lam (theta - lam)` (guard, `caseBig_c`) -/
theorem hQ_of_t_ge_g (c : WCtx x F s t) (ht : 1 ≤ t) :
    (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam) := by
  by_contra h; push Not at h
  exact caseBig_c c ht h

theorem facetSigns_g (c : WCtx x F s t) {y : ℝ} (hy0 : 0 < y) (hyη : y ≤ 1 - WallEdges.lam x)
    (hyp : y < oblX0 x 3) :
    ⟪F.N 0, WallEdges.Wv x - y • (x 0 - x 2)⟫ < 0 ∧ ⟪F.N 1, WallEdges.Wv x - y • (x 0 - x 2)⟫ < 0 ∧
    ⟪F.N 2, WallEdges.Wv x - y • (x 0 - x 2)⟫ = 0 ∧ 0 < ⟪F.N 3, WallEdges.Wv x - y • (x 0 - x 2)⟫ ∧
    ⟪F.N 4, WallEdges.Wv x - y • (x 0 - x 2)⟫ < 0 ∧ ⟪F.N 5, WallEdges.Wv x - y • (x 0 - x 2)⟫ < 0 ∧
    0 < ⟪F.N 6, WallEdges.Wv x - y • (x 0 - x 2)⟫ ∧ 0 < ⟪F.N 7, WallEdges.Wv x - y • (x 0 - x 2)⟫ ∧
    0 < ⟪F.N 8, WallEdges.Wv x - y • (x 0 - x 2)⟫ := by
  have a := scA_of_c c
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hK4 : 0 ≤ WallEdges.K4 x := by
    have h := a.hκ0
    change 0 ≤ WallEdges.K4 x / WallEdges.F4 x at h
    by_contra hn; push Not at hn
    have := div_neg_of_neg_of_pos hn hF4; linarith
  have hlam : 0 < WallEdges.lam x := by
    have h1 := a.hm; have h2 := a.hmL
    change 0 < WallEdges.mm x at h1
    change WallEdges.mm x ≤ WallEdges.lam x at h2
    linarith
  have hl1 : WallEdges.lam x < 1 := a.hl1
  have hhh : 0 < WallEdges.hh x := a.hh
  have hhd : WallEdges.hh x = oblX6 x 3 - WallEdges.lam x := rfl
  have iv4 : ∀ k : Fin 9, F.f k (x 4) - F.f k (x 2) =
      WallEdges.F4 x * ⟪F.N k, WallEdges.Wv x⟫ + WallEdges.L4 x * (F.f k (x 0) - F.f k (x 2)) +
        (WallEdges.K4 x - WallEdges.L4 x + 1) * (F.f k (x 6) - F.f k (x 2)) := by
    intro k
    have h := congrArg (fun w => ⟪F.N k, w⟫) (vec4_c c)
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
    exact h
  have iv5 : ∀ k : Fin 9, F.f k (x 5) - F.f k (x 2) =
      WallEdges.F5 x * ⟪F.N k, WallEdges.Wv x⟫ + WallEdges.L5 x * (F.f k (x 0) - F.f k (x 2)) := by
    intro k
    have h := congrArg (fun w => ⟪F.N k, w⟫) (vec5_c c)
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
    linarith
  have hη : 0 ≤ 1 - WallEdges.lam x - y := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 := A90.fCoord F 0
    have z0 := F.zero 0 0 (by decide); have z1 := F.zero 0 1 (by decide); have z2 := F.zero 0 2 (by decide)
    have g6 := F.neg 0 6 (by decide)
    rw [z0, z1, z2] at h3
    rw [A90.fT, z0, z2]
    have e : F.f 0 (x 3) = oblX6 x 3 * F.f 0 (x 6) := by linear_combination h3
    rw [e]
    nlinarith [mul_pos hhh (neg_pos.2 g6)]
  · have h4 := iv4 1
    have z0 := F.zero 1 0 (by decide); have z6 := F.zero 1 6 (by decide); have z4 := F.neg 1 4 (by decide)
    have g2 := F.neg 1 2 (by decide)
    have hW := A90.fW (x := x) F 1
    rw [z0, z6] at h4
    rw [z6] at hW
    have key : WallEdges.F4 x * (⟪F.N 1, WallEdges.Wv x⟫ + y * F.f 1 (x 2)) =
        F.f 1 (x 4) + WallEdges.K4 x * F.f 1 (x 2) + WallEdges.F4 x * y * F.f 1 (x 2) := by
      linear_combination (-1 : ℝ) * h4
    have hneg : WallEdges.F4 x * (⟪F.N 1, WallEdges.Wv x⟫ + y * F.f 1 (x 2)) < 0 := by
      rw [key]
      nlinarith [mul_nonneg hK4 (neg_nonneg.2 g2.le), mul_pos (mul_pos hF4 hy0) (neg_pos.2 g2)]
    have := neg_of_mul_neg_right hneg hF4.le
    rw [A90.fT, z0, z6]
    rw [hW] at this
    linarith
  · have h5 := iv5 2
    have z0 := F.zero 2 0 (by decide); have z2 := F.zero 2 2 (by decide); have z5 := F.zero 2 5 (by decide)
    rw [z0, z2, z5] at h5
    have : ⟪F.N 2, WallEdges.Wv x⟫ = 0 := by
      have h6 : WallEdges.F5 x * ⟪F.N 2, WallEdges.Wv x⟫ = 0 := by linarith
      rcases mul_eq_zero.1 h6 with h | h
      · exact absurd h hF5.ne'
      · exact h
    rw [inner_sub_right, real_inner_smul_right, F.inner_sub, this, z0, z2]; ring
  · have z0 := F.zero 3 0 (by decide); have z3 := F.zero 3 3 (by decide)
    have g2 := F.neg 3 2 (by decide); have g6 := F.neg 3 6 (by decide)
    rw [A90.fT, z0, z3]
    nlinarith [mul_nonneg hη (neg_nonneg.2 g2.le), mul_pos hlam (neg_pos.2 g6)]
  · have h4 := iv4 4
    have z0 := F.zero 4 0 (by decide); have z6 := F.zero 4 6 (by decide); have z4 := F.zero 4 4 (by decide)
    have g2 := F.neg 4 2 (by decide)
    have hW := A90.fW (x := x) F 4
    rw [z0, z6, z4] at h4
    rw [z6] at hW
    have key : WallEdges.F4 x * (⟪F.N 4, WallEdges.Wv x⟫ + y * F.f 4 (x 2)) =
        WallEdges.K4 x * F.f 4 (x 2) + WallEdges.F4 x * y * F.f 4 (x 2) := by
      linear_combination (-1 : ℝ) * h4
    have hneg : WallEdges.F4 x * (⟪F.N 4, WallEdges.Wv x⟫ + y * F.f 4 (x 2)) < 0 := by
      rw [key]
      nlinarith [mul_nonneg hK4 (neg_nonneg.2 g2.le), mul_pos (mul_pos hF4 hy0) (neg_pos.2 g2)]
    have := neg_of_mul_neg_right hneg hF4.le
    rw [A90.fT, z0, z6]
    rw [hW] at this
    linarith
  · have h3 := A90.fCoord F 5
    have z1 := F.zero 5 1 (by decide); have z2 := F.zero 5 2 (by decide); have z6 := F.zero 5 6 (by decide)
    have g0 := F.neg 5 0 (by decide)
    rw [z1, z2, z6] at h3
    rw [A90.fT, z2, z6]
    have e : F.f 5 (x 3) = oblX0 x 3 * F.f 5 (x 0) := by linear_combination h3
    rw [e]
    nlinarith [mul_pos (sub_pos.2 hyp) (neg_pos.2 g0)]
  · have z2 := F.zero 6 2 (by decide); have z3 := F.zero 6 3 (by decide)
    have g0 := F.neg 6 0 (by decide); have g6 := F.neg 6 6 (by decide)
    rw [A90.fT, z2, z3]
    nlinarith [mul_pos hlam (neg_pos.2 g6), mul_pos hy0 (neg_pos.2 g0)]
  · have z2 := F.zero 7 2 (by decide); have z3 := F.zero 7 3 (by decide); have z6 := F.zero 7 6 (by decide)
    have g0 := F.neg 7 0 (by decide)
    rw [A90.fT, z2, z3, z6]
    nlinarith [mul_pos hy0 (neg_pos.2 g0)]
  · have z3 := F.zero 8 3 (by decide); have z6 := F.zero 8 6 (by decide)
    have g0 := F.neg 8 0 (by decide); have g2 := F.neg 8 2 (by decide)
    rw [A90.fT, z3, z6]
    nlinarith [mul_nonneg hη (neg_nonneg.2 g2.le), mul_pos hy0 (neg_pos.2 g0)]

theorem x46_g (c : WCtx x F s t) : x 4 - x 6 = WallEdges.F4 x • WallEdges.Wv x + WallEdges.L4 x • (x 0 - x 2) +
    (WallEdges.K4 x - WallEdges.L4 x) • (x 6 - x 2) := by
  have := vec4_c c
  rw [show x 4 - x 6 = (x 4 - x 2) - (x 6 - x 2) by abel, this]; module

theorem depthIds_g (c : WCtx x F s t) (y : ℝ) :
    ⟪x 2 - x 6, WallEdges.Wv x - y • (x 0 - x 2)⟫ = y * WallEdges.chi x ∧
    ⟪x 6 - x 0, WallEdges.Wv x - y • (x 0 - x 2)⟫ = y * (⟪x 0 - x 2, x 0 - x 2⟫ - WallEdges.chi x) ∧
    ⟪x 5 - x 0, WallEdges.Wv x - y • (x 0 - x 2)⟫ =
      WallEdges.F5 x * QQ x + y * (1 - WallEdges.L5 x) * ⟪x 0 - x 2, x 0 - x 2⟫ ∧
    ⟪x 4 - x 6, WallEdges.Wv x - y • (x 0 - x 2)⟫ =
      WallEdges.F4 x * QQ x - y * (WallEdges.L4 x * ⟪x 0 - x 2, x 0 - x 2⟫ +
        (WallEdges.K4 x - WallEdges.L4 x) * WallEdges.chi x) ∧
    ⟪x 4 - x 6, x 0 - x 2⟫ = WallEdges.L4 x * ⟪x 0 - x 2, x 0 - x 2⟫ +
        (WallEdges.K4 x - WallEdges.L4 x) * WallEdges.chi x := by
  have hT : WallEdges.Wv x - y • (x 0 - x 2) = (1:ℝ) • WallEdges.Wv x + (-y) • (x 0 - x 2) + (0:ℝ) • (x 6 - x 2) := by
    module
  have hI : x 0 - x 2 = (0:ℝ) • WallEdges.Wv x + (1:ℝ) • (x 0 - x 2) + (0:ℝ) • (x 6 - x 2) := by module
  have d0 := dlt_zero_c c
  have ai := en_AA F
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [A90.gI' F 0 0 (-1) 1 (-y) 0 (by module) hT, d0]; ring
  · rw [A90.gI' F 0 (-1) 1 1 (-y) 0 (by module) hT, d0, ai]; ring
  · rw [A90.gI' F (WallEdges.F5 x) (WallEdges.L5 x - 1) 0 1 (-y) 0
      (by rw [show x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) by abel, vec5_c c]; module) hT, d0, ai]; ring
  · rw [A90.gI' F (WallEdges.F4 x) (WallEdges.L4 x) (WallEdges.K4 x - WallEdges.L4 x) 1 (-y) 0 (x46_g c) hT, d0, ai]
    ring
  · rw [A90.gI' F (WallEdges.F4 x) (WallEdges.L4 x) (WallEdges.K4 x - WallEdges.L4 x) 0 1 0 (x46_g c) hI, d0, ai]
    ring

theorem X_id_g (c : WCtx x F s t) :
    WallEdges.L4 x * ⟪x 0 - x 2, x 0 - x 2⟫ + (WallEdges.K4 x - WallEdges.L4 x) * WallEdges.chi x =
      WallEdges.F4 x * DD x * ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hD := (DD_pos F).ne'
  simp only [sdOf, A54.D4, enKa, th]
  field_simp
  ring

/-- the core: `X > 0` and `Q <= η X` give a lex silhouette (`y = Q / X`). -/
theorem core04625_g (c : WCtx x F s t) (hR0 : 0 < (sdOf x).R0)
    (hX : 0 < (sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ)
    (hQ : (sdOf x).Q < (1 - (sdOf x).lam) * ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ))
    (hηp : 1 - (sdOf x).lam ≤ (sdOf x).p) :
    False := by
  have hL : ¬ Gen.LexAny F := c.N.1.2.1.1.2.2.2.1
  have a := scA_of_c c
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hDD := DD_pos F
  set X := (sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ with hXdef
  have hP : 0 < (sdOf x).P := by
    rw [a.eP]; nlinarith [mul_pos a.hθ0 (sub_pos.2 a.hθ1)]
  have hQpos : 0 < (sdOf x).Q := by rw [a.eQ]; exact mul_pos (mul_pos a.hp a.hd0) hP
  set y := (sdOf x).Q / X with hy
  have hy0 : 0 < y := div_pos hQpos hX
  have hyX : y * X = (sdOf x).Q := div_mul_cancel₀ _ hX.ne'
  have hyη : y ≤ 1 - WallEdges.lam x := by
    rw [hy, div_le_iff₀ hX]; exact hQ.le
  have hyη' : y < 1 - WallEdges.lam x := by
    rw [hy, div_lt_iff₀ hX]; exact hQ
  have hyp : y < oblX0 x 3 := lt_of_lt_of_le hyη' hηp
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩ := facetSigns_g c hy0 hyη hyp
  obtain ⟨d26, d60, d50, d46, d46I⟩ := depthIds_g c y
  have hχ : 0 < WallEdges.chi x := by
    have := A54.th_pos W
    have h : th x = WallEdges.chi x / DD x := rfl
    rw [h] at this
    exact (div_pos_iff_of_pos_right hDD).1 this
  have hHq : 0 < ⟪x 0 - x 2, x 0 - x 2⟫ := by
    have := a.hH
    change 0 < ⟪x 0 - x 2, x 0 - x 2⟫ / DD x at this
    exact (div_pos_iff_of_pos_right hDD).1 this
  have hR0' : 0 < ⟪x 0 - x 2, x 0 - x 2⟫ - WallEdges.chi x := by
    have h := hR0
    change 0 < ⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x at h
    have h2 : th x = WallEdges.chi x / DD x := rfl
    rw [h2, ← sub_div] at h
    exact (div_pos_iff_of_pos_right hDD).1 h
  have hXid := X_id_g c
  have hXpos : 0 < ⟪x 4 - x 6, x 0 - x 2⟫ := by
    rw [d46I, hXid]; exact mul_pos (mul_pos hF4 hDD) hX
  have hu0 : 0 < (sdOf x).u := by linarith [(reg2_of_c c).hu1]
  have hL5 : 0 < 1 - WallEdges.L5 x := by
    have h : (sdOf x).u = (1 - WallEdges.L5 x) / WallEdges.F5 x := rfl
    have := hu0; rw [h] at this
    exact (div_pos_iff_of_pos_right hF5).1 this
  have hQQ : 0 ≤ QQ x := real_inner_self_nonneg
  have e46 : ⟪x 4 - x 6, WallEdges.Wv x - y • (x 0 - x 2)⟫ = 0 := by
    rw [d46, hXid]
    have hq : (sdOf x).Q = QQ x / DD x := rfl
    have : y * (WallEdges.F4 x * DD x * X) = WallEdges.F4 x * DD x * (y * X) := by ring
    rw [this, hyX, hq]; field_simp; ring
  have z04 : ⟪x 0, WallEdges.Wv x - y • (x 0 - x 2)⟫ < ⟪x 4, WallEdges.Wv x - y • (x 0 - x 2)⟫ := by
    have h1 : ⟪x 4 - x 0, WallEdges.Wv x - y • (x 0 - x 2)⟫ =
        ⟪x 4 - x 6, WallEdges.Wv x - y • (x 0 - x 2)⟫ + ⟪x 6 - x 0, WallEdges.Wv x - y • (x 0 - x 2)⟫ := by
      rw [← inner_add_left]; congr 1; abel
    rw [e46, d60] at h1
    rw [inner_sub_left] at h1
    have := mul_pos hy0 hR0'
    linarith
  have z46 : ⟪x 4, WallEdges.Wv x - y • (x 0 - x 2)⟫ ≤ ⟪x 6, WallEdges.Wv x - y • (x 0 - x 2)⟫ := by
    have := e46; rw [inner_sub_left] at this; linarith
  have z62 : ⟪x 6, WallEdges.Wv x - y • (x 0 - x 2)⟫ < ⟪x 2, WallEdges.Wv x - y • (x 0 - x 2)⟫ := by
    have := d26; rw [inner_sub_left] at this
    have := mul_pos hy0 hχ
    linarith
  have z05 : ⟪x 0, WallEdges.Wv x - y • (x 0 - x 2)⟫ < ⟪x 5, WallEdges.Wv x - y • (x 0 - x 2)⟫ := by
    have := d50; rw [inner_sub_left] at this
    have := mul_pos (mul_pos hy0 hL5) hHq
    have := mul_nonneg hF5.le hQQ
    nlinarith
  have hd46 : ⟪x 4, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫ := by
    have h : ⟪x 4 - x 6, x 2 - x 0⟫ = -⟪x 4 - x 6, x 0 - x 2⟫ := by
      rw [← inner_neg_right]; congr 1; abel
    rw [inner_sub_left] at h
    linarith
  have hn2e : ⟪F.N 2, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide)]; linarith [F.neg 2 6 (by decide)]
  have hn2d : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  apply hL
  refine gen_closer F rimP (by norm_num) rimP_inj {3, 6, 7, 8} {0, 1, 2, 4, 5} rimP_cyc
    (WallEdges.Wv x - y • (x 0 - x 2)) (x 2 - x 0) (x 6 - x 2) ?_ ?_ prsLow4 ?_ prs_ok.1
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact lp_pos s3
    · exact lp_pos s6
    · exact lp_pos s7
    · exact lp_pos s8
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg s0
    · exact lp_neg s1
    · exact lp_tie2 (by rw [s2]; simp) (by rw [hn2d]; simp) (by linarith)
    · exact lp_neg s4
    · exact lp_neg s5
  · intro p hp
    simp only [prsLow4, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_lt z04
    · exact ll_of_le_tie z46 hd46
    · exact ll_of_lt z62
    · exact ll_of_lt z05

/-- (11') `D4 R0 <= R sigma` when `p >= η` (A92 2d, via the 05264 LexAny exclusion) -/
theorem eq11_le_g (c : WCtx x F s t) (hp : 1 - (sdOf x).lam ≤ (sdOf x).p) :
    (sdOf x).D4 * (sdOf x).R0 ≤ (sdOf x).R * (1 - (sdOf x).θ) := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hD4 : 0 < (sdOf x).D4 := div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) hF4
  have hR : 0 < (sdOf x).R := by rw [a.eR]; linarith [b.hv, a.hκ0]
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  by_contra hn; push Not at hn
  have hR0 : 0 < (sdOf x).R0 := by
    rcases a.hR0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hn; nlinarith [mul_pos hR (show 0 < 1 - (sdOf x).θ by linarith [a.hθ1])]
    · exact h0
  have hB0 : (sdOf x).B0 = (sdOf x).R * (1 - (sdOf x).θ) + (sdOf x).κ * (sdOf x).θ := by
    rw [a.eB0, a.eR]; ring
  have hX : 0 < (sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ := by
    nlinarith [mul_nonneg a.hκ0 a.hθ0.le]
  have q2 : (sdOf x).Q ≤ (1 - (sdOf x).lam) * (sdOf x).B0 := (sc_q2_c c).2
  have : (sdOf x).Q < (1 - (sdOf x).lam) * ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ) := by
    nlinarith [mul_pos hη (show 0 < (sdOf x).D4 * (sdOf x).R0 - (sdOf x).R * (1 - (sdOf x).θ) by linarith)]
  exact core04625_g c hR0 hX this hp

/-- `G4 > 0` when `p >= η` (A92 2d); `hz` is not needed -/
theorem G4_pos_of_p_ge_g (c : WCtx x F s t) (ht : 1 ≤ t) (hp : 1 - (sdOf x).lam ≤ (sdOf x).p) :
    0 < G4 (sdOf x) := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hD4 : 0 < (sdOf x).D4 := div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) hF4
  have hR : 0 < (sdOf x).R := by rw [a.eR]; linarith [b.hv, a.hκ0]
  have hQ := hQ_of_t_ge_g c ht
  have hL := L0_pos_g c hQ
  have hP : 0 < (sdOf x).P := by
    rw [a.eP]; nlinarith [mul_pos a.hθ0 (sub_pos.2 a.hθ1), a.hR0]
  have hQpos : 0 < (sdOf x).Q := by rw [a.eQ]; exact mul_pos (mul_pos a.hp a.hd0) hP
  have h11 := eq11_le_g c hp
  unfold G4
  have : 0 < L0T (sdOf x) * ((sdOf x).Q + (sdOf x).κ * ((sdOf x).R + (sdOf x).D4 * (sdOf x).θ)) :=
    mul_pos hL (by nlinarith [mul_nonneg a.hκ0 (add_nonneg hR.le (mul_pos hD4 a.hθ0).le)])
  linarith

/-- `t >= 1`, positive endpoint, test (2) holds (A92 2c). -/
theorem branch_t_pos (c : WCtx x F s t) (ht : 1 ≤ t) (hz : 0 < z2end (sdOf x)) (hG : 0 < G4 (sdOf x)) :
    Gen.SplitAny F := split_z2pos_g c ht (hQ_of_t_ge_g c ht) hG (z2end_pos_g c hz)

/-- (2) holds when `p >= η` (A92 2d; the 05264 LexAny exclusion). -/
theorem G4_of_p_ge (c : WCtx x F s t) (ht : 1 ≤ t) (hz : 0 < z2end (sdOf x))
    (hp : 1 - (sdOf x).lam ≤ (sdOf x).p) : 0 < G4 (sdOf x) := G4_pos_of_p_ge_g c ht hp

/-- `t >= 1`, nonpositive endpoint, `D4 h <= p R` so that (3) holds (A94 sec. 2-3). -/
theorem z2_nonpos_g (c : WCtx x F s t) (hz : z2end (sdOf x) ≤ 0) :
    ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫ ≤ 0 := by
  have a := scA_of_c c
  have h := z2Tw_g c (L0' (sdOf x))
  have hp : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  have e : DD x * (L0' (sdOf x) * ((sdOf x).Q - (sdOf x).κ * ((sdOf x).p * (sdOf x).θ + (sdOf x).h)) +
        (sdOf x).p * (sdOf x).R0 - (sdOf x).h * (1 - (sdOf x).θ)) = DD x * z2end (sdOf x) := by
    unfold z2end L0T L0'; ring
  rw [e] at h
  have : DD x * z2end (sdOf x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (DD_pos F).le hz
  by_contra hn; push Not at hn
  nlinarith [mul_pos hp hn]

/-- `D = h sigma - p R0` (A94 (13); `A96.D96`, not imported by A97) -/
noncomputable def D101g (x : Fin 7 → ℝ³) : ℝ :=
  (sdOf x).h * (1 - (sdOf x).θ) - (sdOf x).p * (sdOf x).R0

section a101j
open Minimality.A89 Minimality.A90 Minimality.A91


set_option maxHeartbeats 1600000 in
open Minimality.WallEdges in
theorem sc_c13_g (c : WCtx x F s t) : (1 - th x) * enD0 x ≤ mm x ∧
    pp x * enD0 x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) ≤ mm x * hh x := by
  have W := A54.wd_of A54.psiPos c.N
  have hl : 0 < enL0 x := by
    have hp0' : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
    have hZ' : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
    have hden := en_dP F
    rw [dlt_zero_c c, zero_add] at hden
    have := mul_pos hp0' (PP_pos_c c)
    unfold PP at this
    have : 0 < (pp x + mm x + hh x) * enL0 x := by rw [← hden]; exact this
    exact pos_of_mul_pos_right this hZ'.le
  have hO := W.H.hO
  have hD := D_pos F
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hZ : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
  have e : enD0 x * enL0 x = enWB x := by
    unfold enD0; rw [en_QP F, en_dP F]; field_simp
  -- Gram scalars
  have hWB : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 6 - x 1, x 2 - x 1⟫ := by
    unfold enWB; rw [WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hWC : pp x * ⟪x 0 - x 1, x 6 - x 1⟫ + mm x * ⟪x 2 - x 1, x 6 - x 1⟫ + hh x * ⟪x 6 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← en_WC F, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hcb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hE : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have hA2 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have gD : ∀ C B : ℝ³, ⟪C - B, C - B⟫ = ⟪C, C⟫ - 2 * ⟪B, C⟫ + ⟪B, B⟫ := by
    intro C B; simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm B C]; ring
  have gχ : ∀ A B C : ℝ³, ⟪C - B, A - B⟫ = ⟪A, C⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪B, B⟫ := by
    intro A B C; simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm A C, real_inner_comm B C, real_inner_comm A B]; ring
  have gl : ∀ (A B C : ℝ³) (θ : ℝ), -⟪(A - B) - θ • (C - B), B⟫ = -(⟪A, B⟫ - ⟪B, B⟫) + θ * (⟪B, C⟫ - ⟪B, B⟫) := by
    intro A B C θ; simp only [inner_sub_left, real_inner_smul_left]; rw [real_inner_comm B C]; ring
  have hDD : DD x = ⟪x 6 - x 1, x 6 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold DD; rw [hE]; exact gD _ _
  have hχ : chi x = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
      ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold chi; rw [hE, hA2]; exact gχ _ _ _
  have hl0 : enL0 x = -(⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) +
      th x * (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) := by
    unfold enL0 Jv sJ; rw [hE, hA2]; exact gl _ _ _ _
  have hθ : th x * DD x = chi x := (gram F).hθ
  rw [hDD, hχ] at hθ
  have hWA : ⟪WallEdges.Wv x, x 0 - x 1⟫ = enWB x := by
    have h0 : ⟪WallEdges.Wv x, x 0 - x 2⟫ = 0 := by
      rw [real_inner_comm, WallEdges.haW x, dlt_zero_c c]; simp
    rw [hA2, inner_sub_right] at h0; unfold enWB; linarith
  have hWA2 : pp x * ⟪x 0 - x 1, x 0 - x 1⟫ + mm x * ⟪x 0 - x 1, x 2 - x 1⟫ + hh x * ⟪x 0 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← hWA, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1)]
  have hI2 : ⟪x 0 - x 2, x 0 - x 2⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - 2 * ⟪x 0 - x 1, x 2 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    rw [hA2, gD]; have := real_inner_comm (x 0 - x 1) (x 2 - x 1); linarith
  have hg0 : 0 ≤ ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_nonneg
  obtain ⟨k1, k3⟩ := sc_alg ⟪x 0 - x 1, x 0 - x 1⟫ ⟪x 0 - x 1, x 2 - x 1⟫ ⟪x 0 - x 1, x 6 - x 1⟫
    ⟪x 2 - x 1, x 6 - x 1⟫ ⟪x 2 - x 1, x 2 - x 1⟫ ⟪x 6 - x 1, x 6 - x 1⟫ (pp x) (mm x) (hh x) (th x)
    (by rw [hWC, hWB, hcb]) (by rw [hWA2, hWB, hcb]) hθ
  have hDDp : 0 < DD x := hD
  have hLD : 0 < DD x * enL0 x := mul_pos hDDp hl
  have eWB : enWB x = enD0 x * enL0 x := e.symm
  have hWB' : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 2 - x 1, x 6 - x 1⟫ := by rw [hWB, hcb]
  have hi := hO.1
  have hj := hO.2.1
  have hk := hO.2.2
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have hhp := W.H.hhp
  have hZ0 : 0 < pp x + mm x + hh x := by linarith
  refine ⟨?_, ?_⟩
  · rw [← hl0, ← hWB', ← hDD] at k1
    have h1 : 0 ≤ (pp x + mm x + hh x) * (-⟪x 0 - x 1, x 2 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ +
        ⟪x 0 - x 1, x 6 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫) := by
      apply mul_nonneg hZ0.le
      have hY : 0 ≤ ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_nonneg
      nlinarith [mul_nonneg (neg_nonneg.2 hi) hY, mul_nonneg (neg_nonneg.2 hj) (neg_nonneg.2 hk)]
    rw [← k1, eWB] at h1
    have h2 : 0 ≤ DD x * enL0 x * (mm x - (1 - th x) * enD0 x) := by
      have e2 : DD x * enL0 x * (mm x - (1 - th x) * enD0 x) =
          DD x * (mm x * enL0 x - (1 - th x) * (enD0 x * enL0 x)) := by ring
      rw [e2]; exact h1
    have := (mul_nonneg_iff_of_pos_left hLD).1 h2
    linarith
  · have hΛ : DD x * enL0 x = ⟪x 2 - x 1, x 2 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 6 - x 1, x 6 - x 1⟫ * ⟪x 0 - x 1, x 2 - x 1⟫ +
        ⟪x 0 - x 1, x 2 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 0 - x 1, x 6 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫ -
        ⟪x 0 - x 1, x 6 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ ^ 2 := by
      rw [hl0, hDD]
      linear_combination (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) * hθ
    have hth' : th x * DD x = chi x := (gram F).hθ
    have hR0 : DD x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) =
        ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 6 - x 1⟫ := by
      have : DD x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) = ⟪x 0 - x 2, x 0 - x 2⟫ - th x * DD x := by
        field_simp
      rw [this, hI2, hth', hχ]; ring
    have h1 : 0 ≤ pp x * (pp x + mm x + hh x) * (⟪x 0 - x 1, x 2 - x 1⟫ * ⟪x 0 - x 1, x 6 - x 1⟫ -
        ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫) := by
      apply mul_nonneg (mul_nonneg hp0.le hZ0.le)
      nlinarith [mul_nonneg (neg_nonneg.2 hi) (neg_nonneg.2 hj), mul_nonneg hg0 (neg_nonneg.2 hk)]
    rw [← k3, ← hΛ, ← hWB', ← hR0] at h1
    generalize (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) = R0 at h1 ⊢
    have h2 : 0 ≤ DD x * enL0 x * (mm x * hh x - pp x * enD0 x * R0) := by
      rw [eWB] at h1
      have e2 : DD x * enL0 x * (mm x * hh x - pp x * enD0 x * R0) =
          mm x * hh x * (DD x * enL0 x) - pp x * (enD0 x * enL0 x) * (DD x * R0) := by ring
      rw [e2]; exact h1
    have := (mul_nonneg_iff_of_pos_left hLD).1 h2
    linarith


structure Sc8c1J (S : SD) : Prop where
  c1 : (1 - S.θ) * S.d0 ≤ S.m

theorem sc8_of_g (c : WCtx x F s t) : Sc8c1J (sdOf x) := ⟨(sc_c13_g c).1⟩
noncomputable def l96J (x : Fin 7 → ℝ³) : ℝ := ((sdOf x).lam - (sdOf x).m) / (sdOf x).p

theorem aff_fst_subJ (l : ℝ) : IsAff (fun q : ℝ × ℝ => q.1 - l) := ⟨-l, 1, 0, fun q => by ring⟩

/-- the open convex region (A94 (11)) -/
noncomputable def Om96J (F : S0xFac 9 s0x_S24 x) : Set (ℝ × ℝ) :=
  Hneg (fun q => -q.1) ∩ Hneg (fun q => -q.2) ∩ Hneg (fun q => q.1 - l96J x) ∩
  Hneg (fun q => ⟪F.N 2, Tp x q⟫) ∩ Hneg (fun q => ⟪F.N 3, Tp x q⟫) ∩ Hneg (fun q => ⟪F.N 4, Tp x q⟫) ∩
  Hneg (fun q => ⟪F.N 6, Tp x q⟫) ∩ Hneg (fun q => ⟪x 2 - x 1, Tp x q⟫) ∩ Hneg (fun q => -⟪x 6 - x 1, Tp x q⟫)

theorem Om96_openJ (F : S0xFac 9 s0x_S24 x) : IsOpen (Om96J F) :=
  Hneg_open aff_neg_fst |>.inter (Hneg_open aff_neg_snd) |>.inter (Hneg_open (aff_fst_subJ (l96J x)))
    |>.inter (Hneg_open (inner_Tp_aff _ x)) |>.inter (Hneg_open (inner_Tp_aff _ x))
    |>.inter (Hneg_open (inner_Tp_aff _ x)) |>.inter (Hneg_open (inner_Tp_aff _ x))
    |>.inter (Hneg_open (inner_Tp_aff _ x)) |>.inter (Hneg_open (aff_neg_inner _ x))

theorem Om96_convexJ (F : S0xFac 9 s0x_S24 x) : Convex ℝ (Om96J F) :=
  Hneg_convex aff_neg_fst |>.inter (Hneg_convex aff_neg_snd) |>.inter (Hneg_convex (aff_fst_subJ (l96J x)))
    |>.inter (Hneg_convex (inner_Tp_aff _ x)) |>.inter (Hneg_convex (inner_Tp_aff _ x))
    |>.inter (Hneg_convex (inner_Tp_aff _ x)) |>.inter (Hneg_convex (inner_Tp_aff _ x))
    |>.inter (Hneg_convex (inner_Tp_aff _ x)) |>.inter (Hneg_convex (aff_neg_inner _ x))

noncomputable def f96J (F : S0xFac 9 s0x_S24 x) (q : ℝ × ℝ) : ℝ := ⟪F.N 8, Tp x q⟫
noncomputable def g96J (x : Fin 7 → ℝ³) (q : ℝ × ℝ) : ℝ := ⟪x 3 - x 2, Tp x q⟫

/-- rim 1-6-4-3-2 (rotation of `A46b.rimC`; depth chain `3 < 2 < 1 < 6` at positions `3,4,0,1`) -/
def rim16432J : ZMod 5 → Fin 7 := ![1, 6, 4, 3, 2]
theorem rim16432_injJ : Function.Injective rim16432J := by decide
/-- rim 1-6-3-2 (rotation of `A46b.rimD`; minimum `2` at position 3) -/
def rim1632J : ZMod 4 → Fin 7 := ![1, 6, 3, 2]
theorem rim1632_injJ : Function.Injective rim1632J := by decide

/-- closer (a): `f > 0`, `g3 < 0`; rim 1-6-4-3-2, up `{5,7,8}`, down `{0,1,2,3,4,6}` -/
theorem closer_aJ (c : WCtx x F s t) (q : ℝ × ℝ) (hq : q ∈ Om96J F) (hf : 0 < f96J F q) (hg : g96J x q < 0) :
    Gen.LexAny F := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hX, hY⟩, -⟩, n2⟩, n3⟩, n4⟩, n6⟩, z2⟩, z6⟩ := hq
  simp only [Hneg, Set.mem_ofPred_eq] at hX hY n2 n3 n4 n6 z2 z6
  have hW : Tp x q = -(1:ℝ) • (x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1) := by simp [Tp]
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F one_pos (by linarith) (by linarith)
    (A581.n7_tilt F (B17Bridge.w_pos c.N.1)) hW
  refine ⟨5, inferInstance, rim16432J, {5, 7, 8}, {0, 1, 2, 3, 4, 6}, Tp x q, 0, 0, by norm_num,
    rim16432_injJ, by decide, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl n5
    · exact Or.inl n7
    · exact Or.inl hf
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by linarith)
  · have := robUniLex_five (fun i => ⟪x (rim16432J i), Tp x q⟫) ?_ ?_ ?_
    · simpa using this
    · simp only [g96J, inner_sub_left] at hg
      show ⟪x 3, Tp x q⟫ < ⟪x 2, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z2
      show ⟪x 2, Tp x q⟫ < ⟪x 1, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z6
      show ⟪x 1, Tp x q⟫ < ⟪x 6, Tp x q⟫
      linarith

/-- closer (b): `f < 0`, `g3 > 0`; rim 1-6-3-2, up `{5,7}`, down `{0,1,2,3,4,6,8}` -/
theorem closer_bJ (c : WCtx x F s t) (q : ℝ × ℝ) (hq : q ∈ Om96J F) (hf : f96J F q < 0) (hg : 0 < g96J x q) :
    Gen.LexAny F := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hX, hY⟩, -⟩, n2⟩, n3⟩, n4⟩, n6⟩, z2⟩, z6⟩ := hq
  simp only [Hneg, Set.mem_ofPred_eq] at hX hY n2 n3 n4 n6 z2 z6
  have hf' : ⟪F.N 8, Tp x q⟫ < 0 := hf
  have hW : Tp x q = -(1:ℝ) • (x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1) := by simp [Tp]
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F one_pos (by linarith) (by linarith)
    (A581.n7_tilt F (B17Bridge.w_pos c.N.1)) hW
  refine ⟨4, inferInstance, rim1632J, {5, 7}, {0, 1, 2, 3, 4, 6, 8}, Tp x q, 0, 0, by norm_num,
    rim1632_injJ, by decide, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl n5
    · exact Or.inl n7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by linarith)
  · have := robUniLex_four (fun i => ⟪x (rim1632J i), Tp x q⟫) ?_ ?_ ?_
    · simpa using this
    · simp only [inner_sub_left] at z2
      show ⟪x 2, Tp x q⟫ < ⟪x 1, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z6
      show ⟪x 1, Tp x q⟫ < ⟪x 6, Tp x q⟫
      linarith
    · simp only [g96J, inner_sub_left] at hg
      show ⟪x 2, Tp x q⟫ < ⟪x 3, Tp x q⟫
      linarith

/-- (12): `f g3 >= 0` on `Om96J` when `¬LexAny` -/
theorem sign_prod96J (c : WCtx x F s t) (hL : ¬ Gen.LexAny F) : ∀ q ∈ Om96J F, 0 ≤ f96J F q * g96J x q := by
  intro q hq
  by_contra h
  push Not at h
  rcases lt_trichotomy (f96J F q) 0 with h1 | h1 | h1
  · exact hL (closer_bJ c q hq h1 (by nlinarith [mul_pos_of_neg_of_neg h1 h1]))
  · rw [h1] at h; simp at h
  · exact hL (closer_aJ c q hq h1 (by by_contra h2; push Not at h2; nlinarith))

/-- 2c: non-coincidence, given `(x3-x2).(x3-x6) = Q - lam eta < 0` -/
theorem no_coincide96J (F : S0xFac 9 s0x_S24 x) (hneg : ⟪x 3 - x 2, x 3 - x 6⟫ < 0) :
    ∀ k : ℝ, k ≠ 0 → ∃ q : ℝ × ℝ, g96J x q ≠ k * f96J F q := by
  intro k _
  by_contra hall
  push Not at hall
  have tp : ∀ (v : ℝ³) (q : ℝ × ℝ), ⟪v, Tp x q⟫ =
      -⟪v, x 0 - x 1⟫ + q.1 * ⟪v, x 2 - x 1⟫ + q.2 * ⟪v, x 6 - x 1⟫ := by
    intro v q
    simp only [Tp, inner_add_right, real_inner_smul_right, inner_neg_right]
  have l0 := hall (0, 0)
  have l1 := hall (1, 0)
  have l2 := hall (0, 1)
  simp only [g96J, f96J] at l0 l1 l2
  rw [tp, tp] at l0 l1 l2
  simp only [zero_mul, add_zero, one_mul] at l0 l1 l2
  have hA : ⟪x 3 - x 2, x 0 - x 1⟫ = k * ⟪F.N 8, x 0 - x 1⟫ := by linarith
  have hB : ⟪x 3 - x 2, x 2 - x 1⟫ = k * ⟪F.N 8, x 2 - x 1⟫ := by linarith
  have hC : ⟪x 3 - x 2, x 6 - x 1⟫ = k * ⟪F.N 8, x 6 - x 1⟫ := by linarith
  have hv : ∀ v : Fin 7, ⟪x 3 - x 2, x v - x 1⟫ = k * (F.f 8 (x v) - F.f 8 (x 1)) := by
    intro v
    rw [← F.inner_sub, Cell2LC.hrep x F v]
    simp only [inner_add_right, real_inner_smul_right, hA, hB, hC]; ring
  have f3 := F.zero 8 3 (by decide)
  have f6 := F.zero 8 6 (by decide)
  have h3 := hv 3
  have h6 := hv 6
  have : ⟪x 3 - x 2, x 3 - x 6⟫ = ⟪x 3 - x 2, x 3 - x 1⟫ - ⟪x 3 - x 2, x 6 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [h3, h6, f3, f6] at this
  linarith

/-! ## remaining steps -/

/-- `(x3-x2).(x3-x6) = Q - lam eta <= -lam sigma < 0` under `Q <= lam (theta - lam)`.
Needs: the Gram expansion of `(x3-x2).(x3-x6)` in `sdOf` terms (`Q - lam (1-lam)`), `scA_of`, `sc6_of`. -/
theorem neg_prod96J (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    ⟪x 3 - x 2, x 3 - x 6⟫ < 0 := by
  have a := scA_of_c c
  have hD := DD_pos F
  have iWE : ⟪WallEdges.Wv x, x 6 - x 2⟫ = 0 := WallEdges.hWE F
  have iEW : ⟪x 6 - x 2, WallEdges.Wv x⟫ = 0 := WallEdges.hWE' F
  have h5 := hT5 (x := x)
  have h4 := hT4 (x := x)
  have e : ⟪x 3 - x 2, x 3 - x 6⟫ = QQ x + WallEdges.lam x * (WallEdges.lam x - 1) * DD x := by
    rw [h5, h4]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, iWE, iEW]
    have : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = QQ x := rfl
    have h2 : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
    rw [this, h2]; ring
  have hq : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  have hl : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
  have hQ' : (sdOf x).Q + (sdOf x).lam * ((sdOf x).lam - 1) < 0 := by
    nlinarith [mul_pos hl (sub_pos.2 a.hθ1)]
  have hl' : WallEdges.lam x = (sdOf x).lam := rfl
  rw [e, hq, hl']
  nlinarith [mul_pos hD (neg_pos.2 hQ')]

/-- `D = h sigma - p R0` (A94 (13)) -/
noncomputable def D96J (x : Fin 7 → ℝ³) : ℝ :=
  (sdOf x).h * (1 - (sdOf x).θ) - (sdOf x).p * (sdOf x).R0

theorem z2TwJ (c : WCtx x F s t) (L : ℝ) :
    ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 2 - x 1, Tw x L⟫ =
      DD x * (L * ((sdOf x).Q - (sdOf x).κ * ((sdOf x).p * (sdOf x).θ + (sdOf x).h)) +
        (sdOf x).p * (sdOf x).R0 - (sdOf x).h * (1 - (sdOf x).θ)) := by
  have hv : ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) := by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module
  have hD := (DD_pos F).ne'
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  have hH : PP x + th x * WallEdges.chi x = (sdOf x).H * DD x := by
    rw [← en_AA F]; simp only [sdOf]; field_simp
  rw [← real_inner_smul_left, hv, Tw_eq, gI F, dlt_zero_c c, hH, hQ, hcDD_g c]
  have hR0 : (sdOf x).R0 = (sdOf x).H - (sdOf x).θ := rfl
  have hθ : th x = (sdOf x).θ := rfl
  rw [hR0, hθ]; ring



/-- `Tp(0,1) = C - A = Tw 0` -/
theorem Tp_01J (x : Fin 7 → ℝ³) : Tp x (0, 1) = Tw x 0 := by
  simp only [Tp, Tw]; module

/-- (13): `(p + m + h) z2(Tp(0,1)) = -DD * D` (`z2 = i - k` at Astra's `(x,y) = (1,0)`, negative iff `D > 0`) -/
theorem z2_C96J (c : WCtx x F s t) :
    ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 2 - x 1, Tp x (0, 1)⟫ = -(DD x * D96J x) := by
  rw [Tp_01J, z2TwJ c 0]; unfold D96J; ring

theorem z2_C_neg96J (c : WCtx x F s t) (hD : 0 < D96J x) : ⟪x 2 - x 1, Tp x (0, 1)⟫ < 0 := by
  have a := scA_of_c c
  have h := z2_C96J c
  have hp : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  have : 0 < DD x * D96J x := mul_pos (DD_pos F) hD
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hp.le hn]

theorem lam_pos96J (c : WCtx x F s t) : 0 < (sdOf x).lam := by
  have a := scA_of_c c
  linarith [a.hm, a.hmL]

theorem l96_posJ (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    0 < l96J x := div_pos (lm_pos_g c hQ) (scA_of_c c).hp

theorem ev_lt0J {g : ℝ → ℝ} (hg : Continuous g) (h : g 0 < 0) :
    ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), g e < 0 :=
  eventually_nhdsWithin_of_eventually_nhds ((hg.tendsto 0).eventually (gt_mem_nhds h))

theorem ev_gt96J {g : ℝ → ℝ} (hg : Continuous g) (h : 0 < g 0) :
    ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < g e :=
  eventually_nhdsWithin_of_eventually_nhds ((hg.tendsto 0).eventually (lt_mem_nhds h))

theorem n2_01J (c : WCtx x F s t) : ⟪F.N 2, Tp x (0, 1)⟫ < 0 := by
  rw [Tp_01J]; exact n2Tw_g c le_rfl
theorem n3_01J (c : WCtx x F s t) : ⟪F.N 3, Tp x (0, 1)⟫ < 0 := by
  rw [Tp_01J]; exact n3Tw_g c (by simp)
theorem n4_01J (c : WCtx x F s t) : ⟪F.N 4, Tp x (0, 1)⟫ = 0 := by
  rw [Tp_01J]; exact n4Tw_g c 0
theorem n6_01J (c : WCtx x F s t) (h1t : 1 ≤ t) : ⟪F.N 6, Tp x (0, 1)⟫ < 0 := by
  rw [Tp_01J]; exact n6Tw_g c h1t (by simp)
theorem n8_01J (c : WCtx x F s t) : 0 < ⟪F.N 8, Tp x (0, 1)⟫ := by
  rw [Tp_01J]; exact n8Tw_g c le_rfl
theorem g3_01J (c : WCtx x F s t) : 0 < ⟪x 3 - x 2, Tp x (0, 1)⟫ := by
  rw [Tp_01J, d3Tw_g c]
  have a := scA_of_c c
  have hσ : 0 < 1 - (sdOf x).θ := by linarith [a.hθ1]
  have := lam_pos96J c
  exact mul_pos (DD_pos F) (by nlinarith [mul_pos this hσ])

theorem z6_01J (c : WCtx x F s t) : 0 < ⟪x 6 - x 1, Tp x (0, 1)⟫ := by
  have a := scA_of_c c
  have h2 := z2TwJ c 0
  have h6 := d6Tw_g c 0
  rw [← Tp_01J] at h2 h6
  have hs : x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) := by abel
  rw [hs, inner_add_left, h6]
  have hS : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  have hD := DD_pos F
  have hσ : 0 < 1 - (sdOf x).θ := by linarith [a.hθ1]
  have hpm : 0 < (sdOf x).p + (sdOf x).m := by linarith [a.hp, a.hm]
  have hq1 := mul_pos hpm hσ
  have hq2 := mul_nonneg a.hp.le a.hR0
  have hpos : 0 < DD x * (((sdOf x).p + (sdOf x).m) * (1 - (sdOf x).θ) + (sdOf x).p * (sdOf x).R0) :=
    mul_pos hD (by linarith)
  have : ((sdOf x).p + (sdOf x).m + (sdOf x).h) * (DD x * (1 + 0 * (sdOf x).κ - (sdOf x).θ) +
      ⟪x 2 - x 1, Tp x (0, 1)⟫) =
      DD x * (((sdOf x).p + (sdOf x).m) * (1 - (sdOf x).θ) + (sdOf x).p * (sdOf x).R0) := by
    rw [mul_add, h2]; ring
  exact pos_of_mul_pos_right (this ▸ hpos) hS.le

/-- `n4(B) < 0` (Astra `w4 > 0`): `n4(Tw L) = 0` for `L = 0, 1` -/
theorem n4B_neg96J (c : WCtx x F s t) : ⟪F.N 4, x 2 - x 1⟫ < 0 := by
  have a := scA_of_c c
  have e0 := n4Tw_g c 0
  have e1 := n4Tw_g c 1
  rw [Tw_frame_g c] at e0 e1
  simp only [inner_add_right, real_inner_smul_right] at e0 e1
  have hA := n4A_pos F
  have hC : ⟪F.N 4, x 6 - x 1⟫ = ⟪F.N 4, x 0 - x 1⟫ := by linarith
  rw [hC] at e1
  by_contra hn; push Not at hn
  have hmk : 0 < (sdOf x).m - (sdOf x).κ := sub_pos.2 a.hκm
  nlinarith [mul_nonneg hmk.le hn, mul_pos (show 0 < (sdOf x).p + (sdOf x).h + (sdOf x).κ by
    linarith [a.hp, a.hh, a.hκ0]) hA]

/-- `n6(C) < 0` (Astra `J6 < 0`) from `t >= 1` -/
theorem n6C_neg96J (c : WCtx x F s t) (h1t : 1 ≤ t) : ⟪F.N 6, x 6 - x 1⟫ < 0 := by
  have hJ : A59.J8 (Sym.sym24 F) < 0 := by
    by_contra hh; push Not at hh
    have := A59.t_lt_one' F c.N.1 c.N.2.1 c.N.2.2.1 hh; linarith
  have hneg := F.neg 6 1 (by decide)
  unfold A59.J8 at hJ
  simp only [Sym.sym24_N, Sym.sym24_f] at hJ
  have e1 : (x ∘ Sym.pi24) 2 - (x ∘ Sym.pi24) 1 = x 6 - x 1 := by simp [Sym.pi24]
  have e2 : (x ∘ Sym.pi24) 1 = x 1 := by simp [Sym.pi24]
  have e3 : Sym.sig24 8 = 6 := by decide
  rw [e1, e2, e3] at hJ
  have hd : 0 < -F.f 6 (x 1) := neg_pos.2 hneg
  by_contra hn; push Not at hn
  exact absurd (div_nonneg hn hd.le) (not_le.2 hJ)

/-- `n6(A) > 0` (Astra `I6 > 0`): `p n6A = (lam - m) n6B - (lam + h) n6C` -/
theorem n6A_pos96J (c : WCtx x F s t) (h1t : 1 ≤ t) : 0 < ⟪F.N 6, x 0 - x 1⟫ := by
  have a := scA_of_c c
  have hC := n6C_neg96J c h1t
  have hB : 0 < ⟪F.N 6, x 2 - x 1⟫ := by
    rw [F.inner_sub 6 2 1, F.zero 6 2 (by decide)]; linarith [F.neg 6 1 (by decide)]
  have hW6 : ⟪F.N 6, WallEdges.Wv x⟫ = -WallEdges.lam x * ⟪F.N 6, x 6 - x 2⟫ := by
    rw [WallEdges.nW_eq F 6, F.inner_sub 6 3 2, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]; ring
  have eW : ⟪F.N 6, WallEdges.Wv x⟫ = oblX0 x 3 * ⟪F.N 6, x 0 - x 1⟫ + WallEdges.mm x * ⟪F.N 6, x 2 - x 1⟫ +
      WallEdges.hh x * ⟪F.N 6, x 6 - x 1⟫ := by
    rw [WallEdges.Wv_rep F]; simp only [inner_add_right, real_inner_smul_right]
  have e62 : ⟪F.N 6, x 6 - x 1⟫ = ⟪F.N 6, x 6 - x 2⟫ + ⟪F.N 6, x 2 - x 1⟫ := by
    rw [← inner_add_right]; congr 1; abel
  have hp : (sdOf x).p = oblX0 x 3 := rfl
  have hm : (sdOf x).m = WallEdges.mm x := rfl
  have hh : (sdOf x).h = WallEdges.hh x := rfl
  have hl : (sdOf x).lam = WallEdges.lam x := rfl
  have hp0 := a.hp
  have hmL := a.hmL
  have hh0 := a.hh
  rw [hp] at hp0; rw [hm, hl] at hmL; rw [hh] at hh0
  have hl0 : 0 < WallEdges.lam x := by have := lam_pos96J c; rwa [hl] at this
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hp0.le (neg_nonneg.2 hn), mul_nonneg (sub_nonneg.2 hmL) hB.le,
    mul_pos (show 0 < WallEdges.lam x + WallEdges.hh x by linarith) (neg_pos.2 hC)]

/-- affine facet sign along the segment `(0,0)-(0,1)` (`T = -A + X C`) -/
theorem facet_P96J (v : ℝ³) (x : Fin 7 → ℝ³) {X : ℝ} (hX0 : 0 ≤ X) (hX1 : X < 1) (hA : 0 < ⟪v, x 0 - x 1⟫)
    (hI : ⟪v, Tp x (0, 1)⟫ ≤ 0) : ⟪v, Tp x (0, X)⟫ < 0 := by
  rw [tp_inner] at hI ⊢
  dsimp only at hI ⊢
  simp only [zero_mul, one_mul] at hI ⊢
  nlinarith [mul_pos (sub_pos.2 hX1) hA, mul_nonneg hX0 (show 0 ≤ ⟪v, x 0 - x 1⟫ - ⟪v, x 6 - x 1⟫ by linarith)]

/-- 2b starting point (needs `D > 0`, i.e. `k > i`): `(eps, 1)` has `f > 0`, `g3 > 0` and lies in `Om96J`. -/
theorem start96J (c : WCtx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hD : 0 < D96J x) :
    ∃ p0 ∈ Om96J F, 0 < f96J F p0 ∧ 0 < g96J x p0 := by
  have hl := l96_posJ c hQ
  have hγ : Continuous fun e : ℝ => ((e:ℝ), (1:ℝ)) := by fun_prop
  have hpos : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ∈ Set.Ioi (0:ℝ) := eventually_mem_nhdsWithin
  have eL : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e - l96J x < 0 :=
    ev_lt91 (aff_fst_subJ _) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (by show (0:ℝ) - l96J x < 0; linarith)
  have e2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 2, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (n2_01J c)
  have e3 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 3, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (n3_01J c)
  have e6 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 6, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (n6_01J c h1t)
  have ez2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪x 2 - x 1, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (z2_C_neg96J c hD)
  have ez6 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪x 6 - x 1, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (by
      show -⟪x 6 - x 1, Tp x (0, 1)⟫ < 0; linarith [z6_01J c])
  have ef : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪F.N 8, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (by
      show -⟪F.N 8, Tp x (0, 1)⟫ < 0; linarith [n8_01J c])
  have eg : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪x 3 - x 2, Tp x (e, 1)⟫ < 0 :=
    ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((e:ℝ), (1:ℝ))) hγ (by
      show -⟪x 3 - x 2, Tp x (0, 1)⟫ < 0; linarith [g3_01J c])
  have hev : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ((e:ℝ), (1:ℝ)) ∈ Om96J F ∧ 0 < f96J F (e, 1) ∧
      0 < g96J x (e, 1) := by
    filter_upwards [hpos, eL, e2, e3, e6, ez2, ez6, ef, eg] with e he hL h2 h3 h6 hz2 hz6 hf hg
    have he' : 0 < e := he
    have hn4 : ⟪F.N 4, Tp x (e, 1)⟫ < 0 := by
      have h0 := n4_01J c
      rw [tp_inner] at h0 ⊢
      show -⟪F.N 4, x 0 - x 1⟫ + e * ⟪F.N 4, x 2 - x 1⟫ + 1 * ⟪F.N 4, x 6 - x 1⟫ < 0
      have h0' : -⟪F.N 4, x 0 - x 1⟫ + 0 * ⟪F.N 4, x 2 - x 1⟫ + 1 * ⟪F.N 4, x 6 - x 1⟫ = 0 := h0
      nlinarith [mul_neg_of_pos_of_neg he' (n4B_neg96J c)]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hL⟩, h2⟩, h3⟩, hn4⟩, h6⟩, hz2⟩, hz6⟩, ?_, ?_⟩
    · show -e < 0; linarith
    · show -(1:ℝ) < 0; norm_num
    · show 0 < ⟪F.N 8, Tp x (e, 1)⟫; linarith
    · show 0 < ⟪x 3 - x 2, Tp x (e, 1)⟫; linarith
  obtain ⟨e, he⟩ := hev.exists
  exact ⟨(e, 1), he⟩

/-- the limit point `P0 = (0, i/k)` lies in `closure (Om96J F)` (curve `(eps^2, i/k + eps)`). -/
theorem limit_mem96J (c : WCtx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hD : 0 < D96J x) :
    (0, ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫) ∈ closure (Om96J F) := by
  obtain ⟨-, -, hAB, hAC, hBC0, -, -, hCC⟩ := gm_pos83_c c
  have hl := l96_posJ c hQ
  have hz := z2_C_neg96J c hD
  rw [z2_gram] at hz
  dsimp only at hz
  have hBC : q83BC x < 0 := by linarith
  have hAB' : ⟪x 2 - x 1, x 0 - x 1⟫ = q83AB x := (real_inner_comm _ _).symm
  have hBC' : ⟪x 2 - x 1, x 6 - x 1⟫ = q83BC x := rfl
  rw [hAB', hBC']
  set X := q83AB x / q83BC x with hXdef
  have hX0 : 0 ≤ X := div_nonneg_of_nonpos hAB hBC.le
  have hX1 : X < 1 := (div_lt_one_of_neg hBC).2 (by linarith)
  have hXBC : X * q83BC x = q83AB x := div_mul_cancel₀ _ hBC.ne
  have s2 : ⟪F.N 2, Tp x (0, X)⟫ < 0 := facet_P96J _ x hX0 hX1 (n2A_pos F) (n2_01J c).le
  have s3 : ⟪F.N 3, Tp x (0, X)⟫ < 0 := facet_P96J _ x hX0 hX1 (n3A_pos91 F) (n3_01J c).le
  have s4 : ⟪F.N 4, Tp x (0, X)⟫ < 0 := facet_P96J _ x hX0 hX1 (n4A_pos F) (n4_01J c).le
  have s6 : ⟪F.N 6, Tp x (0, X)⟫ < 0 := facet_P96J _ x hX0 hX1 (n6A_pos96J c h1t) (n6_01J c h1t).le
  have hγ : Continuous fun e : ℝ => ((e ^ 2 : ℝ), X + e) := by fun_prop
  have hpos : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ∈ Set.Ioi (0:ℝ) := eventually_mem_nhdsWithin
  have eL : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ^ 2 - l96J x < 0 :=
    ev_lt0J (g := fun e : ℝ => e ^ 2 - l96J x) (by fun_prop) (by norm_num; exact hl)
  have e2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 2, Tp x (e ^ 2, X + e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) hγ (by simpa using s2)
  have e3 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 3, Tp x (e ^ 2, X + e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) hγ (by simpa using s3)
  have e4 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 4, Tp x (e ^ 2, X + e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) hγ (by simpa using s4)
  have e6 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 6, Tp x (e ^ 2, X + e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) hγ (by simpa using s6)
  have g1 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), q83B x * e + q83BC x < 0 :=
    ev_lt0J (g := fun e : ℝ => q83B x * e + q83BC x) (by fun_prop) (by simpa using hBC)
  have g2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < q83BC x * e + q83C x :=
    ev_gt96J (g := fun e : ℝ => q83BC x * e + q83C x) (by fun_prop) (by simpa using hCC)
  have hev : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ((e ^ 2 : ℝ), X + e) ∈ Om96J F := by
    filter_upwards [hpos, eL, e2, e3, e4, e6, g1, g2] with e he hL h2 h3 h4 h6 hg1 hg2
    have he' : 0 < e := he
    have hz2 : ⟪x 2 - x 1, Tp x (e ^ 2, X + e)⟫ < 0 := by
      rw [z2_gram]
      show -q83AB x + e ^ 2 * q83B x + (X + e) * q83BC x < 0
      nlinarith [mul_neg_of_pos_of_neg he' hg1]
    have hz6 : -⟪x 6 - x 1, Tp x (e ^ 2, X + e)⟫ < 0 := by
      rw [z6_gram]
      show -(-q83AC x + e ^ 2 * q83BC x + (X + e) * q83C x) < 0
      nlinarith [mul_pos he' hg2, mul_nonneg hX0 hCC.le]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hL⟩, h2⟩, h3⟩, h4⟩, h6⟩, hz2⟩, hz6⟩
    · show -e ^ 2 < 0; nlinarith [pow_pos he' 2]
    · show -(X + e) < 0; linarith
  refine mem_closure_of_tendsto (b := nhdsWithin (0:ℝ) (Set.Ioi 0)) (f := fun e : ℝ => ((e ^ 2 : ℝ), X + e)) ?_ hev
  have := (hγ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  simpa using this

/-- 2c finish: `g3(P0) >= 0` -/
theorem limit96J (c : WCtx x F s t) (h1t : 1 ≤ t) (hL : ¬ Gen.LexAny F)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hD : 0 < D96J x) :
    0 ≤ g96J x (0, ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫) := by
  obtain ⟨p0, hp0, hf0, hg0⟩ := start96J c h1t hQ hD
  have hnn := g_nonneg (Om96_openJ F) (Om96_convexJ F) (inner_Tp_aff (F.N 8) x) (inner_Tp_aff (x 3 - x 2) x)
    (sign_prod96J c hL) hp0 hf0 hg0 (no_coincide96J F (neg_prod96J c hQ))
  have hcl : closure (Om96J F) ⊆ {q | 0 ≤ g96J x q} :=
    closure_minimal (fun q hq => hnn q hq) (isClosed_le continuous_const (inner_Tp_aff (x 3 - x 2) x).cont)
  exact hcl (limit_mem96J c h1t hQ hD)

/-- the view `Tp x (0, r)` times `Z = p + m + h`, in the frame `W, x0 - x2, x6 - x2` -/
theorem ZT_rep96J (F : S0xFac 9 s0x_S24 x) (r : ℝ) :
    ((sdOf x).p + (sdOf x).m + (sdOf x).h) • Tp x (0, r) =
      (r - 1) • WallEdges.Wv x + (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p)) • (x 0 - x 2) +
        (((sdOf x).p + (sdOf x).m + (sdOf x).h) * r - (r - 1) * (sdOf x).h) • (x 6 - x 2) := by
  have hv : ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) := by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module
  have e : Tp x (0, r) = -(x 0 - x 2) + r • (x 6 - x 2) + (r - 1) • (x 2 - x 1) := by
    simp only [Tp]; module
  rw [e, smul_add, smul_add, smul_comm _ (r - 1) (x 2 - x 1), hv]
  module

theorem x3_rep96J : x 3 - x 2 = (1:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) +
    (sdOf x).lam • (x 6 - x 2) := by
  rw [hT5]; simp [sdOf]

/-- (14): `D <= lam (m/d0 - sigma)` from `g3(P0) >= 0` (eliminate `J.T0` between `z2 = 0` and the zero B coordinate:
`(m - sigma d0) w0 + d0 D e0 = 0`, `e0 = z6(T0) > 0`, `w0 + lam e0 >= 0`, `m >= sigma d0`). -/
theorem D_bound96J (c : WCtx x F s t) (h1t : 1 ≤ t) (hL : ¬ Gen.LexAny F)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hD : 0 < D96J x) :
    D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)) := by
  have a := scA_of_c c
  have c8 := sc8_of_g c
  have hDD := DD_pos F
  have hO := (A54.wd_of A54.psiPos c.N).H.hO
  have hAB : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hO.1
  have hAC : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.1
  have hBC : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hZp : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  -- k > 0
  have hz2C := z2_C96J c
  have hBCneg : ⟪x 2 - x 1, x 6 - x 1⟫ < 0 := by
    have h1 : 0 < DD x * D96J x := mul_pos hDD hD
    have h2 : ⟪x 2 - x 1, Tp x (0, 1)⟫ < 0 := z2_C_neg96J c hD
    have : ⟪x 2 - x 1, Tp x (0, 1)⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 0 - x 1⟫ := by
      simp only [Tp, inner_add_right, inner_neg_right, real_inner_smul_right]; ring
    have hc := real_inner_comm (x 2 - x 1) (x 0 - x 1)
    linarith
  set r := ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫ with hr
  have hr0 : 0 ≤ r := div_nonneg_of_nonpos (by rw [real_inner_comm]; exact hAB) hBCneg.le
  have hg3 := limit96J c h1t hL hQ hD
  rw [← hr] at hg3
  have hT : Tp x (0, r) = -(x 0 - x 1) + r • (x 6 - x 1) := by simp only [Tp]; module
  have hrb : r * ⟪x 2 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 0 - x 1⟫ := by
    rw [hr]; exact div_mul_cancel₀ _ hBCneg.ne
  have hz2 : ⟪x 2 - x 1, Tp x (0, r)⟫ = 0 := by
    rw [hT, inner_add_right, inner_neg_right, real_inner_smul_right, hrb]
    ring
  have hAA' : ⟪x 0 - x 1, x 3 - x 2⟫ = (sdOf x).p * ⟪x 0 - x 1, x 0 - x 1⟫ +
      ((sdOf x).m - (sdOf x).lam) * ⟪x 0 - x 1, x 2 - x 1⟫ + ((sdOf x).h + (sdOf x).lam) * ⟪x 0 - x 1, x 6 - x 1⟫ := by
    have e : x 3 - x 2 = (sdOf x).p • (x 0 - x 1) + ((sdOf x).m - (sdOf x).lam) • (x 2 - x 1) +
        ((sdOf x).h + (sdOf x).lam) • (x 6 - x 1) := by
      rw [hT5, WallEdges.Wv_rep F]; simp only [sdOf, pp]; module
    rw [e]; simp only [inner_add_right, real_inner_smul_right]
  have he0 : 0 < ⟪x 6 - x 1, Tp x (0, r)⟫ := by
    rw [hT, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_comm (x 0 - x 1)]
    by_contra hn
    push Not at hn
    have hrY := mul_nonneg hr0 hY.le
    have h1 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0 := by linarith
    have h2 : r * ⟪x 6 - x 1, x 6 - x 1⟫ = 0 := by linarith
    have h3 : r = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h hY.ne'
    have h4 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0 := by
      rw [real_inner_comm, ← hrb, h3]; ring
    have hg3' : ⟪x 3 - x 2, Tp x (0, r)⟫ = -(⟪x 0 - x 1, x 3 - x 2⟫) + r * ⟪x 3 - x 2, x 6 - x 1⟫ := by
      rw [hT, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_comm]
    have : ⟪x 3 - x 2, Tp x (0, r)⟫ = -((sdOf x).p * ⟪x 0 - x 1, x 0 - x 1⟫) := by
      rw [hg3', h3, hAA', h1, h4]; ring
    have := mul_pos a.hp hg
    simp only [g96J] at hg3
    linarith
  -- the frame computation
  have hrep := ZT_rep96J F r
  have hB := (show ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module)
  have hx3 := x3_rep96J (x := x)
  have hdl := dlt_zero_c c
  have hch := hcDD_g c
  have gB := gI F 1 (-(sdOf x).p) (-(sdOf x).h) (r - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * r - (r - 1) * (sdOf x).h)
  rw [← hB, ← hrep, real_inner_smul_left, real_inner_smul_right, hz2] at gB
  have gG := gI F 1 0 (sdOf x).lam (r - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * r - (r - 1) * (sdOf x).h)
  rw [← hx3, ← hrep, real_inner_smul_right] at gG
  have gE := gI F 0 0 1 (r - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (r - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * r - (r - 1) * (sdOf x).h)
  have hEE : (0:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (1:ℝ) • (x 6 - x 2) = x 6 - x 1 - (x 2 - x 1) := by
    module
  rw [hEE, ← hrep, inner_sub_left, real_inner_smul_right, real_inner_smul_right, hz2] at gE
  have eQ := a.eQ
  have eP := a.eP
  have hQd : QQ x = (sdOf x).p * (sdOf x).d0 * PP x := by
    have h1 : (sdOf x).Q = QQ x / DD x := rfl
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [h1, h2] at eQ
    field_simp at eQ; linarith
  have hPP : PP x = (sdOf x).P * DD x := by
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [h2]; field_simp
  have hθ : WallEdges.chi x = (sdOf x).θ * DD x := hch
  have hDdef : D96J x * DD x = (sdOf x).h * (1 - (sdOf x).θ) * DD x -
      (sdOf x).p * (PP x - (sdOf x).θ * (1 - (sdOf x).θ) * DD x) := by
    unfold D96J
    have : (sdOf x).R0 = (sdOf x).P - (sdOf x).θ * (1 - (sdOf x).θ) := by linarith
    rw [this, hPP]; ring
  have hth : th x = (sdOf x).θ := rfl
  have hg3' : 0 ≤ ⟪x 3 - x 2, Tp x (0, r)⟫ := hg3
  have hc1 := c8.c1
  have hd0 := a.hd0
  have hZp' := hZp
  rw [hdl, hθ, hth] at gB gG gE
  generalize (sdOf x).p = p at *
  generalize (sdOf x).m = m at *
  generalize (sdOf x).h = h at *
  generalize (sdOf x).θ = θ at *
  generalize (sdOf x).lam = lam at *
  generalize (sdOf x).d0 = d0 at *
  generalize QQ x = QQ at *
  generalize PP x = PP at *
  generalize DD x = DD at *
  generalize D96J x = D at *
  generalize ⟪x 6 - x 1, Tp x (0, r)⟫ = e0 at *
  generalize ⟪x 3 - x 2, Tp x (0, r)⟫ = g3 at *
  have R1 : (m - (1 - θ) * d0) * ((r - 1) * QQ) + d0 * ((h * (1 - θ) * DD - p * (PP - θ * (1 - θ) * DD)) *
      (((p + m + h) * r - (r - 1) * h) - (p + m + h + (r - 1) * p) * θ)) = 0 := by
    linear_combination (d0 * (1 - θ)) * gB + (m * (r - 1)) * hQd
  have hE : (p + m + h) * e0 = DD * (((p + m + h) * r - (r - 1) * h) - (p + m + h + (r - 1) * p) * θ) := by
    linear_combination gE
  have hK : (m - (1 - θ) * d0) * ((r - 1) * QQ) + d0 * D * ((p + m + h) * e0) = 0 := by
    linear_combination R1 + (d0 * D) * hE + (d0 * (((p + m + h) * r - (r - 1) * h) -
      (p + m + h + (r - 1) * p) * θ)) * hDdef
  have R2 : (p + m + h) * g3 = (r - 1) * QQ + lam * ((p + m + h) * e0) := by
    linear_combination gG - lam * gE
  have hu : 0 ≤ m - (1 - θ) * d0 := by linarith
  have hZe : 0 < (p + m + h) * e0 := mul_pos hZp' he0
  have h5 : 0 ≤ (m - (1 - θ) * d0) * ((p + m + h) * g3) := mul_nonneg hu (mul_nonneg hZp'.le hg3')
  have h6 : 0 ≤ ((p + m + h) * e0) * (lam * (m - (1 - θ) * d0) - d0 * D) := by
    have : ((p + m + h) * e0) * (lam * (m - (1 - θ) * d0) - d0 * D) =
        (m - (1 - θ) * d0) * ((p + m + h) * g3) := by
      rw [R2]; linear_combination (-1:ℝ) * hK
    rw [this]; exact h5
  have h7 : 0 ≤ lam * (m - (1 - θ) * d0) - d0 * D := by
    exact (mul_nonneg_iff_of_pos_left hZe).1 h6
  rw [show lam * (m / d0 - (1 - θ)) = lam * (m - (1 - θ) * d0) / d0 by field_simp, le_div_iff₀ hd0]
  linarith

theorem endpoint_signs0_g (c : WCtx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    ⟪F.N 3, Tw x (L0' (sdOf x))⟫ < 0 ∧ ⟪F.N 4, Tw x (L0' (sdOf x))⟫ = 0 ∧ ⟪F.N 6, Tw x (L0' (sdOf x))⟫ < 0 ∧
    ⟪F.N 2, Tw x (L0' (sdOf x))⟫ < 0 := by
  have a := scA_of_c c
  have hLp := L0_pos_g c hQ
  have hLv := Lv_lt_g c
  exact ⟨n3Tw_g c hLv, n4Tw_g c _, n6Tw_g c h1t hLv, n2Tw_g c hLp.le⟩


set_option maxHeartbeats 1600000 in
/-- A92 (21): `D' < l' p θ` for `V <= U` (pure scalars). -/
theorem fb21_g {p m h θ lam d0 R0 u v0 R Q D : ℝ} (hp : 0 < p) (hm : 0 < m) (hh : 0 < h)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hu1 : 1 ≤ u) (hv0 : 0 < v0) (e1 : (1 - lam) / u + lam / v0 = 1) (hRv : v0 ≤ R)
    (hD : D = h * (1 - θ) - p * R0) (hDb : D ≤ lam * (m / d0 - (1 - θ)))
    (k3 : m * u ≤ p * d0 * (R0 + (1 - θ))) (hpu : p ≤ u) (hQ : Q ≤ lam * (θ - lam))
    (Qmu : m * u * θ ≤ Q) (Qh : h * R * (1 - θ) ≤ Q) (hlt : lam < θ) : D < (lam - m) * θ := by
  have hu0 : 0 < u := by linarith
  have hσ : 0 < 1 - θ := by linarith
  have hη : 0 < u - (1 - lam) := by linarith
  have hR0 : 0 < R := by linarith
  have e1' : (1 - lam) * v0 + lam * u = u * v0 := by field_simp at e1; linarith
  have hmu : 0 < m * u * θ := by positivity
  have hml : m < lam := by
    by_contra hge; push Not at hge
    linarith only [Qmu, hQ, mul_pos hl0 hl0, mul_nonneg hθ0.le (sub_nonneg.2 hge), mul_nonneg (mul_nonneg hθ0.le hm.le) (sub_nonneg.2 hu1)]
  -- (A) (u + lam) D <= lam h sigma
  have hDd : D * d0 ≤ lam * (m - (1 - θ) * d0) := by
    have := mul_le_mul_of_nonneg_right hDb hd0.le
    have e : lam * (m / d0 - (1 - θ)) * d0 = lam * (m - (1 - θ) * d0) := by field_simp
    linarith
  have s1 : u * (m - (1 - θ) * d0) ≤ p * d0 * R0 := by
    linarith only [k3, mul_nonneg (mul_nonneg hσ.le hd0.le) (sub_nonneg.2 hpu)]
  have s2 : u * D ≤ lam * (p * R0) := by
    have h1 : d0 * (u * D) ≤ d0 * (lam * (p * R0)) := by
      linarith only [mul_le_mul_of_nonneg_left hDd hu0.le, mul_le_mul_of_nonneg_left s1 hl0.le]
    exact le_of_mul_le_mul_left h1 hd0
  have sA : (u + lam) * D ≤ lam * (h * (1 - θ)) := by
    have : p * R0 = h * (1 - θ) - D := by rw [hD]; ring
    rw [this] at s2; linarith only [s2]
  -- (C)
  have sC : (u + lam) * D * R ≤ lam * (lam * (θ - lam)) := by
    have h1 := mul_le_mul_of_nonneg_right sA hR0.le
    linarith only [h1, mul_le_mul_of_nonneg_left Qh hl0.le, mul_le_mul_of_nonneg_left hQ hl0.le]
  have sB : lam * u ≤ R * (u - (1 - lam)) := by
    linarith only [e1', mul_le_mul_of_nonneg_right hRv hη.le]
  have hmain : u * (lam - m) * θ ≥ lam * (θ * (u - 1) + lam) := by linarith only [Qmu, hQ]
  have hkey : (θ - lam) * (u - (1 - lam)) < (u + lam) * (θ * (u - 1) + lam) := by
    have e : (u + lam) * (θ * (u - 1) + lam) - (θ - lam) * (u - (1 - lam)) =
        θ * (u - 1) ^ 2 + 2 * lam * (u - 1) + lam * θ * (u - 1) + lam * (1 - θ) + 2 * lam ^ 2 := by ring
    have h1 : 0 ≤ θ * (u - 1) ^ 2 := by positivity
    have h2 : 0 ≤ lam * (u - 1) := mul_nonneg hl0.le (sub_nonneg.2 hu1)
    have h3 : 0 ≤ lam * θ * (u - 1) := mul_nonneg (mul_nonneg hl0.le hθ0.le) (sub_nonneg.2 hu1)
    have h4 : 0 < lam * (1 - θ) := mul_pos hl0 hσ
    have h5 : 0 < lam ^ 2 := by positivity
    linarith
  rcases le_or_gt D 0 with hD0 | hD0
  · linarith [mul_pos (sub_pos.2 hml) hθ0]
  · have h2 : (u + lam) * D * (R * (u - (1 - lam))) ≤ lam * (lam * (θ - lam)) * (u - (1 - lam)) := by
      have := mul_le_mul_of_nonneg_right sC hη.le
      linarith only [this]
    have hUD : 0 < (u + lam) * D := mul_pos (by linarith) hD0
    have h3 : (u + lam) * D * (lam * u) ≤ (u + lam) * D * (R * (u - (1 - lam))) :=
      mul_le_mul_of_nonneg_left sB hUD.le
    have h4 : (u + lam) * D * u ≤ lam * ((θ - lam) * (u - (1 - lam))) := by
      have h5 : lam * ((u + lam) * D * u) ≤ lam * (lam * ((θ - lam) * (u - (1 - lam)))) := by linarith only [h2, h3]
      exact le_of_mul_le_mul_left h5 hl0
    have h6 : (u + lam) * (D * u) < (u + lam) * (lam * (θ * (u - 1) + lam)) := by
      have := mul_lt_mul_of_pos_left hkey hl0
      linarith only [this, h4]
    have h7 : D * u < lam * (θ * (u - 1) + lam) := lt_of_mul_lt_mul_left h6 (by linarith)
    have h8 : D * u < u * ((lam - m) * θ) := by linarith only [h7, hmain]
    exact lt_of_mul_lt_mul_left (by linarith [h8] : u * D < u * ((lam - m) * θ)) hu0.le

/-- tangent bound `p <= y*` in the form `p ((1 - θ) v0 + θ u) <= u v0` (`V <= U` version of `A96.tang96`) -/
theorem tang_g (c : WCtx x F s t) : (sdOf x).p * ((1 - (sdOf x).θ) * (sdOf x).v0 + (sdOf x).θ * (sdOf x).u) ≤
    (sdOf x).u * (sdOf x).v0 := by
  have W := A54.wd_of A54.psiPos c.N
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have hae : ⟪F.N 3, x 6 - x 2⟫ < ⟪F.N 3, x 0 - x 2⟫ := en_a3e F
  have he : ⟪F.N 3, x 6 - x 2⟫ ≤ 0 := c.hV
  have hom := en_om F
  have hua := en_ua W
  have hl0 := W.H.lamp
  have hl1 := W.H.lam1
  have hth0 := A54.th_pos W
  have hth1 := A54.th_lt W
  set a := ⟪F.N 3, x 0 - x 2⟫ with ha_def
  set e := ⟪F.N 3, x 6 - x 2⟫ with he_def
  have hu : enU x = (a - WallEdges.lam x * e) / a := by
    rw [eq_div_iff ha.ne']; rw [hom] at hua; linarith
  have hae' : 0 < a - e := by linarith
  have hd : enU x - (1 - WallEdges.lam x) = WallEdges.lam x * (a - e) / a := by rw [hu]; field_simp; ring
  have hae2 : 0 < a - WallEdges.lam x * e := by nlinarith [mul_nonneg hl0.le (neg_nonneg.2 he)]
  have hae3 : 0 < a - th x * e := by nlinarith [mul_nonneg hth0.le (neg_nonneg.2 he)]
  have hv0 : WallEdges.lam x * enU x / (enU x - (1 - WallEdges.lam x)) = (a - WallEdges.lam x * e) / (a - e) := by
    rw [hd, hu]
    field_simp
  have hys : ys F = (a - WallEdges.lam x * e) / (a - th x * e) := by
    unfold ys s3 Jv sJ
    rw [inner_sub_right, real_inner_smul_right, hom]
  have hpy : pp x * (a - th x * e) ≤ a - WallEdges.lam x * e := by
    have : pp x ≤ (a - WallEdges.lam x * e) / (a - th x * e) := by rw [← hys]; exact c.R.1
    rwa [le_div_iff₀ hae3] at this
  show pp x * ((1 - th x) * (WallEdges.lam x * enU x / (enU x - (1 - WallEdges.lam x))) + th x * enU x) ≤
    enU x * (WallEdges.lam x * enU x / (enU x - (1 - WallEdges.lam x)))
  rw [hv0, hu]
  have key : (a - WallEdges.lam x * e) / a * ((a - WallEdges.lam x * e) / (a - e)) -
      pp x * ((1 - th x) * ((a - WallEdges.lam x * e) / (a - e)) + th x * ((a - WallEdges.lam x * e) / a)) =
      (a - WallEdges.lam x * e) * ((a - WallEdges.lam x * e) - pp x * (a - th x * e)) / (a * (a - e)) := by
    field_simp; ring
  have : 0 ≤ (a - WallEdges.lam x * e) * ((a - WallEdges.lam x * e) - pp x * (a - th x * e)) / (a * (a - e)) :=
    div_nonneg (mul_nonneg hae2.le (by linarith)) (mul_pos ha hae').le
  linarith

theorem hlt_g (c : WCtx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ))) :
    D96J x < l96J x * ((sdOf x).p * (sdOf x).θ + (sdOf x).h) := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have k3 := sc10_k3_c c
  have k4 := (sc10_k4k12_c c).1
  have tg := tang_g c
  have hl0 : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
  have hRv : (sdOf x).v0 ≤ (sdOf x).R := by
    rw [b.e2]; have : 0 ≤ (sdOf x).κ / (sdOf x).u := div_nonneg a.hκ0 (by linarith [b.hu1])
    nlinarith [b.hv0]
  have hpu : (sdOf x).p ≤ (sdOf x).u := by
    have h1 : (sdOf x).v0 ≤ (1 - (sdOf x).θ) * (sdOf x).v0 + (sdOf x).θ * (sdOf x).u := by
      nlinarith [mul_nonneg a.hθ0.le (show 0 ≤ (sdOf x).u - (sdOf x).v0 by linarith [b.hu1, b.hv01])]
    have h2 : (sdOf x).p * (sdOf x).v0 ≤ (sdOf x).u * (sdOf x).v0 := by
      nlinarith [mul_le_mul_of_nonneg_left h1 a.hp.le]
    exact le_of_mul_le_mul_right h2 b.hv0
  have Qmu := Qmu_c a k3
  have Qh := Qh_c a k4
  have hlt : (sdOf x).lam < (sdOf x).θ := by
    by_contra hge; push Not at hge
    have : 0 < (sdOf x).m * (sdOf x).u * (sdOf x).θ :=
      mul_pos (mul_pos a.hm (by linarith [b.hu1])) a.hθ0
    nlinarith [mul_nonneg hl0.le (sub_nonneg.2 hge)]
  have key : D96J x < ((sdOf x).lam - (sdOf x).m) * (sdOf x).θ := fb21_g (D := D96J x) a.hp a.hm a.hh a.hθ0 a.hθ1 a.hd0 hl0 a.hl1 b.hu1 b.hv0 b.e1 hRv rfl hDb k3 hpu hQ Qmu Qh hlt
  have hpl : (sdOf x).p * l96J x = (sdOf x).lam - (sdOf x).m := by
    unfold l96J; have := a.hp.ne'; field_simp
  have hlp : 0 < l96J x := l96_posJ c hQ
  have : l96J x * ((sdOf x).p * (sdOf x).θ + (sdOf x).h) = ((sdOf x).lam - (sdOf x).m) * (sdOf x).θ +
      l96J x * (sdOf x).h := by rw [← hpl]; ring
  rw [this]
  nlinarith [mul_pos hlp a.hh]

set_option maxHeartbeats 1600000 in
/-- the split on rim `1-2-3-4-6`, base `61`, corner `2`, pattern `{5,7,8}` up, view `R = -xs A + y B + f C` with a
tie in `n4` (tilt `x1 - x0`) and in the `23` rise (same tilt). -/
theorem split12346nJ (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1))
    (n2 : ⟪F.N 2, R⟫ < 0) (n3 : ⟪F.N 3, R⟫ < 0) (n4 : ⟪F.N 4, R⟫ ≤ 0) (n6 : ⟪F.N 6, R⟫ < 0)
    (n8 : 0 < ⟪F.N 8, R⟫)
    (z2 : 0 < ⟪x 2 - x 1, R⟫) (z3 : 0 < ⟪x 3 - x 2, R⟫) (z4 : 0 < ⟪x 4 - x 2, R⟫)
    (z6 : 0 < ⟪x 6 - x 2, R⟫)
    (r23 : Yf x 3 0 * y + (Yf x 3 1 - 1) * xs ≤ 0) (hq : Yf x 3 1 < 1)
    (r34 : (Yf x 4 0 - Yf x 3 0) * y + (Yf x 4 1 - Yf x 3 1) * xs < 0) : Gen.SplitAny F := by
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F hx hy hf (A581.n7_tilt F (B17Bridge.w_pos hCR)) hR
  obtain ⟨ha, hb, -⟩ := O38Pencil.yf_pos' F 4 (by decide)
  have hΔ : Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := Minimality.T24.FacetCap.frameJ_ne F
  set Δ := Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) with hΔdef
  have hΔ2 : 0 < Δ * Δ := mul_self_pos.2 hΔ
  have hRc : R = capView x (-xs) y f := by rw [hR]; rfl
  have hd1 : x 1 - x 0 = capView x (-1) 0 0 := by unfold capView; module
  have e12 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have e23 : x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1) • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, B17Bridge.hxY F 3]; module
  have e34 : x 4 - x 3 = (Yf x 4 0 - Yf x 3 0) • (x 0 - x 1) + (Yf x 4 1 - Yf x 3 1) • (x 2 - x 1) +
      (Yf x 4 2 - Yf x 3 2) • (x 6 - x 1) := by
    rw [show x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) by abel, B17Bridge.hxY F 4, B17Bridge.hxY F 3]; module
  have e46 : x 6 - x 4 = (-Yf x 4 0) • (x 0 - x 1) + (-Yf x 4 1) • (x 2 - x 1) + (1 - Yf x 4 2) • (x 6 - x 1) := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, B17Bridge.hxY F 4]; module
  have d12R : Minimality.det3 (x 2 - x 1) (x 1 - x 6) R = (0 * y - 1 * (-xs)) * Δ := by
    rw [hRc, e12]; exact A50.hgt _ _ _ _ _ _
  have d23R : Minimality.det3 (x 3 - x 2) (x 1 - x 6) R = (Yf x 3 0 * y - (Yf x 3 1 - 1) * (-xs)) * Δ := by
    rw [hRc, e23]; exact A50.hgt _ _ _ _ _ _
  have d23d : Minimality.det3 (x 3 - x 2) (x 1 - x 6) (x 1 - x 0) = (Yf x 3 0 * 0 - (Yf x 3 1 - 1) * (-1)) * Δ := by
    rw [hd1, e23]; exact A50.hgt _ _ _ _ _ _
  have d34R : Minimality.det3 (x 4 - x 3) (x 1 - x 6) R =
      ((Yf x 4 0 - Yf x 3 0) * y - (Yf x 4 1 - Yf x 3 1) * (-xs)) * Δ := by
    rw [hRc, e34]; exact A50.hgt _ _ _ _ _ _
  have d46R : Minimality.det3 (x 6 - x 4) (x 1 - x 6) R = ((-Yf x 4 0) * y - (-Yf x 4 1) * (-xs)) * Δ := by
    rw [hRc, e46]; exact A50.hgt _ _ _ _ _ _
  have n4d : ⟪F.N 4, x 1 - x 0⟫ < 0 := by
    rw [F.inner_sub 4 1 0, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]
  have hfac : ∀ t : Fin 9, LexPos3 (if A50.pat12346 t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
      (if A50.pat12346 t then ⟪F.N t, x 1 - x 0⟫ else -⟪F.N t, x 1 - x 0⟫)
      (if A50.pat12346 t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
    intro t
    fin_cases t
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · rcases n4.lt_or_eq with h4 | h4
      · exact Or.inl (by simp [A50.pat12346]; linarith)
      · exact Or.inr ⟨by simp [A50.pat12346, h4], Or.inl (by simp [A50.pat12346]; linarith)⟩
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
  have hbase : x (A49.c12346 (4 + 1)) - x (A49.c12346 4) = x 1 - x 6 := rfl
  set σ : ℝ := -Δ with hσ
  refine Gen.splitAny_of_lex3 F (by norm_num) A49.c12346 A49.c12346_inj A50.pat12346 A50.cyc12346_ok
    R (x 1 - x 0) (0 : ℝ³) hfac 4 1 (by decide) (by decide) σ ?_
  intro i hi j hj hjc
  rcases A50.rows12346 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · refine A50.row_mk3 _ _ _ _ σ (-1) (dep := x 1 - x 2) (E := x 2 - x 1)
      (Or.inl (by
        have : ⟪x 1 - x 2, R⟫ = -⟪x 2 - x 1, R⟫ := by
          rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_left]
        rw [this]; linarith)) (Or.inl ?_)
    rw [hbase, d12R, hσ]; nlinarith [mul_pos hx hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 3 - x 2) (E := x 3 - x 2) (Or.inl (by linarith)) ?_
    refine A50.lex_nn2 _ _ _ ?_ ?_
    · rw [hbase, d23R, hσ]; nlinarith [mul_nonneg (neg_nonneg.2 r23) hΔ2.le]
    · rw [hbase, d23d, hσ]; nlinarith [mul_pos (sub_pos.2 hq) hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 3 - x 2) (E := x 4 - x 3) (Or.inl (by linarith)) (Or.inl ?_)
    rw [hbase, d34R, hσ]; linarith [mul_pos (neg_pos.2 r34) hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 4 - x 2) (E := x 4 - x 3) (Or.inl (by linarith)) (Or.inl ?_)
    rw [hbase, d34R, hσ]; linarith [mul_pos (neg_pos.2 r34) hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 4 - x 2) (E := x 6 - x 4) (Or.inl (by linarith)) (Or.inl ?_)
    rw [hbase, d46R, hσ]; nlinarith [mul_pos (add_pos (mul_pos ha hy) (mul_pos hb hx)) hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 6 - x 2) (E := x 6 - x 4) (Or.inl (by linarith)) (Or.inl ?_)
    rw [hbase, d46R, hσ]; nlinarith [mul_pos (add_pos (mul_pos ha hy) (mul_pos hb hx)) hΔ2]


/-! ## 3c: from strict depths at `T*` to a split -/

def rim2361J : ZMod 4 → Fin 7 := ![2, 3, 6, 1]
theorem rim2361_injJ : Function.Injective rim2361J := by decide

/-- closer (c): `n8 < 0`, `z2 > 0`, `z3 > z2`, `z6 > z1`: rim `2-3-6-1` (rotation of `1236`), min at 1 -/
theorem closer_c96J (c : WCtx x F s t) (q : ℝ × ℝ) (hX : 0 < q.2) (hY : 0 < q.1)
    (n2 : ⟪F.N 2, Tp x q⟫ < 0) (n3 : ⟪F.N 3, Tp x q⟫ < 0) (n4 : ⟪F.N 4, Tp x q⟫ < 0)
    (n6 : ⟪F.N 6, Tp x q⟫ < 0) (n8 : ⟪F.N 8, Tp x q⟫ < 0)
    (z2 : 0 < ⟪x 2 - x 1, Tp x q⟫) (z3 : 0 < ⟪x 3 - x 2, Tp x q⟫) (z6 : 0 < ⟪x 6 - x 2, Tp x q⟫) :
    Gen.LexAny F := by
  have hW : Tp x q = -(1:ℝ) • (x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1) := by simp [Tp]
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F one_pos hY hX
    (A581.n7_tilt F (B17Bridge.w_pos c.N.1)) hW
  refine ⟨4, inferInstance, rim2361J, {5, 7}, {0, 1, 2, 3, 4, 6, 8}, Tp x q, 0, 0, by norm_num,
    rim2361_injJ, by decide, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl n5
    · exact Or.inl n7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by linarith)
  · have := robUniLex_four (fun i => ⟪x (rim2361J i), Tp x q⟫) ?_ ?_ ?_
    · simpa using this
    · simp only [inner_sub_left] at z2
      show ⟪x 1, Tp x q⟫ < ⟪x 2, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z3
      show ⟪x 2, Tp x q⟫ < ⟪x 3, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z2 z6
      show ⟪x 1, Tp x q⟫ < ⟪x 6, Tp x q⟫
      linarith

/-- `r34` at `y = l`, `xs = 1`, and `r23`, `hq` -/
theorem rises96J (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    Yf x 3 0 * l96J x + (Yf x 3 1 - 1) * 1 ≤ 0 ∧ Yf x 3 1 < 1 ∧
    (Yf x 4 0 - Yf x 3 0) * l96J x + (Yf x 4 1 - Yf x 3 1) * 1 < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have a := scA_of_c c
  have b := reg2_of_c c
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hlm := lm_pos_g c hQ
  obtain ⟨y30, y31, -⟩ := Minimality.TailK1aClose.yf_obl F 3
  obtain ⟨y40, y41, -⟩ := Minimality.TailK1aClose.yf_obl F 4
  have hq3 : Yf x 3 1 = 1 - ((sdOf x).lam - (sdOf x).m) := by
    rw [y31]; show oblX2 x 3 = 1 - (WallEdges.lam x - WallEdges.mm x); unfold WallEdges.mm; ring
  have hp3 : Yf x 3 0 = (sdOf x).p := by rw [y30]; rfl
  have hL4 : WallEdges.L4 x = (sdOf x).D4 * WallEdges.F4 x := by
    show _ = A54.D4 x * _; unfold A54.D4; field_simp
  have hK4 : WallEdges.K4 x = (sdOf x).κ * WallEdges.F4 x := by
    show _ = enKa x * _; unfold enKa; field_simp
  have ha4 : Yf x 4 0 = WallEdges.F4 x * ((sdOf x).p + (sdOf x).D4) := by
    rw [y40]
    have : oblX0 x 4 = WallEdges.F4 x * oblX0 x 3 + WallEdges.L4 x := by unfold WallEdges.L4; ring
    rw [this, hL4]; show _ = _ * (oblX0 x 3 + _); ring
  have hb4 : Yf x 4 1 = WallEdges.F4 x * ((sdOf x).m - (sdOf x).κ) := by
    rw [y41]
    have : oblX2 x 4 = WallEdges.F4 x * WallEdges.mm x - WallEdges.K4 x := by unfold WallEdges.K4; ring
    rw [this, hK4]; show _ = _ * (WallEdges.mm x - _); ring
  have hvD : 0 < (sdOf x).v + (sdOf x).D4 := by
    have hp := hF4
    rw [F4_eq_c c] at hp; exact one_div_pos.1 hp
  have hFv : WallEdges.F4 x * ((sdOf x).v + (sdOf x).D4) = 1 := by
    rw [F4_eq_c c]; field_simp
  have hD4 : 0 < (sdOf x).D4 := div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) hF4
  have hpl : (sdOf x).p * l96J x = (sdOf x).lam - (sdOf x).m := by
    unfold l96J; have := a.hp.ne'; field_simp
  have hl1 : l96J x < 1 := by
    unfold l96J; rw [div_lt_one a.hp]; exact lam_sub_m_lt_p_g c
  have hR := R_gt_lam_c a b
  refine ⟨?_, ?_, ?_⟩
  · rw [hp3, hq3]; linarith
  · rw [hq3]; linarith
  · rw [ha4, hb4, hp3, hq3]
    have key : (WallEdges.F4 x * ((sdOf x).p + (sdOf x).D4) - (sdOf x).p) * l96J x +
        (WallEdges.F4 x * ((sdOf x).m - (sdOf x).κ) - (1 - ((sdOf x).lam - (sdOf x).m))) * 1 =
        -(WallEdges.F4 x * (((sdOf x).v + (sdOf x).κ - (sdOf x).lam) + (sdOf x).D4 * (1 - l96J x))) := by
      linear_combination (WallEdges.F4 x - 1) * hpl + hFv
    rw [key]
    have : 0 < ((sdOf x).v + (sdOf x).κ - (sdOf x).lam) + (sdOf x).D4 * (1 - l96J x) := by
      have := a.eR; have := mul_pos hD4 (sub_pos.2 hl1); linarith
    linarith [mul_pos hF4 this]

theorem tp_sub96J (x : Fin 7 → ℝ³) (v : ℝ³) (y xs ε : ℝ) :
    ⟪v, Tp x (y, xs - ε)⟫ = ⟪v, Tp x (y, xs)⟫ - ε * ⟪v, x 6 - x 1⟫ := by
  rw [tp_inner, tp_inner]; simp only; ring

/-- glue: strict depths at `T* = Tp (l, xs0)` (`z2 = 0`) give a split, by moving to `xs0 - eps` -/
theorem split_of_tstar96J (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    {xs0 : ℝ} (hxs : 0 < xs0) (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96J x, xs0)⟫ = 0)
    (n2 : ⟪F.N 2, Tp x (l96J x, xs0)⟫ < 0) (n3 : ⟪F.N 3, Tp x (l96J x, xs0)⟫ < 0)
    (n4 : ⟪F.N 4, Tp x (l96J x, xs0)⟫ ≤ 0) (n6 : ⟪F.N 6, Tp x (l96J x, xs0)⟫ < 0)
    (d3 : 0 < ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫) (d4 : 0 < ⟪x 4 - x 2, Tp x (l96J x, xs0)⟫)
    (d6 : 0 < ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫) : Gen.SplitAny F := by
  have hL : ¬ Gen.LexAny F := c.N.1.2.1.1.2.2.2.1
  have hlpos : 0 < l96J x := div_pos (lm_pos_g c hQ) (scA_of_c c).hp
  obtain ⟨r23, hq, r34⟩ := rises96J c hQ
  have c8 : 0 < ⟪F.N 8, x 6 - x 1⟫ := by
    rw [F.inner_sub 8 6 1, F.zero 8 6 (by decide)]; linarith [F.neg 8 1 (by decide)]
  have c4 : 0 < ⟪F.N 4, x 6 - x 1⟫ := by
    rw [F.inner_sub 4 6 1, F.zero 4 6 (by decide)]; linarith [F.neg 4 1 (by decide)]
  have hev : ∀ᶠ ε in nhds (0:ℝ), 0 < xs0 - ε ∧ ⟪F.N 2, Tp x (l96J x, xs0 - ε)⟫ < 0 ∧
      ⟪F.N 3, Tp x (l96J x, xs0 - ε)⟫ < 0 ∧ ⟪F.N 6, Tp x (l96J x, xs0 - ε)⟫ < 0 ∧
      0 < ⟪x 3 - x 2, Tp x (l96J x, xs0 - ε)⟫ ∧ 0 < ⟪x 4 - x 2, Tp x (l96J x, xs0 - ε)⟫ ∧
      0 < ⟪x 6 - x 2, Tp x (l96J x, xs0 - ε)⟫ := by
    have cont : ∀ v : ℝ³, Continuous fun ε : ℝ => ⟪v, Tp x (l96J x, xs0 - ε)⟫ := by
      intro v; simp only [tp_inner]; fun_prop
    have e1 : ∀ v : ℝ³, ⟪v, Tp x (l96J x, xs0)⟫ < 0 → ∀ᶠ ε in nhds (0:ℝ), ⟪v, Tp x (l96J x, xs0 - ε)⟫ < 0 :=
      fun v h => ((cont v).tendsto 0).eventually_lt_const (by simpa using h)
    have e2 : ∀ v : ℝ³, 0 < ⟪v, Tp x (l96J x, xs0)⟫ → ∀ᶠ ε in nhds (0:ℝ), 0 < ⟪v, Tp x (l96J x, xs0 - ε)⟫ :=
      fun v h => ((cont v).tendsto 0).eventually_const_lt (by simpa using h)
    have e0 : ∀ᶠ ε in nhds (0:ℝ), 0 < xs0 - ε :=
      ((continuous_const.sub continuous_id).tendsto 0).eventually_const_lt (by simpa using hxs)
    exact e0.and ((e1 _ n2).and ((e1 _ n3).and ((e1 _ n6).and ((e2 _ d3).and ((e2 _ d4).and (e2 _ d6))))))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hat : ∀ ε : ℝ, 0 < ε → ε < δ →
      0 < xs0 - ε ∧ ⟪F.N 2, Tp x (l96J x, xs0 - ε)⟫ < 0 ∧ ⟪F.N 3, Tp x (l96J x, xs0 - ε)⟫ < 0 ∧
      ⟪F.N 4, Tp x (l96J x, xs0 - ε)⟫ < 0 ∧ ⟪F.N 6, Tp x (l96J x, xs0 - ε)⟫ < 0 ∧
      0 < ⟪x 2 - x 1, Tp x (l96J x, xs0 - ε)⟫ ∧ 0 < ⟪x 3 - x 2, Tp x (l96J x, xs0 - ε)⟫ ∧
      0 < ⟪x 4 - x 2, Tp x (l96J x, xs0 - ε)⟫ ∧ 0 < ⟪x 6 - x 2, Tp x (l96J x, xs0 - ε)⟫ := by
    intro ε hε hεδ
    obtain ⟨h0, h2, h3, h6, g3, g4, g6⟩ := hball (y := ε) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    refine ⟨h0, h2, h3, ?_, h6, ?_, g3, g4, g6⟩
    · rw [tp_sub96J]; nlinarith
    · rw [tp_sub96J, hz2]; nlinarith
  have hn8 : ∀ ε : ℝ, ⟪F.N 8, Tp x (l96J x, xs0 - ε)⟫ = ⟪F.N 8, Tp x (l96J x, xs0)⟫ - ε * ⟪F.N 8, x 6 - x 1⟫ :=
    fun ε => tp_sub96J x _ _ _ ε
  have split_at : ∀ ε : ℝ, 0 < ε → ε < δ → 0 < ⟪F.N 8, Tp x (l96J x, xs0 - ε)⟫ → Gen.SplitAny F := by
    intro ε hε hεδ h8
    obtain ⟨h0, h2, h3, h4, h6, z2, z3, z4, z6⟩ := hat ε hε hεδ
    refine split12346nJ F c.N.1 (xs := 1) (y := l96J x) (f := xs0 - ε) one_pos hlpos h0
      (R := Tp x (l96J x, xs0 - ε)) (by simp [Tp]) h2 h3 h4.le h6 h8 z2 z3 z4 z6 r23 hq r34
  by_cases h8 : ⟪F.N 8, Tp x (l96J x, xs0 - δ / 2)⟫ < 0
  · exfalso
    obtain ⟨h0, h2, h3, h4, h6, z2, z3, z4, z6⟩ := hat (δ / 2) (by linarith) (by linarith)
    exact hL (closer_c96J c _ h0 hlpos h2 h3 h4 h6 h8 z2 z3 z6)
  · push Not at h8
    refine split_at (δ / 4) (by linarith) (by linarith) ?_
    rw [hn8] at h8 ⊢
    nlinarith [mul_pos hδ c8]

/-! ## 3a: the point `T*` -/

/-- the `C`-coordinate of the endpoint view `Tw L0' / (1 - p L0')` on the line `y = l` -/
noncomputable def xV96J (x : Fin 7 → ℝ³) : ℝ :=
  (1 + ((sdOf x).h + (sdOf x).κ) * L0' (sdOf x)) / (1 - (sdOf x).p * L0' (sdOf x))

theorem hxs_pos96J (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    0 < 1 - (sdOf x).p * L0' (sdOf x) := by
  have a := scA_of_c c
  have hLp := L0_pos_g c hQ
  have hμ : (sdOf x).κ < (sdOf x).lam := lt_of_lt_of_le a.hκm a.hmL
  have hLc : (sdOf x).p * L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) = (sdOf x).lam - (sdOf x).m := by
    have : (sdOf x).lam - (sdOf x).κ ≠ 0 := (sub_pos.2 hμ).ne'
    have := a.hp.ne'
    unfold L0'; field_simp
  by_contra h; push Not at h
  have h1 : (sdOf x).lam - (sdOf x).κ ≤ (sdOf x).p * L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) := by
    nlinarith [sub_pos.2 hμ]
  nlinarith [a.hκm]

theorem xV_pos96J (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    0 < xV96J x := by
  have a := scA_of_c c
  have hLp := L0_pos_g c hQ
  unfold xV96J
  exact div_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (add_nonneg a.hh.le a.hκ0) hLp.le))
    (hxs_pos96J c hQ)

theorem Tw_Tp96J (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    Tw x (L0' (sdOf x)) = (1 - (sdOf x).p * L0' (sdOf x)) • Tp x (l96J x, xV96J x) := by
  have a := scA_of_c c
  have hμ : (sdOf x).κ < (sdOf x).lam := lt_of_lt_of_le a.hκm a.hmL
  have hLc : (sdOf x).p * L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) = (sdOf x).lam - (sdOf x).m := by
    have : (sdOf x).lam - (sdOf x).κ ≠ 0 := (sub_pos.2 hμ).ne'
    have := a.hp.ne'
    unfold L0'; field_simp
  have hpl : (sdOf x).p * l96J x = (sdOf x).lam - (sdOf x).m := by
    unfold l96J; have := a.hp.ne'; field_simp
  have hl : l96J x = L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) := by
    apply mul_left_cancel₀ a.hp.ne'; linear_combination hpl - hLc
  have hpos := hxs_pos96J c hQ
  have e1 : (1 - (sdOf x).p * L0' (sdOf x)) * l96J x = ((sdOf x).m - (sdOf x).κ) * L0' (sdOf x) := by
    rw [hl]; linear_combination (-(L0' (sdOf x))) * hLc
  have e2 : (1 - (sdOf x).p * L0' (sdOf x)) * xV96J x =
      1 + ((sdOf x).h + (sdOf x).κ) * L0' (sdOf x) := by
    unfold xV96J; field_simp
  rw [Tw_frame_g c, ← e1, ← e2]; unfold Tp; module

theorem inner_Tw_Tp96J (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (v : ℝ³) : ⟪v, Tw x (L0' (sdOf x))⟫ = (1 - (sdOf x).p * L0' (sdOf x)) * ⟪v, Tp x (l96J x, xV96J x)⟫ := by
  rw [Tw_Tp96J c hQ, real_inner_smul_right]

/-- `k > 0`, i.e. `<B, C> < 0`, from `z2(Tw L0') <= 0` -/
theorem bc_neg96J (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hz : ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫ ≤ 0) : ⟪x 2 - x 1, x 6 - x 1⟫ < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  obtain ⟨hi, hj, hk⟩ := W.H.hO
  have hlpos : 0 < l96J x := div_pos (lm_pos_g c hQ) (scA_of_c c).hp
  have hX := xV_pos96J c hQ
  have hB : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by
    have hinj := Minimality.H24.SAT.inj_of_fac F
    have : x 2 - x 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := hinj h; exact absurd this (by decide))
    exact real_inner_self_pos.2 this
  rw [inner_Tw_Tp96J c hQ] at hz
  have hz' : ⟪x 2 - x 1, Tp x (l96J x, xV96J x)⟫ ≤ 0 :=
    nonpos_of_mul_nonpos_right hz (hxs_pos96J c hQ)
  rw [tp_inner] at hz'
  simp only at hz'
  have hi' : ⟪x 2 - x 1, x 0 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact hi
  by_contra hn; push Not at hn
  nlinarith [mul_pos hlpos hB, mul_nonneg hX.le hn]

/-- `T* = Tp (l, xs0)`: `xs0 > 0`, `z2 = 0`, `xs0 <= xV` -/
theorem exists_xs0_96J (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hz : ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫ ≤ 0) :
    ∃ xs0 : ℝ, 0 < xs0 ∧ xs0 ≤ xV96J x ∧ ⟪x 2 - x 1, Tp x (l96J x, xs0)⟫ = 0 := by
  have W := A54.wd_of A54.psiPos c.N
  obtain ⟨hi, hj, hk⟩ := W.H.hO
  have hBC := bc_neg96J c hQ hz
  have hlpos : 0 < l96J x := div_pos (lm_pos_g c hQ) (scA_of_c c).hp
  have hB : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by
    have hinj := Minimality.H24.SAT.inj_of_fac F
    have : x 2 - x 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := hinj h; exact absurd this (by decide))
    exact real_inner_self_pos.2 this
  have hz' : ⟪x 2 - x 1, Tp x (l96J x, xV96J x)⟫ ≤ 0 := by
    rw [inner_Tw_Tp96J c hQ] at hz
    exact nonpos_of_mul_nonpos_right hz (hxs_pos96J c hQ)
  set s0 := (⟪x 2 - x 1, x 0 - x 1⟫ - l96J x * ⟪x 2 - x 1, x 2 - x 1⟫) / ⟪x 2 - x 1, x 6 - x 1⟫ with hs0
  have hz0 : ⟪x 2 - x 1, Tp x (l96J x, s0)⟫ = 0 := by
    rw [tp_inner]; simp only
    have hne : ⟪x 2 - x 1, x 6 - x 1⟫ ≠ 0 := hBC.ne
    rw [hs0]; field_simp; ring
  refine ⟨s0, ?_, ?_, hz0⟩
  · rw [hs0]
    exact div_pos_of_neg_of_neg (by
      have hi' : ⟪x 2 - x 1, x 0 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact hi
      nlinarith [mul_pos hlpos hB]) hBC
  · have e := tp_sub96J x (x 2 - x 1) (l96J x) (xV96J x) (xV96J x - s0)
    simp only [sub_sub_cancel] at e
    rw [hz0] at e
    by_contra hn; push Not at hn
    nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 hn) hBC]

theorem interp96J {a b t : ℝ} (ha : a < 0) (hb : b ≤ 0) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * a + t * b ≤ 0 := by nlinarith [mul_nonneg h0 (neg_nonneg.2 hb), mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 ha.le)]

theorem interp96'J {a b t : ℝ} (ha : a < 0) (hb : b < 0) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * a + t * b < 0 := by nlinarith [mul_nonneg h0 (neg_nonneg.2 hb.le), mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 ha.le)]

/-- facets 2,3,4: affine on the line `y = l`: negative at `xs = 0` and `<= 0` at `xs = xV` -/
theorem line_neg96J (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (k : Fin 9) (hk : k = 2 ∨ k = 3 ∨ k = 4) {xs0 : ℝ} (h0 : 0 < xs0) (h1 : xs0 ≤ xV96J x)
    (hV : ⟪F.N k, Tp x (l96J x, xV96J x)⟫ ≤ 0) :
    ⟪F.N k, Tp x (l96J x, xs0)⟫ ≤ 0 ∧ (⟪F.N k, Tp x (l96J x, xV96J x)⟫ < 0 → ⟪F.N k, Tp x (l96J x, xs0)⟫ < 0) := by
  have a := scA_of_c c
  have hlpos : 0 < l96J x := div_pos (lm_pos_g c hQ) a.hp
  have hl1 : l96J x < 1 := by
    unfold l96J; rw [div_lt_one a.hp]; exact lam_sub_m_lt_p_g c
  have hX := xV_pos96J c hQ
  have hl1' : 0 < 1 - l96J x := sub_pos.2 hl1
  have v0 : ⟪F.N k, Tp x (l96J x, 0)⟫ < 0 := by
    rw [tp_inner]; simp only [mul_zero, add_zero]
    rw [F.inner_sub k 0 1, F.inner_sub k 2 1]
    have n1 := F.neg k 1 (by rcases hk with rfl | rfl | rfl <;> decide)
    rcases hk with rfl | rfl | rfl
    · rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)]; nlinarith [mul_neg_of_neg_of_pos n1 hl1']
    · have n2 := F.neg 3 2 (by decide)
      rw [F.zero 3 0 (by decide)]; nlinarith [mul_neg_of_neg_of_pos n1 hl1', mul_neg_of_pos_of_neg hlpos n2]
    · have n2 := F.neg 4 2 (by decide)
      rw [F.zero 4 0 (by decide)]; nlinarith [mul_neg_of_neg_of_pos n1 hl1', mul_neg_of_pos_of_neg hlpos n2]
  have e : ⟪F.N k, Tp x (l96J x, xs0)⟫ = (1 - xs0 / xV96J x) * ⟪F.N k, Tp x (l96J x, 0)⟫ +
      (xs0 / xV96J x) * ⟪F.N k, Tp x (l96J x, xV96J x)⟫ := by
    rw [tp_inner, tp_inner, tp_inner]; simp only; field_simp; ring
  have t0 : 0 ≤ xs0 / xV96J x := div_nonneg h0.le hX.le
  have t1 : xs0 / xV96J x ≤ 1 := (div_le_one hX).2 h1
  rw [e]
  exact ⟨interp96J v0 hV t0 t1, fun hs => interp96'J v0 hs t0 t1⟩

theorem hp3_96'J (F : S0xFac 9 s0x_S24 x) : Yf x 3 0 = (sdOf x).p := by
  obtain ⟨y30, -, -⟩ := Minimality.TailK1aClose.yf_obl F 3
  rw [y30]; rfl

theorem hq3_96'J (F : S0xFac 9 s0x_S24 x) : Yf x 3 1 = 1 - ((sdOf x).lam - (sdOf x).m) := by
  obtain ⟨-, y31, -⟩ := Minimality.TailK1aClose.yf_obl F 3
  rw [y31]; show oblX2 x 3 = 1 - (WallEdges.lam x - WallEdges.mm x); unfold WallEdges.mm; ring

/-- the signs at `T*` of facets 2,3,4,6 -/
theorem signs96J (c : WCtx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    {xs0 : ℝ} (h0 : 0 < xs0) (h1 : xs0 ≤ xV96J x) :
    ⟪F.N 2, Tp x (l96J x, xs0)⟫ < 0 ∧ ⟪F.N 3, Tp x (l96J x, xs0)⟫ < 0 ∧
    ⟪F.N 4, Tp x (l96J x, xs0)⟫ ≤ 0 ∧ ⟪F.N 6, Tp x (l96J x, xs0)⟫ < 0 := by
  obtain ⟨en3, en4, en6, en2⟩ := endpoint_signs0_g c h1t hQ
  have hp := hxs_pos96J c hQ
  have a := scA_of_c c
  have hX := xV_pos96J c hQ
  have hlpos : 0 < l96J x := div_pos (lm_pos_g c hQ) a.hp
  have hl1 : l96J x < 1 := by
    unfold l96J; rw [div_lt_one a.hp]; exact lam_sub_m_lt_p_g c
  have V2 : ⟪F.N 2, Tp x (l96J x, xV96J x)⟫ < 0 := by
    rw [inner_Tw_Tp96J c hQ] at en2; exact neg_of_mul_neg_right en2 hp.le
  have V3 : ⟪F.N 3, Tp x (l96J x, xV96J x)⟫ < 0 := by
    rw [inner_Tw_Tp96J c hQ] at en3; exact neg_of_mul_neg_right en3 hp.le
  have V4 : ⟪F.N 4, Tp x (l96J x, xV96J x)⟫ ≤ 0 := by
    rw [inner_Tw_Tp96J c hQ] at en4
    have : (1 - (sdOf x).p * L0' (sdOf x)) * ⟪F.N 4, Tp x (l96J x, xV96J x)⟫ = 0 := en4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · exact h.le
  have V6 : ⟪F.N 6, Tp x (l96J x, xV96J x)⟫ < 0 := by
    rw [inner_Tw_Tp96J c hQ] at en6; exact neg_of_mul_neg_right en6 hp.le
  have hrel : (sdOf x).p * ⟪F.N 6, x 0 - x 1⟫ + (1 - ((sdOf x).lam - (sdOf x).m)) * ⟪F.N 6, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪F.N 6, x 6 - x 1⟫ = ⟪F.N 6, x 2 - x 1⟫ := by
    have e := congrArg (fun w => ⟪F.N 6, w⟫) (B17Bridge.hxY F 3)
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 6 3 1, F.zero 6 3 (by decide)] at e
    have eB : ⟪F.N 6, x 2 - x 1⟫ = 0 - F.f 6 (x 1) := by rw [F.inner_sub 6 2 1, F.zero 6 2 (by decide)]
    rw [hp3_96'J F, hq3_96'J F] at e
    linarith
  have hr : 0 < Yf x 3 2 := (O38Pencil.yf_pos' F 3 (Or.inl rfl)).2.2
  have hpl : (sdOf x).p * l96J x = (sdOf x).lam - (sdOf x).m := by
    unfold l96J; have := a.hp.ne'; field_simp
  have key : ∀ xs : ℝ, (sdOf x).p * ⟪F.N 6, Tp x (l96J x, xs)⟫ = (Yf x 3 2 + (sdOf x).p * xs) * ⟪F.N 6, x 6 - x 1⟫ := by
    intro xs
    rw [tp_inner]; simp only
    linear_combination (-1) * hrel + ⟪F.N 6, x 2 - x 1⟫ * hpl
  have nC : ⟪F.N 6, x 6 - x 1⟫ < 0 := by
    have := key (xV96J x)
    have hpos : 0 < Yf x 3 2 + (sdOf x).p * xV96J x := by nlinarith [mul_pos a.hp hX]
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hpos.le hn, mul_neg_of_pos_of_neg a.hp V6]
  refine ⟨?_, ?_, (line_neg96J c hQ 4 (Or.inr (Or.inr rfl)) h0 h1 V4).1, ?_⟩
  · exact (line_neg96J c hQ 2 (Or.inl rfl) h0 h1 V2.le).2 V2
  · exact (line_neg96J c hQ 3 (Or.inr (Or.inl rfl)) h0 h1 V3.le).2 V3
  · have := key xs0
    have hpos : 0 < Yf x 3 2 + (sdOf x).p * xs0 := by nlinarith [mul_pos a.hp h0]
    by_contra hn; push Not at hn
    nlinarith [mul_neg_of_pos_of_neg hpos nC, mul_nonneg a.hp.le hn]

/-- (15): `z6(T*) > 0` (`k z6 = k j' + Y i' + l (XY - k^2)` with `i', j' >= 0`, `XY > k^2`) -/
theorem d6_96J (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    {xs0 : ℝ} (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0) (hz2 : ⟪x 2 - x 1, Tp x (l96J x, xs0)⟫ = 0) :
    0 < ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ := by
  have hl := l96_posJ c hQ
  obtain ⟨gAB, gAC, hab, hac, hbc0, ha, hb, hcc⟩ := gm_pos83_c c
  have nB1 : ⟪F.N 1, x 2 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 1 2 1, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
  have nC1 : ⟪F.N 1, x 6 - x 1⟫ = 0 := by
    rw [F.inner_sub 1 6 1, F.zero 1 6 (by decide), F.zero 1 1 (by decide)]; ring
  have cs := cs_strict nC1 nB1 hcc
  have cs' : q83BC x ^ 2 < q83B x * q83C x := by
    have h := real_inner_comm (x 2 - x 1) (x 6 - x 1)
    unfold q83BC q83B q83C
    rw [h] at cs
    nlinarith [cs]
  have hs : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have e6 := z6_gram x (l96J x, xs0)
  have e2 := z2_gram x (l96J x, xs0)
  have hz : -q83AB x + l96J x * q83B x + xs0 * q83BC x = 0 := by rw [← e2]; exact hz2
  rw [hs, inner_sub_left, e6, hz2, sub_zero]
  have hbc : q83BC x < 0 := hBC
  have key : (-q83BC x) * (-q83AC x + l96J x * q83BC x + xs0 * q83C x) =
      q83AC x * q83BC x - q83C x * q83AB x + l96J x * (q83B x * q83C x - q83BC x ^ 2) := by
    linear_combination (-q83C x) * hz
  have hpos : 0 < (-q83BC x) * (-q83AC x + l96J x * q83BC x + xs0 * q83C x) := by
    rw [key]; nlinarith [mul_nonneg_of_nonpos_of_nonpos hac hbc.le, mul_nonneg (neg_nonneg.2 hab) hcc.le,
      mul_pos hl (sub_pos.2 cs')]
  exact pos_of_mul_pos_right hpos (neg_pos.2 hbc).le

theorem ZT_rep96'J (F : S0xFac 9 s0x_S24 x) (y xs : ℝ) :
    ((sdOf x).p + (sdOf x).m + (sdOf x).h) • Tp x (y, xs) =
      (y + xs - 1) • WallEdges.Wv x +
        (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (y + xs - 1) * (sdOf x).p)) • (x 0 - x 2) +
        (((sdOf x).p + (sdOf x).m + (sdOf x).h) * xs - (y + xs - 1) * (sdOf x).h) • (x 6 - x 2) := by
  have hv : ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) := by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module
  have e : Tp x (y, xs) = -(x 0 - x 2) + xs • (x 6 - x 2) + (y + xs - 1) • (x 2 - x 1) := by
    simp only [Tp]; module
  rw [e, smul_add, smul_add, smul_comm _ (y + xs - 1) (x 2 - x 1), hv]
  module

/-- scalar core of (16)+(17) for `z3`: from the three Gram identities of `Z T*` in the frame `W, I, E` -/
theorem d3sJ (p m h θ lam d0 R0 DD l xs e g3 QQ PP : ℝ) (hp : 0 < p) (hm : 0 < m) (hh : 0 < h)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0) (hDD : 0 < DD) (hl : 0 < l)
    (hml : m = lam - p * l) (hc1 : (1 - θ) * d0 ≤ m) (he : 0 < e)
    (h14 : h * (1 - θ) - p * R0 ≤ lam * (m / d0 - (1 - θ)))
    (hQQ : QQ = p * d0 * PP) (hPP : PP = (R0 + θ * (1 - θ)) * DD)
    (hgB : 0 = (l + xs - 1) * QQ - p * (-((p + m + h) + (l + xs - 1) * p)) * (PP + θ * (θ * DD))
      + (-h * (-((p + m + h) + (l + xs - 1) * p)) - p * ((p + m + h) * xs - (l + xs - 1) * h)) * (θ * DD)
      - h * ((p + m + h) * xs - (l + xs - 1) * h) * DD)
    (hgG : (p + m + h) * g3 = (l + xs - 1) * QQ + lam * (-((p + m + h) + (l + xs - 1) * p)) * (θ * DD)
      + lam * ((p + m + h) * xs - (l + xs - 1) * h) * DD)
    (hgE : (p + m + h) * e = (-((p + m + h) + (l + xs - 1) * p)) * (θ * DD)
      + ((p + m + h) * xs - (l + xs - 1) * h) * DD) :
    0 < g3 ∧ (h * (1 - θ) - p * R0 < l * (p * θ + h) → lam * e < g3) := by
  have hZ : 0 < p + m + h := by linarith
  have hden : 0 < lam - (1 - θ) * d0 + l * d0 := by nlinarith [mul_pos hl hd0, mul_pos hp hl]
  have key : (lam - (1 - θ) * d0 + l * d0) * ((l + xs - 1) * QQ) =
      d0 * (-(h * (1 - θ) - p * R0) + l * (p * θ + h)) * ((p + m + h) * e) := by
    rw [hgE]; subst hQQ hPP hml
    linear_combination (d0 * (1 - l - θ)) * hgB
  have hG : (p + m + h) * g3 = (l + xs - 1) * QQ + lam * ((p + m + h) * e) := by
    rw [hgE]; linear_combination hgG
  have h14' : d0 * (h * (1 - θ) - p * R0) ≤ lam * (m - (1 - θ) * d0) := by
    have : lam * (m / d0 - (1 - θ)) = lam * (m - (1 - θ) * d0) / d0 := by field_simp
    rw [this, le_div_iff₀ hd0] at h14; linarith
  have hlm : 0 < lam - m := by rw [hml]; nlinarith [mul_pos hp hl]
  have hN : 0 < d0 * (-(h * (1 - θ) - p * R0) + l * (p * θ + h)) + lam * (lam - (1 - θ) * d0 + l * d0) := by
    have t1 : 0 < d0 * l * (p * θ + h + lam) :=
      mul_pos (mul_pos hd0 hl) (by have h1 := mul_pos hp hθ0; have h2 : 0 < lam := by linarith
                                   linarith)
    have t2 : 0 < lam * (lam - m) := mul_pos (by linarith) hlm
    linarith
  have hZe : 0 < (p + m + h) * e := mul_pos hZ he
  refine ⟨?_, fun hw => ?_⟩
  swap
  · have hrhs : 0 < ((p + m + h) * e) * (d0 * (-(h * (1 - θ) - p * R0) + l * (p * θ + h))) :=
      mul_pos hZe (mul_pos hd0 (by linarith only [hw]))
    have h1 : 0 < (lam - (1 - θ) * d0 + l * d0) * ((l + xs - 1) * QQ) := by rw [key]; linarith only [hrhs]
    have h2 : 0 < (l + xs - 1) * QQ := (mul_pos_iff_of_pos_left hden).1 h1
    have h3 : 0 < (p + m + h) * (g3 - lam * e) := by linarith only [hG, h2]
    linarith only [(mul_pos_iff_of_pos_left hZ).1 h3]
  have hfin : 0 < (lam - (1 - θ) * d0 + l * d0) * ((p + m + h) * g3) := by
    have : (lam - (1 - θ) * d0 + l * d0) * ((p + m + h) * g3) =
        ((p + m + h) * e) * (d0 * (-(h * (1 - θ) - p * R0) + l * (p * θ + h)) + lam * (lam - (1 - θ) * d0 + l * d0)) := by
      rw [hG]; linear_combination key
    rw [this]; exact mul_pos hZe hN
  exact (mul_pos_iff_of_pos_left hZ).1 ((mul_pos_iff_of_pos_left hden).1 hfin)


/-- (16)+(17), `z3 > z2`: `w > -lam` at `T*`; zero-depth line monotonicity, `D4 h < p R`, (14), (18) -/
theorem d3x_96J (c : WCtx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    {xs0 : ℝ} (h0 : 0 < xs0) (h1 : xs0 ≤ xV96J x) (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96J x, xs0)⟫ = 0) : 0 < ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ ∧
      (D96J x < l96J x * ((sdOf x).p * (sdOf x).θ + (sdOf x).h) →
        (sdOf x).lam * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ < ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫) := by
  have a := scA_of_c c
  have c8 := sc8_of_g c
  have hDD := DD_pos F
  have hl := l96_posJ c hQ
  have hpl : (sdOf x).p * l96J x = (sdOf x).lam - (sdOf x).m := by
    unfold l96J; have := a.hp.ne'; field_simp
  have he := d6_96J c hQ hBC hz2
  have hrep := ZT_rep96'J F (l96J x) xs0
  have hB := (show ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module)
  have hx3 := x3_rep96J (x := x)
  have hdl := dlt_zero_c c
  have hch := hcDD_g c
  have gB := gI F 1 (-(sdOf x).p) (-(sdOf x).h) (l96J x + xs0 - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (l96J x + xs0 - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * xs0 - (l96J x + xs0 - 1) * (sdOf x).h)
  rw [← hB, ← hrep, real_inner_smul_left, real_inner_smul_right, hz2] at gB
  have gG := gI F 1 0 (sdOf x).lam (l96J x + xs0 - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (l96J x + xs0 - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * xs0 - (l96J x + xs0 - 1) * (sdOf x).h)
  rw [← hx3, ← hrep, real_inner_smul_right] at gG
  have gE := gI F 0 0 1 (l96J x + xs0 - 1)
    (-(((sdOf x).p + (sdOf x).m + (sdOf x).h) + (l96J x + xs0 - 1) * (sdOf x).p))
    (((sdOf x).p + (sdOf x).m + (sdOf x).h) * xs0 - (l96J x + xs0 - 1) * (sdOf x).h)
  have hEE : (0:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (1:ℝ) • (x 6 - x 2) = x 6 - x 2 := by module
  rw [hEE, ← hrep, real_inner_smul_right] at gE
  have eQ := a.eQ
  have eP := a.eP
  have hQd : QQ x = (sdOf x).p * (sdOf x).d0 * PP x := by
    have h1 : (sdOf x).Q = QQ x / DD x := rfl
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [h1, h2] at eQ
    field_simp at eQ; linarith
  have hPP : PP x = ((sdOf x).R0 + (sdOf x).θ * (1 - (sdOf x).θ)) * DD x := by
    have h2 : (sdOf x).P = PP x / DD x := rfl
    rw [← eP, h2]; field_simp
  have hθ : WallEdges.chi x = (sdOf x).θ * DD x := hch
  have hth : th x = (sdOf x).θ := rfl
  rw [hdl, hθ, hth] at gB gG gE
  exact d3sJ (xs := xs0) (QQ := QQ x) (PP := PP x) (DD := DD x) _ _ _ _ _ _ _ _ _ _ a.hp a.hm a.hh a.hθ0 a.hθ1 a.hd0 hDD hl
    (by linarith) c8.c1 he hDb hQd hPP (by linear_combination gB) (by linear_combination gG)
    (by linear_combination gE)

theorem d3_96J (c : WCtx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    {xs0 : ℝ} (h0 : 0 < xs0) (h1 : xs0 ≤ xV96J x) (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96J x, xs0)⟫ = 0) : 0 < ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ :=
  (d3x_96J c h1t hQ hDb h0 h1 hBC hz2).1

/-- scalar core of `z4 > z2`: `p g4 = F4 [(p + D4) g3 + e (p (R - lam) - D4 (h + lam))]` -/
theorem d4sJ (W0 i0 e g3 g4 F4 L4 K4 p h lam D4 R : ℝ) (hF4 : 0 < F4) (hD4 : D4 = L4 / F4)
    (hR : R = (1 - L4) / F4 + K4 / F4) (hW : W0 = p * i0 + h * e)
    (hg4 : g4 = F4 * W0 + L4 * i0 + (K4 - L4 + 1) * e) (hp : 0 < p)
    (hpos : 0 < (p + D4) * g3 + e * (p * (R - lam) - D4 * (h + lam))) (hg3 : g3 = W0 + lam * e) : 0 < g4 := by
  have hL : L4 = D4 * F4 := by rw [hD4]; field_simp
  have hRF : R * F4 = 1 - L4 + K4 := by rw [hR]; field_simp
  have key : p * g4 = F4 * ((p + D4) * g3 + e * (p * (R - lam) - D4 * (h + lam))) := by
    have e1 : p * i0 = W0 - h * e := by linarith
    rw [hg4, hg3]
    have : p * (F4 * W0 + L4 * i0 + (K4 - L4 + 1) * e) = F4 * W0 * p + L4 * (p * i0) + p * (K4 - L4 + 1) * e := by ring
    rw [this, e1]
    have e2 : p * (K4 - L4 + 1) = p * (R * F4) := by rw [hRF]; ring
    linear_combination (-(e * 1)) * 0 + (e) * e2 + (W0 - h * e - 0) * hL
  have : 0 < p * g4 := by rw [key]; exact mul_pos hF4 hpos
  exact (mul_pos_iff_of_pos_left hp).1 this

/-- (17), `z4 > z2`: `(p + D4) w + p R - D4 h > 0`; from `w > -lam` (d3) and `D4 (h + lam) <= p (R - lam)` -/
theorem d4_96J (c : WCtx x F s t) (h1t : 1 ≤ t) (hD : (sdOf x).D4 * (sdOf x).h ≤ (sdOf x).p * (sdOf x).R)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    {xs0 : ℝ} (h0 : 0 < xs0) (h1 : xs0 ≤ xV96J x) (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96J x, xs0)⟫ = 0) : 0 < ⟪x 4 - x 2, Tp x (l96J x, xs0)⟫ := by
  have a := scA_of_c c
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hL4 := WallEdges.L4_pos F W.H.hO W.H.hR
  have hd3 := d3x_96J c h1t hQ hDb h0 h1 hBC hz2
  have hg3 := hd3.1
  have he := d6_96J c hQ hBC hz2
  have hB := (show ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module)
  have hZ : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  have hW : ⟪WallEdges.Wv x, Tp x (l96J x, xs0)⟫ = (sdOf x).p * ⟪x 0 - x 2, Tp x (l96J x, xs0)⟫ +
      (sdOf x).h * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ := by
    have := congrArg (fun v => ⟪v, Tp x (l96J x, xs0)⟫) hB
    simp only [inner_add_left, real_inner_smul_left, hz2, mul_zero, one_mul] at this
    linarith
  have hx4 : x 4 - x 2 = WallEdges.F4 x • WallEdges.Wv x + WallEdges.L4 x • (x 0 - x 2) +
      (WallEdges.K4 x - WallEdges.L4 x + 1) • (x 6 - x 2) := by
    rw [show x 4 - x 2 = (x 4 - x 6) + (x 6 - x 2) by abel, x46_g c]; module
  have hx3 : x 3 - x 2 = WallEdges.Wv x + (sdOf x).lam • (x 6 - x 2) := hT5
  have hg3' : ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ =
      ⟪WallEdges.Wv x, Tp x (l96J x, xs0)⟫ + (sdOf x).lam * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ := by
    rw [hx3, inner_add_left, real_inner_smul_left]
  have hg4' : ⟪x 4 - x 2, Tp x (l96J x, xs0)⟫ = WallEdges.F4 x * ⟪WallEdges.Wv x, Tp x (l96J x, xs0)⟫ +
      WallEdges.L4 x * ⟪x 0 - x 2, Tp x (l96J x, xs0)⟫ +
      (WallEdges.K4 x - WallEdges.L4 x + 1) * ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ := by
    rw [hx4, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have hD4 : (sdOf x).D4 = WallEdges.L4 x / WallEdges.F4 x := rfl
  have hR : (sdOf x).R = (1 - WallEdges.L4 x) / WallEdges.F4 x + WallEdges.K4 x / WallEdges.F4 x := rfl
  have hD4p : 0 < (sdOf x).D4 := by rw [hD4]; exact div_pos hL4 hF4
  have hpos : 0 < ((sdOf x).p + (sdOf x).D4) * ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ +
      ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ * ((sdOf x).p * ((sdOf x).R - (sdOf x).lam) -
        (sdOf x).D4 * ((sdOf x).h + (sdOf x).lam)) := by
    by_cases hK : (sdOf x).D4 * ((sdOf x).h + (sdOf x).lam) ≤ (sdOf x).p * ((sdOf x).R - (sdOf x).lam)
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [a.hp]) hg3) (mul_nonneg he.le (by linarith))
    · push Not at hK
      have hlt := hlt_g c h1t hQ hDb
      have hw := hd3.2 hlt
      have hDh := hD
      have e1 := mul_pos (show 0 < (sdOf x).p + (sdOf x).D4 by linarith [a.hp]) (sub_pos.2 hw)
      have e2 := mul_nonneg he.le (sub_nonneg.2 hDh)
      nlinarith [e1, e2]
  exact d4sJ _ _ _ _ _ (WallEdges.F4 x) (WallEdges.L4 x) (WallEdges.K4 x) (sdOf x).p (sdOf x).h (sdOf x).lam
    (sdOf x).D4 (sdOf x).R hF4 hD4 hR hW hg4' a.hp hpos hg3'

theorem depths96J (c : WCtx x F s t) (h1t : 1 ≤ t) (hD : (sdOf x).D4 * (sdOf x).h ≤ (sdOf x).p * (sdOf x).R)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hDb : D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    {xs0 : ℝ} (h0 : 0 < xs0) (h1 : xs0 ≤ xV96J x) (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96J x, xs0)⟫ = 0) :
    0 < ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ ∧ 0 < ⟪x 4 - x 2, Tp x (l96J x, xs0)⟫ ∧
      0 < ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ :=
  ⟨d3_96J c h1t hQ hDb h0 h1 hBC hz2, d4_96J c h1t hD hQ hDb h0 h1 hBC hz2, d6_96J c hQ hBC hz2⟩

/-- 3a: finish for `V > U` -/
theorem finish96J (c : WCtx x F s t) (h1t : 1 ≤ t) (hD : (sdOf x).D4 * (sdOf x).h ≤ (sdOf x).p * (sdOf x).R)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hz : ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫ ≤ 0)
    (hDb : D96J x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ))) : Gen.SplitAny F := by
  obtain ⟨xs0, h0, h1, hz2⟩ := exists_xs0_96J c hQ hz
  have hBC := bc_neg96J c hQ hz
  obtain ⟨n2, n3, n4, n6⟩ := signs96J c h1t hQ h0 h1
  obtain ⟨d3, d4, d6⟩ := depths96J c h1t hD hQ hDb h0 h1 hBC hz2
  exact split_of_tstar96J c hQ h0 hBC hz2 n2 n3 n4 n6 d3 d4 d6


theorem D_bound_g (c : WCtx x F s t) (ht : 1 ≤ t) (hL : ¬ Gen.LexAny F)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hz : ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫ ≤ 0) :
    D101g x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)) := by
  have a := scA_of_c c
  have c1 := (sc8_of_g c).c1
  by_cases hD : 0 < D96J x
  · exact D_bound96J c ht hL hQ hD
  · push Not at hD
    have h0 : 0 ≤ (sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ) := by
      rw [sub_nonneg, le_div_iff₀ a.hd0]; linarith
    have hl : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
    have : D101g x = D96J x := rfl
    rw [this]
    nlinarith [mul_nonneg hl.le h0]

theorem finish_g (c : WCtx x F s t) (ht : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hz : ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫ ≤ 0)
    (hDb : D101g x ≤ (sdOf x).lam * ((sdOf x).m / (sdOf x).d0 - (1 - (sdOf x).θ)))
    (hD : (sdOf x).D4 * (sdOf x).h ≤ (sdOf x).p * (sdOf x).R) : Gen.SplitAny F :=
  finish96J c ht hD hQ hz hDb
end a101j

section S6c101

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72 Minimality.A80 Minimality.A81
open Minimality.A85 Minimality.A91 Minimality.A101q
open Minimality.A54 Minimality.A57 Minimality.A47 Minimality.A83


/-! ## a101q: wall S6, explicit point on `z6 = 0` (A109 sec. 2) -/

/-- `x* = (j + l Y)/k` (A109 2a) -/
noncomputable def xTq101q (x : Fin 7 → ℝ³) : ℝ := (-q83AC x + lS101f x * q83C x) / (-q83BC x)
/-- `xV = (η/h)(1 + m L0)`: the pencil point `-A + xV B + l C` ~ `Tv(L0)` -/
noncomputable def xVq101q (x : Fin 7 → ℝ³) : ℝ :=
  (1 - (sdOf x).lam) / (sdOf x).h * (1 + (sdOf x).m * L0S101f x)
/-- the view `T = -A + x* B + l C` -/
noncomputable def Tq101q (x : Fin 7 → ℝ³) : ℝ³ := Tp x (xTq101q x, lS101f x)

theorem kpos_101q (c : WCtx x F s t) (hD : 0 < DS101f x) : 0 < -q83BC x := by
  have h := z6I_101i c hD
  rw [A91.z6_gram] at h
  have := (gm_pos83_c c).2.2.2.1
  simp only [mul_one, mul_zero, add_zero] at h
  linarith

theorem lpos_lt1_101q (c : WCtx x F s t) (hs : 1 ≤ s) : 0 < lS101f x ∧ lS101f x < 1 := by
  have a := scA_of_c c
  have b := reg2_of_c c
  refine ⟨lS_pos_101f c hs, ?_⟩
  have k2 := sc10_k2_101k c
  have hu := hηu_c a b
  unfold lS101f
  rw [div_lt_one a.hp]
  linarith [a.hh]

theorem L0eq_101q (c : WCtx x F s t) (hs : 1 ≤ s) :
    (sdOf x).p * L0S101f x * (1 - (sdOf x).lam) = (1 - (sdOf x).lam) - (sdOf x).h := by
  have a := scA_of_c c
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have hp := a.hp.ne'
  have := hη.ne'
  unfold L0S101f; field_simp

theorem Tq_decomp_101q (c : WCtx x F s t) (hs : 1 ≤ s) :
    Tq101q x = ((1 - (sdOf x).lam) / (sdOf x).h) • A89.Tv x (L0S101f x) +
      (xTq101q x - xVq101q x) • (x 2 - x 1) := by
  have a := scA_of_c c
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have hh := a.hh.ne'
  have hp := a.hp.ne'
  have hL := L0eq_101q c hs
  have e1 : (1 - (sdOf x).lam) / (sdOf x).h * (1 - (sdOf x).p * L0S101f x) = 1 := by
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq hh]; linear_combination (-1 : ℝ) * hL
  have e2 : (1 - (sdOf x).lam) / (sdOf x).h * ((sdOf x).h * L0S101f x) = lS101f x := by
    have := hη.ne'
    unfold lS101f L0S101f; field_simp
  rw [Tv_frame_101k c]
  have h3 : ((1 - (sdOf x).lam) / (sdOf x).h) • (-(1 - (sdOf x).p * L0S101f x) • (x 0 - x 1) +
      (1 + (sdOf x).m * L0S101f x) • (x 2 - x 1) + ((sdOf x).h * L0S101f x) • (x 6 - x 1)) +
      (xTq101q x - xVq101q x) • (x 2 - x 1) =
      (-((1 - (sdOf x).lam) / (sdOf x).h * (1 - (sdOf x).p * L0S101f x))) • (x 0 - x 1) +
      (((1 - (sdOf x).lam) / (sdOf x).h * (1 + (sdOf x).m * L0S101f x)) + (xTq101q x - xVq101q x)) • (x 2 - x 1) +
      ((1 - (sdOf x).lam) / (sdOf x).h * ((sdOf x).h * L0S101f x)) • (x 6 - x 1) := by module
  rw [h3, e1, e2]
  have e3 : ((1 - (sdOf x).lam) / (sdOf x).h * (1 + (sdOf x).m * L0S101f x)) + (xTq101q x - xVq101q x)
      = xTq101q x := by unfold xVq101q; ring
  rw [e3]
  unfold Tq101q Tp
  simp only [one_smul]
  module

theorem inner_Tq_101q (c : WCtx x F s t) (hs : 1 ≤ s) (v : ℝ³) :
    ⟪v, Tq101q x⟫ = (1 - (sdOf x).lam) / (sdOf x).h * ⟪v, A89.Tv x (L0S101f x)⟫ +
      (xTq101q x - xVq101q x) * ⟪v, x 2 - x 1⟫ := by
  rw [Tq_decomp_101q c hs, inner_add_right, real_inner_smul_right, real_inner_smul_right]

theorem z6Tq_101q (c : WCtx x F s t) (hD : 0 < DS101f x) : ⟪x 6 - x 1, Tq101q x⟫ = 0 := by
  have hk := kpos_101q c hD
  unfold Tq101q
  rw [A91.z6_gram]
  have hne : q83BC x ≠ 0 := by intro h0; rw [h0] at hk; simp at hk
  simp only [xTq101q]
  field_simp
  ring

theorem z6Tv_nonpos_101q (c : WCtx x F s t) (hz : z6endS101f x ≤ 0) : ⟪x 6 - x 1, A89.Tv x (L0S101f x)⟫ ≤ 0 := by
  have a := scA_of_c c
  have hD := DD_pos F
  have h := Tz6_101i c (L0S101f x)
  have hZ : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  have h2 : ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 6 - x 1, A89.Tv x (L0S101f x)⟫ ≤ 0 := by
    rw [h]; exact mul_nonpos_of_nonneg_of_nonpos hD.le hz
  by_contra hn; push Not at hn
  nlinarith [mul_pos hZ hn]

theorem xT_le_101q (c : WCtx x F s t) (hs : 1 ≤ s) (hz : z6endS101f x ≤ 0) (hD : 0 < DS101f x) :
    xTq101q x ≤ xVq101q x := by
  have a := scA_of_c c
  have hk := kpos_101q c hD
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have e := inner_Tq_101q c hs (x 6 - x 1)
  rw [z6Tq_101q c hD] at e
  have hq : ⟪x 6 - x 1, x 2 - x 1⟫ = q83BC x := real_inner_comm _ _
  have hv := z6Tv_nonpos_101q c hz
  have hh := a.hh
  have hc : (1 - (sdOf x).lam) / (sdOf x).h * ⟪x 6 - x 1, A89.Tv x (L0S101f x)⟫ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_pos hη hh).le hv
  rw [hq] at e
  by_contra hn; push Not at hn
  nlinarith [mul_pos (sub_pos.2 hn) hk]

theorem xT_pos_101q (c : WCtx x F s t) (hs : 1 ≤ s) (hD : 0 < DS101f x) : 0 < xTq101q x := by
  have hk := kpos_101q c hD
  have hl := (lpos_lt1_101q c hs).1
  obtain ⟨-, -, -, hAC, -, -, -, hC⟩ := gm_pos83_c c
  unfold xTq101q
  exact div_pos (by nlinarith [mul_pos hl hC]) hk

/-- n2 at `T`: `<= 0` -/
theorem n2Tq_101q (c : WCtx x F s t) (hs : 1 ≤ s) (hz : z6endS101f x ≤ 0) (hD : 0 < DS101f x) :
    ⟪F.N 2, Tq101q x⟫ ≤ 0 := by
  have e := inner_Tq_101q c hs (F.N 2)
  rw [Tn2_101i c, A91.n2B_eq F] at e
  have := A91.n2A_pos F
  have := xT_le_101q c hs hz hD
  rw [e]; nlinarith

theorem n3Tq_101q (c : WCtx x F s t) (hs : 1 ≤ s) (hz : z6endS101f x ≤ 0) (hD : 0 < DS101f x) :
    ⟪F.N 3, Tq101q x⟫ < 0 := by
  have a := scA_of_c c
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have hl := lpos_lt1_101q c hs
  have hxp := xT_pos_101q c hs hD
  have hA := A91.n3A_pos91 F
  obtain ⟨hLu, -⟩ := L0facts_101k c hs
  have hT := Tn3_101k c (L0S101f x) hLu
  have hle := xT_le_101q c hs hz hD
  have hV := c.hV
  have hC : ⟪F.N 3, x 6 - x 1⟫ = ⟪F.N 3, x 6 - x 2⟫ + ⟪F.N 3, x 2 - x 1⟫ := by
    rw [← inner_add_right]; congr 1; abel
  unfold Tq101q
  rw [A91.tp_inner]
  simp only
  by_cases hB : 0 ≤ ⟪F.N 3, x 2 - x 1⟫
  · have e := inner_Tq_101q c hs (F.N 3)
    unfold Tq101q at e
    rw [A91.tp_inner] at e
    simp only at e
    rw [e]
    have : 0 < (1 - (sdOf x).lam) / (sdOf x).h := div_pos hη a.hh
    nlinarith [mul_nonneg (sub_nonneg.2 hle) hB]
  · push Not at hB
    nlinarith [mul_pos hxp (neg_pos.2 hB), mul_pos hl.1 (neg_pos.2 (show ⟪F.N 3, x 6 - x 1⟫ < 0 by linarith))]


theorem n4Tq_101q (c : WCtx x F s t) (hs : 1 ≤ s) (hD : 0 < DS101f x) : ⟪F.N 4, Tq101q x⟫ < 0 := by
  have hl := lpos_lt1_101q c hs
  have hxp := xT_pos_101q c hs hD
  have hA := A91.n4A_pos F
  have hB := n4B_neg96J c
  have hC : ⟪F.N 4, x 6 - x 1⟫ = ⟪F.N 4, x 0 - x 1⟫ := by
    rw [F.inner_sub 4 6 1, F.inner_sub 4 0 1, F.zero 4 6 (by decide), F.zero 4 0 (by decide)]
  unfold Tq101q
  rw [A91.tp_inner]
  simp only
  rw [hC]
  nlinarith [mul_pos hxp (neg_pos.2 hB), mul_pos (sub_pos.2 hl.2) hA]

theorem n8Tq_101q (c : WCtx x F s t) (hs : 1 ≤ s) (hD : 0 < DS101f x) : ⟪F.N 8, Tq101q x⟫ < 0 := by
  have a := scA_of_c c
  have hl := lpos_lt1_101q c hs
  have hxp := xT_pos_101q c hs hD
  have e := A91.n8_rel F
  have hB := (A59.j8_neg_iff F).1 (J8neg_101i c hs)
  have hC := A91.n8C_pos F
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have hpl : (sdOf x).p * lS101f x = (1 - (sdOf x).lam) - (sdOf x).h := by
    unfold lS101f; field_simp [a.hp.ne']
  unfold Tq101q
  rw [A91.tp_inner]
  simp only
  have hp := a.hp
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hp.le hn, mul_pos (show 0 < (1 - (sdOf x).lam) + (sdOf x).m + (sdOf x).p * xTq101q x by
    have := a.hm; positivity) (neg_pos.2 hB)]

theorem z2Tq_101q (c : WCtx x F s t) (hs : 1 ≤ s) (hD : 0 < DS101f x) : 0 < ⟪x 2 - x 1, Tq101q x⟫ := by
  have hk := kpos_101q c hD
  have hl := (lpos_lt1_101q c hs).1
  obtain ⟨-, -, hAB, hAC, hBC, -, hX, hY⟩ := gm_pos83_c c
  have hcs : q83BC x ^ 2 < q83B x * q83C x := by
    have hN0 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
      rw [F.inner_sub 0 2 1, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]; ring
    have hN6 : ⟪F.N 0, x 6 - x 1⟫ ≠ 0 := by
      rw [F.inner_sub 0 6 1, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
    exact A54.cs_strict hN0 hN6 hX
  have hxT : xTq101q x * (-q83BC x) = -q83AC x + lS101f x * q83C x := by
    have hne : q83BC x ≠ 0 := by intro h0; rw [h0] at hk; simp at hk
    unfold xTq101q; field_simp
  unfold Tq101q
  rw [A91.z2_gram]
  simp only
  have hz : 0 < (-q83BC x) * (-q83AB x + xTq101q x * q83B x + lS101f x * q83BC x) := by
    have : (-q83BC x) * (-q83AB x + xTq101q x * q83B x + lS101f x * q83BC x) =
        (-q83AB x) * (-q83BC x) + (-q83AC x) * q83B x + lS101f x * (q83B x * q83C x - q83BC x ^ 2) := by
      linear_combination q83B x * hxT
    rw [this]
    nlinarith [mul_nonneg (neg_nonneg.2 hAB) hk.le, mul_nonneg (neg_nonneg.2 hAC) hX.le,
      mul_pos hl (sub_pos.2 hcs)]
  exact pos_of_mul_pos_right hz hk.le


/-! ## a101r: z3, z5 at the explicit point `T` (A109 2b), pure-real cores -/

/-- `z3` core: `η c3 = h Y Θ3`, and `c3 > 0` from `h < η` and (13) alone. -/
theorem c3core_101r {p m h lam θ d0 D Q L0 Kk ζ H : ℝ} (hp : 0 < p) (hh : 0 < h) (hhη : h < 1 - lam)
    (hlam : lam < 1) (hθ1 : θ < 1) (hm : 0 < m) (hd0 : 0 < d0) (h13 : D * d0 ≤ (1 - lam) * (h - θ * d0))
    (hQ : 0 < Q) (eL : p * L0 * (1 - lam) = (1 - lam) - h)
    (eQ : Q = d0 * (θ * (p * (1 - θ) + m) - D))
    (eK : Kk = p * D - Q + h * (p * (1 - θ) + m)) (eζ : ζ = L0 * Q - D) :
    0 < (1 * L0 * Q - 0 * H - (lam - 1) * θ) * Kk +
      ζ * (1 * Q - 0 * p * H - 0 * h * θ - (lam - 1) * p * θ - (lam - 1) * h) := by
  have hη : 0 < 1 - lam := by linarith
  have hY : 0 < θ * (p * (1 - θ) + m) - D := by
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hd0.le (neg_nonneg.2 hn)]
  have hL0 : L0 = ((1 - lam) - h) / (p * (1 - lam)) := by
    field_simp; linarith
  have hl : 0 < ((1 - lam) - h) / p := div_pos (by linarith) hp
  set Y := θ * (p * (1 - θ) + m) - D with hYdef
  have key : (1 - lam) * ((1 * L0 * Q - 0 * H - (lam - 1) * θ) * Kk +
      ζ * (1 * Q - 0 * p * H - 0 * h * θ - (lam - 1) * p * θ - (lam - 1) * h)) =
      h * Y * (d0 * ((((1 - lam) - h) / p) * (p * (1 - θ) + m + (1 - lam)) - D - (1 - lam) * θ) +
        (1 - lam) ^ 2) := by
    rw [eζ, eK, hL0, eQ]
    field_simp
    ring
  have hΘ : 0 < d0 * ((((1 - lam) - h) / p) * (p * (1 - θ) + m + (1 - lam)) - D - (1 - lam) * θ) +
        (1 - lam) ^ 2 := by
    have hs : 0 < p * (1 - θ) + m + (1 - lam) := by
      have := mul_pos hp (sub_pos.2 hθ1); nlinarith
    nlinarith [mul_pos hd0 (mul_pos hl hs), mul_pos hη (sub_pos.2 hhη)]
  have : 0 < (1 - lam) * ((1 * L0 * Q - 0 * H - (lam - 1) * θ) * Kk +
      ζ * (1 * Q - 0 * p * H - 0 * h * θ - (lam - 1) * p * θ - (lam - 1) * h)) := by
    rw [key]; exact mul_pos (mul_pos hh hY) hΘ
  exact pos_of_mul_pos_right this hη.le

set_option maxHeartbeats 800000 in
/-- `z5` core: `p η Φ0 = h Y br`, `br > 0` by the two cases `K >= η`, `K < η` (A109 2b) -/
theorem c5core_101r {p m h lam θ d0 D Q L0 Kk ζ R0 H u D5 F5 L5 : ℝ} (hp : 0 < p) (hm : 0 < m)
    (hmL : m ≤ lam) (hh : 0 < h) (hhη : h < 1 - lam) (hlam : lam < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hd0 : 0 < d0) (h13 : D * d0 ≤ (1 - lam) * (h - θ * d0)) (hQ : 0 < Q)
    (eL : p * L0 * (1 - lam) = (1 - lam) - h)
    (eD : p * R0 = m * θ - D) (eH : H = R0 + θ) (hR0 : 0 ≤ R0)
    (eQ : Q = d0 * (θ * (p * (1 - θ) + m) - D))
    (eK : Kk = p * D - Q + h * (p * (1 - θ) + m)) (eζ : ζ = L0 * Q - D)
    (hu1 : 1 ≤ u) (hpl : lam ≤ p) (h11 : h * u < (1 - lam) * (u - (1 - lam)))
    (hQmu : m * u * θ ≤ Q) (hg : Q ≤ (1 - lam) * (lam - θ))
    (hD5 : 0 < D5) (hD5d : D5 ≤ d0) (hc1 : (1 - θ) * d0 ≤ m) (hc2 : θ * d0 ≤ h)
    (hF5 : F5 * (u + D5) = 1) (hL5 : L5 = F5 * D5) :
    0 < (F5 * L0 * Q - L5 * H - (-1) * θ) * Kk +
      ζ * (F5 * Q - L5 * p * H - L5 * h * θ - (-1) * p * θ - (-1) * h) := by
  have hη : 0 < 1 - lam := by linarith
  have hu0 : 0 < u := by linarith
  have hF5p : 0 < F5 := by
    exact pos_of_mul_pos_left (hF5.symm ▸ (zero_lt_one : (0 : ℝ) < 1)) (add_pos hu0 hD5).le
  have hY : 0 < θ * (p * (1 - θ) + m) - D := by
    exact pos_of_mul_pos_right (eQ ▸ hQ) hd0.le
  have hL0 : L0 = ((1 - lam) - h) / (p * (1 - lam)) := by
    field_simp; linarith
  have hl : 0 < ((1 - lam) - h) / p := div_pos (by linarith) hp
  have hHd : H = (m * θ - D) / p + θ := by rw [eH]; field_simp; linarith
  set l := ((1 - lam) - h) / p with hldef
  set Y := θ * (p * (1 - θ) + m) - D with hYdef
  have key : p * (1 - lam) * ((L0 * Q - D5 * H + (u + D5) * θ) * Kk +
      ζ * (Q - D5 * p * H - D5 * h * θ + (u + D5) * (p * θ + h))) =
      h * Y * ((p * u - D5 * m) * (d0 * (l - θ) + (1 - lam)) +
        (p + D5) * d0 * (l * (p * (1 - θ) + m) - D)) := by
    rw [eζ, eK, hL0, eQ, hHd, hldef]
    field_simp
    ring
  have hΘ2 : 0 < d0 * (l - θ) + (1 - lam) := by
    have e : d0 * (l - θ) + (1 - lam) = d0 * l - θ * d0 + (1 - lam) := by ring
    rw [e]; linarith only [mul_pos hd0 hl, hc2, hhη]
  have hs : 0 < p * (1 - θ) + m + (1 - lam) := by
    exact add_pos (add_pos (mul_pos hp (sub_pos.2 hθ1)) hm) hη
  have hΘ3 : 0 < d0 * (l * (p * (1 - θ) + m + (1 - lam)) - D - (1 - lam) * θ) + (1 - lam) ^ 2 := by
    have e : d0 * (l * (p * (1 - θ) + m + (1 - lam)) - D - (1 - lam) * θ) + (1 - lam) ^ 2 =
        d0 * (l * (p * (1 - θ) + m + (1 - lam))) - D * d0 - (1 - lam) * θ * d0 + (1 - lam) ^ 2 := by ring
    rw [e]
    have := mul_pos hd0 (mul_pos hl hs)
    have h2 := mul_pos hη (sub_pos.2 hhη)
    linarith only [this, h2, h13]
  have hbr : 0 < (p * u - D5 * m) * (d0 * (l - θ) + (1 - lam)) +
        (p + D5) * d0 * (l * (p * (1 - θ) + m) - D) := by
    by_cases hb : D5 * ((1 - lam) + m) ≤ p * (u - (1 - lam))
    · have e : (p * u - D5 * m) * (d0 * (l - θ) + (1 - lam)) +
          (p + D5) * d0 * (l * (p * (1 - θ) + m) - D) =
          (p + D5) * (d0 * (l * (p * (1 - θ) + m + (1 - lam)) - D - (1 - lam) * θ) + (1 - lam) ^ 2) +
          (p * (u - (1 - lam)) - D5 * ((1 - lam) + m)) * (d0 * (l - θ) + (1 - lam)) := by ring
      rw [e]
      exact add_pos_of_pos_of_nonneg (mul_pos (show 0 < p + D5 by linarith) hΘ3)
        (mul_nonneg (sub_nonneg.2 hb) hΘ2.le)
    · push Not at hb
      have h16 : p * (u - (1 - lam)) ≤ d0 * ((1 - lam) + m) := by
        have := mul_le_mul_of_nonneg_right hD5d (show 0 ≤ (1 - lam) + m by linarith)
        linarith
      have h17 : p * D < ((1 - lam) - h) * (p * (1 - θ) + m) := by
        have hηu : 1 - lam < u := by linarith
        rcases le_or_gt (1 / 2) (1 - lam) with hη2 | hη2
        · refine A101n.rhs17_big_101n hp hm hη (by linarith) hθ0 hθ1 hηu hh hη2 ?_ h11 ?_
          · have : p * R0 ≥ 0 := mul_nonneg hp.le hR0
            linarith
          · linarith
        · exact A101n.rhs17_small_101n hp hm hη hθ0 hθ1 hηu hu1 hη2 (by linarith)
            h13 h16 h11
      have hlD : 0 < l * (p * (1 - θ) + m) - D := by
        have : l * (p * (1 - θ) + m) = ((1 - lam) - h) * (p * (1 - θ) + m) / p := by
          rw [hldef]; ring
        rw [this]
        have h2 : p * D < ((1 - lam) - h) * (p * (1 - θ) + m) := h17
        rw [sub_pos, lt_div_iff₀ hp]; linarith
      have hd1 : d0 ≤ 1 := by linarith
      have hpu : D5 * m ≤ p * u := by
        have h1 : D5 * m ≤ 1 * m := mul_le_mul_of_nonneg_right (by linarith) hm.le
        have h2 : p * 1 ≤ p * u := mul_le_mul_of_nonneg_left hu1 hp.le
        linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hpu) hΘ2.le)
        (mul_pos (mul_pos (show 0 < p + D5 by linarith) hd0) hlD)
  have h2 : 0 < p * (1 - lam) * ((L0 * Q - D5 * H + (u + D5) * θ) * Kk +
      ζ * (Q - D5 * p * H - D5 * h * θ + (u + D5) * (p * θ + h))) := by
    rw [key]; exact mul_pos (mul_pos hh hY) hbr
  have h3 := pos_of_mul_pos_right h2 (mul_pos hp hη).le
  have e : (F5 * L0 * Q - L5 * H - (-1) * θ) * Kk +
      ζ * (F5 * Q - L5 * p * H - L5 * h * θ - (-1) * p * θ - (-1) * h) =
      F5 * ((L0 * Q - D5 * H + (u + D5) * θ) * Kk +
        ζ * (Q - D5 * p * H - D5 * h * θ + (u + D5) * (p * θ + h))) := by
    rw [hL5]
    linear_combination (-(θ * Kk + ζ * (p * θ + h))) * hF5
  rw [e]; exact mul_pos hF5p h3

/-- `Kk = Z^2 k / DD` (positive cofactor), `k = -q83BC` -/
noncomputable def Kk101r (x : Fin 7 → ℝ³) : ℝ :=
  -(sdOf x).Q - (sdOf x).p ^ 2 * (sdOf x).H + (sdOf x).p * ((sdOf x).p + (sdOf x).m) * (sdOf x).θ -
    (sdOf x).p * (sdOf x).h * (sdOf x).θ + (sdOf x).h * ((sdOf x).p + (sdOf x).m)

theorem gramsd_101r (c : WCtx x F s t) {u v : ℝ³} (a b g a' b' g' : ℝ)
    (hu : u = a • WallEdges.Wv x + b • (x 0 - x 2) + g • (x 6 - x 2))
    (hv : v = a' • WallEdges.Wv x + b' • (x 0 - x 2) + g' • (x 6 - x 2)) :
    ⟪u, v⟫ = DD x * (a * a' * (sdOf x).Q + b * b' * (sdOf x).H + (b * g' + g * b') * (sdOf x).θ +
      g * g') := by
  have hD := (DD_pos F).ne'
  have hc : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  have hH : PP x + th x * WallEdges.chi x = (sdOf x).H * DD x := by
    rw [← en_AA F]; simp only [sdOf]; field_simp
  rw [A90.gI' F a b g a' b' g' hu hv, dlt_zero_c c, hH, hQ, hc]
  have hθ : th x = (sdOf x).θ := rfl
  rw [hθ]; ring

theorem Tvfr_101r (x : Fin 7 → ℝ³) (L : ℝ) :
    A89.Tv x L = L • WallEdges.Wv x + (-1 : ℝ) • (x 0 - x 2) + (0 : ℝ) • (x 6 - x 2) := by
  unfold A89.Tv; module

theorem x21fr_101r (F : S0xFac 9 s0x_S24 x) :
    ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) = (1 : ℝ) • WallEdges.Wv x +
      (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) := by
  rw [WallEdges.Wv_rep F]; simp only [sdOf, pp]; module

theorem x61fr_101r (F : S0xFac 9 s0x_S24 x) :
    ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 6 - x 1) = (1 : ℝ) • WallEdges.Wv x +
      (-(sdOf x).p) • (x 0 - x 2) + ((sdOf x).p + (sdOf x).m) • (x 6 - x 2) := by
  rw [WallEdges.Wv_rep F]; simp only [sdOf, pp]; module

theorem q83BC_Kk_101r (c : WCtx x F s t) :
    ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ((sdOf x).p + (sdOf x).m + (sdOf x).h) * q83BC x =
      -(DD x * Kk101r x) := by
  have e1 : ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ((sdOf x).p + (sdOf x).m + (sdOf x).h) *
      ⟪x 6 - x 1, x 2 - x 1⟫ =
      ⟪((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 6 - x 1),
        ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1)⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hq : ⟪x 6 - x 1, x 2 - x 1⟫ = q83BC x := real_inner_comm _ _
  rw [← hq, e1, gramsd_101r c _ _ _ _ _ _ (x61fr_101r F) (x21fr_101r F)]
  unfold Kk101r; ring

theorem Kkpos_101r (c : WCtx x F s t) (hD : 0 < DS101f x) : 0 < Kk101r x := by
  have hk := kpos_101q c hD
  have a := scA_of_c c
  have hDD := DD_pos F
  have hZ : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  have e := q83BC_Kk_101r c
  have h1 : 0 < ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ((sdOf x).p + (sdOf x).m + (sdOf x).h) *
      (-q83BC x) := mul_pos (mul_pos hZ hZ) hk
  have h2 : 0 < DD x * Kk101r x := by nlinarith
  exact pos_of_mul_pos_right h2 hDD.le

/-- depth at `T` of `v = a W + b I + g E`, scaled by `Kk h` (A109 2b, general form) -/
theorem zgen_101r (c : WCtx x F s t) (hs : 1 ≤ s) (hD : 0 < DS101f x) (a b g : ℝ) (v : ℝ³)
    (hv : v = a • WallEdges.Wv x + b • (x 0 - x 2) + g • (x 6 - x 2)) :
    ⟪v, Tq101q x⟫ * (Kk101r x * (sdOf x).h) = (1 - (sdOf x).lam) * DD x *
      ((a * L0S101f x * (sdOf x).Q - b * (sdOf x).H - g * (sdOf x).θ) * Kk101r x +
        z6endS101f x * (a * (sdOf x).Q - b * (sdOf x).p * (sdOf x).H - b * (sdOf x).h * (sdOf x).θ -
          g * (sdOf x).p * (sdOf x).θ - g * (sdOf x).h)) := by
  have a0 := scA_of_c c
  have hDD := DD_pos F
  have hh := a0.hh
  have hZ : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a0.hp, a0.hm, a0.hh]
  have e1 := inner_Tq_101q c hs v
  have e2 := inner_Tq_101q c hs (x 6 - x 1)
  rw [z6Tq_101q c hD] at e2
  have hq : ⟪x 6 - x 1, x 2 - x 1⟫ = q83BC x := real_inner_comm _ _
  rw [hq] at e2
  have hA : ⟪v, A89.Tv x (L0S101f x)⟫ = DD x * (a * L0S101f x * (sdOf x).Q - b * (sdOf x).H -
      g * (sdOf x).θ) := by
    rw [gramsd_101r c a b g _ _ _ hv (Tvfr_101r x (L0S101f x))]; ring
  have hB : ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪v, x 2 - x 1⟫ = DD x * (a * (sdOf x).Q -
      b * (sdOf x).p * (sdOf x).H - b * (sdOf x).h * (sdOf x).θ - g * (sdOf x).p * (sdOf x).θ -
      g * (sdOf x).h) := by
    rw [← real_inner_smul_right, gramsd_101r c a b g _ _ _ hv (x21fr_101r F)]; ring
  have hz6 := Tz6_101i c (L0S101f x)
  have hq2 := q83BC_Kk_101r c
  have hζ : z6endS101f x = L0S101f x * (sdOf x).Q + (sdOf x).p * (sdOf x).R0 - (sdOf x).m * (sdOf x).θ := rfl
  have hsK : (xTq101q x - xVq101q x) * Kk101r x = (1 - (sdOf x).lam) / (sdOf x).h * z6endS101f x *
      ((sdOf x).p + (sdOf x).m + (sdOf x).h) := by
    apply mul_left_cancel₀ hDD.ne'
    rw [hζ]
    linear_combination (xTq101q x - xVq101q x) * hq2 + (((sdOf x).p + (sdOf x).m + (sdOf x).h) *
      ((sdOf x).p + (sdOf x).m + (sdOf x).h)) * e2 +
      ((1 - (sdOf x).lam) / (sdOf x).h * ((sdOf x).p + (sdOf x).m + (sdOf x).h)) * hz6
  calc ⟪v, Tq101q x⟫ * (Kk101r x * (sdOf x).h)
      = (1 - (sdOf x).lam) * ⟪v, A89.Tv x (L0S101f x)⟫ * Kk101r x +
        ((xTq101q x - xVq101q x) * Kk101r x) * (sdOf x).h * ⟪v, x 2 - x 1⟫ := by
        rw [e1]; field_simp
    _ = (1 - (sdOf x).lam) * ⟪v, A89.Tv x (L0S101f x)⟫ * Kk101r x +
        ((1 - (sdOf x).lam) / (sdOf x).h * z6endS101f x *
          ((sdOf x).p + (sdOf x).m + (sdOf x).h)) * (sdOf x).h * ⟪v, x 2 - x 1⟫ := by rw [hsK]
    _ = (1 - (sdOf x).lam) * (⟪v, A89.Tv x (L0S101f x)⟫ * Kk101r x +
        z6endS101f x * (((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪v, x 2 - x 1⟫)) := by
        field_simp
    _ = _ := by rw [hA, hB]; ring

/-- A92 (11) variant `h u < η (u - η)` -/
theorem h11_101r (c : WCtx x F s t) (hs : 1 ≤ s) :
    (sdOf x).h * (sdOf x).u < (1 - (sdOf x).lam) * ((sdOf x).u - (1 - (sdOf x).lam)) := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have hg := guardS_101f c hs
  have k4 := (sc10_k4k12_c c).1
  have hQh := Qh_c a k4
  have hu := hηu_c a b
  have hu0 : 0 < (sdOf x).u := by linarith [b.hu1]
  have hσ : 0 < 1 - (sdOf x).θ := by linarith [a.hθ1]
  have hl : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have hv0 := b.hv0
  have e1 := b.e1
  have e2 := b.e2
  have hlu : (sdOf x).lam * (sdOf x).u = (sdOf x).v0 * ((sdOf x).u - (1 - (sdOf x).lam)) := by
    have := b.e1
    field_simp at this
    linarith
  have hRv : (sdOf x).v0 ≤ (sdOf x).R := by
    rw [e2]
    have : 0 ≤ (sdOf x).κ / (sdOf x).u := div_nonneg a.hκ0 hu0.le
    nlinarith
  have hθl : (sdOf x).θ * (1 - (sdOf x).lam) > 0 := mul_pos a.hθ0 hη
  have hR : (sdOf x).h * (sdOf x).R < (1 - (sdOf x).lam) * (sdOf x).lam := by
    have : (sdOf x).h * (sdOf x).R * (1 - (sdOf x).θ) < (1 - (sdOf x).lam) * (sdOf x).lam *
        (1 - (sdOf x).θ) := by nlinarith [mul_pos hη hθl]
    exact lt_of_mul_lt_mul_right this hσ.le
  have hhv : (sdOf x).h * (sdOf x).v0 < (1 - (sdOf x).lam) * (sdOf x).lam := by
    nlinarith [mul_le_mul_of_nonneg_left hRv a.hh.le]
  have hfin : (sdOf x).lam * ((sdOf x).h * (sdOf x).u) <
      (sdOf x).lam * ((1 - (sdOf x).lam) * ((sdOf x).u - (1 - (sdOf x).lam))) := by
    have hdu : 0 < (sdOf x).u - (1 - (sdOf x).lam) := by linarith
    have e : (sdOf x).lam * ((sdOf x).h * (sdOf x).u) =
        ((sdOf x).h * (sdOf x).v0) * ((sdOf x).u - (1 - (sdOf x).lam)) := by
      rw [show (sdOf x).lam * ((sdOf x).h * (sdOf x).u) = (sdOf x).h * ((sdOf x).lam * (sdOf x).u) by ring, hlu]
      ring
    nlinarith [mul_lt_mul_of_pos_right hhv hdu]
  exact lt_of_mul_lt_mul_left hfin hl.le

theorem Dd0_101r (c : WCtx x F s t)
    (h13 : DS101f x ≤ (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ)) :
    DS101f x * (sdOf x).d0 ≤ (1 - (sdOf x).lam) * ((sdOf x).h - (sdOf x).θ * (sdOf x).d0) := by
  have a := scA_of_c c
  have := mul_le_mul_of_nonneg_right h13 a.hd0.le
  have hd0 := a.hd0.ne'
  have e : (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ) * (sdOf x).d0 =
      (1 - (sdOf x).lam) * ((sdOf x).h - (sdOf x).θ * (sdOf x).d0) := by
    field_simp
  linarith

theorem eQ_101r (c : WCtx x F s t) : (sdOf x).Q = (sdOf x).d0 * ((sdOf x).θ * ((sdOf x).p * (1 - (sdOf x).θ) +
    (sdOf x).m) - DS101f x) := by
  have a := scA_of_c c
  rw [a.eQ, a.eP]; unfold DS101f; ring

theorem eK_101r (c : WCtx x F s t) : Kk101r x = (sdOf x).p * DS101f x - (sdOf x).Q +
    (sdOf x).h * ((sdOf x).p * (1 - (sdOf x).θ) + (sdOf x).m) := by
  have a := scA_of_c c
  unfold Kk101r DS101f; rw [a.eR0]; ring

/-- `z3 = (w + η) z2 > 0` at `T`; needs only `h < η` and (13) (not `z6end <= 0`) -/
theorem z3Tq_101q (c : WCtx x F s t) (hs : 1 ≤ s) (hD : 0 < DS101f x)
    (h13 : DS101f x ≤ (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ)) :
    0 < ⟪x 3 - x 6, Tq101q x⟫ := by
  have a := scA_of_c c
  have hv3 : x 3 - x 6 = (1 : ℝ) • WallEdges.Wv x + (0 : ℝ) • (x 0 - x 2) +
      ((sdOf x).lam - 1) • (x 6 - x 2) := by
    simp only [sdOf]; unfold WallEdges.Wv; module
  have key := zgen_101r c hs hD 1 0 ((sdOf x).lam - 1) _ hv3
  have hK := Kkpos_101r c hD
  have hC := c3core_101r (H := (sdOf x).H) a.hp a.hh (h_lt_etaS_101f c hs) a.hl1 a.hθ1 a.hm a.hd0
    (Dd0_101r c h13) (Qpos_101f c) (L0eq_101q c hs) (eQ_101r c) (eK_101r c)
    (show z6endS101f x = L0S101f x * (sdOf x).Q - DS101f x by unfold z6endS101f DS101f; ring)
  have hDD := DD_pos F
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have : 0 < ⟪x 3 - x 6, Tq101q x⟫ * (Kk101r x * (sdOf x).h) := by
    rw [key]; exact mul_pos (mul_pos hη hDD) hC
  by_contra hn; push Not at hn
  nlinarith [mul_pos hK a.hh]

theorem z5Tq_101q (c : WCtx x F s t) (hs : 1 ≤ s) (hD : 0 < DS101f x)
    (h13 : DS101f x ≤ (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ)) :
    0 < ⟪x 5 - x 6, Tq101q x⟫ := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have W := A54.wd_of A54.psiPos c.N
  have ht := t_lt_of_s_ge c hs
  obtain ⟨hD5, hD5d⟩ := D5_le_101k c ht
  have hF5 := (WallEdges.F5_pos F W.H.hhp).ne'
  have hFu : WallEdges.F5 x * (sdOf x).u + WallEdges.L5 x = 1 := by
    simp only [sdOf, enU]; field_simp; ring
  have hLD : WallEdges.L5 x = WallEdges.F5 x * (sdOf x).D5 := by
    simp only [sdOf, A54.D5]; field_simp
  have hv5 : x 5 - x 6 = WallEdges.F5 x • WallEdges.Wv x + WallEdges.L5 x • (x 0 - x 2) +
      (-1 : ℝ) • (x 6 - x 2) := by
    have := vec5_c c
    rw [show x 5 - x 6 = (x 5 - x 2) - (x 6 - x 2) by abel, this]; module
  have key := zgen_101r c hs hD (WallEdges.F5 x) (WallEdges.L5 x) (-1) _ hv5
  have hK := Kkpos_101r c hD
  have hFa : WallEdges.F5 x * ((sdOf x).u + (sdOf x).D5) = 1 := by rw [mul_add, ← hLD]; exact hFu
  have hC := c5core_101r (lam := (sdOf x).lam) (R0 := (sdOf x).R0) (H := (sdOf x).H)
    (u := (sdOf x).u) (D5 := (sdOf x).D5) (F5 := WallEdges.F5 x) (L5 := WallEdges.L5 x)
    a.hp a.hm a.hmL a.hh (h_lt_etaS_101f c hs) a.hl1 a.hθ0 a.hθ1 a.hd0 (Dd0_101r c h13)
    (Qpos_101f c) (L0eq_101q c hs)
    (show (sdOf x).p * (sdOf x).R0 = (sdOf x).m * (sdOf x).θ - DS101f x by unfold DS101f; ring)
    (by linarith [a.eR0]) a.hR0 (eQ_101r c) (eK_101r c)
    (show z6endS101f x = L0S101f x * (sdOf x).Q - DS101f x by unfold z6endS101f DS101f; ring)
    b.hu1 (by linarith [sc10_k2_101k c, b.hu1, h_lt_etaS_101f c hs]) (h11_101r c hs)
    (Qmu_c a (sc10_k3_c c)) (guardS_101f c hs) hD5 hD5d (sc_c13_g c).1 (sc_θd_c c) hFa hLD
  have hDD := DD_pos F
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have : 0 < ⟪x 5 - x 6, Tq101q x⟫ * (Kk101r x * (sdOf x).h) := by
    rw [key]; exact mul_pos (mul_pos hη hDD) hC
  by_contra hn; push Not at hn
  nlinarith [mul_pos hK a.hh]

theorem hTq_frame_101q (x : Fin 7 → ℝ³) :
    Tq101q x = (-1 : ℝ) • (x 0 - x 1) + xTq101q x • (x 2 - x 1) + lS101f x • (x 6 - x 1) := by
  simp [Tq101q, Tp]

theorem g53Tq_101q (c : WCtx x F s t) (hs : 1 ≤ s) :
    LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) (Tq101q x))
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) (-(x 2 - x 1)))
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) (-(x 0 - x 1))) := by
  left
  have a := scA_of_c c
  have ht := t_lt_of_s_ge c hs
  obtain ⟨hD5, -⟩ := D5_le_101k c ht
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have hL := L0eq_101q c hs
  have hL0 := L0S_pos_101f c hs
  have hg := g53_101k c hs hD5
  rw [Tdet53_101k c] at hg
  have hdd2 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  have hcv := pos_of_mul_pos_right hg hdd2.le
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have E53 : x 3 - x 5 = (oblX0 x 3 - oblX0 x 5) • (x 0 - x 1) + (oblX2 x 3 - oblX2 x 5) • (x 2 - x 1) +
      (oblX6 x 3 - oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, coord_eq F 3, coord_eq F 5]; module
  rw [det3_cc E53 hB (hTq_frame_101q x)]
  have hl : lS101f x = (1 - (sdOf x).lam) * L0S101f x := by
    unfold lS101f L0S101f; field_simp [a.hp.ne', hη.ne']
  have hcq : 0 < (oblX0 x 3 - oblX0 x 5) * lS101f x + (oblX6 x 3 - oblX6 x 5) := by
    have key : (sdOf x).h * ((oblX0 x 3 - oblX0 x 5) * lS101f x + (oblX6 x 3 - oblX6 x 5)) =
        (1 - (sdOf x).lam) * ((oblX0 x 3 - oblX0 x 5) * (WallEdges.hh x * L0S101f x) +
          (oblX6 x 3 - oblX6 x 5) * (1 - oblX0 x 3 * L0S101f x)) := by
      have hp3 : oblX0 x 3 = (sdOf x).p := rfl
      have hh' : WallEdges.hh x = (sdOf x).h := rfl
      rw [hh', hp3, hl]
      linear_combination (oblX6 x 3 - oblX6 x 5) * hL
    have := mul_pos hη hcv
    rw [← key] at this
    exact pos_of_mul_pos_right this a.hh.le
  nlinarith [mul_pos hcq hdd2]

theorem g36Tq_101q (c : WCtx x F s t) (hs : 1 ≤ s) :
    LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) (Tq101q x))
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) (-(x 2 - x 1)))
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) (-(x 0 - x 1))) := by
  have a := scA_of_c c
  have hhη := h_lt_etaS_101f c hs
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a.hl1]
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hnB : -(x 2 - x 1) = (0 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have E36 : x 6 - x 3 = (-oblX0 x 3) • (x 0 - x 1) + (-oblX2 x 3) • (x 2 - x 1) +
      (1 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, coord_eq F 3]; module
  have hpl : (sdOf x).p * lS101f x = (1 - (sdOf x).lam) - (sdOf x).h := by
    unfold lS101f; field_simp [a.hp.ne']
  have hs' : oblX6 x 3 = WallEdges.hh x + WallEdges.lam x := by unfold WallEdges.hh; ring
  refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · rw [det3_cc E36 hB (hTq_frame_101q x)]
    have hp3 : oblX0 x 3 = (sdOf x).p := rfl
    have hh' : WallEdges.hh x = (sdOf x).h := rfl
    have hla : WallEdges.lam x = (sdOf x).lam := rfl
    rw [hs', hh', hla, hp3]
    linear_combination (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) *
      (-(hpl))
  · rw [det3_cc E36 hB hnB]; ring
  · refine (Tdet36A_101k c).2 ?_
    rw [hs']
    have := hhη
    simp only [sdOf] at this
    linarith


/-- S6 (A109 sec. 2): lex levels `(T, -B, -A)` at the explicit point `T` of `z6 = 0`. -/
theorem split_z6negS101f_q (c : WCtx x F s t) (hs : 1 ≤ s) (hz : z6endS101f x ≤ 0)
    (hD : 0 < DS101f x) (h13 : DS101f x ≤ (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ)) :
    Gen.SplitAny F := by
  have hL : ¬ Gen.LexAny F := c.N.1.2.1.1.2.2.2.1
  have hl := lpos_lt1_101q c hs
  have hxp := xT_pos_101q c hs hD
  have hk := kpos_101q c hD
  have hT := hTq_frame_101q x
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F one_pos hxp hl.1 (A581.n7_tilt F (B17Bridge.w_pos c.N.1))
    (show Tq101q x = -(1:ℝ) • (x 0 - x 1) + xTq101q x • (x 2 - x 1) + lS101f x • (x 6 - x 1) by
      rw [hT])
  have n2 := n2Tq_101q c hs hz hD
  have n3 := n3Tq_101q c hs hz hD
  have n4 := n4Tq_101q c hs hD
  have n8 := n8Tq_101q c hs hD
  have z2 := z2Tq_101q c hs hD
  have z3 := z3Tq_101q c hs hD h13
  have z5 := z5Tq_101q c hs hD h13
  have z6 := z6Tq_101q c hD
  have n2B : 0 < ⟪F.N 2, x 2 - x 1⟫ := by rw [A91.n2B_eq F]; exact A91.n2A_pos F
  have n6B : 0 < ⟪F.N 6, x 2 - x 1⟫ := by
    rw [F.inner_sub 6 2 1, F.zero 6 2 (by decide)]; linarith [F.neg 6 1 (by decide)]
  have k6 : 0 < ⟪x 6 - x 1, -(x 2 - x 1)⟫ := by
    rw [inner_neg_right, real_inner_comm]; exact hk
  have z2' : 0 < ⟪x 2 - x 6, Tq101q x⟫ := by
    rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_left, z6]; linarith
  have hlex2 : ∀ {a : ℝ} {m : ℝ³} {A : ℝ³}, a ≤ 0 → 0 < ⟪m, x 2 - x 1⟫ →
      LexPos3 (-a) (-⟪m, -(x 2 - x 1)⟫) (-⟪m, A⟫) := by
    intro a m A ha hm
    rcases ha.lt_or_eq with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, Or.inl (by rw [inner_neg_right]; linarith)⟩
  by_cases h6 : 0 < ⟪F.N 6, Tq101q x⟫
  · refine split12536L3_101q F c.N.1 (xs := 1) one_pos hxp hl.1
      (show Tq101q x = -(1:ℝ) • (x 0 - x 1) + xTq101q x • (x 2 - x 1) + lS101f x • (x 6 - x 1) by
        rw [hT]) (-(x 2 - x 1)) (-(x 0 - x 1))
      (hlex2 n2 n2B) (Or.inl (by linarith)) (Or.inl (by linarith)) (Or.inl h6) (Or.inl (by linarith))
      (g53Tq_101q c hs) (g36Tq_101q c hs) (Or.inl z2') (Or.inl (by simpa using z5))
      (Or.inl (by simpa using z3)) (Or.inr ⟨z6, Or.inl k6⟩)
  · exfalso
    push Not at h6
    refine hL (lexAny6321_101q F (Tq101q x) (-(x 2 - x 1)) (-(x 0 - x 1)) (Or.inl n5) (Or.inl n7) ?_ ?_ ?_ ?_)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact hlex2 n2 n2B
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact hlex2 h6 n6B
      · exact Or.inl (by linarith)
    · refine Or.inr ⟨by simp only [inner_sub_left] at z6 ⊢; linarith, Or.inl ?_⟩
      simpa [inner_sub_left, inner_neg_right] using k6
    · exact Or.inl (by simp only [inner_sub_left] at z3 z6 ⊢; linarith)
    · exact Or.inl (by simp only [inner_sub_left] at z2 z6 ⊢; linarith)


theorem split_z6negS101f (c : WCtx x F s t) (hs : 1 ≤ s) (hz : z6endS101f x ≤ 0)
    (hD : 0 < DS101f x) (h13 : DS101f x ≤ (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ)) :
    Gen.SplitAny F := split_z6negS101f_q c hs hz hD h13

end S6c101

/-- the entire `s >= 1` branch (A92 sec. 1c, 2a, 2b). -/
theorem branch_s_ge (c : WCtx x F s t) (hs : 1 ≤ s) : Gen.SplitAny F := by
  by_cases hz : 0 < z6endS101f x
  · exact split_z6posS101f c hs hz
  · push Not at hz
    obtain ⟨-, hD⟩ := DS_pos_of_z6_101f c hs hz
    by_cases hL : Gen.LexAny F
    · exact absurd hL c.N.1.2.1.1.2.2.2.1
    · exact split_z6negS101f c hs hz hD (D_boundS101f c hs hL hD)




theorem branch_t_neg (c : WCtx x F s t) (ht : 1 ≤ t) (hz : z2end (sdOf x) ≤ 0)
    (hD : (sdOf x).D4 * (sdOf x).h ≤ (sdOf x).p * (sdOf x).R) : Gen.SplitAny F := by
  have hQ := hQ_of_t_ge_g c ht
  have hz' := z2_nonpos_g c hz
  by_cases hL : Gen.LexAny F
  · exact absurd hL c.N.1.2.1.1.2.2.2.1
  · exact finish_g c ht hQ hz' (D_bound_g c ht hL hQ hz') hD

/-! ## `Ctx2` without `ha` (A92 Ctx2 bridges ported; `ha` was used only by `v_lt_p`) -/

open Minimality.A92 (Reg2)

structure Ctx2b101b (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  N : N2Hyp x F s t
  C : Cover11 (B5 x) (B4 x) (pp x) (ys F)
  R : Residue12 (QQ x) (WallEdges.dlt x) (PP x) (pp x) (ys F) (D5 x) (WallEdges.lam x) (e5 x) (D4 x)
        (1 - WallEdges.lam x) (e4 x)
  d : ⟪x 0, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫
  χ : WallEdges.chi x ≤ ⟪x 0 - x 2, x 0 - x 2⟫
  hV : ⟪F.N 3, x 6 - x 2⟫ ≤ 0
  hs : s < 1
  ht : t < 1

open Minimality.WallEdges (chi dlt lam F4 F5 L4 L5 K4 mm hh)


/-! ported from A83 (they use only `N, R, d, χ`) -/

theorem dlt_zero_2_101b (c : Ctx2b101b x F s t) : dlt x = 0 := by
  have h := c.d
  have e : Tie236.Vv x = -WallEdges.Wv x := WallEdges.Vv_eq_neg x
  rw [e] at h
  simp only [inner_neg_right] at h
  have hd : dlt x = -⟪x 0 - x 2, WallEdges.Wv x⟫ := rfl
  rw [hd]
  have : ⟪x 0 - x 2, WallEdges.Wv x⟫ = ⟪x 0, WallEdges.Wv x⟫ - ⟪x 2, WallEdges.Wv x⟫ := inner_sub_left _ _ _
  linarith

theorem PP_pos_2_101b (c : Ctx2b101b x F s t) : 0 < PP x := by
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have h1 : pp x ≤ ys F := c.R.1
  rcases (PP_nonneg (x := x)).lt_or_eq with h | h
  · exact h
  · exfalso
    have hJ : Jv x = 0 := inner_self_eq_zero.1 h.symm
    have : ys F = 0 := by unfold ys s3; rw [hJ]; simp
    linarith

theorem kap_lt_2_101b (c : Ctx2b101b x F s t) : enKa x < WallEdges.mm x := by
  have W := A54.wd_of A54.psiPos c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hbb : oblX2 x 4 = WallEdges.F4 x * (WallEdges.mm x - enKa x) := by
    unfold enKa WallEdges.K4; field_simp; ring
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hF4.le (sub_nonneg.2 hc)]

theorem scA_of_2_101b (c : Ctx2b101b x F s t) : ScA (sdOf x) := by
  have W := A54.wd_of A54.psiPos c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hD := DD_pos F
  have hp0 : 0 < pp x := T.X0_pos (v := 3) (by decide)
  have hP := PP_pos_2_101b c
  have hQ : 0 < QQ x := W.H.Qp
  have hdl := dlt_zero_2_101b c
  have hc : chi x = th x * DD x := by unfold th; field_simp
  have hth : th x = chi x / DD x := rfl
  have hI : 0 < ⟪x 0 - x 2, x 0 - x 2⟫ := by
    have hx := Minimality.H24.SAT.inj_of_fac F
    exact real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hAA := en_AA F
  refine ⟨hp0, WallEdges.mm_pos F W.H.hO W.H.hR, div_nonneg (WallEdges.K4_nonneg F W.H.hO W.H.hR W.H.hC W.H.h4) hF4.le,
    kap_lt_2_101b c, ?_, WallEdges.hh_pos F W.H.hO W.H.hR, ?_, A54.th_pos W, A54.th_lt W, W.H.lam1, ?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · show WallEdges.mm x ≤ WallEdges.lam x
    have := W.H.hq; unfold WallEdges.mm; linarith
  · show WallEdges.hh x ≤ 1 - WallEdges.lam x
    have := W.H.hr; unfold WallEdges.hh; linarith
  · show 0 < enD0 x
    unfold enD0; rw [hdl]; simp only [zero_add, mul_zero, add_zero]
    exact div_pos hQ (mul_pos hp0 hP)
  · exact div_pos hI hD
  · show 0 ≤ ⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x
    rw [hth, ← sub_div]; exact div_nonneg (by have := c.χ; linarith) hD.le
  · show PP x / DD x = (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) + th x * (1 - th x)
    rw [hAA, hc]; field_simp; ring
  · show QQ x / DD x = pp x * enD0 x * (PP x / DD x)
    unfold enD0; rw [hdl]; simp only [zero_add, mul_zero, add_zero]
    field_simp

theorem vecM_2_101b (c : Ctx2b101b x F s t) : x 4 - x 0 = WallEdges.F4 x • WallEdges.Wv x + (WallEdges.L4 x - 1) • (x 0 - x 2) +
    (WallEdges.K4 x - WallEdges.L4 x + 1) • (x 6 - x 2) := by
  have W := A54.wd_of A54.psiPos c.N
  have := WallEdges.id4 F W.H.hO W.H.hR
  rw [show x 4 - x 0 = (x 4 - x 6) + (x 6 - x 2) - (x 0 - x 2) by abel, this]
  module

theorem vec4_2_101b (c : Ctx2b101b x F s t) : x 4 - x 2 = WallEdges.F4 x • WallEdges.Wv x + WallEdges.L4 x • (x 0 - x 2) +
    (WallEdges.K4 x - WallEdges.L4 x + 1) • (x 6 - x 2) := by
  have W := A54.wd_of A54.psiPos c.N
  have := WallEdges.id4 F W.H.hO W.H.hR
  rw [show x 4 - x 2 = (x 4 - x 6) + (x 6 - x 2) by abel, this]
  module

theorem vec5_2_101b (c : Ctx2b101b x F s t) : x 5 - x 2 = WallEdges.F5 x • WallEdges.Wv x + WallEdges.L5 x • (x 0 - x 2) +
    (0:ℝ) • (x 6 - x 2) := by
  have W := A54.wd_of A54.psiPos c.N
  rw [WallEdges.id3 F W.H.hhp W.H.hwall]; simp

/-- `z5 - z2 = F4 * DD * F5 (Q - D5 L)` at `M`; `z6 - z2 = F4 DD B0`; `z4 - z2 = F4 DD F4 (Q - D4 L + R B0)` -/
theorem bridge52_2_101b (c : Ctx2b101b x F s t) :
    ⟪x 5 - x 2, x 4 - x 0⟫ = WallEdges.F4 x * DD x * (WallEdges.F5 x * ((sdOf x).Q - (sdOf x).D5 * (sdOf x).L)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hF5 := (WallEdges.F5_pos F W.H.hhp).ne'
  have hD := (DD_pos F).ne'
  rw [vec5_2_101b c, vecM_2_101b c, gI F, dlt_zero_2_101b c]
  have hc : chi x = th x * DD x := by unfold th; field_simp
  simp only [sdOf, enV4, enKa, A54.D5, en_AA F, hc]
  field_simp
  ring

theorem bridge62_2_101b (c : Ctx2b101b x F s t) :
    ⟪x 6 - x 2, x 4 - x 0⟫ = WallEdges.F4 x * DD x * (sdOf x).B0 := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hD := (DD_pos F).ne'
  rw [vec6, vecM_2_101b c, gI F, dlt_zero_2_101b c]
  have hc : chi x = th x * DD x := by unfold th; field_simp
  simp only [sdOf, enV4, enKa, hc]
  field_simp
  ring

theorem bridge42_2_101b (c : Ctx2b101b x F s t) :
    ⟪x 4 - x 2, x 4 - x 0⟫ = WallEdges.F4 x * DD x *
      (WallEdges.F4 x * ((sdOf x).Q - (sdOf x).D4 * (sdOf x).L + (sdOf x).R * (sdOf x).B0)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hD := (DD_pos F).ne'
  rw [vec4_2_101b c, vecM_2_101b c, gI F, dlt_zero_2_101b c]
  have hc : chi x = th x * DD x := by unfold th; field_simp
  simp only [sdOf, enV4, enKa, A54.D4, enRR, en_AA F, hc]
  field_simp
  ring
theorem F5_eq_2_101b (c : Ctx2b101b x F s t) : WallEdges.F5 x = 1 / ((sdOf x).u + (sdOf x).D5) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF := (WallEdges.F5_pos F W.H.hhp).ne'
  simp only [sdOf, enU, A54.D5]
  field_simp
  ring
theorem F4_eq_2_101b (c : Ctx2b101b x F s t) : WallEdges.F4 x = 1 / ((sdOf x).v + (sdOf x).D4) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  simp only [sdOf, enV4, A54.D4]
  field_simp
  ring

theorem reg2_of_101b (c : Ctx2b101b x F s t) : Reg2 (sdOf x) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have A := scA_of_2_101b c
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have he : ⟪F.N 3, x 6 - x 2⟫ ≤ 0 := c.hV
  have hom := en_om F
  have hua := en_ua W
  have hRa := en_Ra W
  have hl0 := W.H.lamp
  have hl1 := W.H.lam1
  have hκ0 : 0 ≤ enKa x := A.hκ0
  have hκm : enKa x < WallEdges.mm x := A.hκm
  have hmL : WallEdges.mm x ≤ WallEdges.lam x := A.hmL
  set a := ⟪F.N 3, x 0 - x 2⟫ with ha_def
  set e := ⟪F.N 3, x 6 - x 2⟫ with he_def
  have hu : enU x = (a - lam x * e) / a := by
    rw [eq_div_iff ha.ne']; rw [hom] at hua; linarith
  have hae' : 0 < a - e := by linarith
  have hae2 : 0 < a - lam x * e := by nlinarith [mul_nonneg hl0.le (neg_nonneg.2 he)]
  have hd : enU x - (1 - lam x) = lam x * (a - e) / a := by rw [hu]; field_simp; ring
  have hdpos : 0 < enU x - (1 - lam x) := by rw [hd]; positivity
  have hv0 : lam x * enU x / (enU x - (1 - lam x)) = (a - lam x * e) / (a - e) := by
    rw [hd, hu]
    field_simp
  have hu1 : 1 ≤ enU x := by
    rw [hu, le_div_iff₀ ha]; nlinarith [mul_nonneg hl0.le (neg_nonneg.2 he)]
  have hu0 : 0 < enU x := by linarith
  have hR : enRR x = ((a - lam x * e) + enKa x * a) / (a - e) := by
    rw [eq_div_iff hae'.ne']; rw [hom] at hRa; linarith
  have hv01 : (a - lam x * e) / (a - e) ≤ 1 := by
    rw [div_le_one hae']; nlinarith [mul_nonneg (sub_nonneg.2 hl1.le) (neg_nonneg.2 he)]
  have hvpos : 0 < enV4 x := by
    have : enV4 x = enRR x - enKa x := by unfold enRR; ring
    rw [this, hR, sub_pos, lt_div_iff₀ hae']
    nlinarith [mul_nonneg (sub_nonneg.2 (hκm.trans_le hmL).le) (neg_nonneg.2 he)]
  have e2 : enRR x = lam x * enU x / (enU x - (1 - lam x)) * (1 + enKa x / enU x) := by
    rw [hv0]
    have : enRR x = ((a - lam x * e) + enKa x * a) / (a - e) := hR
    rw [this, hu]; field_simp
  refine ⟨hu1, ?_, ?_, hvpos, ?_, ?_, e2⟩
  · show 0 < lam x * enU x / (enU x - (1 - lam x))
    rw [hv0]; positivity
  · show lam x * enU x / (enU x - (1 - lam x)) ≤ 1
    rw [hv0]; exact hv01
  · show enV4 x ≤ lam x * enU x / (enU x - (1 - lam x))
    have h1 : enKa x / enU x ≤ enKa x := div_le_self hκ0 hu1
    have h2 : lam x * enU x / (enU x - (1 - lam x)) * (enKa x / enU x) ≤ 1 * enKa x :=
      mul_le_mul (by rw [hv0]; exact hv01) h1 (div_nonneg hκ0 hu0.le) zero_le_one
    have hR2 : enRR x = enV4 x + enKa x := rfl
    rw [e2] at hR2
    nlinarith [h2]
  · show (1 - lam x) / enU x + lam x / (lam x * enU x / (enU x - (1 - lam x))) = 1
    field_simp
    linarith

theorem facings2_101b (c : Ctx2b101b x F s t) : 0 < ⟪F.N 6, x 4 - x 0⟫ ∧ 0 < ⟪F.N 8, x 4 - x 0⟫ := by
  have hCR := c.N.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht1 := c.ht
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · have e := congrArg (fun w => ⟪F.N 6, w⟫) hx3
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 6 3 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at e
    have hn := F.neg 6 0 (by decide)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hs.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 ht1) (neg_pos.2 hn)]
  · rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]

theorem gm_pos83_2_101b (c : Ctx2b101b x F s t) : 0 < q83A x * q83B x - q83AB x ^ 2 ∧ 0 < q83A x * q83C x - q83AC x ^ 2 ∧
    q83AB x ≤ 0 ∧ q83AC x ≤ 0 ∧ q83BC x ≤ 0 ∧ 0 < q83A x ∧ 0 < q83B x ∧ 0 < q83C x := by
  have W := A54.wd_of A54.psiPos c.N
  have hO := W.H.hO
  have nA1 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; ring
  have nB1 : ⟪F.N 1, x 2 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 1 2 1, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
  have nA0 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 0 0 1, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
  have nC0 : ⟪F.N 0, x 6 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 0 6 1, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  have nA5 : ⟪F.N 5, x 0 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nA5 (by rw [h0, inner_zero_right]))
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nB1 (by rw [h0, inner_zero_right]))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nC0 (by rw [h0, inner_zero_right]))
  have cAB := cs_strict nA1 nB1 hg
  have cAC := cs_strict nA0 nC0 hg
  refine ⟨?_, ?_, ?_, ?_, ?_, hg, hX, hY⟩
  · unfold q83A q83B q83AB; linarith
  · unfold q83A q83C q83AC; linarith
  · exact hO.1
  · exact hO.2.1
  · exact hO.2.2
theorem gram_data_2_101b (c : Ctx2b101b x F s t) :
    pp x * q83AC x + mm x * q83BC x + hh x * q83C x = pp x * q83AB x + mm x * q83B x + hh x * q83BC x ∧
    pp x * q83A x + mm x * q83AB x + hh x * q83AC x = pp x * q83AB x + mm x * q83B x + hh x * q83BC x ∧
    DD x = q83C x - 2 * q83BC x + q83B x ∧
    ⟪x 0 - x 2, x 0 - x 2⟫ = q83A x - 2 * q83AB x + q83B x ∧
    chi x = q83AC x - q83BC x - q83AB x + q83B x ∧
    pp x * enD0 x * PP x = (pp x + mm x + hh x) * (pp x * q83AB x + mm x * q83B x + hh x * q83BC x) ∧
    PP x = ⟪x 0 - x 2, x 0 - x 2⟫ - 2 * th x * chi x + th x ^ 2 * DD x := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hP := PP_pos_2_101b c
  have hWB : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 6 - x 1, x 2 - x 1⟫ := by
    unfold enWB; rw [WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hWC : pp x * ⟪x 0 - x 1, x 6 - x 1⟫ + mm x * ⟪x 2 - x 1, x 6 - x 1⟫ + hh x * ⟪x 6 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← en_WC F, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hcb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hE : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have hA2 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have gD : ∀ C B : ℝ³, ⟪C - B, C - B⟫ = ⟪C, C⟫ - 2 * ⟪B, C⟫ + ⟪B, B⟫ := by
    intro C B; simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm B C]; ring
  have gχ : ∀ A B C : ℝ³, ⟪C - B, A - B⟫ = ⟪A, C⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪B, B⟫ := by
    intro A B C; simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm A C, real_inner_comm B C, real_inner_comm A B]; ring
  have hDD : DD x = ⟪x 6 - x 1, x 6 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold DD; rw [hE]; exact gD _ _
  have hχ : chi x = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
      ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold chi; rw [hE, hA2]; exact gχ _ _ _
  have hWA : ⟪WallEdges.Wv x, x 0 - x 1⟫ = enWB x := by
    have h0 : ⟪WallEdges.Wv x, x 0 - x 2⟫ = 0 := by
      rw [real_inner_comm, WallEdges.haW x, dlt_zero_2_101b c]; simp
    rw [hA2, inner_sub_right] at h0; unfold enWB; linarith
  have hWA2 : pp x * ⟪x 0 - x 1, x 0 - x 1⟫ + mm x * ⟪x 0 - x 1, x 2 - x 1⟫ + hh x * ⟪x 0 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← hWA, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1)]
  have hI2 : ⟪x 0 - x 2, x 0 - x 2⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - 2 * ⟪x 0 - x 1, x 2 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    rw [hA2, gD]; have := real_inner_comm (x 0 - x 1) (x 2 - x 1); linarith
  have hd : enD0 x = QQ x / (pp x * PP x) := by unfold enD0; rw [dlt_zero_2_101b c]; simp
  have hQP := en_QP F
  rw [dlt_zero_2_101b c] at hQP
  have hQ : pp x * enD0 x * PP x = QQ x := by rw [hd]; field_simp
  have hPP : PP x = ⟪x 0 - x 2, x 0 - x 2⟫ - 2 * th x * chi x + th x ^ 2 * DD x := by
    have hAE : ⟪x 0 - x 2, x 6 - x 2⟫ = chi x := by rw [real_inner_comm]; exact WallEdges.haE x
    have hEA : ⟪x 6 - x 2, x 0 - x 2⟫ = chi x := WallEdges.haE x
    have hDDe : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
    have key : ∀ A E : ℝ³, ⟪A - th x • E, A - th x • E⟫ = ⟪A, A⟫ - 2 * th x * ⟪E, A⟫ + th x ^ 2 * ⟪E, E⟫ := by
      intro A E
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm A E]; ring
    unfold PP Jv sJ
    rw [key, hEA, hDDe]
  refine ⟨?_, ?_, hDD, hI2, hχ, ?_, hPP⟩
  · show _ = _; unfold q83AC q83BC q83C q83AB q83B; rw [hWC, hWB, hcb]
  · unfold q83A q83AB q83AC q83B q83BC; rw [hWA2, hWB, hcb]
  · rw [hQ]; rw [hWB, hcb] at hQP; unfold q83AB q83B q83BC; linarith [hQP]
  
theorem sc10_k3_2_101b (c : Ctx2b101b x F s t) :
    (sdOf x).m * (sdOf x).u ≤ (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (1 - (sdOf x).θ)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hRup := G10DUWire.notRupert_of_coreRest c.N.1
  have cap := A57.en_refCap c.N hRup
  obtain ⟨-, hM3, -, hAC, hBC, hA, -, hC⟩ := gm_pos83_2_101b c
  obtain ⟨R1, R2, hDD, hI2, hχ, hQ, hPP⟩ := gram_data_2_101b c
  have hD := DD_pos F
  have hP := PP_pos_2_101b c
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hhp := W.H.hhp
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have a := scA_of_2_101b c
  have b := reg2_of_101b c
  have hθ : th x * DD x = chi x := (gram F).hθ
  have hμM : enMu' x * (q83A x * q83C x - q83AC x ^ 2) =
      (q83C x - q83AC x) * (-q83AB x) + (q83A x - q83AC x) * (-q83BC x) := by
    unfold enMu'; exact div_mul_cancel₀ _ hM3.ne'
  have hAB := (gm_pos83_2_101b c).2.2.1
  have hμ0 : 0 ≤ enMu' x := by
    have e : enMu' x = ((q83C x - q83AC x) * (-q83AB x) + (q83A x - q83AC x) * (-q83BC x)) /
        (q83A x * q83C x - q83AC x ^ 2) := rfl
    rw [e]
    apply div_nonneg _ hM3.le
    have h1 : 0 ≤ q83C x - q83AC x := by linarith
    have h2 : 0 ≤ q83A x - q83AC x := by linarith
    exact add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg h2 (by linarith))
  have K := k3_alg (pp x) (mm x) (hh x) (q83A x) (q83AB x) (q83AC x) (q83BC x) (q83B x) (q83C x) (enMu' x)
    R1 R2 hμM hM3
  have hΦ : PP x * DD x = (q83A x - 2 * q83AB x + q83B x) * (q83C x - 2 * q83BC x + q83B x) -
      (q83AC x - q83BC x - q83AB x + q83B x) ^ 2 := by
    rw [← hDD, ← hχ, ← hI2, hPP]; linear_combination (th x * DD x - chi x) * hθ
  rw [← hΦ, ← hQ, ← hI2, ← hDD, ← hχ] at K
  have K2 : PP x * (mm x * (pp x + hh x - mm x * enMu' x) * DD x -
      pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ + DD x - 2 * chi x)) = 0 := by
    linear_combination K
  have K3 := (mul_eq_zero.1 K2).resolve_left hP.ne'
  have hHd : ⟪x 0 - x 2, x 0 - x 2⟫ / DD x * DD x = ⟪x 0 - x 2, x 0 - x 2⟫ := div_mul_cancel₀ _ hD.ne'
  have K4 : mm x * (pp x + hh x - mm x * enMu' x) =
      pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x + 1 - 2 * th x) := by
    have : DD x * (mm x * (pp x + hh x - mm x * enMu' x) -
        pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x + 1 - 2 * th x)) = 0 := by
      linear_combination K3 - (pp x * enD0 x * (1 + enMu' x)) * hHd +
        2 * (pp x * enD0 x * (1 + enMu' x)) * hθ
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hD.ne')
  have hu : 0 < enU x := lt_of_lt_of_le one_pos b.hu1
  have h1 := mul_le_mul_of_nonneg_left cap hm.le
  have hmm := mul_nonneg hm.le hμ0
  show mm x * enU x ≤ pp x * enD0 x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x + (1 - th x))
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 1 + enMu' x)
  linarith [h1, K4]
theorem sc_q2_101b (c : Ctx2b101b x F s t) : QQ x / DD x ≤ enU x * lam x * th x ∧
    QQ x / DD x ≤ (1 - lam x) * (enV4 x * (1 - th x) + enKa x) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hD := DD_pos F
  have hdl := dlt_zero_2_101b c
  have b := reg2_of_101b c
  have a := scA_of_2_101b c
  have hth0 := A54.th_pos W
  have hth1 := A54.th_lt W
  have hc : chi x = th x * DD x := by unfold th; field_simp
  obtain ⟨-, -, -, -, h5, h6⟩ := c.N.2.2.2.2.2.2.2.2
  have hx32 : x 3 - x 2 = WallEdges.Wv x + lam x • (x 6 - x 2) := by unfold WallEdges.Wv; abel
  have hx36 : x 3 - x 6 = WallEdges.Wv x + (lam x - 1) • (x 6 - x 2) := by unfold WallEdges.Wv; module
  have iWE : ⟪WallEdges.Wv x, x 6 - x 2⟫ = 0 := WallEdges.hWE F
  have iEW : ⟪x 6 - x 2, WallEdges.Wv x⟫ = 0 := WallEdges.hWE' F
  have iIW : ⟪x 0 - x 2, WallEdges.Wv x⟫ = 0 := by rw [WallEdges.haW x, hdl]; simp
  have iWI : ⟪WallEdges.Wv x, x 0 - x 2⟫ = 0 := by rw [real_inner_comm]; exact iIW
  have iIE : ⟪x 0 - x 2, x 6 - x 2⟫ = th x * DD x := by rw [real_inner_comm, WallEdges.haE x, hc]
  have iEE : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
  have iWW : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = QQ x := rfl
  have e5 : L5 x - 1 = -(F5 x * enU x) := by unfold enU; field_simp; ring
  have e4a : L4 x - 1 = -(F4 x * enV4 x) := by unfold enV4; field_simp; ring
  have e4b : K4 x + 1 - L4 x = F4 x * enRR x := by unfold enRR enV4 enKa; field_simp; ring
  have hv : 0 < enV4 x := b.hv
  have hκ0 : 0 ≤ enKa x := a.hκ0
  refine ⟨?_, ?_⟩
  · rw [vecN2 W, hx32] at h5
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, iWE, iEW, iIW, iWI,
      iIE, iWW, e5] at h5
    rw [div_le_iff₀ hD]
    have : F5 x * (QQ x - enU x * lam x * th x * DD x) ≤ 0 := by nlinarith [h5]
    by_contra hcon; push Not at hcon
    nlinarith [mul_pos hF5 (sub_pos.2 hcon)]
  · rcases h6 with h6 | ⟨h6, -⟩
    · rw [vecM2 W, hx36] at h6
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        iWE, iEW, iIW, iWI, iIE, iEE, iWW, e4a, e4b] at h6
      rw [div_le_iff₀ hD]
      have : F4 x * (QQ x - (1 - lam x) * (enV4 x * (1 - th x) + enKa x) * DD x) ≤ 0 := by
        have hR : enRR x = enV4 x + enKa x := rfl
        rw [hR] at h6; nlinarith [h6]
      by_contra hcon; push Not at hcon
      nlinarith [mul_pos hF4 (sub_pos.2 hcon)]
    · exfalso
      rw [vecM2 W] at h6
      simp only [inner_add_left, real_inner_smul_left, iEW, iIE, iEE, e4a, e4b] at h6
      have hR : enRR x = enV4 x + enKa x := rfl
      rw [hR] at h6
      have : 0 < F4 x * DD x * (enKa x + enV4 x * (1 - th x)) := by
        apply mul_pos (mul_pos hF4 hD); nlinarith
      nlinarith [this]
theorem scD_vec2_101b (c : Ctx2b101b x F s t) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ Tv x (ys F) = α • (x 4 - x 0) + β • (x 5 - x 0) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have hae : ⟪F.N 3, x 6 - x 2⟫ < ⟪F.N 3, x 0 - x 2⟫ := en_a3e F
  have he : ⟪F.N 3, x 6 - x 2⟫ ≤ 0 := c.hV
  have hom := en_om F
  have hua := en_ua W
  have hRa := en_Ra W
  have hl0 := W.H.lamp
  have hl1 := W.H.lam1
  have hκ0 : 0 ≤ enKa x := div_nonneg (WallEdges.K4_nonneg F W.H.hO W.H.hR W.H.hC W.H.h4) hF4.le
  have hth0 := A54.th_pos W
  have hth1 := A54.th_lt W
  set a := ⟪F.N 3, x 0 - x 2⟫ with ha_def
  set e := ⟪F.N 3, x 6 - x 2⟫ with he_def
  have hu : enU x = (a - lam x * e) / a := by
    rw [eq_div_iff ha.ne']; rw [hom] at hua; linarith
  have hae2 : 0 < a - lam x * e := by nlinarith [mul_nonneg hl0.le (neg_nonneg.2 he)]
  have hae3 : 0 < a - th x * e := by nlinarith [mul_nonneg hth0.le (neg_nonneg.2 he)]
  have hae' : 0 < a - e := by linarith
  have hys : ys F = (a - lam x * e) / (a - th x * e) := by
    unfold ys s3 Jv sJ
    rw [inner_sub_right, real_inner_smul_right, hom]
  have hR : enRR x = ((a - lam x * e) + enKa x * a) / (a - e) := by
    rw [eq_div_iff hae'.ne']; rw [hom] at hRa; linarith
  have hRp : 0 < enRR x := by rw [hR]; positivity
  have hyp : 0 < ys F := by rw [hys]; positivity
  have hyθ : ys F * th x < enRR x := by
    rw [hys, hR, div_mul_eq_mul_div, div_lt_div_iff₀ hae3 hae']
    nlinarith [mul_pos (mul_pos hae2 ha) (sub_pos.2 hth1), mul_nonneg (mul_nonneg hκ0 ha.le) hae3.le]
  have key : ys F * th x * (enRR x - enKa x - enU x) + enU x * enRR x = ys F * enRR x := by
    have hy : ys F * (a - th x * e) = a - lam x * e := by rw [hys]; exact div_mul_cancel₀ _ hae3.ne'
    have n2 : a ≠ 0 := ha.ne'
    have n3 : a - e ≠ 0 := hae'.ne'
    rw [hu, hR]; field_simp
    linear_combination (-(a - lam x * e + a * enKa x)) * hy
  have h1 : F4 x * enRR x = 1 - L4 x + K4 x := by unfold enRR enV4 enKa; field_simp
  have h2 : F4 x * enKa x = K4 x := by unfold enKa; field_simp
  have h3 : F4 x * enV4 x = 1 - L4 x := by unfold enV4; field_simp
  have h4 : F5 x * enU x = 1 - L5 x := by unfold enU; field_simp
  refine ⟨ys F * th x / (F4 x * enRR x), (1 - ys F * th x / enRR x) / F5 x, by positivity, ?_, ?_⟩
  · have : 0 < 1 - ys F * th x / enRR x := by
      rw [sub_pos, div_lt_one hRp]; exact hyθ
    positivity
  have hM : x 4 - x 0 = F4 x • WallEdges.Wv x + (L4 x - 1) • (x 0 - x 2) + (K4 x + 1 - L4 x) • (x 6 - x 2) := by
    have := WallEdges.id4 F W.H.hO W.H.hR
    rw [show x 4 - x 0 = (x 4 - x 6) - (x 0 - x 6) by abel, this]
    rw [show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel]; module
  have hN : x 5 - x 0 = F5 x • WallEdges.Wv x + (L5 x - 1) • (x 0 - x 2) := by
    have := WallEdges.id3 F W.H.hhp W.H.hwall
    rw [show x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) by abel, this]; module
  have hF4' := hF4.ne'
  have hF5' := hF5.ne'
  have hR' := hRp.ne'
  have c1 : ys F * th x / (F4 x * enRR x) * F4 x + (1 - ys F * th x / enRR x) / F5 x * F5 x = 1 := by
    field_simp; ring
  have c3 : ys F * th x / (F4 x * enRR x) * (K4 x + 1 - L4 x) = ys F * th x := by
    have : K4 x + 1 - L4 x = F4 x * enRR x := by linarith
    rw [this]; field_simp
  have c2 : ys F * th x / (F4 x * enRR x) * (L4 x - 1) + (1 - ys F * th x / enRR x) / F5 x * (L5 x - 1) =
      -ys F := by
    have e4 : L4 x - 1 = -(F4 x * enV4 x) := by linarith
    have e5 : L5 x - 1 = -(F5 x * enU x) := by linarith
    have ev : enV4 x = enRR x - enKa x := by unfold enRR; ring
    rw [e4, e5, ev]
    field_simp
    linear_combination (-1 : ℝ) * key
  have hTv : Tv x (ys F) = WallEdges.Wv x - ys F • ((x 0 - x 2) - th x • (x 6 - x 2)) := rfl
  set α := ys F * th x / (F4 x * enRR x)
  set β := (1 - ys F * th x / enRR x) / F5 x
  rw [hM, hN, hTv]
  calc _ = (1 : ℝ) • WallEdges.Wv x + (-ys F) • (x 0 - x 2) + (ys F * th x) • (x 6 - x 2) := by module
    _ = (α * F4 x + β * F5 x) • WallEdges.Wv x + (α * (L4 x - 1) + β * (L5 x - 1)) • (x 0 - x 2) +
        (α * (K4 x + 1 - L4 x)) • (x 6 - x 2) := by rw [c1, c2, c3]
    _ = _ := by module

theorem scD_n6_2_101b (c : Ctx2b101b x F s t) : 0 < C5 x (ys F) := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hy0 : 0 < ys F := lt_of_lt_of_le hp0 c.R.1
  obtain ⟨α, β, hα, hβ, hT⟩ := scD_vec2_101b c
  have hM6 := (facings2_101b c).1
  have hN6 : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
    rw [F.inner_sub 6 5 0, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have hE6 : ⟪F.N 6, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub 6 6 2, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
  have h1 : 0 < ⟪F.N 6, Tv x (ys F)⟫ := by
    rw [hT, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_pos (mul_pos hα hM6) (mul_pos hβ hN6)
  have h2 := en_Tθ W
  rw [← h2, real_inner_smul_right, en_n6 W] at h1
  have hr := en_r0θ W
  have e : C5 x (ys F) = ys F * (enR0 F (th x) * lam x + lam x / D5 x - th x) := by
    unfold C5 e5; linear_combination (-lam x) * hr
  rw [e]
  by_contra hc; push Not at hc
  have := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.2 hE6.le) hc
  have e2 : ys F * ((-⟪F.N 6, x 6 - x 2⟫) * (enR0 F (th x) * lam x + lam x / D5 x - th x)) =
      (-⟪F.N 6, x 6 - x 2⟫) * (ys F * (enR0 F (th x) * lam x + lam x / D5 x - th x)) := by ring
  linarith

theorem scD_n8_2_101b (c : Ctx2b101b x F s t) : 0 < C4 x (ys F) := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hy0 : 0 < ys F := lt_of_lt_of_le hp0 c.R.1
  obtain ⟨α, β, hα, hβ, hT⟩ := scD_vec2_101b c
  have hM8 := (facings2_101b c).2
  have hCR := c.N.1
  have hs0 : 0 < s := hCR.2.2.2.2.1
  have ht0 : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hN8 : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
    have e := congrArg (fun w => ⟪F.N 8, w⟫) hx3
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 8 3 0, F.inner_sub 8 4 0, F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at e
    have hn := F.neg 8 0 (by decide)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg ht0.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 c.hs) (neg_pos.2 hn)]
  have hE8 : 0 < ⟪F.N 8, x 6 - x 2⟫ := by
    rw [F.inner_sub 8 6 2, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)]
  have h1 : 0 < ⟪F.N 8, Tv x (ys F)⟫ := by
    rw [hT, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_pos (mul_pos hα hM8) (mul_pos hβ hN8)
  have h2 := en_Tθ W
  rw [← h2, real_inner_smul_right, en_n8 W] at h1
  have hr := en_r0θ W
  have e : C4 x (ys F) = ys F * (enR0 F (th x) * (1 - lam x) - 1 + th x + ((1 - lam x) + enKa x) / D4 x) := by
    unfold C4 e4 enKa; linear_combination (-(1 - lam x)) * hr
  rw [e]
  by_contra hc; push Not at hc
  have := mul_nonpos_of_nonneg_of_nonpos hE8.le hc
  have e2 : ys F * (⟪F.N 8, x 6 - x 2⟫ * (enR0 F (th x) * (1 - lam x) - 1 + th x + ((1 - lam x) + enKa x) / D4 x)) =
      ⟪F.N 8, x 6 - x 2⟫ * (ys F * (enR0 F (th x) * (1 - lam x) - 1 + th x + ((1 - lam x) + enKa x) / D4 x)) := by ring
  linarith

theorem scD_of_2_101b (c : Ctx2b101b x F s t) : ScD (sdOf x) := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hdl := dlt_zero_2_101b c
  have hP := PP_pos_2_101b c
  have hys : pp x ≤ ys F := c.R.1
  have hd0 : enD0 x = QQ x / (pp x * PP x) := by unfold enD0; rw [hdl]; simp
  have g5 := good_side (c := lam x) (e := e5 x) (Q' := QQ x - D5 x * dlt x) (S := D5 x * PP x - dlt x)
    (q5_pos W) W.H.lamp hp0 hys (by have := scD_n6_2_101b c; unfold C5 at this; linarith)
    (fun y hy hyp => (c.C.avoid y hy hyp (lt_of_lt_of_le hyp hys)).1)
  have g4 := good_side (c := 1 - lam x) (e := e4 x) (Q' := QQ x - D4 x * dlt x) (S := D4 x * PP x - dlt x)
    (q4_pos W) (by linarith [W.H.lam1]) hp0 hys (by have := scD_n8_2_101b c; unfold C4 at this; linarith)
    (fun y hy hyp => (c.C.avoid y hy hyp (lt_of_lt_of_le hyp hys)).2)
  rw [hdl] at g5 g4
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_pos (WallEdges.L5_pos F W.H.hhp W.H.hwall) (WallEdges.F5_pos F W.H.hhp)
  · exact div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC)
  · show D5 x ≤ enD0 x
    rw [hd0, le_div_iff₀ (mul_pos hp0 hP)]; nlinarith [g5]
  · show D4 x ≤ enD0 x
    rw [hd0, le_div_iff₀ (mul_pos hp0 hP)]; nlinarith [g4]

/-! ## pure real algebra -/


/-- (3) `Q <= u λ θ`, `Q <= η B0`, (6) `m u <= p d0 (R0 + σ)`.
NEEDS: `A83.sc_q`, `sc10_k23` ported (they call `sc6_of`; use `reg2_of_101b`). -/
theorem sc8q_2_101b (c : Ctx2b101b x F s t) : (sdOf x).Q ≤ (sdOf x).u * (sdOf x).lam * (sdOf x).θ ∧
    (sdOf x).Q ≤ (1 - (sdOf x).lam) * (sdOf x).B0 ∧
    (sdOf x).m * (sdOf x).u ≤ (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (1 - (sdOf x).θ)) :=
  ⟨(sc_q2_101b c).1, (sc_q2_101b c).2, sc10_k3_2_101b c⟩

/-- tangent caps (8): `0 < D4, D5 <= d0`.  NEEDS: port of `A83.scD_of` (uses `A82.wallM_facings`, which needs `V > U`;
the n6/n8 facings at `M` do not: re-derive from the quad relation, as in `wallM_facings`). -/
theorem scD2_101b (c : Ctx2b101b x F s t) : ScD (sdOf x) := scD_of_2_101b c



open Minimality.WallEdges in
/-- `θ d0 <= h` (A57 `en_θd` without `StrictTan`: only `δ = 0`, `P > 0` and the OB1 signs) -/
theorem sc_θd_101b (c : Ctx2b101b x F s t) : th x * enD0 x ≤ WallEdges.hh x := by
  have W := A54.wd_of A54.psiPos c.N
  have hl : 0 < enL0 x := by
    have hp0' : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
    have hZ' : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
    have hden := en_dP F
    rw [dlt_zero_2_101b c, zero_add] at hden
    have := mul_pos hp0' (PP_pos_2_101b c)
    unfold PP at this
    have : 0 < (pp x + mm x + hh x) * enL0 x := by rw [← hden]; exact this
    exact pos_of_mul_pos_right this hZ'.le
  have hO := W.H.hO
  have hD := D_pos F
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hZ : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
  have e : enD0 x * enL0 x = enWB x := by
    unfold enD0; rw [en_QP F, en_dP F]; field_simp
  -- Gram scalars
  have hWB : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 6 - x 1, x 2 - x 1⟫ := by
    unfold enWB; rw [WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hWC : pp x * ⟪x 0 - x 1, x 6 - x 1⟫ + mm x * ⟪x 2 - x 1, x 6 - x 1⟫ + hh x * ⟪x 6 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← en_WC F, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hcb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hE : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have hA2 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have gD : ∀ C B : ℝ³, ⟪C - B, C - B⟫ = ⟪C, C⟫ - 2 * ⟪B, C⟫ + ⟪B, B⟫ := by
    intro C B; simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm B C]; ring
  have gχ : ∀ A B C : ℝ³, ⟪C - B, A - B⟫ = ⟪A, C⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪B, B⟫ := by
    intro A B C; simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm A C, real_inner_comm B C, real_inner_comm A B]; ring
  have gl : ∀ (A B C : ℝ³) (θ : ℝ), -⟪(A - B) - θ • (C - B), B⟫ = -(⟪A, B⟫ - ⟪B, B⟫) + θ * (⟪B, C⟫ - ⟪B, B⟫) := by
    intro A B C θ; simp only [inner_sub_left, real_inner_smul_left]; rw [real_inner_comm B C]; ring
  have hDD : DD x = ⟪x 6 - x 1, x 6 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold DD; rw [hE]; exact gD _ _
  have hχ : chi x = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
      ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold chi; rw [hE, hA2]; exact gχ _ _ _
  have hl0 : enL0 x = -(⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) +
      th x * (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) := by
    unfold enL0 Jv sJ; rw [hE, hA2]; exact gl _ _ _ _
  have hθ : th x * DD x = chi x := (gram F).hθ
  rw [hDD, hχ] at hθ
  have key := en_algb ⟪x 0 - x 1, x 2 - x 1⟫ ⟪x 0 - x 1, x 6 - x 1⟫ ⟪x 2 - x 1, x 6 - x 1⟫
    ⟪x 2 - x 1, x 2 - x 1⟫ ⟪x 6 - x 1, x 6 - x 1⟫ (pp x) (mm x) (hh x) (th x)
    (by rw [hWC, hWB, hcb]) hθ
  rw [← hl0, ← hcb, ← hWB, hcb, ← hDD] at key
  have hX : 0 ≤ ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_nonneg
  have hΔ : ⟪x 0 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
    rw [hE, inner_sub_right]
  have hpos : 0 ≤ (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) * (-⟪x 0 - x 1, x 6 - x 1⟫) +
      (⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) * (-⟪x 2 - x 1, x 6 - x 1⟫) := by
    nlinarith [mul_nonneg hX (neg_nonneg.2 hO.2.1), mul_nonneg (neg_nonneg.2 hO.1) (neg_nonneg.2 hO.2.2)]
  have h2 : 0 ≤ DD x * (hh x * enL0 x - th x * enWB x) := by rw [key]; exact mul_nonneg hZ.le hpos
  have h3 : 0 ≤ hh x * enL0 x - th x * enWB x := by
    have hD' : 0 < DD x := by unfold DD; exact hD
    by_contra hc; push Not at hc; nlinarith [mul_neg_of_pos_of_neg hD' hc]
  rw [← e] at h3
  have h4 : 0 ≤ enL0 x * (hh x - th x * enD0 x) := by
    have : enL0 x * (hh x - th x * enD0 x) = hh x * enL0 x - th x * (enD0 x * enL0 x) := by ring
    rw [this]; exact h3
  have h5 : 0 ≤ hh x - th x * enD0 x := by
    by_contra hc; push Not at hc; nlinarith [mul_neg_of_pos_of_neg hl hc]
  linarith



set_option maxHeartbeats 1600000 in
open Minimality.WallEdges in
theorem sc_c13_101b (c : Ctx2b101b x F s t) : (1 - th x) * enD0 x ≤ mm x ∧
    pp x * enD0 x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) ≤ mm x * hh x := by
  have W := A54.wd_of A54.psiPos c.N
  have hl : 0 < enL0 x := by
    have hp0' : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
    have hZ' : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
    have hden := en_dP F
    rw [dlt_zero_2_101b c, zero_add] at hden
    have := mul_pos hp0' (PP_pos_2_101b c)
    unfold PP at this
    have : 0 < (pp x + mm x + hh x) * enL0 x := by rw [← hden]; exact this
    exact pos_of_mul_pos_right this hZ'.le
  have hO := W.H.hO
  have hD := D_pos F
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hZ : 0 < pp x + mm x + hh x := by linarith [mm_pos F W.H.hO W.H.hR, W.H.hhp]
  have e : enD0 x * enL0 x = enWB x := by
    unfold enD0; rw [en_QP F, en_dP F]; field_simp
  -- Gram scalars
  have hWB : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 6 - x 1, x 2 - x 1⟫ := by
    unfold enWB; rw [WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hWC : pp x * ⟪x 0 - x 1, x 6 - x 1⟫ + mm x * ⟪x 2 - x 1, x 6 - x 1⟫ + hh x * ⟪x 6 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← en_WC F, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hcb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hE : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have hA2 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have gD : ∀ C B : ℝ³, ⟪C - B, C - B⟫ = ⟪C, C⟫ - 2 * ⟪B, C⟫ + ⟪B, B⟫ := by
    intro C B; simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm B C]; ring
  have gχ : ∀ A B C : ℝ³, ⟪C - B, A - B⟫ = ⟪A, C⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪B, B⟫ := by
    intro A B C; simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm A C, real_inner_comm B C, real_inner_comm A B]; ring
  have gl : ∀ (A B C : ℝ³) (θ : ℝ), -⟪(A - B) - θ • (C - B), B⟫ = -(⟪A, B⟫ - ⟪B, B⟫) + θ * (⟪B, C⟫ - ⟪B, B⟫) := by
    intro A B C θ; simp only [inner_sub_left, real_inner_smul_left]; rw [real_inner_comm B C]; ring
  have hDD : DD x = ⟪x 6 - x 1, x 6 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold DD; rw [hE]; exact gD _ _
  have hχ : chi x = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
      ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold chi; rw [hE, hA2]; exact gχ _ _ _
  have hl0 : enL0 x = -(⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) +
      th x * (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) := by
    unfold enL0 Jv sJ; rw [hE, hA2]; exact gl _ _ _ _
  have hθ : th x * DD x = chi x := (gram F).hθ
  rw [hDD, hχ] at hθ
  have hWA : ⟪WallEdges.Wv x, x 0 - x 1⟫ = enWB x := by
    have h0 : ⟪WallEdges.Wv x, x 0 - x 2⟫ = 0 := by
      rw [real_inner_comm, WallEdges.haW x, dlt_zero_2_101b c]; simp
    rw [hA2, inner_sub_right] at h0; unfold enWB; linarith
  have hWA2 : pp x * ⟪x 0 - x 1, x 0 - x 1⟫ + mm x * ⟪x 0 - x 1, x 2 - x 1⟫ + hh x * ⟪x 0 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← hWA, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1)]
  have hI2 : ⟪x 0 - x 2, x 0 - x 2⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - 2 * ⟪x 0 - x 1, x 2 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    rw [hA2, gD]; have := real_inner_comm (x 0 - x 1) (x 2 - x 1); linarith
  have hg0 : 0 ≤ ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_nonneg
  obtain ⟨k1, k3⟩ := sc_alg ⟪x 0 - x 1, x 0 - x 1⟫ ⟪x 0 - x 1, x 2 - x 1⟫ ⟪x 0 - x 1, x 6 - x 1⟫
    ⟪x 2 - x 1, x 6 - x 1⟫ ⟪x 2 - x 1, x 2 - x 1⟫ ⟪x 6 - x 1, x 6 - x 1⟫ (pp x) (mm x) (hh x) (th x)
    (by rw [hWC, hWB, hcb]) (by rw [hWA2, hWB, hcb]) hθ
  have hDDp : 0 < DD x := hD
  have hLD : 0 < DD x * enL0 x := mul_pos hDDp hl
  have eWB : enWB x = enD0 x * enL0 x := e.symm
  have hWB' : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 2 - x 1, x 6 - x 1⟫ := by rw [hWB, hcb]
  have hi := hO.1
  have hj := hO.2.1
  have hk := hO.2.2
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have hhp := W.H.hhp
  have hZ0 : 0 < pp x + mm x + hh x := by linarith
  refine ⟨?_, ?_⟩
  · rw [← hl0, ← hWB', ← hDD] at k1
    have h1 : 0 ≤ (pp x + mm x + hh x) * (-⟪x 0 - x 1, x 2 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ +
        ⟪x 0 - x 1, x 6 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫) := by
      apply mul_nonneg hZ0.le
      have hY : 0 ≤ ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_nonneg
      nlinarith [mul_nonneg (neg_nonneg.2 hi) hY, mul_nonneg (neg_nonneg.2 hj) (neg_nonneg.2 hk)]
    rw [← k1, eWB] at h1
    have h2 : 0 ≤ DD x * enL0 x * (mm x - (1 - th x) * enD0 x) := by
      have e2 : DD x * enL0 x * (mm x - (1 - th x) * enD0 x) =
          DD x * (mm x * enL0 x - (1 - th x) * (enD0 x * enL0 x)) := by ring
      rw [e2]; exact h1
    have := (mul_nonneg_iff_of_pos_left hLD).1 h2
    linarith
  · have hΛ : DD x * enL0 x = ⟪x 2 - x 1, x 2 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 6 - x 1, x 6 - x 1⟫ * ⟪x 0 - x 1, x 2 - x 1⟫ +
        ⟪x 0 - x 1, x 2 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 0 - x 1, x 6 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫ -
        ⟪x 0 - x 1, x 6 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ ^ 2 := by
      rw [hl0, hDD]
      linear_combination (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) * hθ
    have hth' : th x * DD x = chi x := (gram F).hθ
    have hR0 : DD x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) =
        ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 6 - x 1⟫ := by
      have : DD x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) = ⟪x 0 - x 2, x 0 - x 2⟫ - th x * DD x := by
        field_simp
      rw [this, hI2, hth', hχ]; ring
    have h1 : 0 ≤ pp x * (pp x + mm x + hh x) * (⟪x 0 - x 1, x 2 - x 1⟫ * ⟪x 0 - x 1, x 6 - x 1⟫ -
        ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫) := by
      apply mul_nonneg (mul_nonneg hp0.le hZ0.le)
      nlinarith [mul_nonneg (neg_nonneg.2 hi) (neg_nonneg.2 hj), mul_nonneg hg0 (neg_nonneg.2 hk)]
    rw [← k3, ← hΛ, ← hWB', ← hR0] at h1
    generalize (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) = R0 at h1 ⊢
    have h2 : 0 ≤ DD x * enL0 x * (mm x * hh x - pp x * enD0 x * R0) := by
      rw [eWB] at h1
      have e2 : DD x * enL0 x * (mm x * hh x - pp x * enD0 x * R0) =
          mm x * hh x * (DD x * enL0 x) - pp x * (enD0 x * enL0 x) * (DD x * R0) := by ring
      rw [e2]; exact h1
    have := (mul_nonneg_iff_of_pos_left hLD).1 h2
    linarith


/-- (10), first cap: `R <= p + m` (proved from `A57.en_capR`) -/
theorem sc10_k1_101b (c : Ctx2b101b x F s t) : (sdOf x).R ≤ (sdOf x).p + (sdOf x).m := by
  have W := A54.wd_of A54.psiPos c.N
  obtain ⟨hμ0, -, hcap⟩ := A57.en_capR c.N
  have b := reg2_of_101b c
  have a := scA_of_2_101b c
  have hv : 0 < enV4 x := b.hv
  have hR : 0 < enRR x := by
    have : 0 ≤ enKa x := a.hκ0
    unfold enRR; linarith
  have hh := W.H.hhp
  show enRR x ≤ pp x + WallEdges.mm x
  nlinarith [mul_nonneg hR.le hμ0, mul_nonneg hh.le hμ0]



theorem sc10_k4k12_101b (c : Ctx2b101b x F s t) : (sdOf x).h * (sdOf x).R ≤ (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (sdOf x).θ) ∧
    (sdOf x).θ * (sdOf x).R ≤ (sdOf x).p * (sdOf x).H := by
  have W := A54.wd_of A54.psiPos c.N
  obtain ⟨hμ0, -, hcap⟩ := A57.en_capR c.N
  obtain ⟨hM4, -, -, -, -, -, -, -⟩ := gm_pos83_2_101b c
  obtain ⟨R1, R2, hDD, hI2, hχ, hQ, hPP⟩ := gram_data_2_101b c
  have hD := DD_pos F
  have hP := PP_pos_2_101b c
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hhp := W.H.hhp
  have a := scA_of_2_101b c
  have hd0 : 0 < enD0 x := a.hd0
  have hθ : th x * DD x = chi x := (gram F).hθ
  have hμM : mu012 x * (q83A x * q83B x - q83AB x ^ 2) =
      (q83B x - q83AB x) * (-q83AC x) + (q83A x - q83AB x) * (-q83BC x) := by
    have := FootView012.mu012_eq x
    have e : mu012 x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
        (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) := by
      rw [this]; exact div_mul_cancel₀ _ (by exact hM4.ne')
    exact e
  have K := k4_alg (pp x) (mm x) (hh x) (q83A x) (q83AB x) (q83AC x) (q83BC x) (q83B x) (q83C x) (mu012 x)
    R1 R2 hμM hM4
  have hΦ : PP x * DD x = (q83A x - 2 * q83AB x + q83B x) * (q83C x - 2 * q83BC x + q83B x) -
      (q83AC x - q83BC x - q83AB x + q83B x) ^ 2 := by
    rw [← hDD, ← hχ, ← hI2, hPP]; linear_combination (th x * DD x - chi x) * hθ
  rw [← hΦ, ← hQ, ← hI2] at K
  have K2 : PP x * (hh x * (pp x + mm x - hh x * mu012 x) * DD x -
      pp x * enD0 x * (1 + mu012 x) * ⟪x 0 - x 2, x 0 - x 2⟫) = 0 := by linear_combination K
  have K3 := (mul_eq_zero.1 K2).resolve_left hP.ne'
  have hHd : ⟪x 0 - x 2, x 0 - x 2⟫ / DD x * DD x = ⟪x 0 - x 2, x 0 - x 2⟫ := div_mul_cancel₀ _ hD.ne'
  have K4 : hh x * (pp x + mm x - hh x * mu012 x) =
      pp x * enD0 x * (1 + mu012 x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x) := by
    have : DD x * (hh x * (pp x + mm x - hh x * mu012 x) -
        pp x * enD0 x * (1 + mu012 x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x)) = 0 := by
      linear_combination K3 - (pp x * enD0 x * (1 + mu012 x)) * hHd
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hD.ne')
  have b := reg2_of_101b c
  have hv : 0 < enV4 x := b.hv
  have hR : 0 < enRR x := by
    have : 0 ≤ enKa x := a.hκ0
    unfold enRR; linarith
  have h1 := mul_le_mul_of_nonneg_left hcap hhp.le
  have hk4 : hh x * enRR x ≤ pp x * enD0 x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x) := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1 + mu012 x)
    linarith [h1, K4]
  have hθd := sc_θd_101b c
  refine ⟨?_, ?_⟩
  · show hh x * enRR x ≤ pp x * enD0 x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x + th x)
    rw [sub_add_cancel]; exact hk4
  · show th x * enRR x ≤ pp x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x)
    apply le_of_mul_le_mul_right _ hd0
    linarith [mul_le_mul_of_nonneg_right hθd hR.le, hk4]


/-! ## 3b. `s, t < 1`, `a <= 1` -/

/-- context of 3b with `V < U` -/
structure W3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  c : WCtx x F s t
  hs : s < 1
  ht : t < 1
  ha : oblX0 x 4 ≤ 1
  hVU : ⟪F.N 3, x 6 - x 2⟫ < 0

/-- `V = U` forces `u = v = 1` (A92 3a). -/
theorem vu_uv1 (c : WCtx x F s t) (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) : enU x = 1 ∧ enV4 x = 1 := by
  have W := A54.wd_of A54.psiPos c.N
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have hom := en_om F
  have hua := en_ua W
  have hRa := en_Ra W
  rw [hVU] at hom hRa
  have hu : enU x = 1 := by
    have : (enU x - 1) * ⟪F.N 3, x 0 - x 2⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h ha.ne'
  have hR : enRR x = 1 + enKa x := by
    have : (enRR x - 1 - enKa x) * ⟪F.N 3, x 0 - x 2⟫ = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h ha.ne'
  refine ⟨hu, ?_⟩
  have : enV4 x = enRR x - enKa x := by unfold enRR; ring
  linarith

/-- `a <= 1` is `p <= v` -/
theorem a_le_one_iff (c : WCtx x F s t) (ha : oblX0 x 4 ≤ 1) : A57.enV4 x ≥ A54.pp x := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have eV : WallEdges.F4 x * A57.enV4 x = 1 - WallEdges.L4 x := by
    unfold A57.enV4; field_simp
  have hA : oblX0 x 4 = WallEdges.L4 x + A54.pp x * WallEdges.F4 x := by
    unfold WallEdges.L4 A54.pp; ring
  have ha1 : 1 - oblX0 x 4 = WallEdges.F4 x * (A57.enV4 x - A54.pp x) := by
    rw [hA]; linear_combination -eV
  by_contra hc; push Not at hc
  nlinarith [mul_pos hF4 (sub_pos.2 hc)]

/-- the `V = U` stratum is only reached with `p <= 1` (A92 3a/3b: `p < 1`, `p = 1`). -/
theorem vu_p_le_one (c : WCtx x F s t) (hs : s < 1) (ht : t < 1) (ha : oblX0 x 4 ≤ 1)
    (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) : (sdOf x).p ≤ 1 := by
  have h := a_le_one_iff c ha
  have := (vu_uv1 c hVU).2
  show A54.pp x ≤ 1
  linarith




theorem ctx2b_of_w3_101b (c : W3 x F s t) : Ctx2b101b x F s t :=
  ⟨c.c.N, c.c.C, c.c.R, c.c.d, c.c.χ, c.c.hV, c.hs, c.ht⟩

/-- the three depth gaps at `M`, raw form, for `p >= η v` (A92 `raw_gaps2` with `gaps_eta`). -/
theorem raw_gaps_101b (c : Ctx2b101b x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p) :
    0 < ⟪x 5 - x 2, x 4 - x 0⟫ ∧ ⟪x 5 - x 2, x 4 - x 0⟫ < ⟪x 6 - x 2, x 4 - x 0⟫ ∧
      ⟪x 5 - x 2, x 4 - x 0⟫ < ⟪x 4 - x 2, x 4 - x 0⟫ := by
  have a := scA_of_2_101b c
  have b := reg2_of_101b c
  obtain ⟨q1, q2, k3⟩ := sc8q_2_101b c
  have d := scD2_101b c
  have k1 := sc10_k1_101b c
  have k4 := (sc10_k4k12_101b c).1
  have c3 : (sdOf x).p * (sdOf x).d0 * (sdOf x).R0 ≤ (sdOf x).m * (sdOf x).h := (sc_c13_101b c).2
  have hF := DD_pos F
  obtain ⟨c1, c2, c3'⟩ := gaps_eta (sdOf x).D5 (sdOf x).D4 a.hp a.hm a.hh a.hκ0 a.hκm a.hmL a.hhη a.hθ0 a.hθ1
    a.hd0 a.hR0 b.hv hp b.hu1 (b.hv0v.trans (b.hv01.trans b.hu1)) a.hl1 b.hv0 b.hv01 b.e1 b.e2 a.eP a.eQ a.eR
    a.eB0 a.eL q1 q2 k1 k3 k4 c3 d.d5 d.d5d d.d4 d.d4d
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have e5 : WallEdges.F5 x * ((sdOf x).Q - (sdOf x).D5 * (sdOf x).L) =
      ((sdOf x).Q - (sdOf x).D5 * (sdOf x).L) / ((sdOf x).u + (sdOf x).D5) := by
    rw [F5_eq_2_101b c]; ring
  have e4 : WallEdges.F4 x * ((sdOf x).Q - (sdOf x).D4 * (sdOf x).L + (sdOf x).R * (sdOf x).B0) =
      ((sdOf x).Q - (sdOf x).D4 * (sdOf x).L + (sdOf x).R * (sdOf x).B0) / ((sdOf x).v + (sdOf x).D4) := by
    rw [F4_eq_2_101b c]; ring
  have hc : 0 < WallEdges.F4 x * DD x := mul_pos hF4 hF
  rw [bridge52_2_101b c, bridge62_2_101b c, bridge42_2_101b c, e5, e4]
  exact ⟨mul_pos hc (div_pos c1 (by linarith [d.d5, b.hu1])), mul_lt_mul_of_pos_left c2 hc,
    mul_lt_mul_of_pos_left c3' hc⟩

/-- `<x2 - x0, M> = F4 DD L` -/
theorem z20_eq_101b (c : Ctx2b101b x F s t) :
    ⟪x 2 - x 0, x 4 - x 0⟫ = WallEdges.F4 x * DD x * (sdOf x).L := by
  have a := scA_of_2_101b c
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hD := (DD_pos F).ne'
  have hdl := dlt_zero_2_101b c
  have hc : chi x = th x * DD x := by unfold th; field_simp
  have iIW : ⟪x 0 - x 2, WallEdges.Wv x⟫ = 0 := by rw [WallEdges.haW x, hdl]; simp
  have iIE : ⟪x 0 - x 2, x 6 - x 2⟫ = th x * DD x := by rw [real_inner_comm, WallEdges.haE x, hc]
  have e2 : ⟪x 0 - x 2, x 4 - x 0⟫ = (WallEdges.L4 x - 1) * ⟪x 0 - x 2, x 0 - x 2⟫ +
      (WallEdges.K4 x - WallEdges.L4 x + 1) * (th x * DD x) := by
    rw [vecM_2_101b c]
    simp only [inner_add_right, real_inner_smul_right, iIW, iIE]; ring
  have e4a : WallEdges.L4 x - 1 = -(WallEdges.F4 x * enV4 x) := by unfold enV4; field_simp; ring
  have e4b : WallEdges.K4 x - WallEdges.L4 x + 1 = WallEdges.F4 x * (enV4 x + enKa x) := by
    unfold enV4 enKa; field_simp; ring
  have hneg : ⟪x 2 - x 0, x 4 - x 0⟫ = -⟪x 0 - x 2, x 4 - x 0⟫ := by
    rw [← inner_neg_left]; congr 1; abel
  have hH : (sdOf x).H = ⟪x 0 - x 2, x 0 - x 2⟫ / DD x := rfl
  rw [hneg, e2, e4a, e4b, a.eL, a.eR0, hH]
  have hv : (sdOf x).v = enV4 x := rfl
  have hk : (sdOf x).κ = enKa x := rfl
  have hθ : (sdOf x).θ = th x := rfl
  rw [hv, hk, hθ]
  field_simp
  ring

/-- `<x5 - x0, M> = F4 DD F5 (Q + u L) > 0` -/
theorem z50_pos_101b (c : Ctx2b101b x F s t) : 0 < ⟪x 5 - x 0, x 4 - x 0⟫ := by
  have a := scA_of_2_101b c
  have b := reg2_of_101b c
  obtain ⟨-, -, k3⟩ := sc8q_2_101b c
  have d := scD2_101b c
  have hF := DD_pos F
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hQ := QuL_pos101b a.hp a.hm a.hκm a.hθ0 a.hθ1 a.hd0 a.hR0 b.hv (by linarith [b.hu1] : 0 < (sdOf x).u)
    a.eP a.eQ a.eL k3
  have e : ⟪x 5 - x 0, x 4 - x 0⟫ = ⟪x 5 - x 2, x 4 - x 0⟫ + ⟪x 2 - x 0, x 4 - x 0⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have hu5 : (sdOf x).u + (sdOf x).D5 ≠ 0 := by linarith [d.d5, b.hu1]
  have h5 : WallEdges.F5 x * ((sdOf x).u + (sdOf x).D5) = 1 := by
    rw [F5_eq_2_101b c]; field_simp
  rw [e, bridge52_2_101b c, z20_eq_101b c]
  have : WallEdges.F4 x * DD x * (WallEdges.F5 x * ((sdOf x).Q - (sdOf x).D5 * (sdOf x).L)) +
      WallEdges.F4 x * DD x * (sdOf x).L =
      WallEdges.F4 x * DD x * (WallEdges.F5 x * ((sdOf x).Q + (sdOf x).u * (sdOf x).L)) := by
    linear_combination (-(WallEdges.F4 x * DD x * (sdOf x).L)) * h5
  rw [this]
  exact mul_pos (mul_pos hF4 hF) (mul_pos hF5 hQ)

/-- `z3 - z5 = s (z4 - z5) + (s + t - 1) (z5 - z0)` at `M`, from the quad relation. -/
theorem z3_rel_101b (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    ⟪x 3 - x 5, x 4 - x 0⟫ = s * ⟪x 4 - x 5, x 4 - x 0⟫ + (s + t - 1) * ⟪x 5 - x 0, x 4 - x 0⟫ := by
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have e3 : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
  have e4 : x 4 - x 5 = (x 4 - x 0) - (x 5 - x 0) := by abel
  rw [e3, e4, hx3]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
  ring

/-- the common M depth gaps (A89 1c (9)) for `p >= η v`: `z2 < z5 < z6`, `z5 < z4`, `z5 < z3` at `M`. -/
theorem M_gaps (c : W3 x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p) :
    zM x 2 < zM x 5 ∧ zM x 5 < zM x 6 ∧ zM x 5 < zM x 4 ∧ zM x 5 < zM x 3 := by
  have c2 := ctx2b_of_w3_101b c
  obtain ⟨g1, g2, g3⟩ := raw_gaps_101b c2 hp
  have hCR := c.c.N.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hst : 1 < s + t := by
    have := Minimality.T24.TailHinge.s_add_t_gt_one F hx3
    linarith
  have h50 := z50_pos_101b c2
  have r := z3_rel_101b F hCR
  simp only [inner_sub_left] at g1 g2 g3 r h50
  simp only [zM]
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hA : 0 < ⟪x 4, x 4 - x 0⟫ - ⟪x 5, x 4 - x 0⟫ := by linarith
  nlinarith [mul_pos hs hA, mul_pos (sub_pos.2 hst) h50]

/-- `<x2 - x1, M> >= 0` (A89 2b first paragraph: 012 cap, `μ >= k / X`; A83 `z21_pos` with `a <= 1`). -/
theorem z21_nonneg_101b (c : W3 x F s t) : 0 ≤ ⟪x 2 - x 1, x 4 - x 0⟫ := by
  have W := A54.wd_of A54.psiPos c.c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hO := W.H.hO
  obtain ⟨hμ0, hμX, hcap⟩ := A57.en_capR c.c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hX6 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hhp := W.H.hhp
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have hp0 : 0 < pp x := T.X0_pos (v := 3) (by decide)
  have hZ : 0 < pp x + WallEdges.mm x + WallEdges.hh x := by unfold pp at hp0 ⊢; linarith
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have i0 : 0 ≤ -Gm x 0 1 := by rw [g01]; linarith [hO.1]
  have k0 : 0 ≤ -Gm x 1 2 := by rw [g12]; linarith [hO.2.2]
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by
    have hx := Minimality.H24.SAT.inj_of_fac F
    exact real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hF4Z : WallEdges.F4 x * (pp x + WallEdges.mm x + WallEdges.hh x) =
      oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by
    unfold WallEdges.F4 pp; unfold pp at hZ; field_simp
  have hR4 : WallEdges.F4 x * enRR x = 1 - (oblX0 x 4 - pp x * WallEdges.F4 x) +
      (WallEdges.mm x * WallEdges.F4 x - oblX2 x 4) := by
    unfold enRR enV4 enKa WallEdges.L4 WallEdges.K4 pp; field_simp
  have capF : WallEdges.F4 x * (pp x + WallEdges.mm x - enRR x - mu012 x * (WallEdges.hh x + enRR x)) =
      (oblX0 x 4 + oblX2 x 4) - oblX6 x 4 * mu012 x - 1 := by
    linear_combination (-(1 + mu012 x)) * hR4 - mu012 x * hF4Z
  have hc0 : 0 ≤ pp x + WallEdges.mm x - enRR x - mu012 x * (WallEdges.hh x + enRR x) := by
    have : enRR x * (1 + mu012 x) - (pp x + WallEdges.mm x - WallEdges.hh x * mu012 x) =
        -(pp x + WallEdges.mm x - enRR x - mu012 x * (WallEdges.hh x + enRR x)) := by ring
    linarith
  have hcap2 : 0 ≤ (oblX0 x 4 + oblX2 x 4) - oblX6 x 4 * mu012 x - 1 := by
    rw [← capF]; exact mul_nonneg hF4.le hc0
  have e : ⟪x 2 - x 1, x 4 - x 0⟫ = (oblX0 x 4 - 1) * ⟪x 2 - x 1, x 0 - x 1⟫ + oblX2 x 4 * ⟪x 2 - x 1, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [A83.hrep4 F]; simp only [inner_add_right, real_inner_smul_right]
  rw [e, real_inner_comm (x 0 - x 1) (x 2 - x 1)] at *
  have hμX' : -⟪x 2 - x 1, x 6 - x 1⟫ ≤ mu012 x * ⟪x 2 - x 1, x 2 - x 1⟫ := by
    have := hμX; rw [g12, g11] at this; exact this
  have i1 : 0 ≤ -⟪x 0 - x 1, x 2 - x 1⟫ := by rw [g01] at i0; exact i0
  have hx0 : oblX0 x 4 ≤ 1 := c.ha
  nlinarith [mul_nonneg (sub_nonneg.2 hx0) i1, mul_nonneg (sub_nonneg.2 hx0) hX.le,
    mul_nonneg hX6.le (sub_nonneg.2 hμX'), mul_nonneg hX6.le (show 0 ≤ mu012 x * ⟪x 2 - x 1, x 2 - x 1⟫ + ⟪x 2 - x 1, x 6 - x 1⟫ by linarith),
    mul_nonneg hX6.le hμ0, mul_nonneg (mul_nonneg hX6.le hμ0) hX.le]

/-- `z2(M) >= 0` in the frame of `x1`: `<x2 - x1, M> >= 0` (the old statement `0 <= zM x 2` had absolute depth, which
is not translation invariant; A89's `z2` is `<x2 - x1, M>` with `x1` at the origin). -/
theorem z2M_nonneg (c : W3 x F s t) : 0 ≤ ⟪x 2 - x 1, x 4 - x 0⟫ := z21_nonneg_101b c

open Minimality.A82 (a82_ab a82_repM a82_repN a82_key)


/-- **Stage 1a**: the facings at `M = x4 - x0` and the positivity of `xs = 1 - a, y = b, f = c`. -/
theorem wallM_facings_101b (h : A54.N2Hyp x F s t) (ha : oblX0 x 4 < 1) (ht1 : t < 1) :
    0 < 1 - oblX0 x 4 ∧ 0 < oblX2 x 4 ∧ 0 < oblX6 x 4 ∧ ⟪F.N 2, x 4 - x 0⟫ < 0 ∧
      0 < ⟪F.N 6, x 4 - x 0⟫ ∧ 0 < ⟪F.N 8, x 4 - x 0⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hCR := h.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  refine ⟨by linarith, T.X2_pos (v := 4) (by decide), T.X6_pos (v := 4) (by decide), ?_, ?_, ?_⟩
  · rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  · have e := congrArg (fun w => ⟪F.N 6, w⟫) hx3
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 6 3 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at e
    have hn := F.neg 6 0 (by decide)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hs.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 ht1) (neg_pos.2 hn)]
  · rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]



/-- **Stage 1b**: the four determinant rows `g25, g53, g34, g46` at `M`, in the form `splitMA` needs. -/
theorem wallM_dets_101b (h : A54.N2Hyp x F s t) (ha : oblX0 x 4 < 1)
    (hDN : 0 < oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5) (ht1 : t < 1) :
    LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 1 - x 6) (x 4 - x 0))
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 1 - x 6) (-(x 0 - x 1))) 0 ∧
    LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 1 - x 6) (-(x 0 - x 1)))) 0 ∧
    LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) (-(x 0 - x 1)))) 0 ∧
    LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) (-(x 0 - x 1)))) 0 := by
  have hab := a82_ab h
  have T := Minimality.T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hCR := h.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hΔ : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  have hM := a82_repM F
  have hN := a82_repN F
  have ht0 : 0 < t := hCR.2.2.2.2.2.1
  have hx5 : x 5 - x 2 = oblX0 x 5 • (x 0 - x 1) + (oblX2 x 5 - 1) • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    have T := Minimality.T24.M4.type24OfFac F
    rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, T.rep 5]; module
  have h35 : x 3 - x 5 = (s * -(1 - oblX0 x 4) + (t - 1) * (oblX0 x 5 - 1)) • (x 0 - x 1) +
      (s * oblX2 x 4 + (t - 1) * oblX2 x 5) • (x 2 - x 1) + (s * oblX6 x 4 + (t - 1) * oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hx3, hM, hN]; module
  have h43 : x 4 - x 3 = ((1 - s) * -(1 - oblX0 x 4) + (-t) * (oblX0 x 5 - 1)) • (x 0 - x 1) +
      ((1 - s) * oblX2 x 4 + (-t) * oblX2 x 5) • (x 2 - x 1) +
      ((1 - s) * oblX6 x 4 + (-t) * oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) by abel, hx3, hM, hN]; module
  have h64 : x 6 - x 4 = (-(oblX0 x 4)) • (x 0 - x 1) + (-(oblX2 x 4)) • (x 2 - x 1) +
      (1 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 0) - (x 0 - x 1) by abel, hM]; module
  refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
  · rw [a82_key F hx5]
    have e : oblX2 x 4 * oblX0 x 5 + (1 - oblX0 x 4) * (oblX2 x 5 - 1) =
        (oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5) + (oblX0 x 4 + oblX2 x 4 - 1) := by ring
    rw [e]; exact mul_pos hΔ (by linarith)
  · rw [a82_key F h35]
    have e : oblX2 x 4 * (s * -(1 - oblX0 x 4) + (t - 1) * (oblX0 x 5 - 1)) +
        (1 - oblX0 x 4) * (s * oblX2 x 4 + (t - 1) * oblX2 x 5) =
        -((1 - t) * (oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5)) := by ring
    rw [e]; nlinarith [mul_pos hΔ (mul_pos (sub_pos.2 ht1) hDN)]
  · rw [a82_key F h43]
    have e : oblX2 x 4 * ((1 - s) * -(1 - oblX0 x 4) + (-t) * (oblX0 x 5 - 1)) +
        (1 - oblX0 x 4) * ((1 - s) * oblX2 x 4 + (-t) * oblX2 x 5) =
        -(t * (oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5)) := by ring
    rw [e]; nlinarith [mul_pos hΔ (mul_pos ht0 hDN)]
  · rw [a82_key F h64]
    have e : oblX2 x 4 * (-(oblX0 x 4)) + (1 - oblX0 x 4) * (-(oblX2 x 4)) = -oblX2 x 4 := by ring
    rw [e]; nlinarith [mul_pos hΔ hb]


/-- `c e - b f > 0` for `x4 = (a, b, c)`, `x5 = (d, e, f)` (A89 2b (i): `(h + R)(m + u) > h (m - κ)` via (1)). -/
theorem ce_bf_pos_101b (c : Ctx2b101b x F s t) : oblX2 x 4 * oblX6 x 5 < oblX6 x 4 * oblX2 x 5 := by
  have W := A54.wd_of A54.psiPos c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hhp := W.H.hhp
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have hp0 : 0 < pp x := T.X0_pos (v := 3) (by decide)
  have hZ : 0 < pp x + WallEdges.mm x + WallEdges.hh x := by unfold pp at hp0 ⊢; linarith
  have a := scA_of_2_101b c
  have b := reg2_of_101b c
  have eV : WallEdges.F4 x * enV4 x = 1 - WallEdges.L4 x := by unfold enV4; field_simp
  have hκe : WallEdges.F4 x * enKa x = WallEdges.K4 x := by unfold enKa; field_simp
  have hF4Z : WallEdges.F4 x * (pp x + WallEdges.mm x + WallEdges.hh x) =
      oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by
    unfold WallEdges.F4 pp; unfold pp at hZ; field_simp
  have hA : oblX0 x 4 = WallEdges.L4 x + pp x * WallEdges.F4 x := by
    unfold WallEdges.L4 pp; ring
  have hbb : oblX2 x 4 = WallEdges.F4 x * WallEdges.mm x - WallEdges.K4 x := by unfold WallEdges.K4; ring
  have hc4 : oblX6 x 4 = WallEdges.F4 x * (WallEdges.hh x + enRR x) := by
    have : enRR x = enV4 x + enKa x := rfl
    rw [this]; linarith [hF4Z, hbb, hA, eV, hκe]
  have hb4 : oblX2 x 4 = WallEdges.F4 x * (WallEdges.mm x - enKa x) := by rw [hbb, ← hκe]; ring
  have hf5 : oblX6 x 5 = WallEdges.F5 x * WallEdges.hh x := by
    unfold WallEdges.F5; field_simp
  have hu : WallEdges.F5 x * enU x = 1 - WallEdges.L5 x := by unfold enU; field_simp
  have hd : oblX0 x 5 = WallEdges.L5 x + pp x * WallEdges.F5 x := by
    unfold WallEdges.L5 pp; ring
  have hw : pp x + WallEdges.mm x = omega5 x * WallEdges.hh x := W.H.hwall
  have hf0 : oblX6 x 5 ≠ 0 := by rw [hf5]; exact (mul_pos hF5 hhp).ne'
  have hFw : WallEdges.F5 x * (pp x + WallEdges.mm x) = oblX0 x 5 + oblX2 x 5 - 1 := by
    rw [hw]; unfold WallEdges.F5 omega5; field_simp
  have he5 : oblX2 x 5 = WallEdges.F5 x * (enU x + WallEdges.mm x) := by
    linarith [hFw, hd, hu]
  rw [hc4, hb4, hf5, he5]
  have hR : 0 < enRR x := by
    have : enRR x = enV4 x + enKa x := rfl
    have h1 : 0 < enV4 x := b.hv
    have h2 : 0 ≤ enKa x := a.hκ0
    show 0 < enV4 x + enKa x; linarith
  have hu0 : 0 < enU x := by have := b.hu1; show 0 < (sdOf x).u; linarith
  have hκm : enKa x < WallEdges.mm x := a.hκm
  have hκ0 : 0 ≤ enKa x := a.hκ0
  have hFF := mul_pos hF4 hF5
  have : 0 < (WallEdges.hh x + enRR x) * (enU x + WallEdges.mm x) - (WallEdges.mm x - enKa x) * WallEdges.hh x := by
    nlinarith [mul_pos hhp hu0, mul_nonneg hhp.le hκ0, mul_pos hR (add_pos hu0 hm)]
  nlinarith [mul_pos hFF this]

/-- `V > 0` (with `V <= U`): `a < 1` and the height `K5 > K4`, i.e. `D_N = b (d - 1) + (1 - a) e > 0`
(A89 2b (i); `D_N = V3 (c e - b f) / n3(A)`). -/
theorem Vpos_core_101b (c : W3 x F s t) (hV : 0 < V3 x F) :
    oblX0 x 4 < 1 ∧ 0 < oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hα : 0 < ⟪F.N 3, x 0 - x 1⟫ := A80.n3_tiltA F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hM3 : ⟪F.N 3, x 4 - x 0⟫ = 0 := A80.nM3 F
  have hN3 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]; ring
  have eM : ⟪F.N 3, x 4 - x 0⟫ = (oblX0 x 4 - 1) * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 4 * ⟪F.N 3, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪F.N 3, x 6 - x 1⟫ := by
    rw [A83.hrep4 F]; simp only [inner_add_right, real_inner_smul_right]
  have eN : ⟪F.N 3, x 5 - x 0⟫ = (oblX0 x 5 - 1) * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 5 * ⟪F.N 3, x 2 - x 1⟫ +
      oblX6 x 5 * ⟪F.N 3, x 6 - x 1⟫ := by
    rw [a82_repN F]; simp only [inner_add_right, real_inner_smul_right]
  have hVU : ⟪F.N 3, x 6 - x 2⟫ = ⟪F.N 3, x 6 - x 1⟫ - ⟪F.N 3, x 2 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have hlt := c.hVU
  have hV' : 0 < ⟪F.N 3, x 6 - x 1⟫ := hV
  have hβ : ⟪F.N 3, x 6 - x 1⟫ < ⟪F.N 3, x 2 - x 1⟫ := by linarith
  rw [hM3] at eM; rw [hN3] at eN
  have ha1 : oblX0 x 4 < 1 := by
    by_contra hcon; push Not at hcon
    nlinarith [mul_nonneg (sub_nonneg.2 hcon) hα.le, mul_pos hb (hV'.trans hβ), mul_pos hc hV']
  refine ⟨ha1, ?_⟩
  have key : ⟪F.N 3, x 0 - x 1⟫ * (oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5) =
      ⟪F.N 3, x 6 - x 1⟫ * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) := by
    linear_combination (-(oblX2 x 5)) * eM.symm + (oblX2 x 4) * eN.symm
  have hce := ce_bf_pos_101b (ctx2b_of_w3_101b c)
  have : 0 < ⟪F.N 3, x 6 - x 1⟫ * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) :=
    mul_pos hV' (sub_pos.2 hce)
  rw [← key] at this
  exact pos_of_mul_pos_right this hα.le

/-- (i) `V > 0` (A89 2b (i), 125346/16/5, via `A80.splitMA`) -/
theorem split_Vpos (c : W3 x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p)
    (hV : 0 < V3 x F) : Gen.SplitAny F := by
  obtain ⟨ha, hDN⟩ := Vpos_core_101b c hV
  obtain ⟨hx, hy, hf, n2, n6, n8⟩ := wallM_facings_101b c.c.N ha c.ht
  obtain ⟨g25, g53, g34, g46⟩ := wallM_dets_101b c.c.N ha hDN c.ht
  obtain ⟨h25, h56, h54, h53⟩ := M_gaps c hp
  have h21 := z21_nonneg_101b c
  simp only [zM] at h25 h56 h54 h53
  refine A80.splitMA F c.c.N.1 hx hy hf (a82_repM F) n2 n6 n8 g25 g53 g34 g46 ?_ ?_ ?_ ?_ ?_
  · refine Or.inl ?_
    have e : ⟪x 5 - x 1, x 4 - x 0⟫ = ⟪x 5, x 4 - x 0⟫ - ⟪x 2, x 4 - x 0⟫ + ⟪x 2 - x 1, x 4 - x 0⟫ := by
      simp only [inner_sub_left]; ring
    rw [e]; linarith
  · exact Or.inl (by simp only [inner_sub_left]; linarith)
  · exact Or.inl (by simp only [inner_sub_left]; linarith)
  · exact Or.inl (by simp only [inner_sub_left]; linarith)
  · exact Or.inl (by simp only [inner_sub_left]; linarith)

/-! ## a101d: `V = 0` with any `a <= 1`, and the `V = U` stratum (A89 2b (ii), A92 3a, A98 3b) -/

/-- the wall context with `s, t < 1`, `a <= 1` (`W3` without the strict `V < U`) -/
structure W3w101d (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  c : WCtx x F s t
  hs : s < 1
  ht : t < 1
  ha : oblX0 x 4 ≤ 1

theorem ctx2b_of_w3w_101d (c : W3w101d x F s t) : Ctx2b101b x F s t :=
  ⟨c.c.N, c.c.C, c.c.R, c.c.d, c.c.χ, c.c.hV, c.hs, c.ht⟩

/-- the common M depth gaps (A89 1c (9)) for `p >= η v`: `z2 < z5 < z6`, `z5 < z4`, `z5 < z3` at `M`. -/
theorem M_gaps_101d (c : W3w101d x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p) :
    zM x 2 < zM x 5 ∧ zM x 5 < zM x 6 ∧ zM x 5 < zM x 4 ∧ zM x 5 < zM x 3 := by
  have c2 := ctx2b_of_w3w_101d c
  obtain ⟨g1, g2, g3⟩ := raw_gaps_101b c2 hp
  have hCR := c.c.N.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hst : 1 < s + t := by
    have := Minimality.T24.TailHinge.s_add_t_gt_one F hx3
    linarith
  have h50 := z50_pos_101b c2
  have r := z3_rel_101b F hCR
  simp only [inner_sub_left] at g1 g2 g3 r h50
  simp only [zM]
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hA : 0 < ⟪x 4, x 4 - x 0⟫ - ⟪x 5, x 4 - x 0⟫ := by linarith
  nlinarith [mul_pos hs hA, mul_pos (sub_pos.2 hst) h50]


/-- `<x2 - x1, M> >= 0` (A89 2b first paragraph: 012 cap, `μ >= k / X`; A83 `z21_pos` with `a <= 1`). -/
theorem z21_nonneg_101d (c : W3w101d x F s t) : 0 ≤ ⟪x 2 - x 1, x 4 - x 0⟫ := by
  have W := A54.wd_of A54.psiPos c.c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hO := W.H.hO
  obtain ⟨hμ0, hμX, hcap⟩ := A57.en_capR c.c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hX6 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hhp := W.H.hhp
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have hp0 : 0 < pp x := T.X0_pos (v := 3) (by decide)
  have hZ : 0 < pp x + WallEdges.mm x + WallEdges.hh x := by unfold pp at hp0 ⊢; linarith
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have i0 : 0 ≤ -Gm x 0 1 := by rw [g01]; linarith [hO.1]
  have k0 : 0 ≤ -Gm x 1 2 := by rw [g12]; linarith [hO.2.2]
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by
    have hx := Minimality.H24.SAT.inj_of_fac F
    exact real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hF4Z : WallEdges.F4 x * (pp x + WallEdges.mm x + WallEdges.hh x) =
      oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by
    unfold WallEdges.F4 pp; unfold pp at hZ; field_simp
  have hR4 : WallEdges.F4 x * enRR x = 1 - (oblX0 x 4 - pp x * WallEdges.F4 x) +
      (WallEdges.mm x * WallEdges.F4 x - oblX2 x 4) := by
    unfold enRR enV4 enKa WallEdges.L4 WallEdges.K4 pp; field_simp
  have capF : WallEdges.F4 x * (pp x + WallEdges.mm x - enRR x - mu012 x * (WallEdges.hh x + enRR x)) =
      (oblX0 x 4 + oblX2 x 4) - oblX6 x 4 * mu012 x - 1 := by
    linear_combination (-(1 + mu012 x)) * hR4 - mu012 x * hF4Z
  have hc0 : 0 ≤ pp x + WallEdges.mm x - enRR x - mu012 x * (WallEdges.hh x + enRR x) := by
    have : enRR x * (1 + mu012 x) - (pp x + WallEdges.mm x - WallEdges.hh x * mu012 x) =
        -(pp x + WallEdges.mm x - enRR x - mu012 x * (WallEdges.hh x + enRR x)) := by ring
    linarith
  have hcap2 : 0 ≤ (oblX0 x 4 + oblX2 x 4) - oblX6 x 4 * mu012 x - 1 := by
    rw [← capF]; exact mul_nonneg hF4.le hc0
  have e : ⟪x 2 - x 1, x 4 - x 0⟫ = (oblX0 x 4 - 1) * ⟪x 2 - x 1, x 0 - x 1⟫ + oblX2 x 4 * ⟪x 2 - x 1, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [A83.hrep4 F]; simp only [inner_add_right, real_inner_smul_right]
  rw [e, real_inner_comm (x 0 - x 1) (x 2 - x 1)] at *
  have hμX' : -⟪x 2 - x 1, x 6 - x 1⟫ ≤ mu012 x * ⟪x 2 - x 1, x 2 - x 1⟫ := by
    have := hμX; rw [g12, g11] at this; exact this
  have i1 : 0 ≤ -⟪x 0 - x 1, x 2 - x 1⟫ := by rw [g01] at i0; exact i0
  have hx0 : oblX0 x 4 ≤ 1 := c.ha
  nlinarith [mul_nonneg (sub_nonneg.2 hx0) i1, mul_nonneg (sub_nonneg.2 hx0) hX.le,
    mul_nonneg hX6.le (sub_nonneg.2 hμX'), mul_nonneg hX6.le (show 0 ≤ mu012 x * ⟪x 2 - x 1, x 2 - x 1⟫ + ⟪x 2 - x 1, x 6 - x 1⟫ by linarith),
    mul_nonneg hX6.le hμ0, mul_nonneg (mul_nonneg hX6.le hμ0) hX.le]


/-- `N3 . M = 0` in the oblique frame -/
theorem eM_101d (F : S0xFac 9 s0x_S24 x) :
    0 = (oblX0 x 4 - 1) * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 4 * ⟪F.N 3, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪F.N 3, x 6 - x 1⟫ := by
  have hM3 : ⟪F.N 3, x 4 - x 0⟫ = 0 := A80.nM3 F
  have eM : ⟪F.N 3, x 4 - x 0⟫ = (oblX0 x 4 - 1) * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 4 * ⟪F.N 3, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪F.N 3, x 6 - x 1⟫ := by
    rw [A83.hrep4 F]; simp only [inner_add_right, real_inner_smul_right]
  rw [hM3] at eM; exact eM

/-- `N3 . N = 0` in the oblique frame -/
theorem eN_101d (F : S0xFac 9 s0x_S24 x) :
    0 = (oblX0 x 5 - 1) * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 5 * ⟪F.N 3, x 2 - x 1⟫ +
      oblX6 x 5 * ⟪F.N 3, x 6 - x 1⟫ := by
  have hN3 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]; ring
  have eN : ⟪F.N 3, x 5 - x 0⟫ = (oblX0 x 5 - 1) * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 5 * ⟪F.N 3, x 2 - x 1⟫ +
      oblX6 x 5 * ⟪F.N 3, x 6 - x 1⟫ := by
    rw [a82_repN F]; simp only [inner_add_right, real_inner_smul_right]
  rw [hN3] at eN; exact eN

theorem key_101d (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, x 0 - x 1⟫ * (oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5) =
      ⟪F.N 3, x 6 - x 1⟫ * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) := by
  have eM := eM_101d F
  have eN := eN_101d F
  linear_combination (-(oblX2 x 5)) * eM.symm + (oblX2 x 4) * eN.symm

/-- `V > 0` and `V <= U` (the Ctx2b hypothesis `<N3, x6 - x2> <= 0`): `a < 1` and `D_N > 0`. -/
theorem Vpos_core_101d (c : Ctx2b101b x F s t) (hV : 0 < V3 x F) :
    oblX0 x 4 < 1 ∧ 0 < oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hα : 0 < ⟪F.N 3, x 0 - x 1⟫ := A80.n3_tiltA F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have eM := eM_101d F
  have hVU : ⟪F.N 3, x 6 - x 2⟫ = ⟪F.N 3, x 6 - x 1⟫ - ⟪F.N 3, x 2 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have hlt := c.hV
  have hV' : 0 < ⟪F.N 3, x 6 - x 1⟫ := hV
  have hβ : ⟪F.N 3, x 6 - x 1⟫ ≤ ⟪F.N 3, x 2 - x 1⟫ := by linarith
  have ha1 : oblX0 x 4 < 1 := by
    by_contra hcon; push Not at hcon
    nlinarith [mul_nonneg (sub_nonneg.2 hcon) hα.le, mul_pos hb (hV'.trans_le hβ), mul_pos hc hV']
  refine ⟨ha1, ?_⟩
  have key := key_101d F
  have hce := ce_bf_pos_101b c
  have : 0 < ⟪F.N 3, x 6 - x 1⟫ * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) :=
    mul_pos hV' (sub_pos.2 hce)
  rw [← key] at this
  exact pos_of_mul_pos_right this hα.le

/-- `V = 0`: `D_N = 0` (`n3(A) D_N = V (c e - b f)`) -/
theorem V0_core_101d (F : S0xFac 9 s0x_S24 x) (hV : V3 x F = 0) :
    oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5 = 0 := by
  have hα : 0 < ⟪F.N 3, x 0 - x 1⟫ := A80.n3_tiltA F
  have hV' : ⟪F.N 3, x 6 - x 1⟫ = 0 := hV
  have h0 := key_101d F
  rw [hV', zero_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left hα.ne'

/-- the facings at `M` that do not need `a < 1` -/
theorem wallM_facings_101d (h : A54.N2Hyp x F s t) (ht1 : t < 1) :
    0 < oblX2 x 4 ∧ 0 < oblX6 x 4 ∧ ⟪F.N 2, x 4 - x 0⟫ < 0 ∧
      0 < ⟪F.N 6, x 4 - x 0⟫ ∧ 0 < ⟪F.N 8, x 4 - x 0⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hCR := h.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  refine ⟨T.X2_pos (v := 4) (by decide), T.X6_pos (v := 4) (by decide), ?_, ?_, ?_⟩
  · rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  · have e := congrArg (fun w => ⟪F.N 6, w⟫) hx3
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 6 3 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at e
    have hn := F.neg 6 0 (by decide)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hs.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 ht1) (neg_pos.2 hn)]
  · rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]

/-- `d + e > 1` for `x5 = (d, e, f)` (wall: `F5 (p + m) = d + e - 1`) -/
theorem de_gt_101d (h : A54.N2Hyp x F s t) : 1 < oblX0 x 5 + oblX2 x 5 := by
  have W := A54.wd_of A54.psiPos h
  have T := Minimality.T24.M4.type24OfFac F
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hhp := W.H.hhp
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have hp0 : 0 < pp x := T.X0_pos (v := 3) (by decide)
  have hf5 : oblX6 x 5 = WallEdges.F5 x * WallEdges.hh x := by
    unfold WallEdges.F5; field_simp
  have hw : pp x + WallEdges.mm x = omega5 x * WallEdges.hh x := W.H.hwall
  have hf0 : oblX6 x 5 ≠ 0 := by rw [hf5]; exact (mul_pos hF5 hhp).ne'
  have hFw : WallEdges.F5 x * (pp x + WallEdges.mm x) = oblX0 x 5 + oblX2 x 5 - 1 := by
    rw [hw]; unfold WallEdges.F5 omega5; field_simp
  nlinarith [mul_pos hF5 (add_pos hp0 hm)]

/-- `q = s b + t e` (`x3 = x0 + s M + t N`, `oblX2` linear) -/
theorem q_rel_101d (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := by
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have h3 : x 3 - x 1 = (1 - s - t) • (x 0 - x 1) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
    rw [show x 3 - x 1 = (x 3 - x 0) + (x 0 - x 1) by abel, hx3]
    module
  unfold oblX2
  rw [h3]
  simp only [vol3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- the determinant height over base 16 for the second lex component `-A` -/
theorem a82_key3_101d {α β γ : ℝ} {L : ℝ³}
    (hL : L = α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)) :
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 L (x 1 - x 6) (-(x 0 - x 1)) =
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * β := by
  have E61 : x 1 - x 6 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  have EA : -(x 0 - x 1) = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  rw [det3_cc hL E61 EA]; ring

theorem det12_second_101d (F : S0xFac 9 s0x_S24 x) :
    0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 1) (x 1 - x 6) (-(x 0 - x 1)) := by
  have hdd0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have E61 : x 1 - x 6 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  have EA : -(x 0 - x 1) = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  rw [det3_cc hB E61 EA]; nlinarith [hdd0]

/-- `b < q` from `q < e` (`q = s b + t e`, `s + t > 1`, `s, t < 1`) -/
theorem b_lt_q_101d {s t b e q : ℝ} (hb : 0 < b) (ht1 : t < 1) (ht0 : 0 < t)
    (hst : 1 < s + t) (hq : q = s * b + t * e) (hqe : q < e) : b < q := by
  by_contra hcon; push Not at hcon
  have A : 0 ≤ (1 - s) * b - t * e := by nlinarith
  have B : 0 < e * (1 - t) - s * b := by nlinarith
  nlinarith [mul_nonneg A (sub_nonneg.2 ht1.le), mul_pos ht0 B, mul_pos hb (sub_pos.2 hst)]

/-- the four determinant rows at `M` when `D_N = 0` (first components vanish on rows 53, 34, second
components `-(q - e)`, `-(b - q)` over base 16 with third lex argument `-A`). -/
theorem wallM_dets_zero_101d (h : A54.N2Hyp x F s t) (ha : oblX0 x 4 ≤ 1)
    (hDN : oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5 = 0)
    (hbq : oblX2 x 4 < oblX2 x 3) (hqe : oblX2 x 3 < oblX2 x 5) :
    LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 1 - x 6) (x 4 - x 0))
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 1 - x 6) (-(x 0 - x 1))) 0 ∧
    LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 1 - x 6) (-(x 0 - x 1)))) 0 ∧
    LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) (-(x 0 - x 1)))) 0 ∧
    LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) (-(x 0 - x 1)))) 0 := by
  have hab := a82_ab h
  have T := Minimality.T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hd5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hCR := h.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hΔ : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  have hM := a82_repM F
  have hN := a82_repN F
  have ht0 : 0 < t := hCR.2.2.2.2.2.1
  have hq := q_rel_101d F hCR
  have hde := de_gt_101d h
  have hx5 : x 5 - x 2 = oblX0 x 5 • (x 0 - x 1) + (oblX2 x 5 - 1) • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    have T := Minimality.T24.M4.type24OfFac F
    rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, T.rep 5]; module
  have h35 : x 3 - x 5 = (s * -(1 - oblX0 x 4) + (t - 1) * (oblX0 x 5 - 1)) • (x 0 - x 1) +
      (s * oblX2 x 4 + (t - 1) * oblX2 x 5) • (x 2 - x 1) + (s * oblX6 x 4 + (t - 1) * oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hx3, hM, hN]; module
  have h43 : x 4 - x 3 = ((1 - s) * -(1 - oblX0 x 4) + (-t) * (oblX0 x 5 - 1)) • (x 0 - x 1) +
      ((1 - s) * oblX2 x 4 + (-t) * oblX2 x 5) • (x 2 - x 1) +
      ((1 - s) * oblX6 x 4 + (-t) * oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) by abel, hx3, hM, hN]; module
  have h64 : x 6 - x 4 = (-(oblX0 x 4)) • (x 0 - x 1) + (-(oblX2 x 4)) • (x 2 - x 1) +
      (1 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 0) - (x 0 - x 1) by abel, hM]; module
  refine ⟨Or.inl ?_, Or.inr ⟨?_, Or.inl ?_⟩, Or.inr ⟨?_, Or.inl ?_⟩, Or.inl ?_⟩
  · rw [a82_key F hx5]
    apply mul_pos hΔ
    rcases le_or_gt 1 (oblX2 x 5) with h1 | h1
    · nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h1), mul_pos hb hd5]
    · nlinarith [mul_nonneg (show 0 ≤ oblX2 x 4 - (1 - oblX0 x 4) by linarith) (sub_pos.2 h1).le,
        mul_pos hb (sub_pos.2 hde)]
  · rw [a82_key F h35]
    have e : oblX2 x 4 * (s * -(1 - oblX0 x 4) + (t - 1) * (oblX0 x 5 - 1)) +
        (1 - oblX0 x 4) * (s * oblX2 x 4 + (t - 1) * oblX2 x 5) =
        -((1 - t) * (oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5)) := by ring
    rw [e, hDN]; ring
  · rw [a82_key3_101d h35]
    have hβ : s * oblX2 x 4 + (t - 1) * oblX2 x 5 < 0 := by linarith
    nlinarith [mul_pos hΔ (neg_pos.2 hβ)]
  · rw [a82_key F h43]
    have e : oblX2 x 4 * ((1 - s) * -(1 - oblX0 x 4) + (-t) * (oblX0 x 5 - 1)) +
        (1 - oblX0 x 4) * ((1 - s) * oblX2 x 4 + (-t) * oblX2 x 5) =
        -(t * (oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5)) := by ring
    rw [e, hDN]; ring
  · rw [a82_key3_101d h43]
    have hβ : (1 - s) * oblX2 x 4 + (-t) * oblX2 x 5 < 0 := by linarith
    nlinarith [mul_pos hΔ (neg_pos.2 hβ)]
  · rw [a82_key F h64]
    have e : oblX2 x 4 * (-(oblX0 x 4)) + (1 - oblX0 x 4) * (-(oblX2 x 4)) = -oblX2 x 4 := by ring
    rw [e]; nlinarith [mul_pos hΔ hb]

/-! `A80.splitMA` with `xs >= 0` (the tie `a = 1`: facet 5 and edge 12 are decided by the tilt `-A`) -/

theorem auto_facets_d_101d (F : S0xFac 9 s0x_S24 x) {xs y f : ℝ} (hx : 0 ≤ xs) (hy : 0 < y) (hf : 0 < f)
    {R : ℝ³} (hA7 : ⟪F.N 7, x 0 - x 1⟫ < 0)
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1)) :
    ⟪F.N 0, R⟫ < 0 ∧ ⟪F.N 1, R⟫ < 0 ∧ 0 ≤ ⟪F.N 5, R⟫ ∧ 0 < ⟪F.N 7, R⟫ := by
  have e : ∀ k : Fin 9, ⟪F.N k, R⟫ = -xs * (F.f k (x 0) - F.f k (x 1)) + y * (F.f k (x 2) - F.f k (x 1)) +
      f * (F.f k (x 6) - F.f k (x 1)) := by
    intro k
    rw [hR, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
    nlinarith [mul_pos hf (neg_pos.2 (F.neg 0 6 (by decide)))]
  · rw [e, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    nlinarith [mul_pos hy (neg_pos.2 (F.neg 1 2 (by decide)))]
  · rw [e, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
    nlinarith [mul_nonneg hx (neg_pos.2 (F.neg 5 0 (by decide))).le]
  · rw [e, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    rw [F.inner_sub] at hA7
    nlinarith [mul_nonneg hx (neg_pos.2 hA7).le, mul_pos (add_pos hy hf) (neg_pos.2 (F.neg 7 1 (by decide)))]

theorem auto_det12_d_101d (F : S0xFac 9 s0x_S24 x) {xs y f : ℝ} (hx : 0 ≤ xs) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1)) :
    0 ≤ det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 1) (x 1 - x 6) R := by
  have hdd0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hRc : R = (-xs) • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1) := by rw [hR]
  have E61 : x 1 - x 6 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  rw [det3_cc hB E61 hRc]
  nlinarith [mul_nonneg hx hdd0.le]

theorem facsM_d_101d (F : S0xFac 9 s0x_S24 x) (R : ℝ³)
    (n0 : ⟪F.N 0, R⟫ < 0) (n1 : ⟪F.N 1, R⟫ < 0) (n2 : ⟪F.N 2, R⟫ < 0) (n3 : ⟪F.N 3, R⟫ = 0)
    (n4 : ⟪F.N 4, R⟫ = 0) (n5 : 0 ≤ ⟪F.N 5, R⟫) (n6 : 0 < ⟪F.N 6, R⟫) (n7 : 0 < ⟪F.N 7, R⟫)
    (n8 : 0 < ⟪F.N 8, R⟫) :
    ∀ t : Fin 9,
      LexPos3 (if patU t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
        (if patU t then ⟪F.N t, -(x 0 - x 1)⟫ else -⟪F.N t, -(x 0 - x 1)⟫)
        (if patU t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
  intro t
  have h4 := A72.n4_tiltA F
  have h3 := A80.n3_tiltA F
  fin_cases t
  · exact Or.inl (by simp [patU]; linarith)
  · exact Or.inl (by simp [patU]; linarith)
  · exact Or.inl (by simp [patU]; linarith)
  · exact Or.inr ⟨by simp [patU, n3], Or.inl (by rw [inner_neg_right]; simp [patU]; linarith)⟩
  · exact Or.inr ⟨by simp [patU, n4], Or.inl (by rw [inner_neg_right]; simp [patU]; linarith)⟩
  · rcases n5.lt_or_eq with h | h
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inr ⟨by simp [patU, ← h],
        Or.inl (by rw [inner_neg_right]; simp [patU]; linarith [A581.n5_tilt F])⟩
  · exact Or.inl (by simp [patU]; linarith)
  · exact Or.inl (by simp [patU]; linarith)
  · exact Or.inl (by simp [patU]; linarith)

theorem splitMA_101d (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {xs y f : ℝ}
    (hx : 0 ≤ xs) (hy : 0 < y) (hf : 0 < f)
    (hM : x 4 - x 0 = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1))
    (n2 : ⟪F.N 2, x 4 - x 0⟫ < 0) (n6 : 0 < ⟪F.N 6, x 4 - x 0⟫) (n8 : 0 < ⟪F.N 8, x 4 - x 0⟫)
    (g25 : LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 1 - x 6) (x 4 - x 0))
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 1 - x 6) (-(x 0 - x 1))) 0)
    (g53 : LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 1 - x 6) (-(x 0 - x 1)))) 0)
    (g34 : LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) (-(x 0 - x 1)))) 0)
    (g46 : LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) (-(x 0 - x 1)))) 0)
    (z1 : LexPos3 ⟪x 5 - x 1, x 4 - x 0⟫ ⟪x 5 - x 1, -(x 0 - x 1)⟫ 0)
    (z2 : LexPos3 ⟪x 5 - x 2, x 4 - x 0⟫ ⟪x 5 - x 2, -(x 0 - x 1)⟫ 0)
    (z3 : LexPos3 ⟪x 3 - x 5, x 4 - x 0⟫ ⟪x 3 - x 5, -(x 0 - x 1)⟫ 0)
    (z4 : LexPos3 ⟪x 4 - x 5, x 4 - x 0⟫ ⟪x 4 - x 5, -(x 0 - x 1)⟫ 0)
    (z6 : LexPos3 ⟪x 6 - x 5, x 4 - x 0⟫ ⟪x 6 - x 5, -(x 0 - x 1)⟫ 0) : Gen.SplitAny F := by
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets_d_101d F hx hy hf (A581.n7_tilt F (B17Bridge.w_pos hCR)) hM
  have d12 := auto_det12_d_101d F hx hM
  have hfac := facsM_d_101d F (x 4 - x 0) n0 n1 n2 (A80.nM3 F) (A80.nM4 F) n5 n6 n7 n8
  have d12L : LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 1) (x 1 - x 6) (x 4 - x 0))
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 1) (x 1 - x 6) (-(x 0 - x 1))) 0 := by
    rcases d12.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, Or.inl (det12_second_101d F)⟩
  refine Gen.splitAny_of_lex3 F (by norm_num) rim6 rim6_inj patU rim6_patU (x 4 - x 0) (-(x 0 - x 1)) 0 hfac
    5 2 (by decide) (by decide) (-det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) ?_
  intro i hi j hj hjc
  rcases rowsK5 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨-1, A80.lex_cong z1 ?_ ?_ ?_, A80.lex_cong d12L ?_ ?_ ?_⟩ <;>
      simp only [A80.a80r0, A80.a80r1, A80.a80r2, A80.a80r3, A80.a80r4, A80.a80r5, A80.a80s0, A80.a80s1, A80.a80s2, A80.a80s3, A80.a80s4, A80.a80s5, inner_sub_left, inner_zero_right, A80.det3_z] <;> first | rfl | ring
  · refine ⟨-1, A80.lex_cong z2 ?_ ?_ ?_, A80.lex_cong d12L ?_ ?_ ?_⟩ <;>
      simp only [A80.a80r0, A80.a80r1, A80.a80r2, A80.a80r3, A80.a80r4, A80.a80r5, A80.a80s0, A80.a80s1, A80.a80s2, A80.a80s3, A80.a80s4, A80.a80s5, inner_sub_left, inner_zero_right, A80.det3_z] <;> first | rfl | ring
  · refine ⟨-1, A80.lex_cong z2 ?_ ?_ ?_, A80.lex_cong g25 ?_ ?_ ?_⟩ <;>
      simp only [A80.a80r0, A80.a80r1, A80.a80r2, A80.a80r3, A80.a80r4, A80.a80r5, A80.a80s0, A80.a80s1, A80.a80s2, A80.a80s3, A80.a80s4, A80.a80s5, inner_sub_left, inner_zero_right, A80.det3_z] <;> first | rfl | ring
  · refine ⟨1, A80.lex_cong z3 ?_ ?_ ?_, A80.lex_cong g53 ?_ ?_ ?_⟩ <;>
      simp only [A80.a80r0, A80.a80r1, A80.a80r2, A80.a80r3, A80.a80r4, A80.a80r5, A80.a80s0, A80.a80s1, A80.a80s2, A80.a80s3, A80.a80s4, A80.a80s5, inner_sub_left, inner_zero_right, A80.det3_z] <;> first | rfl | ring
  · refine ⟨1, A80.lex_cong z3 ?_ ?_ ?_, A80.lex_cong g34 ?_ ?_ ?_⟩ <;>
      simp only [A80.a80r0, A80.a80r1, A80.a80r2, A80.a80r3, A80.a80r4, A80.a80r5, A80.a80s0, A80.a80s1, A80.a80s2, A80.a80s3, A80.a80s4, A80.a80s5, inner_sub_left, inner_zero_right, A80.det3_z] <;> first | rfl | ring
  · refine ⟨1, A80.lex_cong z4 ?_ ?_ ?_, A80.lex_cong g34 ?_ ?_ ?_⟩ <;>
      simp only [A80.a80r0, A80.a80r1, A80.a80r2, A80.a80r3, A80.a80r4, A80.a80r5, A80.a80s0, A80.a80s1, A80.a80s2, A80.a80s3, A80.a80s4, A80.a80s5, inner_sub_left, inner_zero_right, A80.det3_z] <;> first | rfl | ring
  · refine ⟨1, A80.lex_cong z4 ?_ ?_ ?_, A80.lex_cong g46 ?_ ?_ ?_⟩ <;>
      simp only [A80.a80r0, A80.a80r1, A80.a80r2, A80.a80r3, A80.a80r4, A80.a80r5, A80.a80s0, A80.a80s1, A80.a80s2, A80.a80s3, A80.a80s4, A80.a80s5, inner_sub_left, inner_zero_right, A80.det3_z] <;> first | rfl | ring
  · refine ⟨1, A80.lex_cong z6 ?_ ?_ ?_, A80.lex_cong g46 ?_ ?_ ?_⟩ <;>
      simp only [A80.a80r0, A80.a80r1, A80.a80r2, A80.a80r3, A80.a80r4, A80.a80r5, A80.a80s0, A80.a80s1, A80.a80s2, A80.a80s3, A80.a80s4, A80.a80s5, inner_sub_left, inner_zero_right, A80.det3_z] <;> first | rfl | ring

/-- `V > 0` with `V <= U` (also `V = U`): the `125346/16/5` split (A89 2b (i), A92 3a) -/
theorem split_Vpos_101d (c : W3w101d x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p)
    (hV : 0 < V3 x F) : Gen.SplitAny F := by
  obtain ⟨ha, hDN⟩ := Vpos_core_101d (ctx2b_of_w3w_101d c) hV
  obtain ⟨hx, hy, hf, n2, n6, n8⟩ := wallM_facings_101b c.c.N ha c.ht
  obtain ⟨g25, g53, g34, g46⟩ := wallM_dets_101b c.c.N ha hDN c.ht
  obtain ⟨h25, h56, h54, h53⟩ := M_gaps_101d c hp
  have h21 := z21_nonneg_101d c
  simp only [zM] at h25 h56 h54 h53
  refine A80.splitMA F c.c.N.1 hx hy hf (a82_repM F) n2 n6 n8 g25 g53 g34 g46 ?_ ?_ ?_ ?_ ?_
  · refine Or.inl ?_
    have e : ⟪x 5 - x 1, x 4 - x 0⟫ = ⟪x 5, x 4 - x 0⟫ - ⟪x 2, x 4 - x 0⟫ + ⟪x 2 - x 1, x 4 - x 0⟫ := by
      simp only [inner_sub_left]; ring
    rw [e]; linarith
  · exact Or.inl (by simp only [inner_sub_left]; linarith)
  · exact Or.inl (by simp only [inner_sub_left]; linarith)
  · exact Or.inl (by simp only [inner_sub_left]; linarith)
  · exact Or.inl (by simp only [inner_sub_left]; linarith)

/-- `V = 0`, `e > q`, any `a <= 1` (including the tie `a = 1`): `125346/16/5` with the second lex
component `-A` deciding facet 5, edge 12 and the rows 53, 34 (A89 2b (ii)). -/
theorem split_V0_101d (c : W3w101d x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p)
    (hV : V3 x F = 0) (he : oblX2 x 3 < oblX2 x 5) : Gen.SplitAny F := by
  have hDN := V0_core_101d F hV
  have hCR := c.c.N.1
  have ht0 : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hst : 1 < s + t := by
    have := Minimality.T24.TailHinge.s_add_t_gt_one F hx3
    linarith
  have T := Minimality.T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hq := q_rel_101d F hCR
  have hbq : oblX2 x 4 < oblX2 x 3 := b_lt_q_101d hb c.ht ht0 hst hq he
  have ha := c.ha
  obtain ⟨hy, hf, n2, n6, n8⟩ := wallM_facings_101d c.c.N c.ht
  obtain ⟨g25, g53, g34, g46⟩ := wallM_dets_zero_101d c.c.N ha hDN hbq he
  obtain ⟨h25, h56, h54, h53⟩ := M_gaps_101d c hp
  have h21 := z21_nonneg_101d c
  simp only [zM] at h25 h56 h54 h53
  refine splitMA_101d F hCR (sub_nonneg.2 ha) hy hf (a82_repM F) n2 n6 n8 g25 g53 g34 g46 ?_ ?_ ?_ ?_ ?_
  · refine Or.inl ?_
    have e : ⟪x 5 - x 1, x 4 - x 0⟫ = ⟪x 5, x 4 - x 0⟫ - ⟪x 2, x 4 - x 0⟫ + ⟪x 2 - x 1, x 4 - x 0⟫ := by
      simp only [inner_sub_left]; ring
    rw [e]; linarith
  · exact Or.inl (by simp only [inner_sub_left]; linarith)
  · exact Or.inl (by simp only [inner_sub_left]; linarith)
  · exact Or.inl (by simp only [inner_sub_left]; linarith)
  · exact Or.inl (by simp only [inner_sub_left]; linarith)

/-- (ii) `V = 0`, `e > q` (A89 2b (ii)) -/
theorem split_Vzero (c : W3 x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p)
    (hV : V3 x F = 0) (he : oblX2 x 3 < oblX2 x 5) : Gen.SplitAny F :=
  split_V0_101d ⟨c.c, c.hs, c.ht, c.ha⟩ hp hV he

/-! ### the stratum `V = U` -/

/-- `V = U`: `<N3, x2 - x1> = V` -/
theorem vu_hU_101d (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) : ⟪F.N 3, x 2 - x 1⟫ = ⟪F.N 3, x 6 - x 1⟫ := by
  have : ⟪F.N 3, x 6 - x 2⟫ = ⟪F.N 3, x 6 - x 1⟫ - ⟪F.N 3, x 2 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  linarith

/-- `V = U`: `1 - a = F4 (1 - p)` (`v = 1`) -/
theorem vu_a_101d (c : WCtx x F s t) (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) :
    1 - oblX0 x 4 = WallEdges.F4 x * (1 - A54.pp x) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have eV : WallEdges.F4 x * A57.enV4 x = 1 - WallEdges.L4 x := by
    unfold A57.enV4; field_simp
  have hA : oblX0 x 4 = WallEdges.L4 x + A54.pp x * WallEdges.F4 x := by
    unfold WallEdges.L4 A54.pp; ring
  have hv1 : A57.enV4 x = 1 := (vu_uv1 c hVU).2
  rw [hv1] at eV
  rw [hA]
  linear_combination (-1) * eV

/-- `V = U`: `p >= η v` (`p >= 1 + κ - m >= 1 - λ`, `v = 1`) -/
theorem vu_hp_101d (c : WCtx x F s t) (hs : s < 1) (ht : t < 1) (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) :
    (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p := by
  have c2 : Ctx2b101b x F s t := ⟨c.N, c.C, c.R, c.d, c.χ, c.hV, hs, ht⟩
  have a := scA_of_2_101b c2
  have k1 := sc10_k1_101b c2
  have hv1 : (sdOf x).v = 1 := (vu_uv1 c hVU).2
  have := a.eR
  have := a.hmL
  have := a.hκ0
  rw [hv1]
  linarith

/-- `V = U`, `p < 1` gives `V > 0` -/
theorem vu_Vpos_101d (c : WCtx x F s t) (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p < 1) :
    0 < V3 x F := by
  have W := A54.wd_of A54.psiPos c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have ha := vu_a_101d c hVU
  have hp' : A54.pp x < 1 := hp
  have h1 : 0 < 1 - oblX0 x 4 := by rw [ha]; exact mul_pos hF4 (sub_pos.2 hp')
  have hα : 0 < ⟪F.N 3, x 0 - x 1⟫ := A80.n3_tiltA F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have eM := eM_101d F
  rw [vu_hU_101d hVU] at eM
  by_contra hcon; push Not at hcon
  have hV : ⟪F.N 3, x 6 - x 1⟫ ≤ 0 := hcon
  nlinarith [mul_pos h1 hα, mul_nonneg (add_pos hb hc).le (neg_nonneg.2 hV)]

/-- `V = U`, `p = 1` gives `V = 0` -/
theorem vu_V0_101d (c : WCtx x F s t) (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1) :
    V3 x F = 0 := by
  have T := Minimality.T24.M4.type24OfFac F
  have ha := vu_a_101d c hVU
  have hp' : A54.pp x = 1 := hp
  have h1 : 1 - oblX0 x 4 = 0 := by rw [ha, hp']; ring
  have hα : 0 < ⟪F.N 3, x 0 - x 1⟫ := A80.n3_tiltA F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have eM := eM_101d F
  rw [vu_hU_101d hVU] at eM
  have hc' : (oblX2 x 4 + oblX6 x 4) * ⟪F.N 3, x 6 - x 1⟫ = 0 := by
    linear_combination (-1) * eM + ⟪F.N 3, x 0 - x 1⟫ * h1
  exact (mul_eq_zero.1 hc').resolve_left (add_pos hb hc).ne'

/-- `V = U`, `p < 1` (A92 3a) -/
theorem vu_p_lt (c : WCtx x F s t) (hs : s < 1) (ht : t < 1) (ha : oblX0 x 4 ≤ 1)
    (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p < 1) : Gen.SplitAny F :=
  split_Vpos_101d ⟨c, hs, ht, ha⟩ (vu_hp_101d c hs ht hVU) (vu_Vpos_101d c hVU hp)

/-- `V = U`, `p = 1`, `e > q` (A89 2b height argument, 125346/16/5) -/
theorem vu_p_one_gt (c : WCtx x F s t) (hs : s < 1) (ht : t < 1) (ha : oblX0 x 4 ≤ 1)
    (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1) (he : oblX2 x 3 < oblX2 x 5) :
    Gen.SplitAny F :=
  split_V0_101d ⟨c, hs, ht, ha⟩ (vu_hp_101d c hs ht hVU) (vu_V0_101d c hVU hp) he


/-! ## The rim `1-2-5-0-4-6` (base `16`, corner `4`), up facets `{3,5,6,7,8}` -/

def rim125046 : ZMod 6 → Fin 7 := ![1, 2, 5, 0, 4, 6]
theorem rim125046_inj : Function.Injective rim125046 := by decide
def pat125046 : Fin 9 → Bool := fun t => decide (t = 3 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem rim125046_ok : S0xCycOK s0x_S24 rim125046 pat125046 := by
  unfold S0xCycOK; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem rows125046 : ∀ i j : ZMod 6, i ≠ 5 → (j = i ∨ j = i + 1) → j ≠ 4 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨ (i = 4 ∧ j = 5) := by decide

theorem q0_101e : rim125046 0 = 1 := by decide
theorem q1_101e : rim125046 1 = 2 := by decide
theorem q2_101e : rim125046 2 = 5 := by decide
theorem q3_101e : rim125046 3 = 0 := by decide
theorem q4_101e : rim125046 4 = 4 := by decide
theorem q5_101e : rim125046 5 = 6 := by decide
theorem r0_101e : rim125046 (0 + 1) = 2 := by decide
theorem r1_101e : rim125046 (1 + 1) = 5 := by decide
theorem r2_101e : rim125046 (2 + 1) = 0 := by decide
theorem r3_101e : rim125046 (3 + 1) = 4 := by decide
theorem r4_101e : rim125046 (4 + 1) = 6 := by decide
theorem r5_101e : rim125046 (5 + 1) = 1 := by decide

theorem lexc_101e {a b c a' b' c' : ℝ} (h : LexPos3 a b c) (ha : a = a') (hb : b = b') (hc : c = c') :
    LexPos3 a' b' c' := by subst ha hb hc; exact h

/-- Rim `1-2-5-0-4-6`, base `16` (edge 6->1), corner `4`; lex view `(b, d1, d2)`.
Depth rows `z4 > z1, z2, z5, z0` and `z6 > z4`; determinant rows over base `16`. -/
theorem split125046_101e (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) (sg : ℝ)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if pat125046 t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
              (if pat125046 t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
              (if pat125046 t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫))
    (z1 : LexPos3 ⟪x 4 - x 1, b⟫ ⟪x 4 - x 1, d1⟫ ⟪x 4 - x 1, d2⟫)
    (z2 : LexPos3 ⟪x 4 - x 2, b⟫ ⟪x 4 - x 2, d1⟫ ⟪x 4 - x 2, d2⟫)
    (z5 : LexPos3 ⟪x 4 - x 5, b⟫ ⟪x 4 - x 5, d1⟫ ⟪x 4 - x 5, d2⟫)
    (z0 : LexPos3 ⟪x 4 - x 0, b⟫ ⟪x 4 - x 0, d1⟫ ⟪x 4 - x 0, d2⟫)
    (z6 : LexPos3 ⟪x 6 - x 4, b⟫ ⟪x 6 - x 4, d1⟫ ⟪x 6 - x 4, d2⟫)
    (g0 : LexPos3 (-(sg * det3 (x 2 - x 1) (x 1 - x 6) b)) (-(sg * det3 (x 2 - x 1) (x 1 - x 6) d1))
      (-(sg * det3 (x 2 - x 1) (x 1 - x 6) d2)))
    (g1 : LexPos3 (-(sg * det3 (x 5 - x 2) (x 1 - x 6) b)) (-(sg * det3 (x 5 - x 2) (x 1 - x 6) d1))
      (-(sg * det3 (x 5 - x 2) (x 1 - x 6) d2)))
    (g2 : LexPos3 (-(sg * det3 (x 0 - x 5) (x 1 - x 6) b)) (-(sg * det3 (x 0 - x 5) (x 1 - x 6) d1))
      (-(sg * det3 (x 0 - x 5) (x 1 - x 6) d2)))
    (g3 : LexPos3 (-(sg * det3 (x 4 - x 0) (x 1 - x 6) b)) (-(sg * det3 (x 4 - x 0) (x 1 - x 6) d1))
      (-(sg * det3 (x 4 - x 0) (x 1 - x 6) d2)))
    (g4 : LexPos3 (sg * det3 (x 6 - x 4) (x 1 - x 6) b) (sg * det3 (x 6 - x 4) (x 1 - x 6) d1)
      (sg * det3 (x 6 - x 4) (x 1 - x 6) d2)) : Gen.SplitAny F := by
  refine Gen.splitAny_of_lex3 F (by norm_num) rim125046 rim125046_inj pat125046 rim125046_ok b d1 d2 hfac
    5 4 (by decide) (by decide) sg ?_
  intro i hi j hj hjc
  rcases rows125046 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨-1, lexc_101e z1 ?_ ?_ ?_, lexc_101e g0 ?_ ?_ ?_⟩ <;>
      simp only [q0_101e, q1_101e, q2_101e, q3_101e, q4_101e, q5_101e, r0_101e, r1_101e, r2_101e, r3_101e,
        r4_101e, r5_101e, inner_sub_left] <;> ring
  · refine ⟨-1, lexc_101e z2 ?_ ?_ ?_, lexc_101e g0 ?_ ?_ ?_⟩ <;>
      simp only [q0_101e, q1_101e, q2_101e, q3_101e, q4_101e, q5_101e, r0_101e, r1_101e, r2_101e, r3_101e,
        r4_101e, r5_101e, inner_sub_left] <;> ring
  · refine ⟨-1, lexc_101e z2 ?_ ?_ ?_, lexc_101e g1 ?_ ?_ ?_⟩ <;>
      simp only [q0_101e, q1_101e, q2_101e, q3_101e, q4_101e, q5_101e, r0_101e, r1_101e, r2_101e, r3_101e,
        r4_101e, r5_101e, inner_sub_left] <;> ring
  · refine ⟨-1, lexc_101e z5 ?_ ?_ ?_, lexc_101e g1 ?_ ?_ ?_⟩ <;>
      simp only [q0_101e, q1_101e, q2_101e, q3_101e, q4_101e, q5_101e, r0_101e, r1_101e, r2_101e, r3_101e,
        r4_101e, r5_101e, inner_sub_left] <;> ring
  · refine ⟨-1, lexc_101e z5 ?_ ?_ ?_, lexc_101e g2 ?_ ?_ ?_⟩ <;>
      simp only [q0_101e, q1_101e, q2_101e, q3_101e, q4_101e, q5_101e, r0_101e, r1_101e, r2_101e, r3_101e,
        r4_101e, r5_101e, inner_sub_left] <;> ring
  · refine ⟨-1, lexc_101e z0 ?_ ?_ ?_, lexc_101e g2 ?_ ?_ ?_⟩ <;>
      simp only [q0_101e, q1_101e, q2_101e, q3_101e, q4_101e, q5_101e, r0_101e, r1_101e, r2_101e, r3_101e,
        r4_101e, r5_101e, inner_sub_left] <;> ring
  · refine ⟨-1, lexc_101e z0 ?_ ?_ ?_, lexc_101e g3 ?_ ?_ ?_⟩ <;>
      simp only [q0_101e, q1_101e, q2_101e, q3_101e, q4_101e, q5_101e, r0_101e, r1_101e, r2_101e, r3_101e,
        r4_101e, r5_101e, inner_sub_left] <;> ring
  · refine ⟨1, lexc_101e z6 ?_ ?_ ?_, lexc_101e g4 ?_ ?_ ?_⟩ <;>
      simp only [q0_101e, q1_101e, q2_101e, q3_101e, q4_101e, q5_101e, r0_101e, r1_101e, r2_101e, r3_101e,
        r4_101e, r5_101e, inner_sub_left] <;> ring

/-- facet table for `pat125046`, abstract in the three lex vectors. -/
theorem fac125046_101e (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³)
    (n0 : ⟪F.N 0, b⟫ < 0) (n1 : ⟪F.N 1, b⟫ < 0) (n2 : ⟪F.N 2, b⟫ < 0)
    (n3b : ⟪F.N 3, b⟫ = 0) (n3d : ⟪F.N 3, d1⟫ = 0) (n3e : 0 < ⟪F.N 3, d2⟫)
    (n4b : ⟪F.N 4, b⟫ = 0) (n4d : ⟪F.N 4, d1⟫ < 0)
    (n5 : 0 < ⟪F.N 5, b⟫ ∨ (⟪F.N 5, b⟫ = 0 ∧ 0 < ⟪F.N 5, d1⟫))
    (n6 : 0 < ⟪F.N 6, b⟫) (n7 : 0 < ⟪F.N 7, b⟫) (n8 : 0 < ⟪F.N 8, b⟫) :
    ∀ t : Fin 9,
      LexPos3 (if pat125046 t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
              (if pat125046 t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
              (if pat125046 t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫) := by
  intro t
  fin_cases t
  · exact Or.inl (by simp [pat125046]; linarith)
  · exact Or.inl (by simp [pat125046]; linarith)
  · exact Or.inl (by simp [pat125046]; linarith)
  · exact Or.inr ⟨by simp [pat125046, n3b], Or.inr ⟨by simp [pat125046, n3d], by simp [pat125046]; linarith⟩⟩
  · exact Or.inr ⟨by simp [pat125046, n4b], Or.inl (by simp [pat125046]; linarith)⟩
  · rcases n5 with h | ⟨h0, h1⟩
    · exact Or.inl (by simp [pat125046]; linarith)
    · exact Or.inr ⟨by simp [pat125046, h0], Or.inl (by simp [pat125046]; linarith)⟩
  · exact Or.inl (by simp [pat125046]; linarith)
  · exact Or.inl (by simp [pat125046]; linarith)
  · exact Or.inl (by simp [pat125046]; linarith)

/-! ## Six-cycle (LexAny) closer on `rim6` with a pairs list -/

theorem prsC_ok : pairsRU 6 [(1, 2), (0, 5), (5, 4), (2, 3)] = true := by decide
theorem prsT_ok : pairsRU 6 [(1, 2), (2, 3), (3, 4), (0, 5)] = true := by decide

theorem lexany_six_101e (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³)
    (f0 : LexPos3 (-⟪F.N 0, b⟫) (-⟪F.N 0, d1⟫) (-⟪F.N 0, d2⟫))
    (f1 : LexPos3 (-⟪F.N 1, b⟫) (-⟪F.N 1, d1⟫) (-⟪F.N 1, d2⟫))
    (f2 : LexPos3 (-⟪F.N 2, b⟫) (-⟪F.N 2, d1⟫) (-⟪F.N 2, d2⟫))
    (f3 : LexPos3 (-⟪F.N 3, b⟫) (-⟪F.N 3, d1⟫) (-⟪F.N 3, d2⟫))
    (f4 : LexPos3 (-⟪F.N 4, b⟫) (-⟪F.N 4, d1⟫) (-⟪F.N 4, d2⟫))
    (f5 : LexPos3 ⟪F.N 5, b⟫ ⟪F.N 5, d1⟫ ⟪F.N 5, d2⟫)
    (f6 : LexPos3 ⟪F.N 6, b⟫ ⟪F.N 6, d1⟫ ⟪F.N 6, d2⟫)
    (f7 : LexPos3 ⟪F.N 7, b⟫ ⟪F.N 7, d1⟫ ⟪F.N 7, d2⟫)
    (f8 : LexPos3 ⟪F.N 8, b⟫ ⟪F.N 8, d1⟫ ⟪F.N 8, d2⟫)
    (prs : List (ℕ × ℕ)) (hok : pairsRU 6 prs = true)
    (h : ∀ p ∈ prs, LL x b d1 d2 (rim6 (p.1 : ℕ)) (rim6 (p.2 : ℕ))) : Gen.LexAny F := by
  refine gen_closer F rim6 (by norm_num) rim6_inj {5, 6, 7, 8} {0, 1, 2, 3, 4} rim6_cyc b d1 d2 ?_ ?_ prs h hok
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact f5
    · exact f6
    · exact f7
    · exact f8
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact f0
    · exact f1
    · exact f2
    · exact f3
    · exact f4

/-! ## Wall facts at `M` and `N` -/

/-- the three facings at `M` that do not need `a < 1` -/
theorem facings_101e (h : A54.N2Hyp x F s t) (ht1 : t < 1) :
    ⟪F.N 2, x 4 - x 0⟫ < 0 ∧ 0 < ⟪F.N 6, x 4 - x 0⟫ ∧ 0 < ⟪F.N 8, x 4 - x 0⟫ := by
  have hCR := h.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  · have e := congrArg (fun w => ⟪F.N 6, w⟫) hx3
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 6 3 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at e
    have hn := F.neg 6 0 (by decide)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hs.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 ht1) (neg_pos.2 hn)]
  · rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]

theorem n0n1_101e (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, x 4 - x 0⟫ < 0 ∧ ⟪F.N 1, x 4 - x 0⟫ < 0 := by
  refine ⟨?_, ?_⟩
  · rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)]
  · rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 4 (by decide)]

theorem n7M_101e (c : W3 x F s t) : 0 < ⟪F.N 7, x 4 - x 0⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have ha := c.ha
  have hA : ⟪F.N 7, x 0 - x 1⟫ < 0 := A581.n7_tilt F (B17Bridge.w_pos c.c.N.1)
  have hB : 0 < ⟪F.N 7, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.zero 7 2 (by decide)]; linarith [F.neg 7 1 (by decide)]
  have hC : 0 < ⟪F.N 7, x 6 - x 1⟫ := by
    rw [F.inner_sub, F.zero 7 6 (by decide)]; linarith [F.neg 7 1 (by decide)]
  have eM : ⟪F.N 7, x 4 - x 0⟫ = -(1 - oblX0 x 4) * ⟪F.N 7, x 0 - x 1⟫ + oblX2 x 4 * ⟪F.N 7, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪F.N 7, x 6 - x 1⟫ := by
    rw [a82_repM F]; simp only [inner_add_right, real_inner_smul_right]
  rw [eM]
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (neg_nonneg.2 hA.le), mul_pos hb hB, mul_pos hc hC]

/-- facet 5 at `M` and `N` -/
theorem n5_or_101e (F : S0xFac 9 s0x_S24 x) (ha : oblX0 x 4 ≤ 1) (hd : oblX0 x 4 = 1 → oblX0 x 5 < 1) :
    0 < ⟪F.N 5, x 4 - x 0⟫ ∨ (⟪F.N 5, x 4 - x 0⟫ = 0 ∧ 0 < ⟪F.N 5, x 5 - x 0⟫) := by
  have hA : ⟪F.N 5, x 0 - x 1⟫ < 0 := by
    rw [F.inner_sub, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have hB : ⟪F.N 5, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide)]; ring
  have hC : ⟪F.N 5, x 6 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 6 (by decide), F.zero 5 1 (by decide)]; ring
  have eM : ⟪F.N 5, x 4 - x 0⟫ = -(1 - oblX0 x 4) * ⟪F.N 5, x 0 - x 1⟫ := by
    rw [a82_repM F]; simp only [inner_add_right, real_inner_smul_right, hB, hC]; ring
  have eN : ⟪F.N 5, x 5 - x 0⟫ = (oblX0 x 5 - 1) * ⟪F.N 5, x 0 - x 1⟫ := by
    rw [a82_repN F]; simp only [inner_add_right, real_inner_smul_right, hB, hC]; ring
  rcases ha.lt_or_eq with h | h
  · left; rw [eM]; nlinarith
  · right
    refine ⟨by rw [eM, h]; ring, ?_⟩
    rw [eN]; nlinarith [hd h]

/-- `n5(-A) > 0`, `n3(-A) < 0`... in the forms used -/
theorem n5mA_101e (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 5, -(x 0 - x 1)⟫ := by
  rw [inner_neg_right]
  have : ⟪F.N 5, x 0 - x 1⟫ < 0 := by
    rw [F.inner_sub, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  linarith

/-- `D_N = b (d - 1) + (1 - a) e < 0` when `V < 0` (A89 2b: `n3(A) D_N = V (c e - b f)`) -/
theorem DN_neg_101e (c : W3 x F s t) (hV : V3 x F < 0) :
    oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5 < 0 := by
  have hα : 0 < ⟪F.N 3, x 0 - x 1⟫ := A80.n3_tiltA F
  have hM3 : ⟪F.N 3, x 4 - x 0⟫ = 0 := A80.nM3 F
  have hN3 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]; ring
  have eM : ⟪F.N 3, x 4 - x 0⟫ = (oblX0 x 4 - 1) * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 4 * ⟪F.N 3, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪F.N 3, x 6 - x 1⟫ := by
    rw [A83.hrep4 F]; simp only [inner_add_right, real_inner_smul_right]
  have eN : ⟪F.N 3, x 5 - x 0⟫ = (oblX0 x 5 - 1) * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 5 * ⟪F.N 3, x 2 - x 1⟫ +
      oblX6 x 5 * ⟪F.N 3, x 6 - x 1⟫ := by
    rw [a82_repN F]; simp only [inner_add_right, real_inner_smul_right]
  rw [hM3] at eM; rw [hN3] at eN
  have key : ⟪F.N 3, x 0 - x 1⟫ * (oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5) =
      ⟪F.N 3, x 6 - x 1⟫ * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) := by
    linear_combination (-(oblX2 x 5)) * eM.symm + (oblX2 x 4) * eN.symm
  have hce := ce_bf_pos_101b (ctx2b_of_w3_101b c)
  have hV' : ⟪F.N 3, x 6 - x 1⟫ < 0 := hV
  have : ⟪F.N 3, x 0 - x 1⟫ * (oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5) < 0 := by
    rw [key]; exact mul_neg_of_neg_of_pos hV' (sub_pos.2 hce)
  by_contra h; push Not at h
  nlinarith [mul_nonneg hα.le h]

/-- `d + e > 1` (`F5 (p + m) = d + e - 1`, A82) -/
theorem de_gt_101e (h : A54.N2Hyp x F s t) : 1 < oblX0 x 5 + oblX2 x 5 := by
  have W := A54.wd_of A54.psiPos h
  have T := Minimality.T24.M4.type24OfFac F
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hp0 : 0 < A54.pp x := T.X0_pos (v := 3) (by decide)
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have hw : A54.pp x + WallEdges.mm x = omega5 x * WallEdges.hh x := W.H.hwall
  have hFw : WallEdges.F5 x * (A54.pp x + WallEdges.mm x) = oblX0 x 5 + oblX2 x 5 - 1 := by
    have hh0 : WallEdges.hh x ≠ 0 := W.H.hhp.ne'
    have hf6 : oblX6 x 5 ≠ 0 := (T.X6_pos (v := 5) (by decide)).ne'
    rw [hw]; unfold WallEdges.F5 omega5; field_simp
  nlinarith [mul_pos hF5 (add_pos hp0 hm)]

/-- `a = 1 -> d < 1` from `D_N < 0` -/
theorem d_lt_101e (c : W3 x F s t) (hV : V3 x F < 0) : oblX0 x 4 = 1 → oblX0 x 5 < 1 := by
  intro h1
  have hDN := DN_neg_101e c hV
  have T := Minimality.T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  rw [h1] at hDN
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hb.le (sub_nonneg.2 hc)]

/-! ## determinant keys over base `16` -/

noncomputable abbrev Dl101e (x : Fin 7 → ℝ³) : ℝ := det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)

theorem detK_101e {α β γ aT bT cT : ℝ} {L T : ℝ³}
    (hL : L = α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1))
    (hT : T = aT • (x 0 - x 1) + bT • (x 2 - x 1) + cT • (x 6 - x 1)) :
    det3 L (x 1 - x 6) T = Dl101e x * (α * bT - β * aT) := by
  have E61 : x 1 - x 6 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  rw [det3_cc hL E61 hT]; unfold Dl101e; ring

theorem detM_101e (F : S0xFac 9 s0x_S24 x) {α β γ : ℝ} {L : ℝ³}
    (hL : L = α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)) :
    det3 L (x 1 - x 6) (x 4 - x 0) = Dl101e x * (α * oblX2 x 4 - β * (-(1 - oblX0 x 4))) :=
  detK_101e hL (a82_repM F)

theorem detN_101e (F : S0xFac 9 s0x_S24 x) {α β γ : ℝ} {L : ℝ³}
    (hL : L = α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)) :
    det3 L (x 1 - x 6) (x 5 - x 0) = Dl101e x * (α * oblX2 x 5 - β * (oblX0 x 5 - 1)) :=
  detK_101e hL (a82_repN F)

theorem lpr_pos (D X w : ℝ) (hΔ : 0 < D * D) (hX : X = D * w) (hw : 0 < w) : 0 < -(-D * X) := by
  rw [hX]; nlinarith [mul_pos hΔ hw]
theorem lpr_zero (D X w : ℝ) (hX : X = D * w) (hw : w = 0) : -(-D * X) = 0 := by
  rw [hX, hw]; ring
theorem lpr4_pos (D X w : ℝ) (hΔ : 0 < D * D) (hX : X = D * w) (hw : w < 0) : 0 < -D * X := by
  rw [hX]; nlinarith [mul_pos hΔ (neg_pos.2 hw)]

/-! ## the core: `125046/16/4` -/

theorem core125046_101e (c : W3 x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p)
    (hV : V3 x F < 0)
    (z6 : LexPos3 ⟪x 6 - x 4, x 4 - x 0⟫ ⟪x 6 - x 4, x 5 - x 0⟫ ⟪x 6 - x 4, x 0 - x 1⟫) :
    Gen.SplitAny F := by
  have T := Minimality.T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hd0 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hDN := DN_neg_101e c hV
  have hde := de_gt_101e c.c.N
  have hab := a82_ab c.c.N
  have ha := c.ha
  have hd1 := d_lt_101e c hV
  obtain ⟨h25, h56, h54, h53⟩ := M_gaps c hp
  have h21 := z21_nonneg_101b c
  have h50 := z50_pos_101b (ctx2b_of_w3_101b c)
  simp only [zM] at h25 h56 h54 h53
  obtain ⟨n2M, n6M, n8M⟩ := facings_101e c.c.N c.ht
  obtain ⟨n0M, n1M⟩ := n0n1_101e F
  have n7M := n7M_101e c
  have n5 := n5_or_101e F ha hd1
  have hN3 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]; ring
  have n4N : ⟪F.N 4, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  have hfac := fac125046_101e F (x 4 - x 0) (x 5 - x 0) (x 0 - x 1) n0M n1M n2M (A80.nM3 F) hN3
    (A80.n3_tiltA F) (A80.nM4 F) n4N n5 n6M n7M n8M
  have hΔ : 0 < Dl101e x * Dl101e x := mul_self_pos.2 (det3_e026_ne F)
  -- edge representations
  have repB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hx5 : x 5 - x 2 = oblX0 x 5 • (x 0 - x 1) + (oblX2 x 5 - 1) • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, T.rep 5]; module
  have h05 : x 0 - x 5 = (1 - oblX0 x 5) • (x 0 - x 1) + (-oblX2 x 5) • (x 2 - x 1) +
      (-oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, a82_repN F]; module
  have repM := a82_repM F
  have h64 : x 6 - x 4 = (-(oblX0 x 4)) • (x 0 - x 1) + (-(oblX2 x 4)) • (x 2 - x 1) +
      (1 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 0) - (x 0 - x 1) by abel, repM]; module
  have repM' : x 4 - x 0 = (-(1 - oblX0 x 4)) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1) := repM
  -- depth rows (level 1)
  have z1 : LexPos3 ⟪x 4 - x 1, x 4 - x 0⟫ ⟪x 4 - x 1, x 5 - x 0⟫ ⟪x 4 - x 1, x 0 - x 1⟫ :=
    Or.inl (by simp only [inner_sub_left] at h21 ⊢; linarith)
  have z2 : LexPos3 ⟪x 4 - x 2, x 4 - x 0⟫ ⟪x 4 - x 2, x 5 - x 0⟫ ⟪x 4 - x 2, x 0 - x 1⟫ :=
    Or.inl (by simp only [inner_sub_left]; linarith)
  have z5 : LexPos3 ⟪x 4 - x 5, x 4 - x 0⟫ ⟪x 4 - x 5, x 5 - x 0⟫ ⟪x 4 - x 5, x 0 - x 1⟫ :=
    Or.inl (by simp only [inner_sub_left]; linarith)
  have z0 : LexPos3 ⟪x 4 - x 0, x 4 - x 0⟫ ⟪x 4 - x 0, x 5 - x 0⟫ ⟪x 4 - x 0, x 0 - x 1⟫ :=
    Or.inl (by simp only [inner_sub_left] at h50 ⊢; linarith)
  -- determinant rows
  have w1 : 0 < oblX0 x 5 * oblX2 x 4 - (oblX2 x 5 - 1) * (-(1 - oblX0 x 4)) := by
    by_cases he : 1 ≤ oblX2 x 5
    · nlinarith [mul_nonneg (sub_nonneg.2 he) (sub_nonneg.2 ha), mul_pos hd0 hb]
    · push Not at he
      nlinarith [mul_nonneg (sub_nonneg.2 (show 1 - oblX0 x 4 ≤ oblX2 x 4 by linarith)) (sub_nonneg.2 he.le),
        mul_pos hb (show 0 < oblX0 x 5 + oblX2 x 5 - 1 by linarith)]
  have g0 : LexPos3 (-(-Dl101e x * det3 (x 2 - x 1) (x 1 - x 6) (x 4 - x 0)))
      (-(-Dl101e x * det3 (x 2 - x 1) (x 1 - x 6) (x 5 - x 0)))
      (-(-Dl101e x * det3 (x 2 - x 1) (x 1 - x 6) (x 0 - x 1))) := by
    rcases ha.lt_or_eq with h | h
    · exact Or.inl (lpr_pos _ _ _ hΔ (detM_101e F repB) (by linarith))
    · refine Or.inr ⟨lpr_zero _ _ _ (detM_101e F repB) (by rw [h]; ring), Or.inl ?_⟩
      exact lpr_pos _ _ _ hΔ (detN_101e F repB) (by have := hd1 h; linarith)
  have g1 : LexPos3 (-(-Dl101e x * det3 (x 5 - x 2) (x 1 - x 6) (x 4 - x 0)))
      (-(-Dl101e x * det3 (x 5 - x 2) (x 1 - x 6) (x 5 - x 0)))
      (-(-Dl101e x * det3 (x 5 - x 2) (x 1 - x 6) (x 0 - x 1))) :=
    Or.inl (lpr_pos _ _ _ hΔ (detM_101e F hx5) (by linarith))
  have g2 : LexPos3 (-(-Dl101e x * det3 (x 0 - x 5) (x 1 - x 6) (x 4 - x 0)))
      (-(-Dl101e x * det3 (x 0 - x 5) (x 1 - x 6) (x 5 - x 0)))
      (-(-Dl101e x * det3 (x 0 - x 5) (x 1 - x 6) (x 0 - x 1))) :=
    Or.inl (lpr_pos _ _ _ hΔ (detM_101e F h05) (by nlinarith))
  have g3 : LexPos3 (-(-Dl101e x * det3 (x 4 - x 0) (x 1 - x 6) (x 4 - x 0)))
      (-(-Dl101e x * det3 (x 4 - x 0) (x 1 - x 6) (x 5 - x 0)))
      (-(-Dl101e x * det3 (x 4 - x 0) (x 1 - x 6) (x 0 - x 1))) :=
    Or.inr ⟨lpr_zero _ _ _ (detM_101e F repM') (by ring),
      Or.inl (lpr_pos _ _ _ hΔ (detN_101e F repM') (by nlinarith))⟩
  have g4 : LexPos3 (-Dl101e x * det3 (x 6 - x 4) (x 1 - x 6) (x 4 - x 0))
      (-Dl101e x * det3 (x 6 - x 4) (x 1 - x 6) (x 5 - x 0))
      (-Dl101e x * det3 (x 6 - x 4) (x 1 - x 6) (x 0 - x 1)) :=
    Or.inl (lpr4_pos _ _ _ hΔ (detM_101e F h64) (by nlinarith))
  exact split125046_101e F (x 4 - x 0) (x 5 - x 0) (x 0 - x 1) (-Dl101e x) hfac z1 z2 z5 z0 z6 g0 g1 g2 g3 g4

/-! ## the four lemmas -/

theorem split_Vneg_lt (c : W3 x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p)
    (hV : V3 x F < 0) (hz : zM x 4 < zM x 6) : Gen.SplitAny F :=
  core125046_101e c hp hV (Or.inl (by simp only [zM] at hz; simp only [inner_sub_left]; linarith))

/-- tied case, `(x4 - x6) . N < 0`: the same split, the tie broken at the second lex level -/
theorem split_Vneg_tie_neg (c : W3 x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p)
    (hV : V3 x F < 0) (hz : zM x 4 = zM x 6) (hN : ⟪x 4 - x 6, x 5 - x 0⟫ < 0) : Gen.SplitAny F :=
  core125046_101e c hp hV (Or.inr ⟨by simp only [zM] at hz; simp only [inner_sub_left]; linarith,
    Or.inl (by simp only [inner_sub_left] at hN ⊢; linarith)⟩)

theorem n5A_neg_101e (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, x 0 - x 1⟫ < 0 := by
  rw [F.inner_sub, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]

theorem n5M_eq_101e (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 4 - x 0⟫ = -(1 - oblX0 x 4) * ⟪F.N 5, x 0 - x 1⟫ := by
  have hB : ⟪F.N 5, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide)]; ring
  have hC : ⟪F.N 5, x 6 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 6 (by decide), F.zero 5 1 (by decide)]; ring
  rw [a82_repM F]; simp only [inner_add_right, real_inner_smul_right, hB, hC]; ring

/-- six-cycle closer with the strict facets at `M` supplied from the wall facts; only facets 3, 4, 5 and the
depth pairs are left to the caller. -/
theorem six_view_101e (c : W3 x F s t) (d1 d2 : ℝ³)
    (f3 : LexPos3 (-⟪F.N 3, x 4 - x 0⟫) (-⟪F.N 3, d1⟫) (-⟪F.N 3, d2⟫))
    (f4 : LexPos3 (-⟪F.N 4, x 4 - x 0⟫) (-⟪F.N 4, d1⟫) (-⟪F.N 4, d2⟫))
    (f5 : LexPos3 ⟪F.N 5, x 4 - x 0⟫ ⟪F.N 5, d1⟫ ⟪F.N 5, d2⟫)
    (prs : List (ℕ × ℕ)) (hok : pairsRU 6 prs = true)
    (h : ∀ p ∈ prs, LL x (x 4 - x 0) d1 d2 (rim6 (p.1 : ℕ)) (rim6 (p.2 : ℕ))) : Gen.LexAny F := by
  obtain ⟨n2M, n6M, n8M⟩ := facings_101e c.c.N c.ht
  obtain ⟨n0M, n1M⟩ := n0n1_101e F
  have n7M := n7M_101e c
  exact lexany_six_101e F (x 4 - x 0) d1 d2 (lp_neg n0M) (lp_neg n1M) (lp_neg n2M) f3 f4 f5 (Or.inl n6M)
    (Or.inl n7M) (Or.inl n8M) prs hok h

theorem f3_MA_101e (F : S0xFac 9 s0x_S24 x) :
    LexPos3 (-⟪F.N 3, x 4 - x 0⟫) (-⟪F.N 3, -(x 0 - x 1)⟫) (-⟪F.N 3, (0 : ℝ³)⟫) :=
  Or.inr ⟨neg_eq_zero.2 (A80.nM3 F), Or.inl (by rw [inner_neg_right, neg_neg]; exact A80.n3_tiltA F)⟩

theorem f4_MA_101e (F : S0xFac 9 s0x_S24 x) :
    LexPos3 (-⟪F.N 4, x 4 - x 0⟫) (-⟪F.N 4, -(x 0 - x 1)⟫) (-⟪F.N 4, (0 : ℝ³)⟫) :=
  Or.inr ⟨neg_eq_zero.2 (A80.nM4 F), Or.inl (by rw [inner_neg_right, neg_neg]; exact n4_tiltA F)⟩

theorem f5_MA_101e (F : S0xFac 9 s0x_S24 x) (ha : oblX0 x 4 ≤ 1) :
    LexPos3 ⟪F.N 5, x 4 - x 0⟫ ⟪F.N 5, -(x 0 - x 1)⟫ ⟪F.N 5, (0 : ℝ³)⟫ := by
  have hA := n5A_neg_101e F
  have e := n5M_eq_101e F
  rcases ha.lt_or_eq with h | h
  · exact Or.inl (by rw [e]; nlinarith)
  · exact Or.inr ⟨by rw [e, h]; ring, Or.inl (n5mA_101e F)⟩

/-- depth facts at `M` shared by the six-cycle cases -/
theorem depth16_101e (c : W3 x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p) :
    ⟪x 2, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫ ∧ ⟪x 1, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ ∧
      ⟪x 5, x 4 - x 0⟫ < ⟪x 3, x 4 - x 0⟫ ∧ ⟪x 5, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫ := by
  obtain ⟨h25, h56, h54, h53⟩ := M_gaps c hp
  have h21 := z21_nonneg_101b c
  simp only [zM] at h25 h56 h54 h53
  simp only [inner_sub_left] at h21
  exact ⟨h25, by linarith, h53, h54⟩

/-- `z4 < z6`-free six-cycle: `z6 < z4` at `M` -/
theorem split_Vneg_gt (c : W3 x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p)
    (_hV : V3 x F < 0) (hz : zM x 6 < zM x 4) : Gen.SplitAny F := by
  have hL : ¬ Gen.LexAny F := c.c.N.1.2.1.1.2.2.2.1
  exfalso
  obtain ⟨h25, h16, h53, -⟩ := depth16_101e c hp
  simp only [zM] at hz
  refine hL (six_view_101e c (-(x 0 - x 1)) 0 (f3_MA_101e F) (f4_MA_101e F) (f5_MA_101e F c.ha)
    [(1, 2), (0, 5), (5, 4), (2, 3)] prsC_ok ?_)
  intro p hp'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl
  · exact ll_of_lt h25
  · exact ll_of_lt h16
  · exact ll_of_lt hz
  · exact ll_of_lt h53

/-- `<x3 - x6, M> <= 0` (the edge product of A89 1a: `M . (x3 - C) = F4 (Q - eta B0) <= 0`) -/
theorem z3le6_101e (c : Ctx2b101b x F s t) : ⟪x 3 - x 6, x 4 - x 0⟫ ≤ 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hD := DD_pos F
  have hdl := dlt_zero_2_101b c
  have b := reg2_of_101b c
  have a := scA_of_2_101b c
  have hth0 := A54.th_pos W
  have hth1 := A54.th_lt W
  have hc : chi x = th x * DD x := by unfold th; field_simp
  obtain ⟨-, -, -, -, h5, h6⟩ := c.N.2.2.2.2.2.2.2.2
  have hx36 : x 3 - x 6 = WallEdges.Wv x + (lam x - 1) • (x 6 - x 2) := by unfold WallEdges.Wv; module
  have iWE : ⟪WallEdges.Wv x, x 6 - x 2⟫ = 0 := WallEdges.hWE F
  have iEW : ⟪x 6 - x 2, WallEdges.Wv x⟫ = 0 := WallEdges.hWE' F
  have iIW : ⟪x 0 - x 2, WallEdges.Wv x⟫ = 0 := by rw [WallEdges.haW x, hdl]; simp
  have iWI : ⟪WallEdges.Wv x, x 0 - x 2⟫ = 0 := by rw [real_inner_comm]; exact iIW
  have iIE : ⟪x 0 - x 2, x 6 - x 2⟫ = th x * DD x := by rw [real_inner_comm, WallEdges.haE x, hc]
  have iEE : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
  have e4a : L4 x - 1 = -(F4 x * enV4 x) := by unfold enV4; field_simp; ring
  have e4b : K4 x + 1 - L4 x = F4 x * enRR x := by unfold enRR enV4 enKa; field_simp; ring
  have hv : 0 < enV4 x := b.hv
  have hκ0 : 0 ≤ enKa x := a.hκ0
  rcases h6 with h6 | ⟨h6, -⟩
  · rw [real_inner_comm]; exact h6
  · exfalso
    rw [vecM2 W] at h6
    simp only [inner_add_left, real_inner_smul_left, iEW, iIE, iEE, e4a, e4b] at h6
    have hR : enRR x = enV4 x + enKa x := rfl
    rw [hR] at h6
    have : 0 < F4 x * DD x * (enKa x + enV4 x * (1 - th x)) := by
      apply mul_pos (mul_pos hF4 hD); nlinarith
    nlinarith [this]

theorem split_Vneg_tie_z3 (c : W3 x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p)
    (_hV : V3 x F < 0) (hz : zM x 4 = zM x 6) (h3 : zM x 3 ≠ zM x 4) : Gen.SplitAny F := by
  have hL : ¬ Gen.LexAny F := c.c.N.1.2.1.1.2.2.2.1
  exfalso
  obtain ⟨h25, h16, h53, -⟩ := depth16_101e c hp
  have h36 := z3le6_101e (ctx2b_of_w3_101b c)
  simp only [inner_sub_left] at h36
  simp only [zM] at hz h3
  have h34 : ⟪x 3, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫ := lt_of_le_of_ne (by linarith) h3
  refine hL (six_view_101e c (-(x 0 - x 1)) 0 (f3_MA_101e F) (f4_MA_101e F) (f5_MA_101e F c.ha)
    [(1, 2), (2, 3), (3, 4), (0, 5)] prsT_ok ?_)
  intro p hp'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl
  · exact ll_of_lt h25
  · exact ll_of_lt h53
  · exact ll_of_lt h34
  · exact ll_of_lt h16

theorem split_Vneg_tie_ne (c : W3 x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p)
    (hV : V3 x F < 0) (hz : zM x 4 = zM x 6) (hN : ⟪x 4 - x 6, x 5 - x 0⟫ ≠ 0) : Gen.SplitAny F := by
  rcases hN.lt_or_gt with hN | hN
  · exact split_Vneg_tie_neg c hp hV hz hN
  · have hL : ¬ Gen.LexAny F := c.c.N.1.2.1.1.2.2.2.1
    exfalso
    obtain ⟨h25, h16, h53, -⟩ := depth16_101e c hp
    have hd1 := d_lt_101e c hV
    have n5 := n5_or_101e F c.ha hd1
    have hN3 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
      rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]; ring
    have n4N : ⟪F.N 4, x 5 - x 0⟫ < 0 := by
      rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
    refine hL (six_view_101e c (x 5 - x 0) (-(x 0 - x 1))
      (Or.inr ⟨neg_eq_zero.2 (A80.nM3 F), Or.inr ⟨neg_eq_zero.2 hN3,
        by rw [inner_neg_right, neg_neg]; exact A80.n3_tiltA F⟩⟩)
      (Or.inr ⟨neg_eq_zero.2 (A80.nM4 F), Or.inl (neg_pos.2 n4N)⟩)
      (by rcases n5 with h | ⟨h0, h1⟩
          · exact Or.inl h
          · exact Or.inr ⟨h0, Or.inl h1⟩)
      [(1, 2), (0, 5), (5, 4), (2, 3)] prsC_ok ?_)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact ll_of_lt h25
    · exact ll_of_lt h16
    · simp only [zM] at hz
      have h : LexPos3 (⟪x 4, x 4 - x 0⟫ - ⟪x 6, x 4 - x 0⟫) (⟪x 4, x 5 - x 0⟫ - ⟪x 6, x 5 - x 0⟫)
          (⟪x 4, -(x 0 - x 1)⟫ - ⟪x 6, -(x 0 - x 1)⟫) :=
        Or.inr ⟨by linarith, Or.inl (by simp only [inner_sub_left] at hN; linarith)⟩
      exact h
    · exact ll_of_lt h53


/-! ## a101l GAP 3: `V = U`, `p = 1`, `e <= q` -/

theorem vu_basic_101l (c : WCtx x F s t) (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1) :
    oblX0 x 4 = 1 ∧ oblX0 x 5 = 1 ∧ oblX6 x 5 < oblX6 x 3 := by
  have W := A54.wd_of A54.psiPos c.N
  have hhp := W.H.hhp
  have hF5 := WallEdges.F5_pos F hhp
  have hF5' : WallEdges.F5 x ≠ 0 := hF5.ne'
  have hL5 := WallEdges.L5_pos F hhp W.H.hwall
  have hp' : A54.pp x = 1 := hp
  have ha := vu_a_101d c hVU
  have h4 : oblX0 x 4 = 1 := by
    have : 1 - oblX0 x 4 = 0 := by rw [ha, hp']; ring
    linarith
  have hu1 : A57.enU x = 1 := (vu_uv1 c hVU).1
  have hu : WallEdges.F5 x * A57.enU x = 1 - WallEdges.L5 x := by unfold A57.enU; field_simp
  have hd : oblX0 x 5 = WallEdges.L5 x + A54.pp x * WallEdges.F5 x := by
    unfold WallEdges.L5 A54.pp; ring
  rw [hu1] at hu
  have hd5 : oblX0 x 5 = 1 := by rw [hd, hp']; linarith
  refine ⟨h4, hd5, ?_⟩
  have hf5 : oblX6 x 5 = WallEdges.F5 x * WallEdges.hh x := by
    unfold WallEdges.F5; field_simp
  have a := scA_of_c c
  have hl : 0 < WallEdges.lam x := by
    have := a.hm; have := a.hmL; show 0 < (sdOf x).lam; linarith
  have hr : oblX6 x 3 = WallEdges.hh x + WallEdges.lam x := by unfold WallEdges.hh; ring
  have hF1 : WallEdges.F5 x < 1 := by linarith
  rw [hf5, hr]
  nlinarith [mul_pos hhp (sub_pos.2 hF1)]

theorem n6C_rel_101l (F : S0xFac 9 s0x_S24 x) (hp1 : oblX0 x 3 = 1) (hd5 : oblX0 x 5 = 1) :
    (oblX6 x 3 - oblX6 x 5) * ⟪F.N 6, x 6 - x 1⟫ = (oblX2 x 5 - oblX2 x 3) * ⟪F.N 6, x 2 - x 1⟫ := by
  have e3 := congrArg (fun v => ⟪F.N 6, v⟫) (coord_eq F 3)
  have e5 := congrArg (fun v => ⟪F.N 6, v⟫) (coord_eq F 5)
  simp only [inner_add_right, real_inner_smul_right] at e3 e5
  rw [F.inner_sub 6 3 1, F.zero 6 3 (by decide)] at e3
  rw [F.inner_sub 6 5 1, F.zero 6 5 (by decide)] at e5
  rw [hp1] at e3
  rw [hd5] at e5
  linear_combination e5 - e3

theorem n6B_pos_101l (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 6, x 2 - x 1⟫ := by
  rw [F.inner_sub 6 2 1, F.zero 6 2 (by decide)]; linarith [F.neg 6 1 (by decide)]

theorem J8sym_neg_101l (F : S0xFac 9 s0x_S24 x) (hn : ⟪F.N 6, x 6 - x 1⟫ < 0) :
    A59.J8 (Sym.sym24 F) < 0 := by
  have hneg := F.neg 6 1 (by decide)
  unfold A59.J8
  simp only [Sym.sym24_N, Sym.sym24_f]
  have e1 : (x ∘ Sym.pi24) 2 - (x ∘ Sym.pi24) 1 = x 6 - x 1 := by simp [Sym.pi24]
  have e2 : (x ∘ Sym.pi24) 1 = x 1 := by simp [Sym.pi24]
  have e3 : Sym.sig24 8 = 6 := by decide
  rw [e1, e2, e3]
  exact div_neg_of_neg_of_pos hn (neg_pos.2 hneg)

theorem z63_101l (F : S0xFac 9 s0x_S24 x) :
    ⟪x 6 - x 3, x 3 - x 2⟫ = WallEdges.lam x * (1 - WallEdges.lam x) * DD x - QQ x ∧
    ⟪x 6 - x 3, x 6 - x 2⟫ = (1 - WallEdges.lam x) * DD x := by
  have hWE := WallEdges.hWE F
  have hEW : ⟪x 6 - x 2, WallEdges.Wv x⟫ = 0 := WallEdges.hWE' F
  have hWW : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = QQ x := rfl
  have hEE : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
  have e : x 6 - x 3 = (1 - WallEdges.lam x) • (x 6 - x 2) - WallEdges.Wv x := by
    unfold WallEdges.Wv; module
  refine ⟨?_, ?_⟩
  · rw [e, A90.hT5]
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hWE, hEW,
      hWW, hEE]
    ring
  · rw [e]
    simp only [inner_sub_left, real_inner_smul_left, hWE, hEW, hEE]
    ring

theorem lex_mul_101l {k a0 a1 a2 b0 b1 b2 : ℝ} (hk : 0 < k) (h : LexPos3 a0 a1 a2)
    (e0 : b0 = k * a0) (e1 : b1 = k * a1) (e2 : b2 = k * a2) : LexPos3 b0 b1 b2 := by
  subst e0 e1 e2
  rcases h with h | ⟨h0, h1 | ⟨h1, h2⟩⟩
  · exact Or.inl (mul_pos hk h)
  · exact Or.inr ⟨by rw [h0]; ring, Or.inl (mul_pos hk h1)⟩
  · exact Or.inr ⟨by rw [h0]; ring, Or.inr ⟨by rw [h1]; ring, mul_pos hk h2⟩⟩

def rim16_101l : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def pat16_101l : Fin 9 → Bool := fun t => decide (t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 8)
theorem rim16_inj_101l : Function.Injective rim16_101l := by decide
theorem rim16_ok_101l : S0xCycOK s0x_S24 rim16_101l pat16_101l := by unfold S0xCycOK; decide

theorem rows16a_101l : ∀ i j : ZMod 5, i ≠ 1 → i ≠ 3 → (j = i ∨ j = i + 1) → j ≠ 3 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 4 ∧ j = 4) ∨ (i = 4 ∧ j = 0) := by decide
theorem rows16b_101l : ∀ i j : ZMod 5, i ≠ 3 → i ≠ 1 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 4) ∨ (i = 4 ∧ j = 0) := by decide

theorem facs_101l (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1) (hp1 : oblX0 x 3 = 1)
    (ha4 : oblX0 x 4 = 1) (hA7 : ⟪F.N 7, x 0 - x 1⟫ < 0) :
    ∀ t : Fin 9, LexPos3 (if pat16_101l t then ⟪F.N t, x 3 - x 2⟫ else -⟪F.N t, x 3 - x 2⟫)
      (if pat16_101l t then ⟪F.N t, x 6 - x 2⟫ else -⟪F.N t, x 6 - x 2⟫)
      (if pat16_101l t then ⟪F.N t, x 0 - x 1⟫ else -⟪F.N t, x 0 - x 1⟫) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hr0 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have n1b : ⟪F.N 1, x 3 - x 2⟫ = (oblX2 x 3 - 1) * F.f 1 (x 2) := by
    have e := congrArg (fun v => ⟪F.N 1, v⟫) (coord_eq F 3)
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 1 3 1, F.inner_sub 1 0 1, F.inner_sub 1 2 1, F.inner_sub 1 6 1, F.zero 1 1 (by decide),
      F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
    rw [F.inner_sub 1 3 2]
    linear_combination e
  have n4b : 0 < ⟪F.N 4, x 3 - x 2⟫ := by
    have e3 := congrArg (fun v => ⟪F.N 4, v⟫) (coord_eq F 3)
    have e4 := congrArg (fun v => ⟪F.N 4, v⟫) (coord_eq F 4)
    simp only [inner_add_right, real_inner_smul_right] at e3 e4
    rw [F.inner_sub 4 3 1, F.inner_sub 4 0 1, F.inner_sub 4 2 1, F.inner_sub 4 6 1, F.zero 4 0 (by decide),
      F.zero 4 6 (by decide)] at e3
    rw [F.inner_sub 4 4 1, F.inner_sub 4 0 1, F.inner_sub 4 2 1, F.inner_sub 4 6 1, F.zero 4 4 (by decide),
      F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
    rw [F.inner_sub 4 3 2]
    rw [ha4] at e4
    rw [hp1] at e3
    have hk : 0 < -F.f 4 (x 1) := neg_pos.2 (F.neg 4 1 (by decide))
    have hu : F.f 4 (x 2) - F.f 4 (x 1) < 0 := by
      by_contra h; push Not at h
      nlinarith [mul_nonneg hb4.le h, mul_pos hc4 hk]
    nlinarith [mul_nonneg (sub_nonneg.2 hq) (neg_nonneg.2 hu.le), mul_pos hr0 hk]
  have hU : ∀ k ∈ ({1, 3, 4, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N k, x 3 - x 2⟫ ⟪F.N k, x 6 - x 2⟫ ⟪F.N k, x 0 - x 1⟫ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · have g := F.neg 1 2 (by decide)
      rcases hq.lt_or_eq with h | h
      · exact Or.inl (by rw [n1b]; nlinarith [mul_pos (sub_pos.2 h) (neg_pos.2 g)])
      · refine Or.inr ⟨by rw [n1b, h]; ring, Or.inl ?_⟩
        rw [F.inner_sub 1 6 2, F.zero 1 6 (by decide)]; linarith
    · exact Or.inl (by rw [F.inner_sub 3 3 2, F.zero 3 3 (by decide)]; linarith [F.neg 3 2 (by decide)])
    · exact Or.inl n4b
    · exact Or.inl (by rw [F.inner_sub 8 3 2, F.zero 8 3 (by decide)]; linarith [F.neg 8 2 (by decide)])
  have hD : ∀ k ∈ ({0, 2, 5, 6, 7} : Finset (Fin 9)),
      LexPos3 (-⟪F.N k, x 3 - x 2⟫) (-⟪F.N k, x 6 - x 2⟫) (-⟪F.N k, x 0 - x 1⟫) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [F.inner_sub 0 3 2, F.zero 0 2 (by decide)]; linarith [F.neg 0 3 (by decide)])
    · exact Or.inl (by rw [F.inner_sub 2 3 2, F.zero 2 2 (by decide)]; linarith [F.neg 2 3 (by decide)])
    · exact Or.inl (by rw [F.inner_sub 5 3 2, F.zero 5 2 (by decide)]; linarith [F.neg 5 3 (by decide)])
    · refine Or.inr ⟨by rw [F.inner_sub 6 3 2, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]; ring, Or.inl ?_⟩
      rw [F.inner_sub 6 6 2, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
    · refine Or.inr ⟨by rw [F.inner_sub 7 3 2, F.zero 7 3 (by decide), F.zero 7 2 (by decide)]; ring,
        Or.inr ⟨by rw [F.inner_sub 7 6 2, F.zero 7 6 (by decide), F.zero 7 2 (by decide)]; ring, ?_⟩⟩
      linarith
  intro t
  fin_cases t
  · simpa [pat16_101l] using hD 0 (by decide)
  · simpa [pat16_101l] using hU 1 (by decide)
  · simpa [pat16_101l] using hD 2 (by decide)
  · simpa [pat16_101l] using hU 3 (by decide)
  · simpa [pat16_101l] using hU 4 (by decide)
  · simpa [pat16_101l] using hD 5 (by decide)
  · simpa [pat16_101l] using hD 6 (by decide)
  · simpa [pat16_101l] using hD 7 (by decide)
  · simpa [pat16_101l] using hU 8 (by decide)

theorem coords_101l (F : S0xFac 9 s0x_S24 x) (hp1 : oblX0 x 3 = 1) (hd5 : oblX0 x 5 = 1)
    (he : oblX2 x 5 = oblX2 x 3) :
    x 3 - x 2 = (1 : ℝ) • (x 0 - x 1) + (oblX2 x 3 - 1) • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) ∧
    x 6 - x 2 = (0 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) ∧
    x 0 - x 1 = (1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) ∧
    x 1 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) ∧
    x 3 - x 6 = (1 : ℝ) • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + (oblX6 x 3 - 1) • (x 6 - x 1) ∧
    x 0 - x 5 = (0 : ℝ) • (x 0 - x 1) + (-oblX2 x 3) • (x 2 - x 1) + (-oblX6 x 5) • (x 6 - x 1) ∧
    x 6 - x 1 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) ∧
    x 5 - x 3 = (oblX6 x 5 - oblX6 x 3) • (x 6 - x 1) ∧
    x 5 - x 3 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (oblX6 x 5 - oblX6 x 3) • (x 6 - x 1) := by
  have c3 := coord_eq F 3
  have c5 := coord_eq F 5
  rw [hp1] at c3
  rw [hd5, he] at c5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, c3]; module
  · module
  · module
  · module
  · rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, c3]; module
  · rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, c5]; module
  · module
  · rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, c5, c3]; module
  · rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, c5, c3]; module

theorem guards_101l (c : WCtx x F s t)
    (hQ : (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam) < (sdOf x).Q) :
    ⟪x 0, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ ∧ ⟪x 1, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ ∧
      ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ ∧ ⟪x 1, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have k3 := sc10_k3_c c
  have k4 := (sc10_k4k12_c c).1
  obtain ⟨hCR, hq, hr, -, -, -, -, -, hE⟩ := c.N
  have hDD := DD_pos F
  have hDD0 : DD x ≠ 0 := hDD.ne'
  have hchsd : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  obtain ⟨zA, zB, zC⟩ := z_facts_c c (WallEdges.lam x)
  have hl : 0 < WallEdges.lam x := by have := a.hm; have := a.hmL; show 0 < (sdOf x).lam; linarith
  have hσ : 0 < 1 - th x := by have := a.hθ1; show 0 < 1 - (sdOf x).θ; linarith
  -- z3 - z0 > 0
  have h30 : 0 < ⟪x 3 - x 0, x 3 - x 2⟫ := by
    rw [A90.hT5, zA, hchsd]
    have hQ' : WallEdges.lam x * (th x - WallEdges.lam x) < QQ x / DD x := hQ
    rw [lt_div_iff₀ hDD] at hQ'
    nlinarith [hQ']
  -- z0 - z1 > 0 in the sense (Z) z > 0
  have hpos : 0 < QQ x / DD x + WallEdges.lam x * (WallEdges.mm x * th x - WallEdges.hh x * (1 - th x)) :=
    posQ_c a (R_gt_lam_c a b) k4
  have hZpos : 0 < pp x + WallEdges.mm x + WallEdges.hh x := by
    have := a.hp; have := a.hm; have := a.hh
    show 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h; linarith
  have hz : 0 < ⟪x 0 - x 1, WallEdges.Wv x + WallEdges.lam x • (x 6 - x 2)⟫ := by
    have : 0 < (pp x + WallEdges.mm x + WallEdges.hh x) *
        ⟪x 0 - x 1, WallEdges.Wv x + WallEdges.lam x • (x 6 - x 2)⟫ := by
      rw [zB, hchsd]
      have e : QQ x + WallEdges.lam x * (WallEdges.mm x * (th x * DD x) - WallEdges.hh x * (DD x - th x * DD x)) =
          DD x * (QQ x / DD x + WallEdges.lam x * (WallEdges.mm x * th x - WallEdges.hh x * (1 - th x))) := by
        field_simp
      rw [e]; exact mul_pos hDD hpos
    exact (mul_pos_iff_of_pos_left hZpos).1 this
  have hG0 : ⟪x 0, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by rw [inner_sub_left] at h30; linarith
  have hG1 : ⟪x 1, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
    have e : x 3 - x 1 = (x 3 - x 0) + (x 0 - x 1) := by abel
    have : 0 < ⟪x 3 - x 1, x 3 - x 2⟫ := by
      have h30' : 0 < ⟪x 3 - x 0, WallEdges.Wv x + WallEdges.lam x • (x 6 - x 2)⟫ := by rw [← A90.hT5]; exact h30
      rw [e, inner_add_left, A90.hT5]; linarith [h30', hz]
    rw [inner_sub_left] at this; linarith
  have h02 : ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ := by
    have : 0 < ⟪x 6 - x 0, x 3 - x 2⟫ := by
      rw [A90.hT5, zC, hchsd]
      have : 0 < DD x * (1 - th x) := mul_pos hDD hσ
      nlinarith [mul_pos hl this]
    rw [inner_sub_left] at this; linarith
  have hz' : ⟪x 1, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ := by
    have : 0 < ⟪x 0 - x 1, x 3 - x 2⟫ := by rw [A90.hT5]; exact hz
    rw [inner_sub_left] at this; linarith
  exact ⟨hG0, hG1, h02, hz'⟩


theorem caseBigJ_101l (c : WCtx x F s t) (hJ : A59.J8 (Sym.sym24 F) < 0)
    (hQ : (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam) < (sdOf x).Q) : False := by
  obtain ⟨hCR, hq, hr, -, -, -, -, -, hE⟩ := c.N
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hP5 : P5 x ≤ 0 := hE.2.2.2.2.1
  obtain ⟨hG0, hG1, h02, -⟩ := guards_101l c hQ
  have hS := A90.j8_mirror' F hCR hq hr h02 hP5 hJ (Or.inr ⟨hG0, hG1⟩)
  exact A48b.noSplit_of_dom (Sym.sym24 F) hCR' hS

/-- `J6 = 0`, `Q <= lam eta`: base `16`, corner `3`, omitted edge `35`. -/
theorem ep3a_101l (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1) (hp1 : oblX0 x 3 = 1)
    (ha4 : oblX0 x 4 = 1) (hd5 : oblX0 x 5 = 1) (he : oblX2 x 5 = oblX2 x 3)
    (hA7 : ⟪F.N 7, x 0 - x 1⟫ < 0)
    (z0 : ⟪x 0, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫) (z1 : ⟪x 1, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫)
    (z5 : ⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫) (z6 : ⟪x 3, x 3 - x 2⟫ ≤ ⟪x 6, x 3 - x 2⟫)
    (e6 : ⟪x 3, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫) : Gen.EdgePlaneAny x := by
  have hfac := facs_101l F hq hp1 ha4 hA7
  obtain ⟨cb, cd1, cd2, cE01, cE63, cE50, cC, c53s, c53c⟩ := coords_101l F hp1 hd5 he
  have T := Minimality.T24.M4.type24OfFac F
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hdd0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  generalize hD0 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = dd at hdd0
  have key : ∀ (E W : ℝ³) (a1 b1 c1 a3 b3 c3 : ℝ),
      E = a1 • (x 0 - x 1) + b1 • (x 2 - x 1) + c1 • (x 6 - x 1) →
      W = a3 • (x 0 - x 1) + b3 • (x 2 - x 1) + c3 • (x 6 - x 1) →
      det3 E (x 6 - x 1) W = (b1 * a3 - a1 * b3) * dd := by
    intro E W a1 b1 c1 a3 b3 c3 hE hW
    rw [det3_cc hE cC hW, hD0]; ring
  have L01 : LexPos3 (1 - oblX2 x 3) 1 0 := by
    rcases hq.lt_or_eq with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, Or.inl one_pos⟩
  have det01 : LexPos3 (dd * -1 * det3 (x 1 - x 0) (x 6 - x 1) (x 3 - x 2))
      (dd * -1 * det3 (x 1 - x 0) (x 6 - x 1) (x 6 - x 2))
      (dd * -1 * det3 (x 1 - x 0) (x 6 - x 1) (x 0 - x 1)) := by
    rw [key _ _ _ _ _ _ _ _ cE01 cb, key _ _ _ _ _ _ _ _ cE01 cd1, key _ _ _ _ _ _ _ _ cE01 cd2]
    exact lex_mul_101l hdd0 L01 (by ring) (by ring) (by ring)
  have det63 : LexPos3 (dd * 1 * det3 (x 3 - x 6) (x 6 - x 1) (x 3 - x 2))
      (dd * 1 * det3 (x 3 - x 6) (x 6 - x 1) (x 6 - x 2))
      (dd * 1 * det3 (x 3 - x 6) (x 6 - x 1) (x 0 - x 1)) := by
    rw [key _ _ _ _ _ _ _ _ cE63 cb, key _ _ _ _ _ _ _ _ cE63 cd1, key _ _ _ _ _ _ _ _ cE63 cd2]
    exact lex_mul_101l hdd0 (show LexPos3 1 1 (oblX2 x 3) from Or.inl one_pos) (by ring) (by ring) (by ring)
  have det50 : LexPos3 (dd * -1 * det3 (x 0 - x 5) (x 6 - x 1) (x 3 - x 2))
      (dd * -1 * det3 (x 0 - x 5) (x 6 - x 1) (x 6 - x 2))
      (dd * -1 * det3 (x 0 - x 5) (x 6 - x 1) (x 0 - x 1)) := by
    rw [key _ _ _ _ _ _ _ _ cE50 cb, key _ _ _ _ _ _ _ _ cE50 cd1, key _ _ _ _ _ _ _ _ cE50 cd2]
    exact lex_mul_101l hdd0 (show LexPos3 (oblX2 x 3) 0 (oblX2 x 3) from Or.inl hq0) (by ring) (by ring)
      (by ring)
  have dep0 : LexPos3 (-1 * ⟪x 0 - x 3, x 3 - x 2⟫) (-1 * ⟪x 0 - x 3, x 6 - x 2⟫)
      (-1 * ⟪x 0 - x 3, x 0 - x 1⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep1 : LexPos3 (-1 * ⟪x 1 - x 3, x 3 - x 2⟫) (-1 * ⟪x 1 - x 3, x 6 - x 2⟫)
      (-1 * ⟪x 1 - x 3, x 0 - x 1⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep5 : LexPos3 (-1 * ⟪x 5 - x 3, x 3 - x 2⟫) (-1 * ⟪x 5 - x 3, x 6 - x 2⟫)
      (-1 * ⟪x 5 - x 3, x 0 - x 1⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep6 : LexPos3 (1 * ⟪x 6 - x 3, x 3 - x 2⟫) (1 * ⟪x 6 - x 3, x 6 - x 2⟫)
      (1 * ⟪x 6 - x 3, x 0 - x 1⟫) := by
    rcases z6.lt_or_eq with h | h
    · exact Or.inl (by rw [inner_sub_left]; linarith)
    · exact Or.inr ⟨by rw [inner_sub_left]; linarith, Or.inl (by rw [inner_sub_left]; linarith)⟩
  refine Minimality.Split.EV.epAny_of_lex3Ex F (Minimality.H24.SAT.inj_of_fac F) (by decide) (by norm_num)
    rim16_101l rim16_inj_101l pat16_101l rim16_ok_101l (x 3 - x 2) (x 6 - x 2) (x 0 - x 1) hfac
    1 3 (by decide) (by decide) dd 3 (Or.inr rfl) (oblX6 x 5 - oblX6 x 3) c53s ?_
  intro i hi hii j hj hjc
  rcases rows16a_101l i j hi hii hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep0 det01
  · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep1 det01
  · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep6 det63
  · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep5 det50
  · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep0 det50

/-- `J6 = 0`, `Q > lam eta`: base `35`, corner `6`, omitted edge `16`. -/
theorem ep3b_101l (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1) (hp1 : oblX0 x 3 = 1)
    (ha4 : oblX0 x 4 = 1) (hd5 : oblX0 x 5 = 1) (he : oblX2 x 5 = oblX2 x 3)
    (hfr : oblX6 x 5 < oblX6 x 3) (hA7 : ⟪F.N 7, x 0 - x 1⟫ < 0)
    (z0 : ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫) (z1 : ⟪x 1, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫)
    (z5 : ⟪x 5, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫) (z3 : ⟪x 6, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫) :
    Gen.EdgePlaneAny x := by
  have hfac := facs_101l F hq hp1 ha4 hA7
  obtain ⟨cb, cd1, cd2, cE01, cE63, cE50, cC, c53s, c53c⟩ := coords_101l F hp1 hd5 he
  have T := Minimality.T24.M4.type24OfFac F
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hdd0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  generalize hD0 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = dd at hdd0
  have hk : 0 < (oblX6 x 3 - oblX6 x 5) * (dd * dd) := mul_pos (sub_pos.2 hfr) hdd0
  have key : ∀ (E W : ℝ³) (a1 b1 c1 a3 b3 c3 : ℝ),
      E = a1 • (x 0 - x 1) + b1 • (x 2 - x 1) + c1 • (x 6 - x 1) →
      W = a3 • (x 0 - x 1) + b3 • (x 2 - x 1) + c3 • (x 6 - x 1) →
      det3 E (x 5 - x 3) W = (oblX6 x 5 - oblX6 x 3) * ((b1 * a3 - a1 * b3) * dd) := by
    intro E W a1 b1 c1 a3 b3 c3 hE hW
    rw [det3_cc hE c53c hW, hD0]; ring
  have L01 : LexPos3 (1 - oblX2 x 3) 1 0 := by
    rcases hq.lt_or_eq with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, Or.inl one_pos⟩
  have det01 : LexPos3 (-dd * -1 * det3 (x 1 - x 0) (x 5 - x 3) (x 3 - x 2))
      (-dd * -1 * det3 (x 1 - x 0) (x 5 - x 3) (x 6 - x 2))
      (-dd * -1 * det3 (x 1 - x 0) (x 5 - x 3) (x 0 - x 1)) := by
    rw [key _ _ _ _ _ _ _ _ cE01 cb, key _ _ _ _ _ _ _ _ cE01 cd1, key _ _ _ _ _ _ _ _ cE01 cd2]
    exact lex_mul_101l hk L01 (by ring) (by ring) (by ring)
  have det63 : LexPos3 (-dd * 1 * det3 (x 3 - x 6) (x 5 - x 3) (x 3 - x 2))
      (-dd * 1 * det3 (x 3 - x 6) (x 5 - x 3) (x 6 - x 2))
      (-dd * 1 * det3 (x 3 - x 6) (x 5 - x 3) (x 0 - x 1)) := by
    rw [key _ _ _ _ _ _ _ _ cE63 cb, key _ _ _ _ _ _ _ _ cE63 cd1, key _ _ _ _ _ _ _ _ cE63 cd2]
    exact lex_mul_101l hk (show LexPos3 1 1 (oblX2 x 3) from Or.inl one_pos) (by ring) (by ring) (by ring)
  have det50 : LexPos3 (-dd * -1 * det3 (x 0 - x 5) (x 5 - x 3) (x 3 - x 2))
      (-dd * -1 * det3 (x 0 - x 5) (x 5 - x 3) (x 6 - x 2))
      (-dd * -1 * det3 (x 0 - x 5) (x 5 - x 3) (x 0 - x 1)) := by
    rw [key _ _ _ _ _ _ _ _ cE50 cb, key _ _ _ _ _ _ _ _ cE50 cd1, key _ _ _ _ _ _ _ _ cE50 cd2]
    exact lex_mul_101l hk (show LexPos3 (oblX2 x 3) 0 (oblX2 x 3) from Or.inl hq0) (by ring) (by ring)
      (by ring)
  have dep0 : LexPos3 (-1 * ⟪x 0 - x 6, x 3 - x 2⟫) (-1 * ⟪x 0 - x 6, x 6 - x 2⟫)
      (-1 * ⟪x 0 - x 6, x 0 - x 1⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep1 : LexPos3 (-1 * ⟪x 1 - x 6, x 3 - x 2⟫) (-1 * ⟪x 1 - x 6, x 6 - x 2⟫)
      (-1 * ⟪x 1 - x 6, x 0 - x 1⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep5 : LexPos3 (-1 * ⟪x 5 - x 6, x 3 - x 2⟫) (-1 * ⟪x 5 - x 6, x 6 - x 2⟫)
      (-1 * ⟪x 5 - x 6, x 0 - x 1⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep3 : LexPos3 (1 * ⟪x 3 - x 6, x 3 - x 2⟫) (1 * ⟪x 3 - x 6, x 6 - x 2⟫)
      (1 * ⟪x 3 - x 6, x 0 - x 1⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have hne : oblX6 x 5 - oblX6 x 3 ≠ 0 := (sub_neg.2 hfr).ne
  have hpar : x 6 - x 1 = (oblX6 x 5 - oblX6 x 3)⁻¹ • (x 5 - x 3) := by
    rw [c53s, smul_smul, inv_mul_cancel₀ hne, one_smul]
  refine Minimality.Split.EV.epAny_of_lex3Ex F (Minimality.H24.SAT.inj_of_fac F) (by decide) (by norm_num)
    rim16_101l rim16_inj_101l pat16_101l rim16_ok_101l (x 3 - x 2) (x 6 - x 2) (x 0 - x 1) hfac
    3 2 (by decide) (by decide) (-dd) 1 (Or.inl (by decide)) (oblX6 x 5 - oblX6 x 3)⁻¹ hpar ?_
  intro i hi hii j hj hjc
  rcases rows16b_101l i j hi hii hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) (-1) dep0 det01
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) (-1) dep1 det01
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) 1 dep3 det63
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) (-1) dep5 det50
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) (-1) dep0 det50

theorem gap3_101l (c : WCtx x F s t) (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1)
    (he : oblX2 x 5 ≤ oblX2 x 3)
    (hQ : (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam) < (sdOf x).Q) : False := by
  obtain ⟨h4, h5, hfr⟩ := vu_basic_101l c hVU hp
  have hp1 : oblX0 x 3 = 1 := hp
  obtain ⟨hCR, hq, hr, -, -, -, -, -, hE⟩ := c.N
  have hq1 : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hA7 := A581.n7_tilt F (B17Bridge.w_pos hCR)
  rcases he.lt_or_eq with hlt | heq
  · have rel := n6C_rel_101l F hp1 h5
    have hB := n6B_pos_101l F
    have hn : ⟪F.N 6, x 6 - x 1⟫ < 0 := by
      by_contra hh; push Not at hh
      nlinarith [mul_nonneg (sub_pos.2 hfr).le hh, mul_pos (sub_pos.2 hlt) hB]
    exact caseBigJ_101l c (J8sym_neg_101l F hn) hQ
  · obtain ⟨zg0, zg1, zg02, zg01⟩ := guards_101l c hQ
    have hP5 : P5 x ≤ 0 := hE.2.2.2.2.1
    have z5 : ⟪x 5, x 3 - x 2⟫ ≤ ⟪x 0, x 3 - x 2⟫ := by
      have := hP5; unfold P5 at this; rw [inner_sub_left] at this; linarith
    have hDD := DD_pos F
    obtain ⟨hz63, hz63E⟩ := z63_101l F
    have a := scA_of_c c
    have hl1 : WallEdges.lam x < 1 := a.hl1
    have hFr := hCR.2.2.2.1
    by_cases hQa : (sdOf x).Q ≤ (sdOf x).lam * (1 - (sdOf x).lam)
    · have hQ' : QQ x / DD x ≤ WallEdges.lam x * (1 - WallEdges.lam x) := hQa
      rw [div_le_iff₀ hDD] at hQ'
      refine hFr (Gen.freeAny_of_edgePlaneAny (ep3a_101l F hq1 hp1 h4 h5 heq hA7 zg0 (by linarith)
        (by linarith) ?_ ?_))
      · rw [inner_sub_left] at hz63; linarith
      · rw [inner_sub_left] at hz63E; nlinarith [mul_pos (sub_pos.2 hl1) hDD]
    · have hQ' : WallEdges.lam x * (1 - WallEdges.lam x) < QQ x / DD x := not_le.1 hQa
      rw [lt_div_iff₀ hDD] at hQ'
      exact hFr (Gen.freeAny_of_edgePlaneAny (ep3b_101l F hq1 hp1 h4 h5 heq hfr hA7 zg02
        (by linarith) (by linarith) (by rw [inner_sub_left] at hz63; linarith)))

theorem vu_p_one_le_Q_g (c : WCtx x F s t) (hs : s < 1) (ht : t < 1) (ha : oblX0 x 4 ≤ 1)
    (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1) (he : oblX2 x 5 ≤ oblX2 x 3) :
    (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam) := by
  by_contra hQ; push Not at hQ
  exact gap3_101l c hVU hp he hQ


/-! ## a101p: GAP 4 (A109 sec. 1) -- sign table, step 1b (6): `J8 >= 0` -/

theorem Q_ge_m_th_101p (c : WCtx x F s t) : (sdOf x).m * (sdOf x).θ ≤ (sdOf x).Q := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have h := Qmu_c a (sc10_k3_c c)
  have : (sdOf x).m * (sdOf x).θ ≤ (sdOf x).m * (sdOf x).u * (sdOf x).θ := by
    have := mul_pos a.hm a.hθ0
    nlinarith [b.hu1]
  linarith

theorem T4facts_101p (c : WCtx x F s t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    ⟪x 0, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ ∧ ⟪x 1, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ ∧
      ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := by
  have a := scA_of_c c
  have hDD := DD_pos F
  have hDD0 : DD x ≠ 0 := hDD.ne'
  have hchsd : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have hQD : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  obtain ⟨zA, zB, -⟩ := z_facts_c c (WallEdges.lam x - 1)
  have hl : 0 < WallEdges.lam x := by have := a.hm; have := a.hmL; show 0 < (sdOf x).lam; linarith
  have hl1 : WallEdges.lam x < 1 := a.hl1
  have hθ : th x = (sdOf x).θ := rfl
  have hlam : WallEdges.lam x = (sdOf x).lam := rfl
  have hmm : WallEdges.mm x = (sdOf x).m := rfl
  have hhh : WallEdges.hh x = (sdOf x).h := rfl
  have hQp := Qpos_101f c
  have hθl : (sdOf x).lam < (sdOf x).θ := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hl.le (sub_nonneg.2 hc)]
  have hmθ := Q_ge_m_th_101p c
  have hσ : 0 < 1 - (sdOf x).θ := by linarith [a.hθ1]
  have h30 : 0 < ⟪x 3 - x 0, x 3 - x 6⟫ := by
    rw [A90.hT4, zA, hchsd, hQD, hθ, hlam]
    have : 0 < DD x * ((sdOf x).Q + (1 - (sdOf x).lam) * ((sdOf x).θ - (sdOf x).lam)) :=
      mul_pos hDD (by nlinarith)
    nlinarith [this]
  have hz : 0 < ⟪x 0 - x 1, x 3 - x 6⟫ := by
    have hZ : 0 < (pp x + WallEdges.mm x + WallEdges.hh x) * ⟪x 0 - x 1, x 3 - x 6⟫ := by
      rw [A90.hT4, zB, hchsd, hQD, hθ, hlam, hmm, hhh]
      have : 0 < DD x * ((sdOf x).Q + (1 - (sdOf x).lam) * ((sdOf x).h * (1 - (sdOf x).θ) -
          (sdOf x).m * (sdOf x).θ)) :=
        mul_pos hDD (by nlinarith [mul_pos a.hh hσ, mul_pos a.hm a.hθ0, mul_pos hl (mul_pos a.hm a.hθ0)])
      nlinarith [this]
    have hZp : 0 < pp x + WallEdges.mm x + WallEdges.hh x := by
      have := a.hp; have := a.hm; have := a.hh
      show 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h; linarith
    exact (mul_pos_iff_of_pos_left hZp).1 hZ
  have h20 : 0 < ⟪x 2 - x 0, x 3 - x 6⟫ := by
    rw [A90.hT4, z_x20_c c, hchsd, hθ]
    have := mul_pos (mul_pos (sub_pos.2 hl1) a.hθ0) hDD
    nlinarith [this]
  have e1 : ⟪x 0, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ := by rw [inner_sub_left] at h30; linarith
  refine ⟨e1, ?_, ?_⟩
  · rw [inner_sub_left] at hz; linarith
  · rw [inner_sub_left] at h20; linarith

/-- (6) first half: `J8 >= 0` (A109 1b), via `A90.j8_split'` at `T4 = x3 - C`. -/
theorem J8_nonneg_101p (c : WCtx x F s t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    0 ≤ ⟪F.N 8, x 2 - x 1⟫ := by
  by_contra hJ; push Not at hJ
  obtain ⟨hCR, hq, hr, hE4, -, -, -, -, hE⟩ := c.N
  obtain ⟨g0, g1, h02⟩ := T4facts_101p c hQ
  have hP4 : P4 x ≤ 0 := by
    rcases hE.2.2.2.2.2 with h | ⟨h, -⟩
    · exact h
    · exact absurd (M_E_pos_c c) (not_lt.2 h.le)
  have hS := A90.j8_split' F hCR hq hr h02 hP4 ((A59.j8_neg_iff F).2 hJ) (Or.inr ⟨g0, g1⟩)
  exact A48b.noSplit_of_dom F hCR hS

/-- (6): `c >= r` (A109 1b), from `J8 >= 0`, `a = p = 1` and `b < q` (`rises96J`). -/
theorem c_ge_r_101p (c : WCtx x F s t) (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    oblX6 x 3 ≤ oblX6 x 4 := by
  obtain ⟨h4, -, -⟩ := vu_basic_101l c hVU hp
  have hp1 : oblX0 x 3 = 1 := hp
  have hJ := J8_nonneg_101p c hQ
  obtain ⟨-, -, r34⟩ := rises96J c hQ
  obtain ⟨y30, y31, y32⟩ := Minimality.TailK1aClose.yf_obl F 3
  obtain ⟨y40, y41, y42⟩ := Minimality.TailK1aClose.yf_obl F 4
  have hl : 0 < l96J x := div_pos (lm_pos_g c hQ) (scA_of_c c).hp
  have hbq : oblX2 x 4 < oblX2 x 3 := by
    rw [y30, y31, y40, y41, h4, hp1] at r34
    nlinarith [r34]
  have c8 : 0 < ⟪F.N 8, x 6 - x 1⟫ := by
    rw [F.inner_sub 8 6 1, F.zero 8 6 (by decide)]; linarith [F.neg 8 1 (by decide)]
  have z3 : ⟪F.N 8, x 3 - x 6⟫ = 0 := by
    simp [F.inner_sub 8 3 6, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]
  have z4 : ⟪F.N 8, x 4 - x 6⟫ = 0 := by
    simp [F.inner_sub 8 4 6, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]
  have e3 : x 3 - x 6 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + (oblX6 x 3 - 1) • (x 6 - x 1) := by
    rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, B17Bridge.hxY F 3, y30, y31, y32]; module
  have e4 : x 4 - x 6 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + (oblX6 x 4 - 1) • (x 6 - x 1) := by
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, B17Bridge.hxY F 4, y40, y41, y42]; module
  have i3 := congrArg (fun w => ⟪F.N 8, w⟫) e3
  have i4 := congrArg (fun w => ⟪F.N 8, w⟫) e4
  simp only [inner_add_right, real_inner_smul_right] at i3 i4
  rw [z3] at i3; rw [z4] at i4
  rw [h4] at i4; rw [hp1] at i3
  have key : (oblX6 x 4 - oblX6 x 3) * ⟪F.N 8, x 6 - x 1⟫ = (oblX2 x 3 - oblX2 x 4) * ⟪F.N 8, x 2 - x 1⟫ := by
    linear_combination i3 - i4
  by_contra hc; push Not at hc
  nlinarith [mul_pos (sub_pos.2 hc) c8, mul_nonneg (sub_pos.2 hbq).le hJ]

/-! ## a101s: GAP 4, `z2end > 0` branch (A109 1d/1e) -/

theorem ev_pos_101s (u v : ℝ) (hu : 0 < u) : ∀ᶠ ε in nhds (0:ℝ), 0 < u + ε * v := by
  have hc : Continuous fun ε : ℝ => u + ε * v := by fun_prop
  have h0 : (0:ℝ) < u + 0 * v := by simpa using hu
  exact (hc.tendsto 0).eventually (lt_mem_nhds h0)

set_option maxHeartbeats 1600000 in
/-- `split12346n` with `n6 <= 0` (tie), by tilting the view by a small `-A`: `n6(A) > 0`, `n4(A) >= 0`. -/
theorem split12346n_le_101s (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hA4 : 0 ≤ ⟪F.N 4, x 0 - x 1⟫) (hA6 : 0 < ⟪F.N 6, x 0 - x 1⟫) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1))
    (n2 : ⟪F.N 2, R⟫ < 0) (n3 : ⟪F.N 3, R⟫ < 0) (n4 : ⟪F.N 4, R⟫ ≤ 0) (n6 : ⟪F.N 6, R⟫ ≤ 0)
    (n8 : 0 < ⟪F.N 8, R⟫)
    (z2 : 0 < ⟪x 2 - x 1, R⟫) (z3 : 0 < ⟪x 3 - x 2, R⟫) (z4 : 0 < ⟪x 4 - x 2, R⟫)
    (z6 : 0 < ⟪x 6 - x 2, R⟫)
    (r23 : Yf x 3 0 * y + (Yf x 3 1 - 1) * xs ≤ 0) (hq : Yf x 3 1 < 1)
    (r34 : (Yf x 4 0 - Yf x 3 0) * y + (Yf x 4 1 - Yf x 3 1) * xs < 0) : Gen.SplitAny F := by
  have ip : ∀ (v : ℝ³) (ε : ℝ), ⟪v, R + ε • (-(x 0 - x 1))⟫ = ⟪v, R⟫ - ε * ⟪v, x 0 - x 1⟫ := by
    intro v ε; rw [inner_add_right, real_inner_smul_right, inner_neg_right]; ring
  have hpos : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < ε := eventually_mem_nhdsWithin
  have mono := fun {p : ℝ → Prop} (h : ∀ᶠ ε in nhds (0:ℝ), p ε) =>
    h.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have e2 := mono (ev_pos_101s (-⟪F.N 2, R⟫) ⟪F.N 2, x 0 - x 1⟫ (by linarith))
  have e3 := mono (ev_pos_101s (-⟪F.N 3, R⟫) ⟪F.N 3, x 0 - x 1⟫ (by linarith))
  have e8 := mono (ev_pos_101s ⟪F.N 8, R⟫ (-⟪F.N 8, x 0 - x 1⟫) n8)
  have f2 := mono (ev_pos_101s ⟪x 2 - x 1, R⟫ (-⟪x 2 - x 1, x 0 - x 1⟫) z2)
  have f3 := mono (ev_pos_101s ⟪x 3 - x 2, R⟫ (-⟪x 3 - x 2, x 0 - x 1⟫) z3)
  have f4 := mono (ev_pos_101s ⟪x 4 - x 2, R⟫ (-⟪x 4 - x 2, x 0 - x 1⟫) z4)
  have f6 := mono (ev_pos_101s ⟪x 6 - x 2, R⟫ (-⟪x 6 - x 2, x 0 - x 1⟫) z6)
  have g34 := mono (ev_pos_101s (-((Yf x 4 0 - Yf x 3 0) * y + (Yf x 4 1 - Yf x 3 1) * xs)) (-(Yf x 4 1 - Yf x 3 1)) (by linarith))
  have key : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), Gen.SplitAny F := by
    filter_upwards [hpos, e2, e3, e8, f2, f3, f4, f6, g34] with ε hε h2 h3 h8 k2 k3 k4 k6 k34
    refine A96.split12346n F hCR (xs := xs + ε) (y := y) (f := f) (by linarith) hy hf
      (R := R + ε • (-(x 0 - x 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hq ?_
    · rw [hR]; module
    · rw [ip]; linarith
    · rw [ip]; linarith
    · rw [ip]; linarith [mul_nonneg hε.le hA4]
    · rw [ip]; linarith [mul_pos hε hA6]
    · rw [ip]; linarith
    · rw [ip]; linarith
    · rw [ip]; linarith
    · rw [ip]; linarith
    · rw [ip]; linarith
    · linarith [mul_nonneg hε.le (sub_nonneg.2 hq.le)]
    · linarith
  obtain ⟨_, h⟩ := key.exists
  exact h

theorem n6C_nonpos_101s (c : WCtx x F s t) (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1)
    (he : oblX2 x 5 ≤ oblX2 x 3) : ⟪F.N 6, x 6 - x 1⟫ ≤ 0 := by
  obtain ⟨-, h5, hfr⟩ := vu_basic_101l c hVU hp
  have hp1 : oblX0 x 3 = 1 := hp
  have rel := n6C_rel_101l F hp1 h5
  have hB := n6B_pos_101l F
  by_contra hh; push Not at hh
  nlinarith [mul_pos (sub_pos.2 hfr) hh, mul_nonneg (sub_nonneg.2 he) hB.le]

theorem n6A_pos_101s (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hC : ⟪F.N 6, x 6 - x 1⟫ ≤ 0) : 0 < ⟪F.N 6, x 0 - x 1⟫ ∧
    (sdOf x).p * ⟪F.N 6, x 0 - x 1⟫ = ((sdOf x).lam - (sdOf x).m) * ⟪F.N 6, x 2 - x 1⟫ -
      ((sdOf x).lam + (sdOf x).h) * ⟪F.N 6, x 6 - x 1⟫ := by
  have a := scA_of_c c
  have hB : 0 < ⟪F.N 6, x 2 - x 1⟫ := n6B_pos_101l F
  have hW6 : ⟪F.N 6, WallEdges.Wv x⟫ = -WallEdges.lam x * ⟪F.N 6, x 6 - x 2⟫ := by
    rw [WallEdges.nW_eq F 6, F.inner_sub 6 3 2, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]; ring
  have eW : ⟪F.N 6, WallEdges.Wv x⟫ = oblX0 x 3 * ⟪F.N 6, x 0 - x 1⟫ + WallEdges.mm x * ⟪F.N 6, x 2 - x 1⟫ +
      WallEdges.hh x * ⟪F.N 6, x 6 - x 1⟫ := by
    rw [WallEdges.Wv_rep F]; simp only [inner_add_right, real_inner_smul_right]
  have e62 : ⟪F.N 6, x 6 - x 1⟫ = ⟪F.N 6, x 6 - x 2⟫ + ⟪F.N 6, x 2 - x 1⟫ := by
    rw [← inner_add_right]; congr 1; abel
  have hp : (sdOf x).p = oblX0 x 3 := rfl
  have hm : (sdOf x).m = WallEdges.mm x := rfl
  have hh : (sdOf x).h = WallEdges.hh x := rfl
  have hl : (sdOf x).lam = WallEdges.lam x := rfl
  have hlm := lm_pos_g c hQ
  have hp0 := a.hp
  have hh0 := a.hh
  have key : (sdOf x).p * ⟪F.N 6, x 0 - x 1⟫ = ((sdOf x).lam - (sdOf x).m) * ⟪F.N 6, x 2 - x 1⟫ -
      ((sdOf x).lam + (sdOf x).h) * ⟪F.N 6, x 6 - x 1⟫ := by
    rw [hp, hm, hl, hh]
    rw [hW6] at eW
    linear_combination (-1 : ℝ) * eW + WallEdges.lam x * e62
  refine ⟨?_, key⟩
  by_contra hn; push Not at hn
  have := mul_nonneg hp0.le (neg_nonneg.2 hn)
  nlinarith [mul_pos hlm hB, mul_nonneg (add_pos (lt_of_lt_of_le a.hm a.hmL) hh0).le (neg_nonneg.2 hC)]

theorem n6Tw_le_101s (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hp : (sdOf x).p = 1) (hC : ⟪F.N 6, x 6 - x 1⟫ ≤ 0) :
    ⟪F.N 6, Tw x (L0' (sdOf x))⟫ ≤ 0 := by
  have a := scA_of_c c
  obtain ⟨-, hA⟩ := n6A_pos_101s c hQ hC
  rw [hp] at hA
  have hB : 0 < ⟪F.N 6, x 2 - x 1⟫ := n6B_pos_101l F
  have hμ : (sdOf x).κ < (sdOf x).lam := lt_of_lt_of_le a.hκm a.hmL
  have hLc : L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) = (sdOf x).lam - (sdOf x).m := by
    have : (sdOf x).lam - (sdOf x).κ ≠ 0 := (sub_pos.2 hμ).ne'
    unfold L0'; rw [hp]; field_simp
  have hL0 := L0_pos_g c hQ
  have hlm := lm_pos_g c hQ
  have hL1 : L0' (sdOf x) ≤ 1 := by
    have : 0 < (sdOf x).m - (sdOf x).κ := sub_pos.2 a.hκm
    nlinarith [sub_pos.2 hμ]
  rw [Tw_frame_g c, hp]
  simp only [inner_add_right, real_inner_smul_right, inner_neg_right, ← neg_smul, real_inner_smul_right]
  have hK : 0 ≤ (1 - L0' (sdOf x)) * ((sdOf x).lam + (sdOf x).h) + 1 +
      ((sdOf x).h + (sdOf x).κ) * L0' (sdOf x) := by
    have := a.hh; have := a.hκ0
    nlinarith [mul_nonneg (sub_nonneg.2 hL1) (add_pos (lt_of_lt_of_le a.hm a.hmL) a.hh).le,
      mul_nonneg (add_nonneg a.hh.le a.hκ0) hL0.le, (lt_of_lt_of_le a.hm a.hmL)]
  have e : ⟪F.N 6, x 6 - x 1⟫ * ((1 - L0' (sdOf x)) * ((sdOf x).lam + (sdOf x).h) + 1 +
      ((sdOf x).h + (sdOf x).κ) * L0' (sdOf x)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC hK
  nlinarith [e, hA, hLc]

/-- strict signs at `Tw L0`: n2 < 0, n3,n4,n6 < 0 (n4 = 0), n8 > 0 and depth gaps (15) `z6>z2`, `z3>z2`, `z4>z2`
(uses `eq11` for the last). -/
theorem endpoint_signs_101s (c : WCtx x F s t) (hn6le : ⟪F.N 6, Tw x (L0' (sdOf x))⟫ ≤ 0)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hG : 0 < G4 (sdOf x)) :
    ⟪F.N 3, Tw x (L0' (sdOf x))⟫ < 0 ∧ ⟪F.N 4, Tw x (L0' (sdOf x))⟫ = 0 ∧ ⟪F.N 6, Tw x (L0' (sdOf x))⟫ ≤ 0 ∧
    ⟪x 6 - x 2, Tw x (L0' (sdOf x))⟫ > 0 ∧ ⟪x 3 - x 2, Tw x (L0' (sdOf x))⟫ > 0 ∧
    ⟪x 4 - x 2, Tw x (L0' (sdOf x))⟫ > 0 ∧ ⟪F.N 2, Tw x (L0' (sdOf x))⟫ < 0 ∧ 0 < ⟪F.N 8, Tw x (L0' (sdOf x))⟫ := by
  have W := A54.wd_of A54.psiPos c.N
  have a := scA_of_c c
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hD := DD_pos F
  have hLp := L0_pos_g c hQ
  have hLv := Lv_lt_g c
  have hQn := sc_Q_nn a
  have hl0 : 0 < (sdOf x).lam := lt_of_lt_of_le a.hm a.hmL
  have hσ : 0 < 1 - (sdOf x).θ := by have := a.hθ1; linarith
  have hRpos : 0 < (sdOf x).R := by
    have b := reg2_of_c c
    rw [a.eR]; linarith [b.hv, a.hκ0]
  have hD4 : 0 < (sdOf x).D4 :=
    div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) hF4
  have hk := a.hκ0
  have hg : 0 < 1 + L0' (sdOf x) * (sdOf x).κ - (sdOf x).θ := by nlinarith [mul_nonneg hLp.le hk]
  refine ⟨n3Tw_g c hLv, n4Tw_g c _, hn6le, ?_, ?_, ?_, n2Tw_g c hLp.le, n8Tw_g c hLp.le⟩
  · rw [d6Tw_g c]; exact mul_pos hD hg
  · rw [d3Tw_g c]
    exact mul_pos hD (by nlinarith [mul_nonneg hLp.le hQn, mul_pos hl0 hg])
  · rw [d4Tw_g c]
    exact mul_pos (mul_pos hD hF4) hG



theorem split_z2pos_101s (c : WCtx x F s t) (hn6le : ⟪F.N 6, Tw x (L0' (sdOf x))⟫ ≤ 0) (hA4 : 0 ≤ ⟪F.N 4, x 0 - x 1⟫) (hA6 : 0 < ⟪F.N 6, x 0 - x 1⟫)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hG : 0 < G4 (sdOf x))
    (hz : 0 < ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫) : Gen.SplitAny F := by
  have W := A54.wd_of A54.psiPos c.N
  have a := scA_of_c c
  have b := reg2_of_c c
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  obtain ⟨hn3, hn4, hn6, hd6, hd3, hd4, hn2, hn8⟩ := endpoint_signs_101s c hn6le hQ hG
  have hLp := L0_pos_g c hQ
  have hlm := lm_pos_g c hQ
  have hμ : (sdOf x).κ < (sdOf x).lam := lt_of_lt_of_le a.hκm a.hmL
  have hLc : (sdOf x).p * L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) = (sdOf x).lam - (sdOf x).m := by
    have : (sdOf x).lam - (sdOf x).κ ≠ 0 := (sub_pos.2 hμ).ne'
    have := a.hp.ne'
    unfold L0'; field_simp
  have hxs : 0 < 1 - (sdOf x).p * L0' (sdOf x) := by
    by_contra h; push Not at h
    have h1 : (sdOf x).lam - (sdOf x).κ ≤ (sdOf x).p * L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) := by
      nlinarith [sub_pos.2 hμ]
    nlinarith [a.hκm]
  have hy : 0 < ((sdOf x).m - (sdOf x).κ) * L0' (sdOf x) := mul_pos (sub_pos.2 a.hκm) hLp
  have hf : 0 < 1 + ((sdOf x).h + (sdOf x).κ) * L0' (sdOf x) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (add_nonneg a.hh.le a.hκ0) hLp.le)
  obtain ⟨y30, y31, -⟩ := Minimality.TailK1aClose.yf_obl F 3
  obtain ⟨y40, y41, -⟩ := Minimality.TailK1aClose.yf_obl F 4
  have hq3 : Yf x 3 1 = 1 - ((sdOf x).lam - (sdOf x).m) := by
    rw [y31]; show oblX2 x 3 = 1 - (WallEdges.lam x - WallEdges.mm x); unfold WallEdges.mm; ring
  have hp3 : Yf x 3 0 = (sdOf x).p := by rw [y30]; rfl
  have hL4 : WallEdges.L4 x = (sdOf x).D4 * WallEdges.F4 x := by
    show _ = A54.D4 x * _; unfold A54.D4; field_simp
  have hK4 : WallEdges.K4 x = (sdOf x).κ * WallEdges.F4 x := by
    show _ = enKa x * _; unfold enKa; field_simp
  have ha4 : Yf x 4 0 = WallEdges.F4 x * ((sdOf x).p + (sdOf x).D4) := by
    rw [y40]
    have : oblX0 x 4 = WallEdges.F4 x * oblX0 x 3 + WallEdges.L4 x := by unfold WallEdges.L4; ring
    rw [this, hL4]; show _ = _ * (oblX0 x 3 + _); ring
  have hb4 : Yf x 4 1 = WallEdges.F4 x * ((sdOf x).m - (sdOf x).κ) := by
    rw [y41]
    have : oblX2 x 4 = WallEdges.F4 x * WallEdges.mm x - WallEdges.K4 x := by unfold WallEdges.K4; ring
    rw [this, hK4]; show _ = _ * (WallEdges.mm x - _); ring
  have hFv : WallEdges.F4 x * ((sdOf x).v + (sdOf x).D4) = 1 := by
    have hp := hF4
    have hvD : (sdOf x).v + (sdOf x).D4 ≠ 0 := by
      rw [F4_eq_c c] at hp; exact (one_div_pos.1 hp).ne'
    rw [F4_eq_c c]; field_simp
  have hvD : 0 < (sdOf x).v + (sdOf x).D4 := by
    have hp := hF4
    rw [F4_eq_c c] at hp; exact one_div_pos.1 hp
  have hD4 : 0 < (sdOf x).D4 := div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) hF4
  have hRl : (sdOf x).lam < (sdOf x).v + (sdOf x).κ := by
    have := R_gt_lam_c a b; have := a.eR; linarith
  have key := A90.r34_alg (sdOf x).p (sdOf x).m (sdOf x).κ (sdOf x).lam (sdOf x).v (sdOf x).D4
    (L0' (sdOf x)) (WallEdges.F4 x) a.hp a.hκm hμ hD4 hFv hLc hRl (lam_sub_m_lt_p_g c) hvD
  refine split12346n_le_101s F c.N.1 hA4 hA6 hxs hy hf (Tw_frame_g c _) hn2 hn3 hn4.le hn6 hn8 hz hd3 hd4 hd6 ?_ ?_ ?_
  · rw [hp3, hq3]; apply le_of_eq; linear_combination hLc
  · rw [hq3]; linarith
  · rw [ha4, hb4, hp3, hq3]
    nlinarith [hLc, key]

/-- `G4 > 0` when `p >= η` (A92 2d); `hz` is not needed -/
theorem G4_pos_101s (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) (hp : 1 - (sdOf x).lam ≤ (sdOf x).p) :
    0 < G4 (sdOf x) := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hD4 : 0 < (sdOf x).D4 := div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) hF4
  have hR : 0 < (sdOf x).R := by rw [a.eR]; linarith [b.hv, a.hκ0]
  have hL := L0_pos_g c hQ
  have hP : 0 < (sdOf x).P := by
    rw [a.eP]; nlinarith [mul_pos a.hθ0 (sub_pos.2 a.hθ1), a.hR0]
  have hQpos : 0 < (sdOf x).Q := by rw [a.eQ]; exact mul_pos (mul_pos a.hp a.hd0) hP
  have h11 := eq11_le_g c hp
  unfold G4
  have : 0 < L0T (sdOf x) * ((sdOf x).Q + (sdOf x).κ * ((sdOf x).R + (sdOf x).D4 * (sdOf x).θ)) :=
    mul_pos hL (by nlinarith [mul_nonneg a.hκ0 (add_nonneg hR.le (mul_pos hD4 a.hθ0).le)])
  linarith

theorem vu_z2pos_101s (c : WCtx x F s t) (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1)
    (he : oblX2 x 5 ≤ oblX2 x 3) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hz : 0 < z2end (sdOf x)) : Gen.SplitAny F := by
  have a := scA_of_c c
  have hC := n6C_nonpos_101s c hVU hp he
  have hA6 := (n6A_pos_101s c hQ hC).1
  have hA4 : 0 ≤ ⟪F.N 4, x 0 - x 1⟫ := by
    rw [F.inner_sub 4 0 1, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]
  have hlam : 0 < (sdOf x).lam := lt_of_lt_of_le a.hm a.hmL
  have hG := G4_pos_101s c hQ (by rw [hp]; linarith)
  exact split_z2pos_101s c (n6Tw_le_101s c hQ hp hC) hA4 hA6 hQ hG (z2end_pos_g c hz)

/-! ## a101t: GAP 4, `z2end <= 0` branch -- transition lemma (8) -/

theorem tpi_101t (v : ℝ³) (x : Fin 7 → ℝ³) (q : ℝ × ℝ) :
    ⟪v, Tp x q⟫ = -⟪v, x 0 - x 1⟫ + q.1 * ⟪v, x 2 - x 1⟫ + q.2 * ⟪v, x 6 - x 1⟫ := by
  simp only [Tp, inner_add_right, real_inner_smul_right, inner_neg_right]

theorem ev_neg_101t (u v : ℝ) (hu : u < 0) : ∀ᶠ ε in nhds (0:ℝ), u + ε * v < 0 := by
  have hc : Continuous fun ε : ℝ => u + ε * v := by fun_prop
  have h0 : u + 0 * v < (0:ℝ) := by simpa using hu
  exact (hc.tendsto 0).eventually (gt_mem_nhds h0)

/-- real wedge: slopes `a2, G2 > 0`, non-proportional, some `s` makes the product negative -/
theorem wedge_101t (a1 a2 g1 G2 : ℝ) (h2 : 0 < a2) (hG : 0 < G2) (hne : a1 * G2 ≠ g1 * a2) :
    ∃ s : ℝ, (a1 + a2 * s) * (g1 + G2 * s) < 0 := by
  refine ⟨(-a1 / a2 + -g1 / G2) / 2, ?_⟩
  have hd : -a1 / a2 ≠ -g1 / G2 := by
    intro h
    apply hne
    field_simp at h
    linarith
  have e : (a1 + a2 * ((-a1 / a2 + -g1 / G2) / 2)) * (g1 + G2 * ((-a1 / a2 + -g1 / G2) / 2)) =
      -(a2 * G2) * ((-a1 / a2 - -g1 / G2) / 2) ^ 2 := by
    field_simp; ring
  rw [e]
  have : 0 < ((-a1 / a2 - -g1 / G2) / 2) ^ 2 := by
    have : (-a1 / a2 - -g1 / G2) / 2 ≠ 0 := by
      intro h; apply hd; linarith
    positivity
  nlinarith [mul_pos h2 hG]

theorem c8_101t (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 6 - x 1⟫ := by
  rw [F.inner_sub 8 6 1, F.zero 8 6 (by decide)]; linarith [F.neg 8 1 (by decide)]

/-- (8) core: at `q* = (0, xs)` with `g = 0`, strict signs, and `G2 > 0`, `¬LexAny` is contradicted. -/
theorem cross_101t (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hL : ¬ Gen.LexAny F) {xs : ℝ} (hxs : 0 < xs)
    (n2 : ⟪F.N 2, Tp x (0, xs)⟫ < 0) (n3 : ⟪F.N 3, Tp x (0, xs)⟫ < 0)
    (n4 : ⟪F.N 4, Tp x (0, xs)⟫ < 0) (n6 : ⟪F.N 6, Tp x (0, xs)⟫ < 0)
    (z2 : ⟪x 2 - x 1, Tp x (0, xs)⟫ < 0) (z6 : 0 < ⟪x 6 - x 1, Tp x (0, xs)⟫)
    (hg : ⟪x 3 - x 2, Tp x (0, xs)⟫ = 0) (hG : 0 < ⟪x 3 - x 2, x 6 - x 1⟫) : False := by
  have hlpos : 0 < l96J x := div_pos (lm_pos_g c hQ) (scA_of_c c).hp
  have c8 := c8_101t F
  have hneg := neg_prod96J c hQ
  have hpos : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < ε := eventually_mem_nhdsWithin
  have mono := fun {p : ℝ → Prop} (h : ∀ᶠ ε in nhds (0:ℝ), p ε) =>
    h.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  -- the point family q(ε) = (ε, xs + s ε); open-region membership for small ε
  have mem : ∀ s : ℝ, ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ((ε, xs + s * ε) : ℝ × ℝ) ∈ Om96J F := by
    intro s
    have key : ∀ v : ℝ³, ⟪v, Tp x (0, xs)⟫ < 0 →
        ∀ᶠ ε in nhds (0:ℝ), ⟪v, Tp x (ε, xs + s * ε)⟫ < 0 := by
      intro v hv
      have e : ∀ ε : ℝ, ⟪v, Tp x (ε, xs + s * ε)⟫ = ⟪v, Tp x (0, xs)⟫ +
          ε * (⟪v, x 2 - x 1⟫ + s * ⟪v, x 6 - x 1⟫) := by
        intro ε; rw [tpi_101t, tpi_101t]; simp only; ring
      simp only [e]
      exact ev_neg_101t _ _ hv
    have kz6 : ∀ᶠ ε in nhds (0:ℝ), ⟪-(x 6 - x 1), Tp x (ε, xs + s * ε)⟫ < 0 := by
      refine key _ ?_
      rw [inner_neg_left]; linarith
    have k2 := mono (key _ n2)
    have k3 := mono (key _ n3)
    have k4 := mono (key _ n4)
    have k6 := mono (key _ n6)
    have kz2 := mono (key _ z2)
    have kz6' := mono kz6
    have kx : ∀ᶠ ε in nhds (0:ℝ), -(xs + s * ε) < 0 := by
      have := ev_neg_101t (-xs) (-s) (by linarith)
      filter_upwards [this] with ε h; linarith
    have kl : ∀ᶠ ε in nhds (0:ℝ), ε - l96J x < 0 := by
      have := ev_neg_101t (-l96J x) 1 (by linarith)
      filter_upwards [this] with ε h; linarith
    filter_upwards [hpos, mono kx, mono kl, k2, k3, k4, k6, kz2, kz6'] with ε he hx hl h2 h3 h4 h6 hz2 hz6
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · show -ε < 0; linarith
    · exact hx
    · exact hl
    · exact h2
    · exact h3
    · exact h4
    · exact h6
    · exact hz2
    · show -⟪x 6 - x 1, Tp x (ε, xs + s * ε)⟫ < 0
      have := hz6; rw [inner_neg_left] at this; linarith
  -- coordinates
  set f0 := f96J F (0, xs) with hf0
  have ef : ∀ ε s : ℝ, f96J F (ε, xs + s * ε) = f0 + ε * (⟪F.N 8, x 2 - x 1⟫ + s * ⟪F.N 8, x 6 - x 1⟫) := by
    intro ε s; simp only [f96J, hf0]; rw [tpi_101t, tpi_101t]; simp only; ring
  have eg : ∀ ε s : ℝ, g96J x (ε, xs + s * ε) =
      ε * (⟪x 3 - x 2, x 2 - x 1⟫ + s * ⟪x 3 - x 2, x 6 - x 1⟫) := by
    intro ε s; simp only [g96J]; rw [tpi_101t]
    have := hg; rw [tpi_101t] at this; simp only at this ⊢; nlinarith [this]
  have fin : ∀ s : ℝ, (∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), f96J F (ε, xs + s * ε) * g96J x (ε, xs + s * ε) < 0) →
      False := by
    intro s hs
    obtain ⟨ε, h1, h2⟩ := (hs.and (mem s)).exists
    exact absurd (sign_prod96J c hL _ h2) (not_le.2 h1)
  rcases lt_trichotomy f0 0 with h0 | h0 | h0
  · -- f0 < 0: choose g = ε
    set s := (1 - ⟪x 3 - x 2, x 2 - x 1⟫) / ⟪x 3 - x 2, x 6 - x 1⟫ with hs
    have e1 : ⟪x 3 - x 2, x 2 - x 1⟫ + s * ⟪x 3 - x 2, x 6 - x 1⟫ = 1 := by
      rw [hs]; field_simp; ring
    refine fin s ?_
    have := mono (ev_neg_101t f0 (⟪F.N 8, x 2 - x 1⟫ + s * ⟪F.N 8, x 6 - x 1⟫) h0)
    filter_upwards [this, hpos] with ε h he
    rw [ef, eg, e1]; nlinarith
  · -- f0 = 0: wedge
    have hne : ⟪F.N 8, x 2 - x 1⟫ * ⟪x 3 - x 2, x 6 - x 1⟫ ≠ ⟪x 3 - x 2, x 2 - x 1⟫ * ⟪F.N 8, x 6 - x 1⟫ := by
      intro hprop
      obtain ⟨q, hq⟩ := no_coincide96J F hneg (⟪x 3 - x 2, x 6 - x 1⟫ / ⟪F.N 8, x 6 - x 1⟫) (div_pos hG c8).ne'
      apply hq
      have hg' : -⟪x 3 - x 2, x 0 - x 1⟫ + xs * ⟪x 3 - x 2, x 6 - x 1⟫ = 0 := by
        have := hg; rw [tpi_101t] at this; simpa using this
      have h0' : -⟪F.N 8, x 0 - x 1⟫ + xs * ⟪F.N 8, x 6 - x 1⟫ = 0 := by
        have := h0; rw [hf0] at this; simp only [f96J] at this; rw [tpi_101t] at this; simpa using this
      simp only [g96J, f96J]
      rw [tpi_101t, tpi_101t]
      field_simp
      linear_combination (⟪F.N 8, x 6 - x 1⟫) * hg' - ⟪x 3 - x 2, x 6 - x 1⟫ * h0' - (q.1) * hprop
    obtain ⟨s, hs⟩ := wedge_101t _ _ _ _ c8 hG hne
    refine fin s ?_
    filter_upwards [hpos] with ε he
    rw [ef, eg, h0]
    have := mul_neg_of_pos_of_neg (mul_pos he he) hs
    nlinarith [this]
  · set s := (-1 - ⟪x 3 - x 2, x 2 - x 1⟫) / ⟪x 3 - x 2, x 6 - x 1⟫ with hs
    have e1 : ⟪x 3 - x 2, x 2 - x 1⟫ + s * ⟪x 3 - x 2, x 6 - x 1⟫ = -1 := by
      rw [hs]; field_simp; ring
    refine fin s ?_
    have := mono (ev_neg_101t (-f0) (-(⟪F.N 8, x 2 - x 1⟫ + s * ⟪F.N 8, x 6 - x 1⟫)) (by linarith))
    filter_upwards [this, hpos] with ε h he
    rw [ef, eg, e1]; nlinarith

theorem tp0_101t (v : ℝ³) (x : Fin 7 → ℝ³) (a : ℝ) :
    ⟪v, Tp x (0, a)⟫ = -⟪v, x 0 - x 1⟫ + a * ⟪v, x 6 - x 1⟫ := by
  rw [tpi_101t]; simp

set_option maxHeartbeats 1600000 in
/-- (8), case `i < k` (`xi < 1`): `z3 - z2 >= 0` at the `z2 = 0` point of the line `y = 0`. -/
theorem trans_101t (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1) (he : oblX2 x 5 ≤ oblX2 x 3)
    (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hxi1 : ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫ < 1) :
    0 ≤ ⟪x 3 - x 2, Tp x (0, ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫)⟫ := by
  have hL : ¬ Gen.LexAny F := c.N.1.2.1.1.2.2.2.1
  have W := A54.wd_of A54.psiPos c.N
  obtain ⟨hi, hj, hk⟩ := W.H.hO
  have hi' : ⟪x 2 - x 1, x 0 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact hi
  set xi := ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫ with hxi
  have hxi0 : 0 ≤ xi := div_nonneg_of_nonpos hi' hBC.le
  have hz2xi : ⟪x 2 - x 1, Tp x (0, xi)⟫ = 0 := by
    have e : xi * ⟪x 2 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 0 - x 1⟫ := by
      rw [hxi]; exact div_mul_cancel₀ _ hBC.ne
    rw [tp0_101t]; linarith
  by_contra hneg; push Not at hneg
  have L1 := g3_01J c
  set G2 := ⟪x 3 - x 2, x 6 - x 1⟫ with hG2
  have eL : ∀ a b : ℝ, ⟪x 3 - x 2, Tp x (0, a)⟫ = ⟪x 3 - x 2, Tp x (0, b)⟫ + (a - b) * G2 := by
    intro a b; rw [tpi_101t, tpi_101t]; simp only; ring
  have hG : 0 < G2 := by
    have := eL 1 xi
    have h1 : 0 < (1 - xi) * G2 := by nlinarith
    exact pos_of_mul_pos_right h1 (sub_pos.2 hxi1).le
  set xst := xi - ⟪x 3 - x 2, Tp x (0, xi)⟫ / G2 with hxst
  have hq1 : xi < xst := by
    have : 0 < -⟪x 3 - x 2, Tp x (0, xi)⟫ / G2 := div_pos (by linarith) hG
    rw [hxst]; linarith [neg_div G2 ⟪x 3 - x 2, Tp x (0, xi)⟫]
  have hq2 : xst < 1 := by
    have e : G2 * (xst - xi) = -⟪x 3 - x 2, Tp x (0, xi)⟫ := by
      rw [hxst]; field_simp; ring
    have := eL 1 xi
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hG.le (sub_nonneg.2 hn)]
  have hgx : ⟪x 3 - x 2, Tp x (0, xst)⟫ = 0 := by
    have := eL xst xi
    have e : G2 * (xst - xi) = -⟪x 3 - x 2, Tp x (0, xi)⟫ := by
      rw [hxst]; field_simp; ring
    nlinarith
  have hx0 : 0 < xst := by linarith
  -- facet signs
  have n3A : ⟪F.N 3, x 0 - x 1⟫ = -F.f 3 (x 1) := by
    rw [F.inner_sub 3 0 1, F.zero 3 0 (by decide)]; ring
  have n3B : ⟪F.N 3, x 2 - x 1⟫ = F.f 3 (x 2) - F.f 3 (x 1) := by
    rw [F.inner_sub 3 2 1]
  have f3b := F.neg 3 2 (by decide)
  have n3C : ⟪F.N 3, x 6 - x 1⟫ = F.f 3 (x 2) - F.f 3 (x 1) := by
    have : x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) := by abel
    rw [this, inner_add_right, hVU, n3B]; ring
  have n4A : ⟪F.N 4, x 0 - x 1⟫ = -F.f 4 (x 1) := by
    rw [F.inner_sub 4 0 1, F.zero 4 0 (by decide)]; ring
  have n4C : ⟪F.N 4, x 6 - x 1⟫ = -F.f 4 (x 1) := by
    rw [F.inner_sub 4 6 1, F.zero 4 6 (by decide)]; ring
  have n2A : ⟪F.N 2, x 0 - x 1⟫ = -F.f 2 (x 1) := by
    rw [F.inner_sub 2 0 1, F.zero 2 0 (by decide)]; ring
  have f2 := F.neg 2 1 (by decide)
  have f3 := F.neg 3 1 (by decide)
  have f4 := F.neg 4 1 (by decide)
  have hC6 := n6C_nonpos_101s c hVU hp he
  have hA6 := (n6A_pos_101s c hQ hC6).1
  have hn2C := n2C_neg_101i c
  have hCC : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := by
    have hinj := Minimality.H24.SAT.inj_of_fac F
    have : x 6 - x 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := hinj h; exact absurd this (by decide))
    exact real_inner_self_pos.2 this
  have hj' : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0 := hj
  refine cross_101t c hQ hL hx0 ?_ ?_ ?_ ?_ ?_ ?_ hgx hG
  · rw [tp0_101t, n2A]; nlinarith [mul_nonneg hx0.le (neg_nonneg.2 hn2C.le)]
  · rw [tp0_101t, n3A, n3C]; nlinarith
  · rw [tp0_101t, n4A, n4C]; nlinarith
  · rw [tp0_101t]; nlinarith [mul_nonneg hx0.le (neg_nonneg.2 hC6)]
  · have e : ⟪x 2 - x 1, Tp x (0, xst)⟫ = ⟪x 2 - x 1, Tp x (0, xi)⟫ + (xst - xi) * ⟪x 2 - x 1, x 6 - x 1⟫ := by
      rw [tp0_101t, tp0_101t]; ring
    rw [e, hz2xi]
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hq1) hBC]
  · rw [tp0_101t]
    have : ⟪x 6 - x 1, x 0 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact hj'
    nlinarith [mul_pos hx0 hCC]

/-! (10) the ratio argument along `z2 = 0` -/

theorem gramdet_101t (x : Fin 7 → ℝ³) :
    q83A x * (q83B x * q83C x - q83BC x ^ 2) - q83AB x * (q83AB x * q83C x - q83AC x * q83BC x) +
      q83AC x * (q83AB x * q83BC x - q83B x * q83AC x) =
    Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ^ 2 := by
  unfold q83A q83B q83C q83AB q83AC q83BC
  simp only [Minimality.det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial, PiLp.sub_apply]
  ring

/-- pure real ratio lemma: `z3(0) >= 0` on the line `z2 = 0` propagates to `z3(y) > 0`, `y > 0` -/
theorem ratio_101t (a ab ac bb bc cc r y : ℝ) (ha : 0 < a) (hbb : 0 < bb) (hab : ab ≤ 0) (hac : ac ≤ 0) (hbc : bc < 0)
    (hr : 0 < r) (hy : 0 < y)
    (hdet : 0 < a * (bb * cc - bc ^ 2) - ab * (ab * cc - ac * bc) + ac * (ab * bc - bb * ac))
    (H0 : 0 ≤ (-a + 0 * ab + (ab / bc) * ac) + r * (-ac + 0 * bc + (ab / bc) * cc)) :
    0 < (-a + y * ab + ((ab - y * bb) / bc) * ac) + r * (-ac + y * bc + ((ab - y * bb) / bc) * cc) := by
  set xi := ab / bc with hxi
  set xs := (ab - y * bb) / bc with hxs
  have hk : 0 < -bc := neg_pos.2 hbc
  have hxi0 : 0 ≤ xi := div_nonneg_of_nonpos hab hbc.le
  set u0 := -ac + 0 * bc + xi * cc with hu0
  set w0 := a - 0 * ab - xi * ac with hw0
  set u := -ac + y * bc + xs * cc with hu
  set w := a - y * ab - xs * ac with hw
  have hw0pos : 0 < w0 := by
    have : 0 ≤ xi * (-ac) := mul_nonneg hxi0 (neg_nonneg.2 hac)
    rw [hw0]; nlinarith
  have hxs0 : 0 ≤ xs := by
    rw [hxs]; apply div_nonneg_of_nonpos _ hbc.le
    nlinarith [mul_pos hy hbb]
  have key : (u * w0 - u0 * w) * (-bc) = y * (a * (bb * cc - bc ^ 2) - ab * (ab * cc - ac * bc) +
      ac * (ab * bc - bb * ac)) := by
    have hbc0 : bc ≠ 0 := hbc.ne
    rw [hu, hw, hu0, hw0, hxs, hxi]; field_simp; ring
  have hwpos : 0 < w := by
    rw [hw]; nlinarith [mul_nonneg hy.le (neg_nonneg.2 hab), mul_nonneg hxs0 (neg_nonneg.2 hac)]
  have hkey : 0 < u * w0 - u0 * w := by
    have : 0 < (u * w0 - u0 * w) * (-bc) := by rw [key]; exact mul_pos hy hdet
    exact pos_of_mul_pos_left this hk.le
  have e : w0 * (r * u - w) = w * (r * u0 - w0) + r * (u * w0 - u0 * w) := by ring
  have h0' : 0 ≤ r * u0 - w0 := by rw [hu0, hw0]; linarith
  have : 0 < w0 * (r * u - w) := by
    rw [e]; nlinarith [mul_nonneg hwpos.le h0', mul_pos hr hkey]
  have : 0 < r * u - w := pos_of_mul_pos_right this hw0pos.le
  rw [hu, hw] at this
  linarith
section a101u
open Minimality.A91 (tp_inner z6_gram z2_gram)
open Minimality.A90 (Tw Tw_eq nTw L0')

/-! ## a101u: GAP 4, `z2end <= 0` branch -- assembly -/

/-- `G2 = <x3 - x2, x6 - x1> > 0` (A109: `Q/Z + lam (Y + k)`), via the `W, I, E` Gram frame. -/
theorem G2_pos_101u (c : WCtx x F s t) : 0 < ⟪x 3 - x 2, x 6 - x 1⟫ := by
  have a := scA_of_c c
  have hv : ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 2 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) + (-(sdOf x).h) • (x 6 - x 2) := by
    have := WallEdges.Wv_rep F
    simp only [sdOf, pp]
    rw [this]; module
  have hC : ((sdOf x).p + (sdOf x).m + (sdOf x).h) • (x 6 - x 1) =
      (1:ℝ) • WallEdges.Wv x + (-(sdOf x).p) • (x 0 - x 2) +
        (((sdOf x).p + (sdOf x).m + (sdOf x).h) - (sdOf x).h) • (x 6 - x 2) := by
    have e : x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) := by abel
    rw [e, smul_add, hv]; module
  have hx32 : x 3 - x 2 = (1:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (WallEdges.lam x) • (x 6 - x 2) := by
    unfold WallEdges.Wv; module
  have hZ : ((sdOf x).p + (sdOf x).m + (sdOf x).h) * ⟪x 3 - x 2, x 6 - x 1⟫ =
      QQ x + WallEdges.lam x * DD x * ((sdOf x).p * (1 - th x) + (sdOf x).m) := by
    rw [← real_inner_smul_right, hC, hx32, gI F, dlt_zero_c c, hcDD_g c]
    simp only [sdOf, pp]
    ring
  have hD := DD_pos F
  have hQD : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  have hQp := Qpos_101f c
  have hl : 0 < WallEdges.lam x := by have := a.hm; have := a.hmL; show 0 < (sdOf x).lam; linarith
  have hθ : th x = (sdOf x).θ := rfl
  have hσ : 0 < 1 - (sdOf x).θ := by linarith [a.hθ1]
  have hZp : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a.hp, a.hm, a.hh]
  have hpos : 0 < QQ x + WallEdges.lam x * DD x * ((sdOf x).p * (1 - th x) + (sdOf x).m) := by
    rw [hθ, hQD]
    have := mul_pos (mul_pos hl hD) (add_pos (mul_pos a.hp hσ) a.hm)
    nlinarith [mul_pos hQp hD]
  rw [← hZ] at hpos
  exact pos_of_mul_pos_right hpos hZp.le

/-- `z3 >= 0` at the `z2 = 0` point of the line `y = 0`: transition lemma (8) for `xi < 1`, slope bound else. -/
theorem z3_T0_101u (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1) (he : oblX2 x 5 ≤ oblX2 x 3)
    (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0) :
    0 ≤ ⟪x 3 - x 2, Tp x (0, ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫)⟫ := by
  by_cases hxi : ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫ < 1
  · exact trans_101t c hQ hVU hp he hBC hxi
  · push Not at hxi
    have G2 := G2_pos_101u c
    have L1 := g3_01J c
    have e : ⟪x 3 - x 2, Tp x (0, ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫)⟫ =
        ⟪x 3 - x 2, Tp x (0, 1)⟫ +
          (⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫ - 1) * ⟪x 3 - x 2, x 6 - x 1⟫ := by
      rw [tpi_101t, tpi_101t]; simp only; ring
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 hxi) G2.le]

/-- depth relative to corner 2 for a vertex with `Yf v 0 = 1` -/
theorem depth_101u (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (h : Yf x v 0 = 1) (R : ℝ³) :
    ⟪x v - x 2, R⟫ = ⟪x 0 - x 1, R⟫ + (Yf x v 1 - 1) * ⟪x 2 - x 1, R⟫ + Yf x v 2 * ⟪x 6 - x 1, R⟫ := by
  have e : x v - x 2 = (Yf x v 0) • (x 0 - x 1) + (Yf x v 1 - 1) • (x 2 - x 1) + Yf x v 2 • (x 6 - x 1) := by
    have := B17Bridge.hxY F v
    rw [show x v - x 2 = (x v - x 1) - (x 2 - x 1) by abel, this]; module
  rw [e, h]
  simp only [inner_add_left, real_inner_smul_left, one_mul]

/-- (10): `z3, z4 > 0` at `Tp (l, xs0)` (`z2 = 0`) -/
theorem d34_101u (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1) (he : oblX2 x 5 ≤ oblX2 x 3)
    (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0) {xs0 : ℝ}
    (hzz : ⟪x 2 - x 1, Tp x (l96J x, xs0)⟫ = 0) (d6 : 0 < ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫) :
    0 < ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ ∧ 0 < ⟪x 4 - x 2, Tp x (l96J x, xs0)⟫ := by
  have hl := l96_posJ c hQ
  obtain ⟨gAB, gAC, hab, hac, hbc0, ha, hb, hcc⟩ := gm_pos83_c c
  have hp1 : Yf x 3 0 = 1 := by rw [hp3_96'J F]; exact hp
  have h4a : Yf x 4 0 = 1 := by
    obtain ⟨y40, -, -⟩ := Minimality.TailK1aClose.yf_obl F 4
    rw [y40]; exact (vu_basic_101l c hVU hp).1
  have hr : 0 < Yf x 3 2 := (O38Pencil.yf_pos' F 3 (Or.inl rfl)).2.2
  have hcr : Yf x 3 2 ≤ Yf x 4 2 := by
    obtain ⟨-, -, y32⟩ := Minimality.TailK1aClose.yf_obl F 3
    obtain ⟨-, -, y42⟩ := Minimality.TailK1aClose.yf_obl F 4
    rw [y32, y42]; exact c_ge_r_101p c hVU hp hQ
  have hdet : 0 < q83A x * (q83B x * q83C x - q83BC x ^ 2) - q83AB x * (q83AB x * q83C x - q83AC x * q83BC x) +
      q83AC x * (q83AB x * q83BC x - q83B x * q83AC x) := by
    have hne := Minimality.T24.FacetCap.frameJ_ne F
    rw [gramdet_101t]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  have gA : ∀ q : ℝ × ℝ, ⟪x 0 - x 1, Tp x q⟫ = -q83A x + q.1 * q83AB x + q.2 * q83AC x := by
    intro q; rw [tp_inner]; rfl
  have gC := z6_gram x
  have gB := z2_gram x
  -- H0 at the point (0, ab/bc)
  have H0' := z3_T0_101u c hQ hVU hp he hBC
  have hxi : ⟪x 2 - x 1, x 0 - x 1⟫ / ⟪x 2 - x 1, x 6 - x 1⟫ = q83AB x / q83BC x := by
    rw [real_inner_comm (x 0 - x 1) (x 2 - x 1)]; rfl
  rw [hxi] at H0'
  have hz0 : ⟪x 2 - x 1, Tp x (0, q83AB x / q83BC x)⟫ = 0 := by
    rw [gB]; simp only
    have : q83BC x ≠ 0 := hBC.ne
    field_simp; ring
  rw [depth_101u F 3 hp1, hz0, gA, gC] at H0'
  simp only at H0'
  have H0 : 0 ≤ (-q83A x + 0 * q83AB x + (q83AB x / q83BC x) * q83AC x) +
      Yf x 3 2 * (-q83AC x + 0 * q83BC x + (q83AB x / q83BC x) * q83C x) := by linarith
  have hxs0 : xs0 = (q83AB x - l96J x * q83B x) / q83BC x := by
    have e2 := gB (l96J x, xs0)
    rw [hzz] at e2
    simp only at e2
    have : q83BC x ≠ 0 := hBC.ne
    field_simp; linarith
  have R3 := ratio_101t (q83A x) (q83AB x) (q83AC x) (q83B x) (q83BC x) (q83C x) (Yf x 3 2) (l96J x)
    ha hb hab hac hBC hr hl hdet H0
  have e3 : ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ = (-q83A x + l96J x * q83AB x + xs0 * q83AC x) +
      Yf x 3 2 * (-q83AC x + l96J x * q83BC x + xs0 * q83C x) := by
    rw [depth_101u F 3 hp1, hzz, gA, gC]; simp only; ring
  have hz3 : 0 < ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ := by
    rw [e3, hxs0]; linarith
  refine ⟨hz3, ?_⟩
  have hC6 : ⟪x 6 - x 1, Tp x (l96J x, xs0)⟫ = ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫ := by
    have : x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) := by abel
    rw [this, inner_add_left, hzz, add_zero]
  have e4 : ⟪x 4 - x 2, Tp x (l96J x, xs0)⟫ = ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫ +
      (Yf x 4 2 - Yf x 3 2) * ⟪x 6 - x 1, Tp x (l96J x, xs0)⟫ := by
    rw [depth_101u F 4 h4a, depth_101u F 3 hp1, hzz]; ring
  rw [e4, hC6]
  nlinarith [mul_nonneg (sub_nonneg.2 hcr) d6.le]

/-- signs of facets 2,3,4 at `Tp (l, xs0)` (copy of `signs96J` with `endpoint_signs_101s`) -/
theorem signs101u (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1) (he : oblX2 x 5 ≤ oblX2 x 3)
    {xs0 : ℝ} (h0 : 0 < xs0) (h1 : xs0 ≤ xV96J x) :
    ⟪F.N 2, Tp x (l96J x, xs0)⟫ < 0 ∧ ⟪F.N 3, Tp x (l96J x, xs0)⟫ < 0 ∧
    ⟪F.N 4, Tp x (l96J x, xs0)⟫ ≤ 0 := by
  have a := scA_of_c c
  have hC := n6C_nonpos_101s c hVU hp he
  have hlam : 0 < (sdOf x).lam := lt_of_lt_of_le a.hm a.hmL
  have hG := G4_pos_101s c hQ (by rw [hp]; linarith)
  obtain ⟨en3, en4, -, -, -, -, en2, -⟩ := endpoint_signs_101s c (n6Tw_le_101s c hQ hp hC) hQ hG
  have hpp := hxs_pos96J c hQ
  have V2 : ⟪F.N 2, Tp x (l96J x, xV96J x)⟫ < 0 := by
    rw [inner_Tw_Tp96J c hQ] at en2; exact neg_of_mul_neg_right en2 hpp.le
  have V3 : ⟪F.N 3, Tp x (l96J x, xV96J x)⟫ < 0 := by
    rw [inner_Tw_Tp96J c hQ] at en3; exact neg_of_mul_neg_right en3 hpp.le
  have V4 : ⟪F.N 4, Tp x (l96J x, xV96J x)⟫ ≤ 0 := by
    rw [inner_Tw_Tp96J c hQ] at en4
    have : (1 - (sdOf x).p * L0' (sdOf x)) * ⟪F.N 4, Tp x (l96J x, xV96J x)⟫ = 0 := en4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hpp.ne'
    · exact h.le
  exact ⟨(line_neg96J c hQ 2 (Or.inl rfl) h0 h1 V2.le).2 V2, (line_neg96J c hQ 3 (Or.inr (Or.inl rfl)) h0 h1 V3.le).2 V3,
    (line_neg96J c hQ 4 (Or.inr (Or.inr rfl)) h0 h1 V4).1⟩

/-- `n6 <= 0` along the whole line `y = l`, `xs > 0` (key identity `p n6(Tp(l,xs)) = (r + p xs) n6(C)`) -/
theorem n6le_101u (c : WCtx x F s t) (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1)
    (he : oblX2 x 5 ≤ oblX2 x 3) {xs : ℝ} (h0 : 0 < xs) :
    ⟪F.N 6, Tp x (l96J x, xs)⟫ ≤ 0 := by
  have a := scA_of_c c
  have hC := n6C_nonpos_101s c hVU hp he
  have hrel : (sdOf x).p * ⟪F.N 6, x 0 - x 1⟫ + (1 - ((sdOf x).lam - (sdOf x).m)) * ⟪F.N 6, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪F.N 6, x 6 - x 1⟫ = ⟪F.N 6, x 2 - x 1⟫ := by
    have e := congrArg (fun w => ⟪F.N 6, w⟫) (B17Bridge.hxY F 3)
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 6 3 1, F.zero 6 3 (by decide)] at e
    have eB : ⟪F.N 6, x 2 - x 1⟫ = 0 - F.f 6 (x 1) := by rw [F.inner_sub 6 2 1, F.zero 6 2 (by decide)]
    rw [hp3_96'J F, hq3_96'J F] at e
    linarith
  have hr : 0 < Yf x 3 2 := (O38Pencil.yf_pos' F 3 (Or.inl rfl)).2.2
  have hpl : (sdOf x).p * l96J x = (sdOf x).lam - (sdOf x).m := by
    unfold l96J; have := a.hp.ne'; field_simp
  have key : (sdOf x).p * ⟪F.N 6, Tp x (l96J x, xs)⟫ = (Yf x 3 2 + (sdOf x).p * xs) * ⟪F.N 6, x 6 - x 1⟫ := by
    rw [tp_inner]; simp only
    linear_combination (-1) * hrel + ⟪F.N 6, x 2 - x 1⟫ * hpl
  have hpos : 0 < Yf x 3 2 + (sdOf x).p * xs := by nlinarith [mul_pos a.hp h0]
  by_contra hn; push Not at hn
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le hC, mul_pos a.hp hn]

/-- `robUniLex_four` for arbitrary second and third components (strict first components) -/
theorem robUniLex_four' (z : ZMod 4 → ℝ × ℝ × ℝ) (h1 : (z 3).1 < (z 0).1) (h2 : (z 0).1 < (z 1).1)
    (h3 : (z 3).1 < (z 2).1) : RobUniLex z := by
  have hK : ∀ i j, Minimality.A91.Kk4 i j → (z i).1 < (z j).1 := by
    intro i j h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  intro B b c d' hb hbc hcd hd
  have := Minimality.A91.table4 B b (by omega) c (by omega) d' hd hb hbc hcd
  have key : ∀ i j, Minimality.A91.Kk4 i j → LexLt3 (z i) (z j) := fun i j h => Or.inl (sub_pos.2 (hK i j h))
  rcases this with h | h | h | h
  · exact Or.inl (key _ _ h)
  · exact Or.inr (Or.inl (key _ _ h))
  · exact Or.inr (Or.inr (Or.inl (key _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (key _ _ h)))

/-- closer (c) with `n6 <= 0`: secondary `-A` (`n6(A) > 0`) resolves a tie at facet 6 -/
theorem closer_c101u (c : WCtx x F s t) (q : ℝ × ℝ) (hX : 0 < q.2) (hY : 0 < q.1)
    (n2 : ⟪F.N 2, Tp x q⟫ < 0) (n3 : ⟪F.N 3, Tp x q⟫ < 0) (n4 : ⟪F.N 4, Tp x q⟫ < 0)
    (n6 : ⟪F.N 6, Tp x q⟫ ≤ 0) (n8 : ⟪F.N 8, Tp x q⟫ < 0)
    (z2 : 0 < ⟪x 2 - x 1, Tp x q⟫) (z3 : 0 < ⟪x 3 - x 2, Tp x q⟫) (z6 : 0 < ⟪x 6 - x 2, Tp x q⟫)
    (hA6 : 0 < ⟪F.N 6, x 0 - x 1⟫) : Gen.LexAny F := by
  have hW : Tp x q = -(1:ℝ) • (x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1) := by simp [Tp]
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F one_pos hY hX
    (A581.n7_tilt F (B17Bridge.w_pos c.N.1)) hW
  refine ⟨4, inferInstance, rim2361J, {5, 7}, {0, 1, 2, 3, 4, 6, 8}, Tp x q, -(x 0 - x 1), 0, by norm_num,
    rim2361_injJ, by decide, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl n5
    · exact Or.inl n7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · rcases n6.lt_or_eq with h | h
      · exact Or.inl (by linarith)
      · refine Or.inr ⟨by linarith, Or.inl ?_⟩
        rw [inner_neg_right]; linarith
    · exact Or.inl (by linarith)
  · refine robUniLex_four' _ ?_ ?_ ?_
    · simp only [inner_sub_left] at z2
      show ⟪x 1, Tp x q⟫ < ⟪x 2, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z3
      show ⟪x 2, Tp x q⟫ < ⟪x 3, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z2 z6
      show ⟪x 1, Tp x q⟫ < ⟪x 6, Tp x q⟫
      linarith

/-- glue (copy of `split_of_tstar96J` with `n6 <= 0`): strict depths at `T* = Tp (l, xs0)` give a split -/
theorem split_of_tstar101t (c : WCtx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    {xs0 : ℝ} (hxs : 0 < xs0) (hBC : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz2 : ⟪x 2 - x 1, Tp x (l96J x, xs0)⟫ = 0)
    (n2 : ⟪F.N 2, Tp x (l96J x, xs0)⟫ < 0) (n3 : ⟪F.N 3, Tp x (l96J x, xs0)⟫ < 0)
    (n4 : ⟪F.N 4, Tp x (l96J x, xs0)⟫ ≤ 0)
    (n6 : ∀ xs : ℝ, 0 < xs → ⟪F.N 6, Tp x (l96J x, xs)⟫ ≤ 0)
    (hA6 : 0 < ⟪F.N 6, x 0 - x 1⟫)
    (d3 : 0 < ⟪x 3 - x 2, Tp x (l96J x, xs0)⟫) (d4 : 0 < ⟪x 4 - x 2, Tp x (l96J x, xs0)⟫)
    (d6 : 0 < ⟪x 6 - x 2, Tp x (l96J x, xs0)⟫) : Gen.SplitAny F := by
  have hL : ¬ Gen.LexAny F := c.N.1.2.1.1.2.2.2.1
  have hlpos : 0 < l96J x := div_pos (lm_pos_g c hQ) (scA_of_c c).hp
  obtain ⟨r23, hq, r34⟩ := rises96J c hQ
  have hA4 : 0 ≤ ⟪F.N 4, x 0 - x 1⟫ := by
    rw [F.inner_sub 4 0 1, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]
  have c8 : 0 < ⟪F.N 8, x 6 - x 1⟫ := by
    rw [F.inner_sub 8 6 1, F.zero 8 6 (by decide)]; linarith [F.neg 8 1 (by decide)]
  have c4 : 0 < ⟪F.N 4, x 6 - x 1⟫ := by
    rw [F.inner_sub 4 6 1, F.zero 4 6 (by decide)]; linarith [F.neg 4 1 (by decide)]
  have hev : ∀ᶠ ε in nhds (0:ℝ), 0 < xs0 - ε ∧ ⟪F.N 2, Tp x (l96J x, xs0 - ε)⟫ < 0 ∧
      ⟪F.N 3, Tp x (l96J x, xs0 - ε)⟫ < 0 ∧
      0 < ⟪x 3 - x 2, Tp x (l96J x, xs0 - ε)⟫ ∧ 0 < ⟪x 4 - x 2, Tp x (l96J x, xs0 - ε)⟫ ∧
      0 < ⟪x 6 - x 2, Tp x (l96J x, xs0 - ε)⟫ := by
    have cont : ∀ v : ℝ³, Continuous fun ε : ℝ => ⟪v, Tp x (l96J x, xs0 - ε)⟫ := by
      intro v; simp only [tp_inner]; fun_prop
    have e1 : ∀ v : ℝ³, ⟪v, Tp x (l96J x, xs0)⟫ < 0 → ∀ᶠ ε in nhds (0:ℝ), ⟪v, Tp x (l96J x, xs0 - ε)⟫ < 0 :=
      fun v h => ((cont v).tendsto 0).eventually_lt_const (by simpa using h)
    have e2 : ∀ v : ℝ³, 0 < ⟪v, Tp x (l96J x, xs0)⟫ → ∀ᶠ ε in nhds (0:ℝ), 0 < ⟪v, Tp x (l96J x, xs0 - ε)⟫ :=
      fun v h => ((cont v).tendsto 0).eventually_const_lt (by simpa using h)
    have e0 : ∀ᶠ ε in nhds (0:ℝ), 0 < xs0 - ε :=
      ((continuous_const.sub continuous_id).tendsto 0).eventually_const_lt (by simpa using hxs)
    exact e0.and ((e1 _ n2).and ((e1 _ n3).and ((e2 _ d3).and ((e2 _ d4).and (e2 _ d6)))))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hat : ∀ ε : ℝ, 0 < ε → ε < δ →
      0 < xs0 - ε ∧ ⟪F.N 2, Tp x (l96J x, xs0 - ε)⟫ < 0 ∧ ⟪F.N 3, Tp x (l96J x, xs0 - ε)⟫ < 0 ∧
      ⟪F.N 4, Tp x (l96J x, xs0 - ε)⟫ < 0 ∧ ⟪F.N 6, Tp x (l96J x, xs0 - ε)⟫ ≤ 0 ∧
      0 < ⟪x 2 - x 1, Tp x (l96J x, xs0 - ε)⟫ ∧ 0 < ⟪x 3 - x 2, Tp x (l96J x, xs0 - ε)⟫ ∧
      0 < ⟪x 4 - x 2, Tp x (l96J x, xs0 - ε)⟫ ∧ 0 < ⟪x 6 - x 2, Tp x (l96J x, xs0 - ε)⟫ := by
    intro ε hε hεδ
    obtain ⟨h0, h2, h3, g3, g4, g6⟩ := hball (y := ε) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    refine ⟨h0, h2, h3, ?_, n6 _ h0, ?_, g3, g4, g6⟩
    · rw [tp_sub96J]; nlinarith
    · rw [tp_sub96J, hz2]; nlinarith
  have hn8 : ∀ ε : ℝ, ⟪F.N 8, Tp x (l96J x, xs0 - ε)⟫ = ⟪F.N 8, Tp x (l96J x, xs0)⟫ - ε * ⟪F.N 8, x 6 - x 1⟫ :=
    fun ε => tp_sub96J x _ _ _ ε
  have split_at : ∀ ε : ℝ, 0 < ε → ε < δ → 0 < ⟪F.N 8, Tp x (l96J x, xs0 - ε)⟫ → Gen.SplitAny F := by
    intro ε hε hεδ h8
    obtain ⟨h0, h2, h3, h4, h6, z2, z3, z4, z6⟩ := hat ε hε hεδ
    exact split12346n_le_101s F c.N.1 hA4 hA6 (xs := 1) (y := l96J x) (f := xs0 - ε) one_pos hlpos h0
      (R := Tp x (l96J x, xs0 - ε)) (by simp [Tp]) h2 h3 h4.le h6 h8 z2 z3 z4 z6 r23 hq r34
  by_cases h8 : ⟪F.N 8, Tp x (l96J x, xs0 - δ / 2)⟫ < 0
  · exfalso
    obtain ⟨h0, h2, h3, h4, h6, z2, z3, z4, z6⟩ := hat (δ / 2) (by linarith) (by linarith)
    exact hL (closer_c101u c _ h0 hlpos h2 h3 h4 h6 h8 z2 z3 z6 hA6)
  · push Not at h8
    refine split_at (δ / 4) (by linarith) (by linarith) ?_
    rw [hn8] at h8 ⊢
    nlinarith [mul_pos hδ c8]

/-- GAP 4, `z2end <= 0` branch (A109 1c-1e) -/
theorem vu_z2nonpos_101u (c : WCtx x F s t) (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1)
    (he : oblX2 x 5 ≤ oblX2 x 3) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hz : z2end (sdOf x) ≤ 0) : Gen.SplitAny F := by
  have hz2 := z2_nonpos_g c hz
  have hBC := bc_neg96J c hQ hz2
  obtain ⟨xs0, h0, h1, hzz⟩ := exists_xs0_96J c hQ hz2
  have hC := n6C_nonpos_101s c hVU hp he
  have hA6 := (n6A_pos_101s c hQ hC).1
  obtain ⟨n2, n3, n4⟩ := signs101u c hQ hVU hp he h0 h1
  have d6 := d6_96J c hQ hBC hzz
  obtain ⟨d3, d4⟩ := d34_101u c hQ hVU hp he hBC hzz d6
  exact split_of_tstar101t c hQ h0 hBC hzz n2 n3 n4 (fun xs hxs => n6le_101u c hVU hp he hxs) hA6 d3 d4 d6

end a101u

/-- GAP 4, `z2end <= 0` branch (A109 1c-1e): see `vu_z2nonpos_101u` -/
theorem vu_z2nonpos_101s (c : WCtx x F s t) (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1)
    (he : oblX2 x 5 ≤ oblX2 x 3) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hz : z2end (sdOf x) ≤ 0) : Gen.SplitAny F := vu_z2nonpos_101u c hVU hp he hQ hz

/-- GAP 4 (A92 3b second half): with `Q <= lam (theta - lam)` and `J6 <= 0`, `p = 1`, `s < 1`: `z2end > 0` gives
`G4 > 0` (`G4_pos_of_p_ge_g`, needs only `hQ`, `p >= η`) and then `split_z2pos_g`; `z2end <= 0`: (3) holds strictly
(`D4 h <= d0 h <= h <= η < 1 <= R = p R`), then `finish_g`/`D_bound_g`.  The ported `split_z2pos_g`/`finish_g` take
`1 <= t` only through `M6_nonpos_g : n6 (x4 - x0) <= 0` (inside `n6Tw_g`); for `V = U, p = 1` this must be replaced by
the sign of `n6 (M) = b + J6 c` (A92 2c: "inside, n6 < 0").  Open: `hM6`. -/
theorem vu_p_one_le_core_g (c : WCtx x F s t) (hs : s < 1) (ht : t < 1) (ha : oblX0 x 4 ≤ 1)
    (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1) (he : oblX2 x 5 ≤ oblX2 x 3)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) : Gen.SplitAny F := by
  by_cases hz : 0 < z2end (sdOf x)
  · exact vu_z2pos_101s c hVU hp he hQ hz
  · exact vu_z2nonpos_101s c hVU hp he hQ (not_lt.1 hz)

/-- `V = U`, `p = 1`, `e <= q` (A92 1b, 3b incl. the parallel-edge exception at `J6 = 0`) -/
theorem vu_p_one_le (c : WCtx x F s t) (hs : s < 1) (ht : t < 1) (ha : oblX0 x 4 ≤ 1)
    (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) (hp : (sdOf x).p = 1) (he : oblX2 x 5 ≤ oblX2 x 3) :
    Gen.SplitAny F := by
  have hQ := vu_p_one_le_Q_g c hs ht ha hVU hp he
  exact vu_p_one_le_core_g c hs ht ha hVU hp he hQ
/-! ## The residue -/

/-- the `[hypothesis]` residue of A98 sec. 3 (not proved): five claims, all of the form "`SplitAny F` at the
residual wall points" (the first one scalar). -/
def ResRefl7 : Prop :=
  -- t >= 1, positive endpoint, p < η: test (2)
  (∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), WCtx x F s t → 1 ≤ t →
      0 < z2end (sdOf x) → (sdOf x).p < 1 - (sdOf x).lam → 0 < G4 (sdOf x)) ∧
  -- t >= 1, nonpositive endpoint, D4 h > p R
  (∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), WCtx x F s t → 1 ≤ t →
      z2end (sdOf x) ≤ 0 → (sdOf x).p * (sdOf x).R < (sdOf x).D4 * (sdOf x).h → Gen.SplitAny F) ∧
  -- 3b: p < η v
  (∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), W3 x F s t →
      (sdOf x).p < (1 - (sdOf x).lam) * (sdOf x).v → Gen.SplitAny F) ∧
  -- 3b: p >= η v, V = 0, e <= q
  (∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), W3 x F s t →
      V3 x F = 0 → oblX2 x 5 ≤ oblX2 x 3 → Gen.SplitAny F) ∧
  -- 3b: p >= η v, V < 0, z3 = z4 = z6 at M, (x4 - C).N = 0
  (∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), W3 x F s t →
      V3 x F < 0 → zM x 3 = zM x 4 → zM x 4 = zM x 6 → ⟪x 4 - x 6, x 5 - x 0⟫ = 0 → Gen.SplitAny F)

/-- 3b, `V < U`, assembled from the lemmas above -/
theorem w3_split (h : ResRefl7) (c : W3 x F s t) : Gen.SplitAny F := by
  obtain ⟨-, -, h3, h4, h5⟩ := h
  by_cases hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p
  · -- V sign
    rcases lt_trichotomy (V3 x F) 0 with hV | hV | hV
    · rcases lt_trichotomy (zM x 4) (zM x 6) with hz | hz | hz
      · exact split_Vneg_lt c hp hV hz
      · by_cases hN : ⟪x 4 - x 6, x 5 - x 0⟫ = 0
        · by_cases h3' : zM x 3 = zM x 4
          · exact h5 x F s t c hV h3' hz hN
          · exact split_Vneg_tie_z3 c hp hV hz h3'
        · exact split_Vneg_tie_ne c hp hV hz hN
      · exact split_Vneg_gt c hp hV hz
    · by_cases he : oblX2 x 3 < oblX2 x 5
      · exact split_Vzero c hp hV he
      · exact h4 x F s t c hV (not_lt.1 he)
    · exact split_Vpos c hp hV
  · exact h3 x F s t c (not_le.1 hp)

/-- `V = U`, `a <= 1` stratum -/
theorem vu_split (c : WCtx x F s t) (hs : s < 1) (ht : t < 1) (ha : oblX0 x 4 ≤ 1)
    (hVU : ⟪F.N 3, x 6 - x 2⟫ = 0) : Gen.SplitAny F := by
  have hp := vu_p_le_one c hs ht ha hVU
  rcases hp.lt_or_eq with hp | hp
  · exact vu_p_lt c hs ht ha hVU hp
  · by_cases he : oblX2 x 5 ≤ oblX2 x 3
    · exact vu_p_one_le c hs ht ha hVU hp he
    · exact vu_p_one_gt c hs ht ha hVU hp (not_le.1 he)

/-! ## Assembly -/

theorem resRefl6_of (h : ResRefl7) : A92.ResRefl6 := by
  intro x F s t hN hC h12 hS hd hχ hV hor
  have c : WCtx x F s t := ⟨hN, hC, h12, hd, hχ, hV⟩
  suffices hsp : Gen.SplitAny F from A48b.noSplit_of_dom F hN.1 hsp
  by_cases hs : 1 ≤ s
  · exact branch_s_ge c hs
  · by_cases ht : 1 ≤ t
    · -- t >= 1
      by_cases hz : 0 < z2end (sdOf x)
      · refine branch_t_pos c ht hz ?_
        by_cases hp : 1 - (sdOf x).lam ≤ (sdOf x).p
        · exact G4_of_p_ge c ht hz hp
        · exact h.1 x F s t c ht hz (not_le.1 hp)
      · push Not at hz
        by_cases hD : (sdOf x).D4 * (sdOf x).h ≤ (sdOf x).p * (sdOf x).R
        · exact branch_t_neg c ht hz hD
        · exact h.2.1 x F s t c ht hz (not_le.1 hD)
    · push Not at hs ht
      have ha : oblX0 x 4 ≤ 1 := by
        rcases hor with h | h | h
        · exact h
        · exact absurd h (not_le.2 hs)
        · exact absurd h (not_le.2 ht)
      rcases hV.lt_or_eq with hlt | heq
      · exact w3_split h ⟨c, hs, ht, ha, hlt⟩
      · exact vu_split c hs ht ha heq


/-! ## 101h: claim 5 (stratum (ii), `V < 0`, `z4 = z6` at `M`, `(x4 - x6).N = 0`) -/

theorem det3_prop_101h (ν A M N e : ℝ³) (hM : ⟪ν, M⟫ = 0) (hN : ⟪ν, N⟫ = 0) :
    ⟪ν, A⟫ * det3 e M N = det3 A M N * ⟪ν, e⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hM hN ⊢
  simp only [det3_expand]
  linear_combination ((N 1 * e 2 - N 2 * e 1) * A 0 + (N 2 * e 0 - N 0 * e 2) * A 1 + (N 0 * e 1 - N 1 * e 0) * A 2) * hM - ((M 1 * e 2 - M 2 * e 1) * A 0 + (M 2 * e 0 - M 0 * e 2) * A 1 + (M 0 * e 1 - M 1 * e 0) * A 2) * hN

theorem det3_MM_101h (e M : ℝ³) : det3 e M M = 0 := by
  simp only [det3_expand]; ring

theorem sgn_neg_101h (nA D Δ dt ν : ℝ) (hnA : 0 < nA) (hD : Δ * D < 0) (hp : nA * dt = D * ν) (hν : 0 < ν) :
    Δ * dt < 0 := by
  by_contra h; push Not at h
  have h1 : 0 ≤ nA * (Δ * dt) := mul_nonneg hnA.le h
  have h2 : nA * (Δ * dt) = (Δ * D) * ν := by linear_combination Δ * hp
  nlinarith [mul_neg_of_neg_of_pos hD hν]

theorem sgn_pos_101h (nA D Δ dt ν : ℝ) (hnA : 0 < nA) (hD : Δ * D < 0) (hp : nA * dt = D * ν) (hν : ν < 0) :
    0 < Δ * dt := by
  by_contra h; push Not at h
  have h1 : nA * (Δ * dt) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnA.le h
  have h2 : nA * (Δ * dt) = (Δ * D) * ν := by linear_combination Δ * hp
  nlinarith [mul_pos_of_neg_of_neg hD hν]

theorem lexN_101h (σ s : ℝ) (e M N A : ℝ³) (h : 0 < σ * s * det3 e M N) :
    LexPos3 (σ * s * det3 e M M) (σ * s * det3 e M N) (σ * s * det3 e M A) :=
  Or.inr ⟨by rw [det3_MM_101h]; ring, Or.inl h⟩

theorem lexA_101h (σ s : ℝ) (e M N A : ℝ³) (h0 : σ * s * det3 e M N = 0) (h : 0 < σ * s * det3 e M A) :
    LexPos3 (σ * s * det3 e M M) (σ * s * det3 e M N) (σ * s * det3 e M A) :=
  Or.inr ⟨by rw [det3_MM_101h]; ring, Or.inr ⟨h0, h⟩⟩

def rimC : ZMod 6 → Fin 7 := ![1, 2, 5, 0, 4, 6]
theorem rimC_inj : Function.Injective rimC := by decide
def patC : Fin 9 → Bool := fun t => decide (t = 3 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8)
theorem rimC_cyc : S0xCycOK s0x_S24 rimC patC := by unfold S0xCycOK; decide

theorem rc0 : rimC 0 = 1 := by decide
theorem rc1 : rimC 1 = 2 := by decide
theorem rc2 : rimC 2 = 5 := by decide
theorem rc3 : rimC 3 = 0 := by decide
theorem rc4 : rimC 4 = 4 := by decide
theorem rc5 : rimC 5 = 6 := by decide
theorem rs0 : rimC (0 + 1) = 2 := by decide
theorem rs1 : rimC (1 + 1) = 5 := by decide
theorem rs2 : rimC (2 + 1) = 0 := by decide
theorem rs3 : rimC (3 + 1) = 4 := by decide
theorem rs4 : rimC (4 + 1) = 6 := by decide
theorem rs5 : rimC (5 + 1) = 1 := by decide

theorem rowsC : ∀ i j : ZMod 6, i ≠ 3 → (j = i ∨ j = i + 1) → j ≠ 5 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨
      (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 4) ∨ (i = 5 ∧ j = 0) := by decide

/-- `d < 1` (`1 - d = F5 (u - p)`, `u > 1 >= v >= p`) -/
theorem d_lt_one_101h (c : W3 x F s t) : oblX0 x 5 < 1 := by
  have c2 := ctx2b_of_w3_101b c
  have W := A54.wd_of A54.psiPos c.c.N
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hpv := a_le_one_iff c.c c.ha
  have ha3 : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have hom := en_om F
  have hua := en_ua W
  have hl0 := W.H.lamp
  have he := c.hVU
  have hu1 : 1 < enU x := by
    have : enU x * ⟪F.N 3, x 0 - x 2⟫ = ⟪F.N 3, x 0 - x 2⟫ - lam x * ⟪F.N 3, x 6 - x 2⟫ := by
      rw [hua, hom]
    nlinarith [mul_pos hl0 (neg_pos.2 he)]
  have r := reg2_of_101b c2
  have hvv : (sdOf x).v = enV4 x := rfl
  have hgt : pp x < enU x := by
    have h1 := r.hv0v
    have h2 := r.hv01
    rw [hvv] at h1
    linarith
  have hu : WallEdges.F5 x * enU x = 1 - WallEdges.L5 x := by unfold enU; field_simp
  have hd : oblX0 x 5 = WallEdges.L5 x + pp x * WallEdges.F5 x := by
    unfold WallEdges.L5 pp; ring
  nlinarith [mul_pos hF5 (sub_pos.2 hgt)]

theorem U_pos_101h (c : W3 x F s t) (hV : V3 x F < 0) : 0 < ⟪F.N 3, x 2 - x 1⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hα := A80.n3_tiltA F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hM3 : ⟪F.N 3, x 4 - x 0⟫ = 0 := A80.nM3 F
  have eM : ⟪F.N 3, x 4 - x 0⟫ = (oblX0 x 4 - 1) * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 4 * ⟪F.N 3, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪F.N 3, x 6 - x 1⟫ := by
    rw [A83.hrep4 F]; simp only [inner_add_right, real_inner_smul_right]
  rw [hM3] at eM
  have hV' : ⟪F.N 3, x 6 - x 1⟫ < 0 := hV
  have : 0 < oblX2 x 4 * ⟪F.N 3, x 2 - x 1⟫ := by
    nlinarith [mul_nonneg (sub_nonneg.2 c.ha) hα.le, mul_pos hc (neg_pos.2 hV')]
  exact pos_of_mul_pos_right this hb.le

theorem n3N_101h (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
  rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]; ring

/-- `Δ * det3 (A, M, N) < 0` -/
theorem hD_101h (c : W3 x F s t) :
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 4 - x 0) (x 5 - x 0) < 0 := by
  have hA : x 0 - x 1 = (1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hc := det3_cc hA (a82_repM F) (a82_repN F)
  have h1 := ce_bf_pos_101b (ctx2b_of_w3_101b c)
  have hΔ2 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  rw [hc]
  nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 h1) hΔ2]

theorem dets_101h (c : W3 x F s t) (hV : V3 x F < 0) :
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 1) (x 4 - x 0) (x 5 - x 0) < 0 ∧
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 4 - x 0) (x 5 - x 0) < 0 ∧
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 1 - x 6) (x 4 - x 0) (x 5 - x 0) < 0 ∧
    0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 4 - x 0) (x 5 - x 0) ∧
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 5) (x 4 - x 0) (x 0 - x 1) < 0 := by
  have hα := A80.n3_tiltA F
  have hD := hD_101h c
  have hM3 : ⟪F.N 3, x 4 - x 0⟫ = 0 := A80.nM3 F
  have hN3 := n3N_101h F
  have pr := fun e => det3_prop_101h (F.N 3) (x 0 - x 1) (x 4 - x 0) (x 5 - x 0) e hM3 hN3
  have hU := U_pos_101h c hV
  have hV' : ⟪F.N 3, x 6 - x 1⟫ < 0 := hV
  refine ⟨sgn_neg_101h _ _ _ _ _ hα hD (pr _) hU, sgn_neg_101h _ _ _ _ _ hα hD (pr _) ?_,
    sgn_neg_101h _ _ _ _ _ hα hD (pr _) ?_, sgn_pos_101h _ _ _ _ _ hα hD (pr _) ?_, ?_⟩
  · rw [F.inner_sub, F.zero 3 5 (by decide)]; linarith [F.neg 3 2 (by decide)]
  · have a := F.inner_sub 3 1 6
    have b := F.inner_sub 3 6 1
    rw [a]; rw [b] at hV'; linarith
  · rw [F.inner_sub, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  · have e : det3 (x 0 - x 5) (x 4 - x 0) (x 0 - x 1) = det3 (x 0 - x 1) (x 4 - x 0) (x 5 - x 0) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [e]; exact hD

theorem dz_101h : det3 (x 0 - x 5) (x 4 - x 0) (x 5 - x 0) = 0 := by
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem wA_pos_101h (c : W3 x F s t) (hV : V3 x F < 0) (hz : zM x 4 = zM x 6)
    (hN : ⟪x 4 - x 6, x 5 - x 0⟫ = 0) : 0 < ⟪x 4 - x 6, x 0 - x 1⟫ := by
  have hM3 : ⟪F.N 3, x 4 - x 0⟫ = 0 := A80.nM3 F
  have hN3 := n3N_101h F
  have hα := A80.n3_tiltA F
  have hwM : ⟪x 4 - x 6, x 4 - x 0⟫ = 0 := by
    simp only [zM] at hz; rw [inner_sub_left]; linarith
  have pw := det3_prop_101h (x 4 - x 6) (x 0 - x 1) (x 4 - x 0) (x 5 - x 0) (x 4 - x 6) hwM hN
  have p3 := det3_prop_101h (F.N 3) (x 0 - x 1) (x 4 - x 0) (x 5 - x 0) (x 4 - x 6) hM3 hN3
  have hD := hD_101h c
  have hD0 : det3 (x 0 - x 1) (x 4 - x 0) (x 5 - x 0) ≠ 0 := by
    intro h0; rw [h0] at hD; simp at hD
  have hν : 0 < ⟪F.N 3, x 4 - x 6⟫ := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have hww : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := by
    rcases (real_inner_self_nonneg (x := x 4 - x 6)).lt_or_eq with h | h
    · exact h
    · exfalso
      have : x 4 - x 6 = 0 := inner_self_eq_zero.1 h.symm
      rw [this] at hν; simp at hν
  have key : ⟪x 4 - x 6, x 0 - x 1⟫ * ⟪F.N 3, x 4 - x 6⟫ = ⟪F.N 3, x 0 - x 1⟫ * ⟪x 4 - x 6, x 4 - x 6⟫ := by
    apply mul_left_cancel₀ hD0
    linear_combination (-⟪x 4 - x 6, x 0 - x 1⟫) * p3 + ⟪F.N 3, x 0 - x 1⟫ * pw
  by_contra h; push Not at h
  nlinarith [mul_pos hα hww, mul_nonneg (neg_nonneg.2 h) hν.le]

/-- `n5 (M) >= 0`, `n7 (M) > 0` for `a <= 1` -/
theorem facs57_101h (c : W3 x F s t) :
    0 ≤ ⟪F.N 5, x 4 - x 0⟫ ∧ 0 < ⟪F.N 7, x 4 - x 0⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hx : 0 ≤ 1 - oblX0 x 4 := by linarith [c.ha]
  have hy : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hf : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hA7 := A581.n7_tilt F (B17Bridge.w_pos c.c.N.1)
  have e : ∀ k : Fin 9, ⟪F.N k, x 4 - x 0⟫ = -(1 - oblX0 x 4) * (F.f k (x 0) - F.f k (x 1)) +
      oblX2 x 4 * (F.f k (x 2) - F.f k (x 1)) + oblX6 x 4 * (F.f k (x 6) - F.f k (x 1)) := by
    intro k
    rw [a82_repM F, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub]
  constructor
  · rw [e, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
    nlinarith [mul_nonneg hx (neg_pos.2 (F.neg 5 0 (by decide))).le]
  · rw [e, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    rw [F.inner_sub] at hA7
    nlinarith [mul_nonneg hx (neg_pos.2 hA7).le, mul_pos (add_pos hy hf) (neg_pos.2 (F.neg 7 1 (by decide)))]

theorem n5N_101h (c : W3 x F s t) : 0 < ⟪F.N 5, x 5 - x 0⟫ := by
  have hd := d_lt_one_101h c
  have e : ⟪F.N 5, x 5 - x 0⟫ = (oblX0 x 5 - 1) * (F.f 5 (x 0) - F.f 5 (x 1)) +
      oblX2 x 5 * (F.f 5 (x 2) - F.f 5 (x 1)) + oblX6 x 5 * (F.f 5 (x 6) - F.f 5 (x 1)) := by
    rw [a82_repN F, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub]
  rw [e, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
  nlinarith [mul_pos (sub_pos.2 hd) (neg_pos.2 (F.neg 5 0 (by decide)))]

theorem facs268_101h (c : W3 x F s t) : ⟪F.N 2, x 4 - x 0⟫ < 0 ∧ 0 < ⟪F.N 6, x 4 - x 0⟫ ∧
    0 < ⟪F.N 8, x 4 - x 0⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hCR := c.c.N.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have ht1 := c.ht
  refine ⟨?_, ?_, ?_⟩
  · rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  · have e := congrArg (fun w => ⟪F.N 6, w⟫) hx3
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 6 3 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at e
    have hn := F.neg 6 0 (by decide)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hs.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 ht1) (neg_pos.2 hn)]
  · rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]

theorem facs_101h (c : W3 x F s t) :
    ∀ t' : Fin 9, LexPos3 (if patC t' then ⟪F.N t', x 4 - x 0⟫ else -⟪F.N t', x 4 - x 0⟫)
      (if patC t' then ⟪F.N t', x 5 - x 0⟫ else -⟪F.N t', x 5 - x 0⟫)
      (if patC t' then ⟪F.N t', x 0 - x 1⟫ else -⟪F.N t', x 0 - x 1⟫) := by
  intro t'
  have n0 : ⟪F.N 0, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)]
  have n1 : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 4 (by decide)]
  obtain ⟨n2, n6, n8⟩ := facs268_101h c
  obtain ⟨n5, n7⟩ := facs57_101h c
  have n5N := n5N_101h c
  have n3M : ⟪F.N 3, x 4 - x 0⟫ = 0 := A80.nM3 F
  have n3N := n3N_101h F
  have n3A := A80.n3_tiltA F
  have n4M : ⟪F.N 4, x 4 - x 0⟫ = 0 := A80.nM4 F
  have n4N : ⟪F.N 4, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  fin_cases t'
  · exact Or.inl (by simp [patC]; linarith)
  · exact Or.inl (by simp [patC]; linarith)
  · exact Or.inl (by simp [patC]; linarith)
  · exact Or.inr ⟨by simp [patC]; linarith, Or.inr ⟨by simp [patC]; linarith, by simp [patC]; linarith⟩⟩
  · exact Or.inr ⟨by simp [patC]; linarith, Or.inl (by simp [patC]; linarith)⟩
  · rcases n5.eq_or_lt with h | h
    · exact Or.inr ⟨by simp [patC]; linarith, Or.inl (by simp [patC]; linarith)⟩
    · exact Or.inl (by simp [patC]; linarith)
  · exact Or.inl (by simp [patC]; linarith)
  · exact Or.inl (by simp [patC]; linarith)
  · exact Or.inl (by simp [patC]; linarith)

theorem depth_101h (c : W3 x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p) :
    ⟪x 1 - x 6, x 4 - x 0⟫ < 0 ∧ ⟪x 2 - x 6, x 4 - x 0⟫ < 0 ∧ ⟪x 5 - x 6, x 4 - x 0⟫ < 0 ∧
      ⟪x 0 - x 6, x 4 - x 0⟫ < 0 := by
  obtain ⟨g25, g56, g54, g53⟩ := M_gaps c hp
  have h21 := z21_nonneg_101b c
  have h50 := z50_pos_101b (ctx2b_of_w3_101b c)
  simp only [zM] at g25 g56
  simp only [inner_sub_left] at h21 h50 ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem claim5_101h (c : W3 x F s t) (hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p)
    (hV : V3 x F < 0) (hz : zM x 4 = zM x 6) (hN : ⟪x 4 - x 6, x 5 - x 0⟫ = 0) : Gen.SplitAny F := by
  obtain ⟨d1, d2, d5, d0⟩ := depth_101h c hp
  obtain ⟨e21, e52, e16, e64, e05⟩ := dets_101h c hV
  have hA := wA_pos_101h c hV hz hN
  have hwM : ⟪x 4 - x 6, x 4 - x 0⟫ = 0 := by
    simp only [zM] at hz; rw [inner_sub_left]; linarith
  have dz := dz_101h (x := x)
  refine Gen.splitAny_of_lex3 F (by norm_num) rimC rimC_inj patC rimC_cyc (x 4 - x 0) (x 5 - x 0)
    (x 0 - x 1) (facs_101h c) 3 5 (by decide) (by decide)
    (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) ?_
  intro i hi j hj hjc
  rcases rowsC i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨-1, ?_, ?_⟩ <;>
      simp only [rc0, rc1, rc2, rc3, rc4, rc5, rs0, rs1, rs2, rs3, rs4, rs5]
    · exact Or.inl (by linarith)
    · exact lexN_101h _ _ _ _ _ _ (by linarith)
  · refine ⟨-1, ?_, ?_⟩ <;>
      simp only [rc0, rc1, rc2, rc3, rc4, rc5, rs0, rs1, rs2, rs3, rs4, rs5]
    · exact Or.inl (by linarith)
    · exact lexN_101h _ _ _ _ _ _ (by linarith)
  · refine ⟨-1, ?_, ?_⟩ <;>
      simp only [rc0, rc1, rc2, rc3, rc4, rc5, rs0, rs1, rs2, rs3, rs4, rs5]
    · exact Or.inl (by linarith)
    · exact lexN_101h _ _ _ _ _ _ (by linarith)
  · refine ⟨-1, ?_, ?_⟩ <;>
      simp only [rc0, rc1, rc2, rc3, rc4, rc5, rs0, rs1, rs2, rs3, rs4, rs5]
    · exact Or.inl (by linarith)
    · exact lexN_101h _ _ _ _ _ _ (by linarith)
  · refine ⟨-1, ?_, ?_⟩ <;>
      simp only [rc0, rc1, rc2, rc3, rc4, rc5, rs0, rs1, rs2, rs3, rs4, rs5]
    · exact Or.inl (by linarith)
    · exact lexA_101h _ _ _ _ _ _ (by rw [dz]; ring) (by linarith)
  · refine ⟨-1, ?_, ?_⟩ <;>
      simp only [rc0, rc1, rc2, rc3, rc4, rc5, rs0, rs1, rs2, rs3, rs4, rs5]
    · exact Or.inl (by linarith)
    · exact lexA_101h _ _ _ _ _ _ (by rw [dz]; ring) (by linarith)
  · refine ⟨1, ?_, ?_⟩ <;>
      simp only [rc0, rc1, rc2, rc3, rc4, rc5, rs0, rs1, rs2, rs3, rs4, rs5]
    · exact Or.inr ⟨by rw [hwM]; ring, Or.inr ⟨by rw [hN]; ring, by linarith⟩⟩
    · exact lexN_101h _ _ _ _ _ _ (by linarith)
  · refine ⟨-1, ?_, ?_⟩ <;>
      simp only [rc0, rc1, rc3, rc5, rs1, rs3, rs5]
    · exact Or.inl (by linarith)
    · exact lexN_101h _ _ _ _ _ _ (by linarith)

/-- ResRefl7 claim 5 with the `p < ηv` case supplied by claim 3. -/
theorem claim5_full_101h
    (h3 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), W3 x F s t →
      (sdOf x).p < (1 - (sdOf x).lam) * (sdOf x).v → Gen.SplitAny F)
    (c : W3 x F s t) (hV : V3 x F < 0) (hz : zM x 4 = zM x 6)
    (hN : ⟪x 4 - x 6, x 5 - x 0⟫ = 0) : Gen.SplitAny F := by
  by_cases hp : (1 - (sdOf x).lam) * (sdOf x).v ≤ (sdOf x).p
  · exact claim5_101h c hp hV hz hN
  · exact h3 x F s t c (not_le.1 hp)
