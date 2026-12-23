module

public import Minimality.A114alg
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# A114g: pure-real Gram-frame lemmas for Astra A114 sec. 2b (claim 3, step 3)

Gram of `(A, B, C)`: `<A,A> = g`, `<A,B> = -i`, `<A,C> = -j`, `<B,B> = X`, `<B,C> = -k`, `<C,C> = Y`.
`W = (p, m, h)`, `Z = p + m + h`, `W.A = W.B = W.C = Q/Z`, `|E|^2 = X + Y + 2k = 1`.
Depth of `T = alpha A + beta B + gamma C`: `z0 = alpha g - beta i - gamma j`, `z2 = -alpha i + beta X - gamma k`,
`z6 = -alpha j - beta k + gamma Y`.  `lam = lambda`, `eta = 1 - lam`, `theta = i - j + k + X`, `sigma = 1 - theta`,
`H = g + 2 i + X`, `R0 = H - theta`, `P = R0 + theta sigma`, `d = Q/(p P)`, `D = h sigma - p R0`.
-/

namespace Minimality.A114g

structure GF (g i j k X Y p m h Q : ℝ) : Prop where
  hE : X + Y + 2 * k = 1
  eA : (p + m + h) * (p * g - m * i - h * j) = Q
  eB : (p + m + h) * (-p * i + m * X - h * k) = Q
  eC : (p + m + h) * (-p * j - m * k + h * Y) = Q
  hp : 0 < p
  hm : 0 < m
  hh : 0 < h
  hQ : 0 < Q
  hi : 0 ≤ i
  hj : 0 ≤ j
  hk : 0 ≤ k
  hg : 0 < g
  hY : 0 < Y
  hgY : j ^ 2 < g * Y

section
variable {g i j k X Y p m h Q : ℝ}

theorem gf_Z (G : GF g i j k X Y p m h Q) : 0 < p + m + h := by
  linarith [G.hp, G.hm, G.hh]

private theorem gf_WE (G : GF g i j k X Y p m h Q) : p * (i - j) - m * (X + k) + h * (Y + k) = 0 := by
  have hZ := gf_Z G
  have : (p + m + h) * (p * (i - j) - m * (X + k) + h * (Y + k)) = 0 := by
    linear_combination G.eC - G.eB
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hZ.ne'
  · exact h0

private theorem gf_WI (G : GF g i j k X Y p m h Q) : p * (g + i) - m * (i + X) + h * (k - j) = 0 := by
  have hZ := gf_Z G
  have : (p + m + h) * (p * (g + i) - m * (i + X) + h * (k - j)) = 0 := by
    linear_combination G.eA - G.eB
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hZ.ne'
  · exact h0

/-- (3): the six Gram-sign identities (a) -/
theorem dict3 (G : GF g i j k X Y p m h Q) {θ H R0 : ℝ} (hθ : θ = i - j + k + X) (hH : H = g + 2 * i + X)
    (hR0 : R0 = H - θ) :
    (p + m + h) * (X + k) = p * θ + h ∧
    (p + m + h) * (j - i) = h * (1 - θ) - m * θ ∧
    (p + m + h) * (k - i) = h * (1 - θ) - p * R0 ∧
    (p + m + h) * (Y + j) = (p + m + h) * (1 - θ) - (h * (1 - θ) - p * R0) ∧
    (p + m + h) * (X + i) = p * H + h * θ ∧
    (p + m + h) * (g + j) = (m + h) * R0 + h * (1 - θ) := by
  have hE := G.hE
  have hWE := gf_WE G
  have hWI := gf_WI G
  subst hθ hH
  subst hR0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Minimality.A114b.dict_Xk hE hWE]
  · rw [Minimality.A114b.dict_ji hE hWE]
  · rw [Minimality.A114b.dict_ki hE hWE hWI]; ring
  · rw [Minimality.A114b.dict_Yj hE hWE hWI]; ring
  · rw [Minimality.A114b.dict_Xi hWI]
  · rw [Minimality.A114b.dict_gj hE hWE hWI]; ring

/-! ### rows (12), branch `D >= 0`: `T = pA + hC` -/

theorem rowP_z0 (G : GF g i j k X Y p m h Q) : 0 < p * g - h * j := by
  have hZ := gf_Z G
  have a0 : (p + m + h) * (p * g - h * j) = Q + (p + m + h) * m * i := by linear_combination G.eA
  have : 0 < (p + m + h) * (p * g - h * j) := by
    rw [a0]; nlinarith [G.hQ, mul_nonneg (mul_nonneg hZ.le G.hm.le) G.hi]
  exact pos_of_mul_pos_right this hZ.le

theorem rowP_z6 (G : GF g i j k X Y p m h Q) {θ H R0 : ℝ} (hD : 0 ≤ h * (1 - θ) - p * R0)
    (hθ : θ = i - j + k + X) (hH : H = g + 2 * i + X) (hR0 : R0 = H - θ) :
    p * g - h * j ≤ -p * j + h * Y := by
  have hZ := gf_Z G
  obtain ⟨-, -, d3, -⟩ := dict3 G hθ hH hR0
  have hki : 0 ≤ k - i := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos hZ (neg_pos.2 hc)]
  have : 0 ≤ (p + m + h) * ((-p * j + h * Y) - (p * g - h * j)) := by
    have : (p + m + h) * ((-p * j + h * Y) - (p * g - h * j)) = (p + m + h) * m * (k - i) := by
      linear_combination G.eC - G.eA
    rw [this]; exact mul_nonneg (mul_nonneg hZ.le G.hm.le) hki
  have := nonneg_of_mul_nonneg_right this hZ
  linarith

/-- z3 > z6 -/
theorem rowP_z3 (G : GF g i j k X Y p m h Q) {θ lam u : ℝ}
    (hθ : θ = i - j + k + X) (hθ0 : 0 < θ) (hmL : m ≤ lam) (hl1 : lam < 1) (hu : 1 - lam < u)
    (hpu : u ≤ p + h) (hQmu : m * u * θ ≤ Q) (h7 : h * (1 - θ) - m * θ ≤ (u - 1) * θ) :
    -p * j + h * Y < p * (p * g - h * j) + (m + (1 - lam)) * (-p * i - h * k)
      + (h + lam) * (-p * j + h * Y) := by
  have hZ := gf_Z G
  have dk : (p + m + h) * (X + k) = p * θ + h := by
    have hE := G.hE; have hWE := gf_WE G
    subst hθ; rw [Minimality.A114b.dict_Xk hE hWE]
  have a0 : (p + m + h) * (p * g - h * j) = Q + (p + m + h) * m * i := by linear_combination G.eA
  have a2 : (p + m + h) * (-p * i - h * k) = Q - (p + m + h) * m * X := by linear_combination G.eB
  have a6 : (p + m + h) * (-p * j + h * Y) = Q + (p + m + h) * m * k := by linear_combination G.eC
  have key : (p + m + h) * ((p * (p * g - h * j) + (m + (1 - lam)) * (-p * i - h * k)
      + (h + lam) * (-p * j + h * Y)) - (-p * j + h * Y)) = (p + h) * Q - m * (1 - lam) * (p * θ + h) := by
    linear_combination p * a0 + (m + (1 - lam)) * a2 + (h - (1 - lam)) * a6 - m * G.eB
      - m * (1 - lam) * dk
  have hη : 0 < 1 - lam := by linarith
  have hu1 : h * (1 - θ) ≤ (u - (1 - lam)) * θ := by nlinarith
  have s1 : (1 - lam) * (p * θ + h) < (p + h) * u * θ := by
    have e1 : (1 - lam) * h ≤ (1 - lam) * θ * (h + u - (1 - lam)) := by nlinarith [mul_le_mul_of_nonneg_left hu1 hη.le]
    nlinarith [mul_pos (sub_pos.2 hu) (show 0 < p + h - (1 - lam) by linarith), mul_pos hθ0 (mul_pos (sub_pos.2 hu) (show 0 < p + h - (1 - lam) by linarith))]
  have s2 : m * ((1 - lam) * (p * θ + h)) < m * ((p + h) * u * θ) := mul_lt_mul_of_pos_left s1 G.hm
  have s3 : (p + h) * (m * u * θ) ≤ (p + h) * Q := mul_le_mul_of_nonneg_left hQmu (by linarith [G.hp, G.hh])
  have : 0 < (p + m + h) * ((p * (p * g - h * j) + (m + (1 - lam)) * (-p * i - h * k)
      + (h + lam) * (-p * j + h * Y)) - (-p * j + h * Y)) := by rw [key]; nlinarith
  have := pos_of_mul_pos_right this hZ.le
  linarith

/-- z5 >= z0, with the equality case `D = 0` -/
theorem rowP_z5 (G : GF g i j k X Y p m h Q) {θ H R0 d u : ℝ} (hθ0 : 0 < θ)
    (hθ : θ = i - j + k + X) (hH : H = g + 2 * i + X) (hR0 : R0 = H - θ)
    (hd : Q = p * d * (R0 + θ * (1 - θ))) (hd0 : 0 < d) (hR00 : 0 ≤ R0)
    (hD : 0 ≤ h * (1 - θ) - p * R0) (hk3 : m * u ≤ p * d * (R0 + (1 - θ))) :
    0 ≤ (p * (p * g - h * j) + m * (-p * i - h * k) + h * (-p * j + h * Y))
        - u * ((p * g - h * j) - (-p * i - h * k)) := by
  have hZ := gf_Z G
  obtain ⟨-, -, -, -, d5, -⟩ := dict3 G hθ hH hR0
  have a0 : (p + m + h) * (p * g - h * j) = Q + (p + m + h) * m * i := by linear_combination G.eA
  have a2 : (p + m + h) * (-p * i - h * k) = Q - (p + m + h) * m * X := by linear_combination G.eB
  have a6 : (p + m + h) * (-p * j + h * Y) = Q + (p + m + h) * m * k := by linear_combination G.eC
  have key : (p + m + h) * ((p * (p * g - h * j) + m * (-p * i - h * k) + h * (-p * j + h * Y))
        - u * ((p * g - h * j) - (-p * i - h * k))) = (p + h) * Q - u * m * (p * H + h * θ) := by
    linear_combination (p - u) * a0 + (m + u) * a2 + h * a6 - m * G.eB - u * m * d5
  have hP : (p + h) * (R0 + θ * (1 - θ)) - (R0 + (1 - θ)) * (p * H + h * θ) = R0 * (h * (1 - θ) - p * R0) := by
    have hHe : H = R0 + θ := by linarith
    rw [hHe]; ring
  have hmu : u * m * (p * H + h * θ) ≤ p * d * (R0 + (1 - θ)) * (p * H + h * θ) := by
    have := mul_le_mul_of_nonneg_right hk3 (show 0 ≤ p * H + h * θ by
      have hHe : H = R0 + θ := by linarith
      rw [hHe]; nlinarith [mul_nonneg G.hp.le hR00, mul_pos G.hp hθ0, mul_pos G.hh hθ0])
    linarith
  have : 0 ≤ (p + m + h) * ((p * (p * g - h * j) + m * (-p * i - h * k) + h * (-p * j + h * Y))
        - u * ((p * g - h * j) - (-p * i - h * k))) := by
    rw [key]
    have e : (p + h) * Q - p * d * (R0 + (1 - θ)) * (p * H + h * θ) = p * d * (R0 * (h * (1 - θ) - p * R0)) := by
      rw [hd]; linear_combination (p * d) * hP
    nlinarith [mul_nonneg (mul_nonneg G.hp.le hd0.le) (mul_nonneg hR00 hD)]
  exact nonneg_of_mul_nonneg_right this hZ

/-- secondary level `C`: `N.C / F5 = Q/Z + u (j - k)` -/
theorem sec_C (G : GF g i j k X Y p m h Q) {u : ℝ} (hu0 : 0 ≤ u) (hkj : k ≤ j) :
    0 < Q + (p + m + h) * u * (j - k) := by
  have hZ := gf_Z G
  nlinarith [G.hQ, mul_nonneg (mul_nonneg hZ.le hu0) (sub_nonneg.2 hkj)]

/-! ### rows (12), branch `D < 0`: `T = pA + c C`, `c = h + m xi` -/

theorem xi_c (G : GF g i j k X Y p m h Q) {ξ : ℝ} (hξ : ξ * (Y + j) = i - k) :
    (h + m * ξ) * (Y + j) = p * (g + j) := by
  have hZ := gf_Z G
  have : (p + m + h) * ((h + m * ξ) * (Y + j) - p * (g + j)) = 0 := by
    linear_combination (m * (p + m + h)) * hξ + G.eC - G.eA
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hZ.ne'
  · linarith

/-- (11) -/
theorem xi11 (G : GF g i j k X Y p m h Q) {θ H R0 d ξ : ℝ}
    (hθ : θ = i - j + k + X) (hH : H = g + 2 * i + X) (hR0 : R0 = H - θ)
    (hθ1 : θ < 1) (hc1 : (1 - θ) * d ≤ m) (hc3 : p * d * R0 ≤ m * h)
    (hD : h * (1 - θ) - p * R0 < 0) (hξ : ξ * (Y + j) = i - k) :
    0 ≤ ξ ∧ ξ < 1 ∧ d * (1 - θ) ≤ m * (1 - ξ) := by
  have hZ := gf_Z G
  obtain ⟨-, -, d3, d4, -⟩ := dict3 G hθ hH hR0
  have hσ : 0 < 1 - θ := by linarith
  have hYj : 0 < Y + j := by linarith [G.hY, G.hj]
  have hik : 0 < i - k := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hZ.le (sub_nonneg.2 hc), d3]
  have hξ0 : 0 < ξ := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) hYj.le]
  have hK : 0 < (p + m + h) * (1 - θ) - (h * (1 - θ) - p * R0) := by
    rw [← d4]; exact mul_pos hZ hYj
  have e1 : ξ * ((p + m + h) * (1 - θ) - (h * (1 - θ) - p * R0)) = -(h * (1 - θ) - p * R0) := by
    rw [← d4]
    have : (p + m + h) * (k - i) = h * (1 - θ) - p * R0 := d3
    nlinarith [hξ, this]
  have e2 : (1 - ξ) * ((p + m + h) * (1 - θ) - (h * (1 - θ) - p * R0)) = (p + m + h) * (1 - θ) := by
    linear_combination (-1) * e1 + 0 * hξ
  have hξ1 : ξ < 1 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) hK.le, mul_pos hZ hσ]
  refine ⟨hξ0.le, hξ1, ?_⟩
  by_contra hc; push Not at hc
  have m1 := mul_lt_mul_of_pos_right hc hK
  have e3 : m * (1 - ξ) * ((p + m + h) * (1 - θ) - (h * (1 - θ) - p * R0)) = m * ((p + m + h) * (1 - θ)) := by
    linear_combination m * e2
  rw [e3] at m1
  have hdD : d * (h * (1 - θ) - p * R0) ≥ d * h * (1 - θ) - m * h := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) (show 0 ≤ p + m by linarith [G.hp, G.hm]), mul_pos hσ hσ,
    mul_nonneg hσ.le (sub_nonneg.2 hc1), mul_nonneg (mul_nonneg hσ.le (sub_nonneg.2 hc1)) (show 0 ≤ p + m by linarith [G.hp, G.hm])]

theorem dneg_z0 (G : GF g i j k X Y p m h Q) {c : ℝ} (hc : c * (Y + j) = p * (g + j)) :
    p * g - c * j = -p * j + c * Y ∧ 0 < p * g - c * j := by
  have hYj : 0 < Y + j := by linarith [G.hY, G.hj]
  refine ⟨by linear_combination (-1) * hc, ?_⟩
  have : (Y + j) * (p * g - c * j) = p * (g * Y - j ^ 2) := by linear_combination (-j) * hc
  have h2 : 0 < (Y + j) * (p * g - c * j) := by rw [this]; exact mul_pos G.hp (by linarith [G.hgY])
  exact pos_of_mul_pos_right h2 hYj.le

/-- z3 > z6 at `D < 0`, from the reflected cap (multiplied out) -/
theorem dneg_z3 (G : GF g i j k X Y p m h Q) {c lam u : ℝ} (hc : c * (Y + j) = p * (g + j))
    (hu : 1 - lam < u)
    (cap : u * ((g * Y - j ^ 2) + ((Y + j) * i + (g + j) * k))
      ≤ (p + h) * (g * Y - j ^ 2) - m * ((Y + j) * i + (g + j) * k)) :
    -p * j + c * Y < p * (p * g - c * j) + (m + (1 - lam)) * (-p * i - c * k)
      + (h + lam) * (-p * j + c * Y) := by
  have hYj : 0 < Y + j := by linarith [G.hY, G.hj]
  have hDn : 0 < g * Y - j ^ 2 := by linarith [G.hgY]
  have hNn : 0 ≤ (Y + j) * i + (g + j) * k := by
    have := G.hi; have := G.hj; have := G.hk; have := G.hg; have := G.hY
    positivity
  have z2 : (Y + j) * (-p * i - c * k) = -p * ((Y + j) * i + (g + j) * k) := by linear_combination (-k) * hc
  have z0 : (Y + j) * (p * g - c * j) = p * (g * Y - j ^ 2) := by linear_combination (-j) * hc
  have z6 : (Y + j) * (-p * j + c * Y) = p * (g * Y - j ^ 2) := by linear_combination Y * hc
  have hz0 := (dneg_z0 G hc).2
  have e : (Y + j) * ((p * (p * g - c * j) + (m + (1 - lam)) * (-p * i - c * k)
      + (h + lam) * (-p * j + c * Y)) - (-p * j + c * Y)) =
      p * ((p + h - (1 - lam)) * (g * Y - j ^ 2) - (m + (1 - lam)) * ((Y + j) * i + (g + j) * k)) := by
    linear_combination p * z0 + (m + (1 - lam)) * z2 + (h - (1 - lam)) * z6
  have hη : 0 < (p + h - (1 - lam)) * (g * Y - j ^ 2) - (m + (1 - lam)) * ((Y + j) * i + (g + j) * k) := by
    nlinarith [mul_pos (sub_pos.2 hu) hDn, mul_nonneg (sub_pos.2 hu).le hNn]
  have : 0 < (Y + j) * ((p * (p * g - c * j) + (m + (1 - lam)) * (-p * i - c * k)
      + (h + lam) * (-p * j + c * Y)) - (-p * j + c * Y)) := by rw [e]; exact mul_pos G.hp hη
  have := pos_of_mul_pos_right this hYj.le
  linarith

private theorem dneg_ids {c : ℝ} (hc : c * (Y + j) = p * (g + j)) :
    (Y + j) * (p * g - c * j) = p * (g * Y - j ^ 2) ∧
    (Y + j) * (-p * i - c * k) = -p * ((Y + j) * i + (g + j) * k) ∧
    (Y + j) * (-p * j + c * Y) = p * (g * Y - j ^ 2) :=
  ⟨by linear_combination (-j) * hc, by linear_combination (-k) * hc, by linear_combination Y * hc⟩

/-- z5 >= z0 at `D < 0`, from the reflected cap -/
theorem dneg_z5 (G : GF g i j k X Y p m h Q) {c u : ℝ} (hc : c * (Y + j) = p * (g + j))
    (cap : u * ((g * Y - j ^ 2) + ((Y + j) * i + (g + j) * k))
      ≤ (p + h) * (g * Y - j ^ 2) - m * ((Y + j) * i + (g + j) * k)) :
    0 ≤ (p * (p * g - c * j) + m * (-p * i - c * k) + h * (-p * j + c * Y))
        - u * ((p * g - c * j) - (-p * i - c * k)) := by
  have hYj : 0 < Y + j := by linarith [G.hY, G.hj]
  obtain ⟨z0, z2, z6⟩ := dneg_ids (i := i) (k := k) hc
  have e : (Y + j) * ((p * (p * g - c * j) + m * (-p * i - c * k) + h * (-p * j + c * Y))
        - u * ((p * g - c * j) - (-p * i - c * k))) =
      p * ((p + h - u) * (g * Y - j ^ 2) - (m + u) * ((Y + j) * i + (g + j) * k)) := by
    linear_combination p * z0 + m * z2 + h * z6 - u * z0 + u * z2
  have : 0 ≤ (Y + j) * ((p * (p * g - c * j) + m * (-p * i - c * k) + h * (-p * j + c * Y))
        - u * ((p * g - c * j) - (-p * i - c * k))) := by
    rw [e]; exact mul_nonneg G.hp.le (by nlinarith)
  exact nonneg_of_mul_nonneg_right this hYj

end

/-- (10) -/
theorem bound10 {p m h lam u mp ξ J6 I6 D5 : ℝ} (hp : 0 < p) (hm : 0 < m) (hmL : m ≤ lam)
    (hh : 0 < h) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (hmp0 : 0 < mp) (hmp : mp ≤ m * (1 - ξ)) (hhm : h + m ≤ 1)
    (hu : 1 ≤ u) (hD5 : 0 < D5) (h13 : 0 ≤ lam - m - (lam - m * ξ) * J6)
    (hI : p * I6 = lam - m - (h + lam) * J6) (hE : lam * (1 - J6) = D5 * (1 - I6)) :
    p * (mp - D5) ≤ u * (lam - m) := by
  have hlm : 0 ≤ lam - m := by linarith
  have hl0 : 0 < lam := by linarith
  rcases le_or_gt J6 0 with hJ | hJ
  · have hI0 : 0 ≤ I6 := by
      have : 0 ≤ p * I6 := by rw [hI]; nlinarith
      exact nonneg_of_mul_nonneg_right this hp
    have hI1 : 1 - I6 ≤ 1 := by linarith
    have h1 : lam ≤ lam * (1 - J6) := by nlinarith
    have hpos : 0 < D5 * (1 - I6) := by rw [← hE]; nlinarith
    have h2 : D5 * (1 - I6) ≤ D5 := by nlinarith
    have : mp ≤ D5 := by nlinarith
    nlinarith [mul_nonneg hp.le (sub_nonneg.2 this), mul_nonneg (by linarith : (0:ℝ) ≤ u) hlm]
  · set s := h + m * ξ with hs
    have hs0 : 0 ≤ s := by positivity
    have hsu : s ≤ u := by nlinarith
    have hmξ : m * ξ ≤ m := by nlinarith
    have hlmξ : 0 < lam - m * ξ := by nlinarith
    have hJ1 : J6 < 1 := by nlinarith
    have hpI : -(s * J6) ≤ p * I6 := by rw [hI]; nlinarith
    have hA : mp ≤ lam * (1 - J6) := by
      nlinarith [mul_nonneg (mul_nonneg hm.le hξ0) (sub_nonneg.2 hJ1.le)]
    have hlpos : 0 < D5 * (1 - I6) := by rw [← hE]; nlinarith
    have hI1 : 0 < 1 - I6 := by
      by_contra hc; push Not at hc; nlinarith [mul_nonneg hD5.le (neg_nonneg.2 hc)]
    -- a D5 >= p mp with a = p + s J6
    have hb : p * (1 - I6) ≤ p + s * J6 := by nlinarith
    have hK : p * mp ≤ D5 * (p + s * J6) := by
      have : p * mp ≤ p * (D5 * (1 - I6)) := by rw [← hE]; exact mul_le_mul_of_nonneg_left hA hp.le
      nlinarith [mul_le_mul_of_nonneg_left hb hD5.le]
    have ha : 0 < p + s * J6 := by nlinarith [mul_nonneg hs0 hJ.le]
    have hG : p * (mp - D5) ≤ mp * (s * J6) := by
      by_contra hc; push Not at hc
      have h1 := mul_lt_mul_of_pos_left hc ha
      have h2 : p * (mp * (s * J6)) ≤ (p + s * J6) * (mp * (s * J6)) := by
        nlinarith [mul_nonneg (mul_nonneg hmp0.le hs0) (mul_nonneg hJ.le hJ.le), mul_nonneg hmp0.le (mul_nonneg hs0 hJ.le)]
      nlinarith [mul_le_mul_of_nonneg_left hK hp.le]
    have hJm : m * (1 - ξ) * J6 ≤ lam - m := by
      have hm1 : 0 ≤ m * (1 - ξ) := mul_nonneg hm.le (sub_nonneg.2 hξ1.le)
      have e0 : m * (1 - ξ) * (J6 * (lam - m * ξ)) ≤ m * (1 - ξ) * (lam - m) :=
        mul_le_mul_of_nonneg_left (by linarith [h13]) hm1
      have e1' : m * (1 - ξ) * (lam - m) ≤ (lam - m * ξ) * (lam - m) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hlm
      have e1 : m * (1 - ξ) * J6 * (lam - m * ξ) ≤ (lam - m * ξ) * (lam - m) := by
        calc m * (1 - ξ) * J6 * (lam - m * ξ) = m * (1 - ξ) * (J6 * (lam - m * ξ)) := by ring
          _ ≤ _ := e0.trans e1'
      exact le_of_mul_le_mul_right (by linarith [e1]) hlmξ
    have hmJ : mp * J6 ≤ lam - m := by
      have := mul_le_mul_of_nonneg_right hmp hJ.le
      linarith [hJm]
    have f1 := mul_le_mul_of_nonneg_left hsu (mul_nonneg hmp0.le hJ.le)
    have f2 := mul_le_mul_of_nonneg_left hmJ (by linarith : (0:ℝ) ≤ u)
    linarith [hG, f1, f2]

end Minimality.A114g
