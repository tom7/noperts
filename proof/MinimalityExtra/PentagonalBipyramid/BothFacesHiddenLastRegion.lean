module

public import MinimalityExtra.PentagonalBipyramid.BothFacesHiddenSingleRegions
public import MinimalityExtra.PentagonalBipyramid.BothFacesHiddenInequalities
public import MinimalityExtra.BipyramidSweep
public import MinimalityExtra.TwoOutlinesAtAnEdge

@[expose] public section

/-!
# The faces `045`, `046` both hidden: the last region

Letters: `j = 1 - i`, `h = 1 - J`, `B = a - 1`, `y = b s₁`, `w = m - y`, `j R = f - d s₁`, `r = R - 1`, `be = d / j`.
Three parts: `b y > be B R` (a view behind a vertex), else a sweep through a face (`sweepInequality`) or an outline next to an apex edge
(`outlineInequality`), by the sign of `E = (J + c - 1) (f B - m j) - k K`.
-/

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open BothHiddenLow (Facts facts)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

namespace LastRegion

/-- With `S₀ ≤ 0`: `b j r > d w + i b`. -/
private theorem key_row {J c k i d f b m s0 s1 H j r w : ℝ} (J0 : 0 < J) (c0 : 0 < c) (d0 : 0 < d) (i0 : 0 < i) (b0 : 0 < b)
    (di : d < i * b) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) (S0 : H + m ≤ b * s0) (cm : b * (1 - k) < c * m)
    (hj : j = 1 - i) (hr : j * (r + 1) = f - d * s1) (hw : w = m - b * s1) : d * w + i * b < b * j * r := by
  have cs : s0 * (c * i + J * d) = i * (1 - k) + J * (f - 1) := by linear_combination i * e1 - J * e2
  have low : 1 - k + J * m ≤ (c + J * b) * s0 := by
    have := mul_le_mul_of_nonneg_left S0 J0.le
    linarith
  have S : (1 - k + J * m) * (c * i + J * d) ≤ (c + J * b) * (i * (1 - k) + J * (f - 1)) := by
    have := mul_le_mul_of_nonneg_right low (add_pos (mul_pos c0 i0) (mul_pos J0 d0)).le
    rw [← cs]; linarith
  have id : J * ((c + J * b) * (b * j * r - d * w - i * b)) =
      b * ((c + J * b) * (i * (1 - k) + J * (f - 1)) - (1 - k + J * m) * (c * i + J * d))
        + J * (b * i - d) * (c * m - b * (1 - k)) := by
    have e : b * j * r = b * (f - d * s1 - j) := by linear_combination b * hr
    rw [e, hw, hj]; ring
  have P : 0 < J * ((c + J * b) * (b * j * r - d * w - i * b)) := by
    rw [id]
    exact add_pos_of_nonneg_of_pos (mul_nonneg b0.le (sub_nonneg.2 S))
      (mul_pos (mul_pos J0 (by linarith)) (sub_pos.2 cm))
  have := pos_of_mul_pos_right (pos_of_mul_pos_right P J0.le) (add_pos c0 (mul_pos J0 b0)).le
  linarith

example : ∃ J c k i d f b m s0 s1 H j r w : ℝ, 0 < J ∧ 0 < c ∧ 0 < d ∧ 0 < i ∧ 0 < b ∧ d < i * b ∧ J * H + c * s0 + k = 1 ∧
    i * H - d * s0 + f = 1 ∧ H + m ≤ b * s0 ∧ b * (1 - k) < c * m ∧ j = 1 - i ∧ j * (r + 1) = f - d * s1 ∧ w = m - b * s1 :=
  ⟨1 / 2, 1, 3 / 4, 1 / 2, 1 / 4, 11 / 8, 1, 1 / 2, 1 / 2, 0, -1 / 2, 1 / 2, 7 / 4, 1 / 2, by norm_num⟩

/-- `h R = k + c s₁`. -/
private theorem hR_eq {J c k i d f s1 j h R : ℝ} (j0 : j ≠ 0) (hj : j = 1 - i) (hh : h = 1 - J) (hR : j * R = f - d * s1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) : h * R = k + c * s1 := by
  refine mul_left_cancel₀ j0 ?_
  subst hj hh; linear_combination (1 - J) * hR - es

/-- `E = j h · reducedP1`. -/
private theorem E_eq {a b m i d f J c k s1 j h R be z w g r P : ℝ} (j0 : j ≠ 0) (h0 : h ≠ 0) (d0 : d ≠ 0) (r0 : r ≠ 0)
    (hj : j = 1 - i) (hh : h = 1 - J) (hbe : be = d / j) (hz : z = c / (h * be)) (hw : w = m - b * s1) (hg : g = a - 1 - w)
    (hr : r = R - 1) (hP : P = b * r / be) (hf : f = j * R + d * s1) (hk : k = h * R - c * s1) :
    (J + c - 1) * (f * (a - 1) - m * (1 - i)) - k * (b * (1 - i) - d * (a - 1)) = j * h * reducedP1 w g r P z be s1 := by
  have i' : i = 1 - j := by linarith
  have J' : J = 1 - h := by linarith
  have d' : d = be * j := by rw [hbe]; field_simp
  have c' : c = z * h * be := by rw [hz, hbe]; field_simp
  have a' : a = 1 + w + g := by linarith
  have m' : m = w + b * s1 := by linarith
  have R' : R = 1 + r := by linarith
  have be0 : be ≠ 0 := by rw [hbe]; exact div_ne_zero d0 j0
  have e : P / r = b / be := by rw [hP]; field_simp
  unfold reducedP1
  rw [e, hf, hk, i', J', d', c', a', m', R']
  field_simp
  ring

/-- The last row of the outline next to the apex edge. -/
private theorem F_eq {a b m i d f J c k s1 j h R be z w g r T : ℝ} (j0 : j ≠ 0) (h0 : h ≠ 0) (d0 : d ≠ 0)
    (hj : j = 1 - i) (hh : h = 1 - J) (hbe : be = d / j) (hz : z = c / (h * be)) (hw : w = m - b * s1) (hg : g = a - 1 - w)
    (hr : r = R - 1) (hT : T = i / j) (hf : f = j * R + d * s1) (hk : k = h * R - c * s1) :
    (J + c - 1) * (a * i + f - i * m - 1) - k * (b * i - d) =
      j * h * be * (T * (z * g - b * r / be) + z * r + (1 + r) + T * (b * s1) / be - (s1 + (T * (b + g) + r) / be)) := by
  have i' : i = T * j := by rw [hT]; field_simp
  have J' : J = 1 - h := by linarith
  have d' : d = be * j := by rw [hbe]; field_simp
  have c' : c = z * h * be := by rw [hz, hbe]; field_simp
  have a' : a = 1 + w + g := by linarith
  have m' : m = w + b * s1 := by linarith
  have R' : R = 1 + r := by linarith
  have be0 : be ≠ 0 := by rw [hbe]; exact div_ne_zero d0 j0
  have jT : j + T * j = 1 := by linarith
  rw [hf, hk, i', J', d', c', a', m', R']
  field_simp
  linear_combination (h * (z * be - 1)) * jT

/-- The two inequalities of the sweep through a face, from the one in `X = h R - s - J w`. -/
private theorem sweep_rows {J c k i d b m s j h R be r w D X : ℝ} (J0 : 0 < J) (c0 : 0 < c) (b0 : 0 < b) (be0 : 0 < be) (r0 : 0 < r)
    (s1 : s < 1) (hbe : be = d / j) (hh : h = 1 - J) (hr : r = R - 1) (hk : h * R = k + c * s) (hw : w = m - b * s)
    (hD : D = c - be * J) (D1 : 1 < D) (hX : X = h * R - s - J * w) (Y4 : 1 - c - k + J * (m - b) < 0) (j1 : j = 1 - i)
    (main : J * (c + h * be) * X < h * (D - 1) * (r + (1 - s) * D)) (h0 : 0 < h) :
    d / (b * (1 - i)) * (b * (1 - s) / (R - (1 - c - k) / J)) < 1 ∧
      (1 + d / (b * (1 - i))) * (1 + d / (b * (1 - i)) * ((1 - J) * b / c)) * (b * (1 - s) / (R - (1 - c - k) / J)) *
          ((1 - J) * b / c * R - J * b / c * (m - b * s) - (J * b / c + (1 - J) * b / c) * s) ≤
        (1 - 1 / c - d / (b * (1 - i)) * (J * b / c)) * (1 - d / (b * (1 - i)) * (b * (1 - s) / (R - (1 - c - k) / J))) *
          ((1 - J) * b / c) * (b - m - (1 - c - k) / J) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = r + c * (1 - s) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; exact add_pos r0 (mul_pos c0 (by linarith))
  have J' : J ≠ 0 := J0.ne'
  have c' : c ≠ 0 := c0.ne'
  have b' : b ≠ 0 := b0.ne'
  have Q' : Q ≠ 0 := Q0.ne'
  have k' : k = h * R - c * s := by linarith
  have R' : R = r + 1 := by linarith
  have J'' : J = 1 - h := by linarith
  have eI : R - (1 - c - k) / J = Q / J := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    field_simp
    rw [hQ, k', R', J'']; ring
  have erho : d / (b * (1 - i)) = be / b := by rw [hbe, j1, div_div, mul_comm]
  have eal : b * (1 - s) / (R - (1 - c - k) / J) = b * (1 - s) * J / Q := by rw [eI, div_div_eq_mul_div]
  have T0 : 0 < r + (1 - s) * D := add_pos r0 (mul_pos (by linarith) (by linarith))
  have era : 1 - be / b * (b * (1 - s) * J / Q) = (r + (1 - s) * D) / Q := by
    field_simp
    rw [hQ, hD]; ring
  have eD : (1 - J) * b / c * R - J * b / c * (m - b * s) - (J * b / c + (1 - J) * b / c) * s = b * X / c := by
    rw [hX, hw, hh]; ring
  have esw : 1 - 1 / c - be / b * (J * b / c) = (D - 1) / c := by rw [hD]; field_simp; ring
  have eww : (1 - J) * b / c = h * b / c := by rw [hh]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = J * b + c := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X + (1 - s) * (Y - 1) := ⟨_, rfl⟩
  have eZ : J * (b - m - (1 - c - k) / J) = Z := by
    rw [mul_sub, mul_div_cancel₀ _ J', hZ, hX, hY, hw, k', hh]; ring
  have Z0 : 0 < Z := by
    have : J * (b - m - (1 - c - k) / J) = -(1 - c - k + J * (m - b)) := by rw [mul_sub, mul_div_cancel₀ _ J']; ring
    rw [← eZ, this]; linarith
  have eW : b - m - (1 - c - k) / J = Z / J := by rw [eq_div_iff J', mul_comm, eZ]
  have rho : 0 < (r + (1 - s) * D) / Q := div_pos T0 Q0
  refine ⟨?_, ?_⟩
  · rw [erho, eal]; linarith
  have YD : Y - D = J * (b + be) := by rw [hY, hD]; ring
  have chD : c - h * D = J * (c + h * be) := by rw [hD, hh]; ring
  have A : (Y - D) * (J * (c + h * be)) * (1 - s) * X ≤ h * (D - 1) * (r + (1 - s) * D) * Z := by
    have YD0 : 0 < Y - D := by rw [YD]; exact mul_pos J0 (add_pos b0 be0)
    have Kp : 0 < J * (c + h * be) := mul_pos J0 (add_pos c0 (mul_pos h0 be0))
    have M0 : 0 ≤ h * (D - 1) * (r + (1 - s) * D) := (mul_pos (mul_pos h0 (by linarith)) T0).le
    rcases le_or_gt X 0 with X0 | X0
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg YD0.le Kp.le) (by linarith)) X0).trans
        (mul_nonneg M0 Z0.le)
    have h1 : (Y - D) * (1 - s) ≤ Z := by
      have : (1 - s) * (Y - D) ≤ (1 - s) * (Y - 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    calc (Y - D) * (J * (c + h * be)) * (1 - s) * X = (Y - D) * (1 - s) * (J * (c + h * be) * X) := by ring
      _ ≤ (Y - D) * (1 - s) * (h * (D - 1) * (r + (1 - s) * D)) :=
          mul_le_mul_of_nonneg_left main.le (mul_nonneg YD0.le (by linarith))
      _ ≤ Z * (h * (D - 1) * (r + (1 - s) * D)) := mul_le_mul_of_nonneg_right h1 M0
      _ = _ := mul_comm _ _
  have F0 : 0 ≤ b / (c ^ 2 * Q * J) := (div_pos b0 (mul_pos (mul_pos (pow_pos c0 2) Q0) J0)).le
  rw [erho, eal, eD, esw, era, eww, eW]
  have l : (1 + be / b) * (1 + be / b * (h * b / c)) * (b * (1 - s) * J / Q) * (b * X / c) =
      b / (c ^ 2 * Q * J) * ((Y - D) * (J * (c + h * be)) * (1 - s) * X) := by
    rw [YD]; field_simp
  have rr : (D - 1) / c * ((r + (1 - s) * D) / Q) * (h * b / c) * (Z / J) =
      b / (c ^ 2 * Q * J) * (h * (D - 1) * (r + (1 - s) * D) * Z) := by
    field_simp
  rw [l, rr]
  exact mul_le_mul_of_nonneg_left A F0

example : ∃ J c k i d b m s j h R be r w D X : ℝ, 0 < J ∧ 0 < c ∧ 0 < b ∧ 0 < be ∧ 0 < r ∧ s < 1 ∧ be = d / j ∧ h = 1 - J ∧
    r = R - 1 ∧ h * R = k + c * s ∧ w = m - b * s ∧ D = c - be * J ∧ 1 < D ∧ X = h * R - s - J * w ∧
    1 - c - k + J * (m - b) < 0 ∧ j = 1 - i ∧ J * (c + h * be) * X < h * (D - 1) * (r + (1 - s) * D) ∧ 0 < h :=
  ⟨1 / 2, 2, 1, 1 / 2, 1 / 4, 1, 1 / 2, 0, 1 / 2, 1 / 2, 2, 1 / 2, 1, 1 / 2, 7 / 4, 3 / 4, by norm_num⟩

/-- `b² j s₁ > d B R`: a view behind a vertex. -/
private theorem behind (R : N.Ring x U V) (L : N.Label) (F : Facts N) (K : 0 < N.K)
    (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0) (S0 : N.H + N.m ≤ N.b * N.s0)
    (A3 : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m)) (ma : N.m ≤ N.a) {Rr : ℝ} (hR : (1 - N.i) * Rr = N.f - N.d * N.s1)
    (R1 : 1 < Rr) (wB : N.m - N.b * N.s1 < N.a - 1)
    (hi : N.d * (N.a - 1) * Rr < N.b * N.b * (1 - N.i) * N.s1) : Loc x := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have j0 : 0 < 1 - N.i := by linarith [L.iJ, L.J1]
  have b0 := L.b0
  have d0 := L.d0
  have B0 : 0 < N.a - 1 := by linarith [F.a1]
  obtain ⟨η, hη⟩ : ∃ η, η = N.d * (N.a - 1) / ((1 - N.i) * N.b ^ 2) := ⟨_, rfl⟩
  have η0 : 0 ≤ η := by rw [hη]; exact (div_pos (mul_pos d0 B0) (mul_pos j0 (pow_pos b0 2))).le
  have ηm : η * ((1 - N.i) * N.b ^ 2) = N.d * (N.a - 1) := by
    rw [hη, div_mul_cancel₀]; exact (mul_pos j0 (pow_pos b0 2)).ne'
  have bη : N.b * η < 1 := by
    have h1 : N.b * η * ((1 - N.i) * N.b) < 1 * ((1 - N.i) * N.b) := by
      have e : N.b * η * ((1 - N.i) * N.b) = N.d * (N.a - 1) := by linear_combination ηm
      unfold Nums.K at K
      linarith
    exact lt_of_mul_lt_mul_right h1 (mul_pos j0 b0).le
  have κ0 : 0 < N.s1 - η * Rr := by
    have h1 : η * Rr * ((1 - N.i) * N.b ^ 2) < N.s1 * ((1 - N.i) * N.b ^ 2) := by
      have e : η * Rr * ((1 - N.i) * N.b ^ 2) = N.d * (N.a - 1) * Rr := by linear_combination Rr * ηm
      linarith
    linarith [lt_of_mul_lt_mul_right h1 (mul_pos j0 (pow_pos b0 2)).le]
  have cs : N.c * N.s0 = 1 - N.k - N.J * N.H := by linarith [L.e1]
  have Mm : N.m ≤ N.b * N.s0 - N.H := by linarith
  refine J_behind R L (M := N.b * N.s0 - N.H) (h := η) (κ := N.s1 - η * Rr) Mm (.inl ⟨A3, ?_, ?_, by linarith⟩) η0 κ0.le bη
    ?_ ?_ ?_ ?_
  · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ N.b * N.s0 - N.H - N.m by linarith)
      (show 1 - N.J - N.c ≤ 0 by linarith [F.Jc])
    linarith
  · have e : 1 - N.c - N.k + N.J * (N.b * N.s0 - N.H - N.b) = -((1 - N.s0) * (N.c + N.J * N.b)) := by
      linear_combination -cs
    have := mul_pos (show 0 < 1 - N.s0 by linarith [F.s01]) (add_pos L.c0 (mul_pos J0 b0))
    linarith
  · have f' : N.f = (1 - N.i) * Rr + N.d * N.s1 := by linarith
    have BR : 0 < (N.a - 1) * Rr - (N.m - N.b * N.s1) := by
      have := le_mul_of_one_le_right B0.le R1.le
      linarith
    have e : (N.b * N.f - N.d * N.m) * (N.a - 1 + N.b * η) - N.K * (N.m - N.b * (N.s1 - η * Rr)) =
        ((N.a - 1) * Rr - (N.m - N.b * N.s1)) * (N.b * (1 - N.i) + N.d * N.b * η) := by
      unfold Nums.K
      rw [f']
      ring
    have := mul_nonneg BR.le (add_nonneg (mul_pos b0 j0).le (mul_nonneg (mul_pos d0 b0).le η0))
    linarith
  · have h1 : N.b * (1 - N.f) + N.d * (N.m - N.a) ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos b0.le (show 1 - N.f ≤ 0 by linarith [F.f1])
      have := mul_nonpos_of_nonneg_of_nonpos d0.le (show N.m - N.a ≤ 0 by linarith)
      linarith
    refine (mul_nonpos_of_nonpos_of_nonneg h1 (by linarith)).trans (mul_nonneg (sub_pos.2 L.di).le ?_)
    have : η * N.b * 1 ≤ η * N.b * Rr := mul_le_mul_of_nonneg_left R1.le (mul_nonneg η0 b0.le)
    have h2 : 0 < N.b * (N.s1 - η * Rr) := mul_pos b0 κ0
    linarith
  · have e : (1 - N.i) * (N.s1 - (N.s1 - η * Rr)) = η * ((1 - N.i) * Rr) := by ring
    rw [e, hR]
  · exact le_of_eq (by linear_combination -ηm)

/-- **The last region**, from the two claims. -/
private theorem J_lastRegion (R : N.Ring x U V) (L : N.Label) (F : Facts N) (K : 0 < N.K)
    (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0) (Y : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (S0 : N.H + N.m ≤ N.b * N.s0)
    (A3 : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m)) (km : N.J * N.m < N.k) (e : N.i + N.f < 1 + N.d) (b1 : 1 < N.b)
    (Jk : N.J + N.k < 1) (ma : N.m ≤ N.a) (t : (N.a - 1) * N.f < (N.m - N.b * N.s1) * (1 - N.i + N.d)) : Loc x := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have i1 : N.i < 1 := L.iJ.trans L.J1
  have b0 := L.b0
  have d0 := L.d0
  have c0 := L.c0
  have i0 := L.i0
  obtain ⟨j, hj⟩ : ∃ j, j = 1 - N.i := ⟨_, rfl⟩
  have j0 : 0 < j := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = 1 - N.J := ⟨_, rfl⟩
  have h0 : 0 < h := by linarith [L.J1]
  obtain ⟨Rr, hR⟩ : ∃ Rr, j * Rr = N.f - N.d * N.s1 := ⟨_, mul_div_cancel₀ _ j0.ne'⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Rr - 1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = N.m - N.b * N.s1 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = N.a - 1 - w := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be, be = N.d / j := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = N.c / (h * be) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = N.b * r / be := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = h / N.J := ⟨_, rfl⟩
  have w0 : 0 < w := by linarith [L.mb]
  have be0 : 0 < be := by rw [hbe]; exact div_pos d0 j0
  have dbe : N.d = be * j := by rw [hbe, div_mul_cancel₀ _ j0.ne']
  have key : N.d * w + N.i * N.b < N.b * j * r :=
    key_row J0 c0 d0 i0 b0 L.di L.e1 L.e2 S0 F.cm hj (show j * (r + 1) = N.f - N.d * N.s1 by rw [hr, ← hR]; ring) hw
  have r0 : 0 < r := by
    have : 0 < N.b * j * r := lt_trans (add_pos (mul_pos d0 w0) (mul_pos i0 b0)) key
    exact pos_of_mul_pos_right this (mul_pos b0 j0).le
  have hk : h * Rr = N.k + N.c * N.s1 := hR_eq j0.ne' hj hh hR L.es
  have A3' : N.c * (N.a - 1 - w) = N.b * h * r + (N.c * (N.a - 1 - N.m) - N.b * (N.J + N.k - 1)) := by
    rw [hw, hr, hh] at *; linear_combination (-N.b) * hk
  have cg : N.b * h * r < N.c * g := by rw [hg, A3']; linarith
  have g0 : 0 < g := pos_of_mul_pos_right (lt_trans (mul_pos (mul_pos b0 h0) r0) cg) c0.le
  have wB : N.m - N.b * N.s1 < N.a - 1 := by linarith
  have R1 : 1 < Rr := by linarith
  rcases lt_or_ge (N.d * (N.a - 1) * Rr) (N.b * N.b * (1 - N.i) * N.s1) with hi | lo
  · exact behind R L F K X S0 A3 ma (hj ▸ hR) R1 wB hi
  have P0 : 0 < P := by rw [hP]; exact div_pos (mul_pos b0 r0) be0
  have z0 : 0 < z := by rw [hz]; exact div_pos c0 (mul_pos h0 be0)
  have q0 : 0 < q := by rw [hq]; exact div_pos h0 J0
  have Pr : P / r = N.b / be := by rw [hP]; field_simp
  have Pd : P = N.b * j * r / N.d := by rw [hP, hbe]; field_simp
  have cB : N.b * N.J < N.c * (N.a - 1) := by linarith [F.cm]
  have red : Reduced w g r (N.b * N.s1) P z be q N.b N.s1 := by
    refine ⟨w0, g0, r0, mul_pos b0 L.s10, P0, z0, be0, q0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Pr]; field_simp
    · field_simp
    · rw [Pd, lt_div_iff₀ d0]
      have := mul_lt_mul_of_pos_left (show (1 : ℝ) * 1 < N.b * 1 by linarith) d0
      have h1 : N.d < N.i * N.b := L.di
      linarith
    · have e' : z * (N.b * N.s1) - P = N.b / (h * be) * (N.c * N.s1 - h * r) := by rw [hz, hP]; field_simp
      have : 0 < N.c * N.s1 - h * r := by
        have : h * r = h * Rr - h := by rw [hr]; ring
        linarith
      have := mul_pos (div_pos b0 (mul_pos h0 be0)) this
      linarith
    · have e' : z * g - P = (N.c * g - N.b * h * r) / (h * be) := by rw [hz, hP]; field_simp
      have := div_pos (sub_pos.2 cg) (mul_pos h0 be0)
      linarith
    · have e' : (w + g) * (1 + r) * r - P * (N.b * N.s1) =
          r / N.d * (N.d * (N.a - 1) * Rr - N.b * N.b * (1 - N.i) * N.s1) := by
        rw [Pd, ← hj, hg, hr]; field_simp; ring
      have := mul_nonneg (div_pos r0 d0).le (sub_nonneg.2 lo)
      linarith
    · have e' : be * (w - (w + g) * N.s1) - (g + (w + g) * r) = (w * (1 - N.i + N.d) - (N.a - 1) * N.f) / j := by
        have f' : N.f = j * Rr + N.d * N.s1 := by linarith
        rw [hbe, hg, hr, ← hj, f']; field_simp; ring
      have : 0 < w * (1 - N.i + N.d) - (N.a - 1) * N.f := by rw [hw]; linarith
      have := div_pos this j0
      linarith
    · have : w + N.b * N.s1 = N.m := by rw [hw]; ring
      rw [this, hq, lt_div_iff₀ J0]
      linarith
    · have e' : q * z - P / r / (w + g) = (N.c * (N.a - 1) - N.b * N.J) / (N.J * be * (N.a - 1)) := by
        have B0 : N.a - 1 ≠ 0 := by linarith [F.a1]
        have wg : w + g = N.a - 1 := by rw [hg]; ring
        rw [Pr, wg, hq, hz]; field_simp
      have := div_pos (sub_pos.2 cB) (mul_pos (mul_pos J0 be0) (show 0 < N.a - 1 by linarith [F.a1]))
      linarith
    · rw [hw]; linarith [F.mb]
  have f' : N.f = j * Rr + N.d * N.s1 := by linarith
  have k' : N.k = h * Rr - N.c * N.s1 := by linarith
  have E := E_eq (P := P) j0.ne' h0.ne' d0.ne' r0.ne' hj hh hbe hz hw hg hr hP f' k'
  rcases lt_or_ge (reducedP1 w g r P z be N.s1) 0 with neg | pos
  · obtain ⟨J', hJ'⟩ : ∃ J' : ℝ, J' = 1 / (1 + q) := ⟨_, rfl⟩
    have eJ : J' = N.J := by
      rw [hJ', hq, hh]; field_simp; ring
    have eh : h = q / (1 + q) := by
      rw [hq, hh]; field_simp; ring
    obtain ⟨D1, main⟩ := sweepInequality _ _ _ _ _ _ _ _ _ _ red neg N.J h N.c (N.c - be * N.J) (Rr - N.s1 / h - w / q)
      (eJ ▸ hJ') eh (by rw [hz]; field_simp) rfl (by rw [hr]; ring)
    obtain ⟨Xr, hX⟩ : ∃ Xr, Xr = h * Rr - N.s1 - N.J * w := ⟨_, rfl⟩
    have eY : Rr - N.s1 / h - w / q = Xr / h := by rw [hX, hq]; field_simp
    rw [eY] at main
    have main' : N.J * (N.c + h * be) * Xr < h * (N.c - be * N.J - 1) * (r + (1 - N.s1) * (N.c - be * N.J)) := by
      have := mul_lt_mul_of_pos_left main h0
      have e1 : h * (N.J * (N.c + h * be) * (Xr / h)) = N.J * (N.c + h * be) * Xr := by field_simp
      rw [e1] at this
      linarith
    have s1 : N.s1 < 1 := L.s11
    obtain ⟨ra, row⟩ := sweep_rows (k := N.k) (i := N.i) (d := N.d) (m := N.m) (j := j) (R := Rr) (w := w) J0 c0 b0 be0 r0 s1
      hbe hh hr hk hw rfl D1 hX Y hj main' h0
    have last : N.b * (1 - N.J) * (Rr - 1) < N.c * (N.a - 1 - (N.m - N.b * N.s1)) := by
      rw [← hw, ← hr, ← hh, ← hg]; exact cg
    have Kd : N.d * (N.a - 1) < N.b * (1 - N.i) := by unfold Nums.K at K; linarith
    exact bipyramidWithASweepThroughAFaceIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.s1 Rr
      R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB d0 L.iJ L.J1 L.es L.s10 L.mb b1.le F.Jc km Kd
      (hj ▸ hR) last ra row
  have E0 : 0 ≤ (N.J + N.c - 1) * (N.f * (N.a - 1) - N.m * (1 - N.i)) - N.k * (N.b * (1 - N.i) - N.d * (N.a - 1)) := by
    rw [E]; exact mul_nonneg (mul_pos j0 h0).le pos
  have Jc : 1 < N.J + N.c := by
    refine lt_of_le_of_ne F.Jc fun q' => ?_
    rw [show N.J + N.c - 1 = 0 by linarith, zero_mul, zero_sub] at E0
    have := mul_pos L.k0 K
    unfold Nums.K at this
    linarith
  obtain ⟨T, hT⟩ : ∃ T, T = N.i / j := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; exact div_pos i0 j0
  have TP : T * (P / r) + w ≤ P := by
    have e' : P - (T * (P / r) + w) = (N.b * j * r - N.d * w - N.i * N.b) / N.d := by
      rw [Pr, hT, hP, hbe]; field_simp; ring
    have := div_pos (show 0 < N.b * j * r - N.d * w - N.i * N.b by linarith) d0
    linarith
  have Tq : T * q ≤ 1 := by
    have e' : 1 - T * q = (N.J - N.i) / (j * N.J) := by
      rw [hT, hq, hh, hj]
      have : 1 - N.i ≠ 0 := by linarith
      field_simp; ring
    have := div_pos (sub_pos.2 L.iJ) (mul_pos j0 J0)
    linarith
  have II := outlineInequality _ _ _ _ _ _ _ _ _ _ red pos T T0 TP Tq
  have F2 : 0 ≤ (N.J + N.c - 1) * (N.a * N.i + N.f - N.i * N.m - 1) - N.k * (N.b * N.i - N.d) := by
    rw [F_eq j0.ne' h0.ne' d0.ne' hj hh hbe hz hw hg hr hT f' k', ← hP]
    exact mul_nonneg (mul_pos (mul_pos j0 h0) be0).le (by linarith)
  have H1 := L.H1
  have o : N.c * (1 - N.f - N.i) < N.d * (N.J + N.k - 1) := by
    have e' : N.d * (N.J + N.k - 1) - N.c * (1 - N.f - N.i) = (1 - N.H) * (N.c * N.i + N.d * N.J) := by
      linear_combination N.d * L.e1 + N.c * L.e2
    have := mul_pos (sub_pos.2 H1) (add_pos (mul_pos c0 i0) (mul_pos d0 J0))
    linarith
  have side : (1 - N.i) * (1 - N.c - N.k) < N.J * (N.f - N.d) := by
    have dJ : N.d * N.J < N.c * (1 - N.i) := by
      have h1 := mul_lt_mul_of_pos_left cB d0
      have h2 := mul_lt_mul_of_pos_left (show N.d * (N.a - 1) < N.b * (1 - N.i) by unfold Nums.K at K; linarith) c0
      have h3 : N.b * (N.d * N.J) < N.b * (N.c * (1 - N.i)) := by linarith
      exact lt_of_mul_lt_mul_left h3 b0.le
    have e' : N.J * (N.f - N.d) - (1 - N.i) * (1 - N.c - N.k) =
        N.J * (1 - N.H) + (1 - N.s0) * (N.c * (1 - N.i) - N.J * N.d) := by
      linear_combination (1 - N.i) * L.e1 + N.J * L.e2
    have := mul_pos J0 (sub_pos.2 H1)
    have := mul_pos (show 0 < 1 - N.s0 by linarith [F.s01]) (show 0 < N.c * (1 - N.i) - N.J * N.d by linarith)
    linarith
  exact bipyramidWithAnOutlineNextToTheApexEdge51IsLocallyRupert x N.a N.b N.m N.i N.d N.f N.J N.c N.k R.hm R.hA R.hB
    R.pos.2.2.2.2.2.2.2 J0 L.J1 Jc d0 L.k0 L.m0 i0 (by linarith [L.di]) L.L0 e side o (by linarith) (by linarith)

/-- **`X4, Y4 < 0`, `S₀ ≤ 0`, `K > 0`**, up to `tie`. -/
theorem J_bothHidden (R : N.Ring x U V) (L : N.Label) (c4 : Center x 4) (K : 0 < N.K)
    (X : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0) (Y : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (S0 : N.H + N.m ≤ N.b * N.s0)
    (tie : N.c * (N.a - 1 - N.m) < N.b * (N.J + N.k - 1) → (N.J + N.c - 1) * (N.f - 1) = N.k * (N.i - N.d) →
      ∀ M v : ℝ, M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) → v * N.b = M + N.m - N.a →
        N.J * M + N.k = (1 - N.c) * v → Loc x) : Loc x := by
  by_contra g
  exact g (BothHiddenSingle.J_bothHiddenLast R L c4 K X Y S0 tie fun A3 km e b1 Jk ma t =>
    J_lastRegion R L (facts R L g c4 K S0) K X Y S0 A3 km e b1 Jk ma t)

end LastRegion

end MinimalityExtra.PentagonalBipyramid
