module

public import MinimalityExtra.PentagonalBipyramid.TwoHiddenFacesAndAVisibleOne
public import MinimalityExtra.PentagonalBipyramid.NarrowVertexWithOneFaceHidden
public import MinimalityExtra.PentagonalBipyramid.Statements4

@[expose] public section

/-!
# A narrow vertex behind a face, with a center at the ring vertex `4`

The face `046` is hidden in the view from `3` to `2`, `K ≤ 0`, the face `016` is not seen in this view (`S₀ = H + m - b s₀ ≤ 0`),
and `4` is a center. The result is `bipyramid_locallyRupert_of_low_face_with_a_center`.
-/

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.CentersOfABipyramid (rot rot_inj Cen)
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.EdgeViewOfABipyramid (rename)
open Minimality.TricappedViews (Side)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

namespace BothHidden

/-! ## Step 0: the sign of `H` -/

theorem cramer (u p e g : ℝ³) : det3 p e g • u = det3 u e g • p + det3 p u g • e + det3 p e u • g := by
  ext t; fin_cases t <;> simp [det3] <;> ring

/-- The three sides of the shadow, in numbers. `α β γ` are the coordinates of the view. -/
theorem view_numbers {b m i d f J c k H s0 α β γ mE mG nP nE oP oE t B : ℝ}
    (b0 : 0 < b) (i0 : 0 < i) (J0 : 0 < J) (c0 : 0 < c) (d0 : 0 < d) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (ne : ¬ (α = 0 ∧ β = 0 ∧ γ = 0))
    (mE0 : mE < 0) (mG0 : mG < 0) (h1 : β * mE + γ * mG = 0) (hC1 : -b * mE + m * mG < 0)
    (nP0 : nP < 0) (nE0 : nE < 0) (h2 : α * nP + β * nE = 0) (hC2 : nP - b * nE < 0)
    (t0 : 0 < t) (hA : J * oP + c * oE + k * t = t) (hB : i * oP - d * oE + f * t = B) (Bt : B < t)
    (h3 : α * oP + β * oE + γ * t = 0) :
    ∃ h z : ℝ, 0 < h ∧ h < 1 ∧ 0 < z ∧ z < m ∧ 0 < h * H - b * s0 + z := by
  have β0 : β ≠ 0 := by
    intro h
    rw [h] at h1 h2
    have g0 : γ = 0 := by
      have : γ * mG = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right mG0.ne
    have a0 : α = 0 := by
      have : α * nP = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right nP0.ne
    exact ne ⟨a0, h, g0⟩
  obtain ⟨h, hh⟩ : ∃ h, h * β = -b * α := ⟨_, div_mul_cancel₀ _ β0⟩
  obtain ⟨z, hz⟩ : ∃ z, z * β = -b * γ := ⟨_, div_mul_cancel₀ _ β0⟩
  have z1 : z * mG = b * mE := mul_left_cancel₀ β0 (by linear_combination mG * hz - b * h1)
  have h4 : h * nP = b * nE := mul_left_cancel₀ β0 (by linear_combination nP * hh - b * h2)
  have h5 : h * oP - b * oE + z * t = 0 := (mul_eq_zero.1 (show β * (h * oP - b * oE + z * t) = 0 by
    linear_combination oP * hh + t * hz - b * h3)).resolve_left β0
  have z0 : 0 < z := pos_of_mul_neg_left (z1 ▸ mul_neg_of_pos_of_neg b0 mE0) mG0.le
  have zm : z < m := by
    have : (m - z) * mG < 0 := by linarith
    exact sub_pos.1 (pos_of_mul_neg_left this mG0.le)
  have hp : 0 < h := pos_of_mul_neg_left (h4 ▸ mul_neg_of_pos_of_neg b0 nE0) nP0.le
  have h1' : h < 1 := by
    have : (1 - h) * nP < 0 := by linarith
    exact sub_pos.1 (pos_of_mul_neg_left this nP0.le)
  refine ⟨h, z, hp, h1', z0, zm, ?_⟩
  have q1 : J * (oP - t * H) + c * (oE - t * s0) = 0 := by linear_combination hA - t * e1
  have q2 : i * (oP - t * H) - d * (oE - t * s0) < 0 := by
    have : i * (oP - t * H) - d * (oE - t * s0) = B - t := by linear_combination hB - t * e2
    linarith
  have E0 : 0 < oE - t * s0 := by
    have : (i * c + d * J) * -(oE - t * s0) < 0 := by
      have e : (i * c + d * J) * -(oE - t * s0) = J * (i * (oP - t * H) - d * (oE - t * s0)) := by linear_combination (-i) * q1
      rw [e]; exact mul_neg_of_pos_of_neg J0 q2
    exact neg_neg_iff_pos.1 (neg_of_mul_neg_right this (add_pos (mul_pos i0 c0) (mul_pos d0 J0)).le)
  have P0 : oP - t * H < 0 :=
    neg_of_mul_neg_right (a := J) (by linarith [mul_pos c0 E0]) J0.le
  have : 0 < t * (h * H - b * s0 + z) := by
    have e : t * (h * H - b * s0 + z) = -(h * (oP - t * H)) + b * (oE - t * s0) := by linear_combination h5
    rw [e]
    exact add_pos (neg_pos.2 (mul_neg_of_pos_of_neg hp P0)) (mul_pos b0 E0)
  exact pos_of_mul_pos_right this t0.le

theorem low_of_view {b m H s0 h z : ℝ} (S0 : H + m ≤ b * s0) (h0 : 0 < h) (h1 : h < 1) (z0 : z < m) (s : 0 < h * H - b * s0 + z) :
    H < 0 ∧ b * s0 < m := by
  have H0 : H < 0 := by
    by_contra! c
    have := mul_le_mul_of_nonneg_right h1.le c
    linarith
  exact ⟨H0, by linarith [mul_neg_of_pos_of_neg h0 H0]⟩

theorem center_low (R : N.Ring x U V) (L : N.Label) (c4 : Center x 4) (S0 : N.H + N.m ≤ N.b * N.s0) : N.H < 0 ∧ N.b * N.s0 < N.m := by
  obtain ⟨u, C⟩ := (center_iff 4).1 c4
  have C' : Cen x 3 0 5 6 u := C
  obtain ⟨m1, u1, z1, l1⟩ := C'.bp
  obtain ⟨m2, u2, z2, l2⟩ := C'.bq
  obtain ⟨m3, u3, z3, l3⟩ := C'.dq
  have D := FarSideOfAFace.det_ne (x := x) (U := U) (V := V) ⟨R.a0, R.a1, R.a2, R.a3, R.a4, R.b0, R.b1, R.b2, R.b3, R.b4, R.hm, R.hA, R.hB, R.c0, R.d0, R.iJ, R.J1⟩
  have cr := cramer u (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)
  have ev : ∀ n : ℝ³, ⟪n, u⟫ = 0 → det3 u (x 4 - x 3) (x 6 - x 3) * ⟪n, x 5 - x 3⟫ + det3 (x 5 - x 3) u (x 6 - x 3) * ⟪n, x 4 - x 3⟫ +
      det3 (x 5 - x 3) (x 4 - x 3) u * ⟪n, x 6 - x 3⟫ = 0 := fun n h => by
    have := congrArg (fun v => ⟪n, v⟫) cr
    simp only [inner_add_right, real_inner_smul_right, h, mul_zero] at this
    exact this.symm
  have C2 : ∀ n : ℝ³, N.a * ⟪n, x 2 - x 3⟫ = ⟪n, x 5 - x 3⟫ - N.b * ⟪n, x 4 - x 3⟫ + N.m * ⟪n, x 6 - x 3⟫ := fun n => by
    have := congrArg (fun v => ⟪n, v⟫) R.hm
    simp only [inner_add_right, inner_sub_right (𝕜 := ℝ) n (N.a • (x 2 - x 3) + N.b • (x 4 - x 3)), real_inner_smul_right] at this
    linarith
  have ne : ¬ (det3 u (x 4 - x 3) (x 6 - x 3) = 0 ∧ det3 (x 5 - x 3) u (x 6 - x 3) = 0 ∧ det3 (x 5 - x 3) (x 4 - x 3) u = 0) := by
    rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at cr
    exact C.u0 ((smul_eq_zero.1 cr).resolve_left D)
  have sp : ∀ n : ℝ³, ∀ j, ⟪n, x j - x 0⟫ = ⟪n, x j - x 3⟫ - ⟪n, x 0 - x 3⟫ := fun n j => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have E1 := ev m1 u1
  rw [z1, mul_zero, zero_add] at E1
  have E2 := ev m2 u2
  rw [z2, mul_zero, add_zero] at E2
  have E3 := ev m3 u3
  have c1 := C2 m1
  rw [z1, zero_sub] at c1
  have c2 := C2 m2
  rw [z2, mul_zero, add_zero] at c2
  have h26 : ⟪m3, x 6 - x 3⟫ = ⟪m3, x 0 - x 3⟫ := by
    have := sp m3 6; rw [z3] at this; linarith
  have t0 : 0 < ⟪m3, x 0 - x 3⟫ := by
    have h := l3 3 (by decide) (by decide)
    rw [sp, sub_self, inner_zero_right] at h; linarith
  have B : ⟪m3, x 1 - x 3⟫ < ⟪m3, x 0 - x 3⟫ := by
    have h := l3 1 (by decide) (by decide)
    rw [sp] at h; linarith
  have hA : ⟪m3, x 0 - x 3⟫ = N.J * ⟪m3, x 5 - x 3⟫ + N.c * ⟪m3, x 4 - x 3⟫ + N.k * ⟪m3, x 6 - x 3⟫ := by
    conv_lhs => rw [R.hA]
    simp only [inner_add_right, real_inner_smul_right]
  have hB : ⟪m3, x 1 - x 3⟫ = N.i * ⟪m3, x 5 - x 3⟫ - N.d * ⟪m3, x 4 - x 3⟫ + N.f * ⟪m3, x 6 - x 3⟫ := by
    conv_lhs => rw [R.hB]
    simp only [inner_add_right, inner_sub_right (𝕜 := ℝ) m3 (N.i • (x 5 - x 3)), real_inner_smul_right]
  rw [h26] at hA hB E3
  have C1 : N.a * ⟪m1, x 2 - x 3⟫ < 0 := mul_neg_of_pos_of_neg L.a0 (l1 2 (by decide) (by decide))
  have C2' : N.a * ⟪m2, x 2 - x 3⟫ < 0 := mul_neg_of_pos_of_neg L.a0 (l2 2 (by decide) (by decide))
  obtain ⟨h, z, h0, h1, -, zm, s⟩ := view_numbers (b := N.b) (m := N.m) (i := N.i) (d := N.d) (f := N.f) (J := N.J) (c := N.c) (k := N.k) (H := N.H) (s0 := N.s0)
    L.b0 L.i0 (L.i0.trans L.iJ) L.c0 L.d0 L.e1 L.e2 ne (l1 4 (by decide) (by decide)) (l1 6 (by decide) (by decide)) E1 (by linarith)
    (l2 5 (by decide) (by decide)) (l2 4 (by decide) (by decide)) E2 (by linarith) t0 hA.symm hB.symm B E3
  exact low_of_view S0 h0 h1 zm s

/-! ## Numbers -/

/-- The face `126` is above, `N < 0`. -/
theorem bf_big {b m i d f H s0 : ℝ} (d0 : 0 < d) (di : d < i * b) (e2 : i * H - d * s0 + f = 1) (H0 : H < 0) (S0 : H + m ≤ b * s0) :
    b + d * m < b * f := by
  have h1 := mul_le_mul_of_nonneg_left (show H ≤ b * s0 - m by linarith) d0.le
  have h2 := mul_pos (sub_pos.2 di) (neg_pos.2 H0)
  have e : b * f = b + b * d * s0 - b * i * H := by linear_combination b * e2
  linarith

theorem Eb_pos {i d f J c k : ℝ} (big : 1 < J + c + k) (k0 : 0 < k) (f1 : 1 < f) (e : i + f ≤ 1 + d) :
    0 < (J + c - 1) * (f - 1) - k * (i - d) := by
  have h1 := mul_pos (show 0 < J + c + k - 1 by linarith) (sub_pos.2 f1)
  have h2 := mul_nonneg k0.le (show 0 ≤ 1 + d - i - f by linarith)
  linarith

theorem ia_big {a b i d : ℝ} (i0 : 0 < i) (i1 : i < 1) (d0 : 0 < d) (di : d < i * b) (K : b * (1 - i) ≤ d * (a - 1)) : 1 < i * a := by
  have h1 := mul_le_mul_of_nonneg_left K i0.le
  have h2 := mul_lt_mul_of_pos_right di (sub_pos.2 i1)
  have : d * (1 - i) < d * (i * (a - 1)) := by linarith
  linarith [lt_of_mul_lt_mul_left this d0.le]

/-- Step 2: `k < J m` if `v ≥ 0`. -/
theorem k_small {a b m J c k Nn v : ℝ} (b0 : 0 < b) (J0 : 0 < J) (c0 : 0 < c) (v0 : 0 ≤ v) (hv : b * v = Nn + m - a)
    (Ja : 1 < J * a) (val : J * Nn + c * v + k < 1) : k < J * m := by
  have e : J * Nn = J * (b * v) + J * a - J * m := by rw [hv]; ring
  have h1 := mul_nonneg v0 (add_pos (mul_pos b0 J0) c0).le
  linarith

/-- Step 2: the two faces `235`, `236`. -/
theorem sa12 {b m J c k H s0 : ℝ} (b0 : 0 < b) (m0 : 0 < m) (J0 : 0 < J) (k0 : 0 < k) (s00 : 0 < s0) (s01 : s0 < 1)
    (e1 : J * H + c * s0 + k = 1) (H0 : H < 0) (S0 : H + m ≤ b * s0) (Y : 1 - c - k + J * (m - b) < 0) (km : k < J * m) :
    0 < b * k - m * (1 - c) ∧ 0 < b * J + c - 1 := by
  have c1 : 0 < b * J + c - 1 := by linarith
  refine ⟨?_, c1⟩
  rcases le_or_gt 1 c with hc | hc
  · linarith [mul_pos b0 k0, mul_nonneg m0.le (sub_nonneg.2 hc)]
  have e : s0 * (b * k - m * (1 - c)) = b * k * s0 - m * (k - (1 - s0) + J * H) := by linear_combination m * e1
  refine pos_of_mul_pos_right (a := s0) ?_ s00.le
  rw [e]
  have p0 : 0 < 1 - s0 := sub_pos.2 s01
  have pos := mul_pos (mul_pos b0 k0) s00
  rcases le_or_gt (k - (1 - s0) + J * H) 0 with h | h
  · linarith [mul_nonpos_of_nonneg_of_nonpos m0.le h]
  have h1 := mul_le_mul_of_nonneg_right (show m ≤ b * s0 - H by linarith) h.le
  have h2 : k < J * (b * s0 - H) := km.trans_le (mul_le_mul_of_nonneg_left (by linarith) J0.le)
  have h3 : 0 < b * s0 * (1 - s0 - J * H) := mul_pos (mul_pos b0 s00) (by linarith [mul_neg_of_pos_of_neg J0 H0])
  have h4 : 0 ≤ -H * (J * (b * s0) - (k - (1 - s0) + J * H)) := mul_nonneg (neg_nonneg.2 H0.le) (by linarith)
  linarith [mul_pos (mul_pos b0 s00) p0]

/-- `Eb ≤ 0` and `i (1 - c) < J d`. -/
theorem jc_of {i d f J c k : ℝ} (i0 : 0 < i) (J0 : 0 < J) (k0 : 0 < k) (big : 1 < J + c + k) (f1 : 1 < f)
    (Eb : (J + c - 1) * (f - 1) - k * (i - d) ≤ 0) (M0 : i * (1 - c) - J * d < 0) (lt : i * (1 - c) - J * d < i * k - J * (f - 1)) : d < i ∧ 1 < J + c := by
  have eM : i * (1 - c) - J * d = i * (1 - J - c) - J * (d - i) := by ring
  have hw : k * (d - i) ≤ (1 - J - c) * (f - 1) := by linarith
  rcases lt_trichotomy (1 - J - c) 0 with w | w | w
  · refine ⟨?_, by linarith⟩
    have h := hw.trans_lt (mul_neg_of_neg_of_pos w (sub_pos.2 f1))
    exact sub_neg.1 (neg_of_mul_neg_right h k0.le)
  · rw [w, zero_mul] at hw
    rw [eM, w, mul_zero, zero_sub] at M0
    have h1 : d - i ≤ 0 := nonpos_of_mul_nonpos_right hw k0
    linarith [mul_nonpos_of_nonneg_of_nonpos J0.le h1]
  · exfalso
    have h1 : 0 < d - i := by
      refine pos_of_mul_pos_right (a := J) ?_ J0.le
      linarith [mul_pos i0 w]
    have h2 := mul_lt_mul_of_pos_left lt w
    have h3 := mul_le_mul_of_nonneg_left hw J0.le
    have h4 : (1 - J - c) * (i * (1 - c) - J * d) < k * (i * (1 - c) - J * d) := by
      have e : k * (i * (1 - c) - J * d) = (1 - J - c) * (i * k) - J * (k * (d - i)) := by ring
      linarith
    have h6 : 1 - J - c < k := by linarith
    linarith [mul_lt_mul_of_neg_right h6 M0]

/-- The number `S` of step 2b is positive. -/
theorem S_pos {i d f J c k p g s0 Q : ℝ} (i0 : 0 < i) (i1 : i < 1) (d0 : 0 < d) (J0 : 0 < J) (k0 : 0 < k) (s00 : 0 < s0) (g0 : 0 < g) (p0 : 0 < p)
    (f1 : 1 < f) (df : d < f) (rg : f - 1 = d * s0 + i * g) (Jpi : p * i < J) (Jc : 1 < J + c) (ps : p = 1 - s0)
    (C1 : (1 - c) * f - k * d < 0)
    (Qb : J + k * (1 - i) + k * d * p + p * (f - 1) * (c - 1) + J * (f - 1) - p * i ≤ Q) :
    0 < Q ∧ 0 < f * Q + (i + (f - 1)) * (c - 1) * (1 + d * s0) + k * d * (i + d * s0) - i * g * J * d := by
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have r0 : 0 < f - 1 := sub_pos.2 f1
  have f0 : 0 < f := by linarith
  have ig0 : 0 < i * g := mul_pos i0 g0
  have igr : i * g ≤ f - 1 := by linarith [mul_pos d0 s00]
  have p1 : p < 1 := by linarith
  have kj0 := mul_pos k0 j0
  have kdp0 := mul_pos (mul_pos k0 d0) p0
  have igJd : i * g * (J * d) ≤ f * (J * (f - 1)) := by
    have h1 := mul_le_mul_of_nonneg_right igr (mul_pos J0 d0).le
    have h2 := mul_le_mul_of_nonneg_left df.le (mul_pos r0 J0).le
    linarith
  have mix : 0 < J * (f - 1) + p * (f - 1) * (c - 1) := by
    have h : 0 < J + p * (c - 1) := by
      rcases le_or_gt 1 c with hc | hc
      · linarith [mul_nonneg p0.le (sub_nonneg.2 hc)]
      · have := mul_le_mul_of_nonneg_right p1.le (sub_pos.2 hc).le
        linarith
    have := mul_pos r0 h
    linarith
  have Q0 : 0 < Q := by linarith
  refine ⟨Q0, ?_⟩
  have kdi : 0 < k * d * (i + d * s0) := mul_pos (mul_pos k0 d0) (add_pos i0 (mul_pos d0 s00))
  rcases le_or_gt 1 c with hc | hc
  · have h1 : J * (f - 1) < Q := by
      linarith [mul_nonneg (mul_pos p0 r0).le (sub_nonneg.2 hc)]
    have h2 := mul_lt_mul_of_pos_left h1 f0
    have h3 : 0 ≤ (i + (f - 1)) * (c - 1) * (1 + d * s0) :=
      mul_nonneg (mul_nonneg (add_pos i0 r0).le (sub_nonneg.2 hc)) (by linarith [mul_pos d0 s00])
    linarith
  · have c0' : 0 < 1 - c := sub_pos.2 hc
    have kd : (1 - c) * f < k * d := by linarith
    have kc : 1 - c < k := by
      have h2 := mul_le_mul_of_nonneg_left df.le c0'.le
      exact lt_of_mul_lt_mul_right (show (1 - c) * d < k * d by linarith) d0.le
    have h1 := mul_le_mul_of_nonneg_left Qb f0.le
    have h2 := mul_le_mul_of_nonneg_left (show (1 - c) * (f - 1) ≤ k * d by linarith) (mul_pos f0 p0).le
    have h3 := mul_le_mul_of_nonneg_left kd.le (add_pos i0 (mul_pos d0 s00)).le
    have h4 : (1 - c) * ((1 - i) * (i * g)) ≤ k * ((1 - i) * f) := by
      have a1 := mul_le_mul_of_nonneg_left (show i * g ≤ f by linarith) (mul_pos c0' j0).le
      have a2 := mul_le_mul_of_nonneg_right kc.le (mul_pos j0 f0).le
      linarith
    have h5 := mul_pos f0 (sub_pos.2 Jpi)
    have e : (1 - c) * (f * (i + d * s0) - (i + (f - 1)) * (1 + d * s0)) = -((1 - c) * ((1 - i) * (i * g))) := by
      have : f * (i + d * s0) - (i + (f - 1)) * (1 + d * s0) = -((1 - i) * (i * g)) := by
        have ef : f = 1 + d * s0 + i * g := by linarith
        rw [ef]; ring
      rw [this]; ring
    linarith

/-- Step 2a: the face `126`. -/
theorem sa4 {a b m i d f J c k H s0 Nn v : ℝ} (i0 : 0 < i) (iJ : i < J) (J1 : J < 1) (d0 : 0 < d) (di : d < i * b) (c0 : 0 < c) (k0 : 0 < k)
    (big : 1 < J + c + k) (s01 : s0 < 1) (mb : m ≤ b) (ia : 1 < i * a) (f1 : 1 < f)
    (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) (e : 1 + d ≤ i + f)
    (Eb : (J + c - 1) * (f - 1) - k * (i - d) ≤ 0)
    (hN : Nn * (i * b - d) = b * (1 - f) + d * (m - a)) (Nneg : Nn < 0) (v0 : 0 ≤ v) (iNv : i * Nn - d * v + f = 1) :
    0 < J * Nn + k - v * (1 - c) := by
  have i1 : i < 1 := iJ.trans J1
  have p0 : 0 < 1 - s0 := sub_pos.2 s01
  have Q0 := sub_pos.2 di
  have J0 := i0.trans iJ
  have hv : (i * b - d) * v = 1 - f + i * (m - a) := by
    have : d * ((i * b - d) * v) = d * (1 - f + i * (m - a)) := by linear_combination i * hN - (i * b - d) * iNv
    exact mul_left_cancel₀ d0.ne' this
  have Mp : (J * d + i * c) * (1 - s0) = i * k - J * (f - 1) - (i * (1 - c) - J * d) := by
    linear_combination J * e2 - i * e1
  have Mp0 : 0 < (J * d + i * c) * (1 - s0) := mul_pos (add_pos (mul_pos J0 d0) (mul_pos i0 c0)) p0
  have id : (i * b - d) * (J * Nn + k - v * (1 - c)) =
      b * ((J * d + i * c) * (1 - s0)) + (b - m + a) * (i * (1 - c) - J * d) - d * k + (f - 1) * (1 - c) := by
    linear_combination J * hN - (1 - c) * hv - b * Mp
  rcases le_or_gt 0 (i * (1 - c) - J * d) with M0 | M0
  · refine pos_of_mul_pos_right (a := i * b - d) ?_ Q0.le
    rw [id]
    have h1 : d * ((J * d + i * c) * (1 - s0)) < i * (b * ((J * d + i * c) * (1 - s0))) := by
      have := mul_lt_mul_of_pos_right di Mp0; linarith
    have h2 : a * (i * (1 - c) - J * d) ≤ (b - m + a) * (i * (1 - c) - J * d) := mul_le_mul_of_nonneg_right (by linarith) M0
    have h3 : i * (1 - c) - J * d ≤ i * (a * (i * (1 - c) - J * d)) := by
      have := mul_le_mul_of_nonneg_right ia.le M0; linarith
    have h4 : 0 ≤ (i * (1 - c) - J * d) * (f - 1 - d + 1) := mul_nonneg M0 (by linarith)
    have h5 : d * ((J * d + i * c) * (1 - s0)) = d * (i * k) - d * (J * (f - 1)) - d * (i * (1 - c) - J * d) := by
      linear_combination d * Mp
    have key : 0 < i * (b * ((J * d + i * c) * (1 - s0)) + (b - m + a) * (i * (1 - c) - J * d) - d * k + (f - 1) * (1 - c)) := by
      have h6 := mul_le_mul_of_nonneg_left h2 i0.le
      have e3 : d * (i * k) - d * (J * (f - 1)) - d * (i * (1 - c) - J * d) + (i * (1 - c) - J * d) - i * (d * k) + i * ((f - 1) * (1 - c)) =
          (i * (1 - c) - J * d) * (f - 1 - d + 1) := by ring
      linarith
    exact pos_of_mul_pos_right key i0.le
  · obtain ⟨di', Jc⟩ := jc_of i0 J0 k0 big f1 Eb M0 (by linarith)
    by_contra! h
    have h1 : k * (i - d) ≤ (v * (1 - c) - J * Nn) * (i - d) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have r : f - 1 = d * v - i * Nn := by linarith
    have h2 : (J + c - 1) * (d * v - i * Nn) ≤ (v * (1 - c) - J * Nn) * (i - d) := by rw [← r]; linarith
    have h3 : 0 ≤ (v - Nn) * (i * (1 - c) - J * d) := by linarith
    have h4 := mul_neg_of_pos_of_neg (show 0 < v - Nn by linarith) M0
    linarith

/-- Step 2b: the face `125`. -/
theorem sa3 {a b m i d f J c k H s0 u T : ℝ} (b0 : 0 < b) (m0 : 0 < m) (i0 : 0 < i) (iJ : i < J) (J1 : J < 1) (d0 : 0 < d) (c0 : 0 < c) (k0 : 0 < k)
    (big : 1 < J + c + k) (s00 : 0 < s0) (s01 : s0 < 1) (mb : m ≤ b) (ia : 1 < i * a) (f1 : 1 < f) (P0 : d * m < b * f)
    (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) (e : 1 + d ≤ i + f) (H0 : H < 0) (S0 : H + m ≤ b * s0)
    (s1pos : (1 - i) * k < (1 - J) * f) (K : b * (1 - i) ≤ d * (a - 1))
    (Eb : (J + c - 1) * (f - 1) - k * (i - d) ≤ 0) (vr : (f - 1) + i * (a - m) ≤ 0)
    (hT : T * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hu : b * u = 1 - a + m * T) :
    0 < J + k * T - u * (1 - c) := by
  have i1 : i < 1 := iJ.trans J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have p0 : 0 < 1 - s0 := sub_pos.2 s01
  have J0 := i0.trans iJ
  have D0 := sub_pos.2 P0
  have df : d < f := by linarith
  have r0 : 0 < f - 1 := sub_pos.2 f1
  have Du : (b * f - d * m) * u = f * (1 - a) + (1 - i) * m := by
    refine mul_left_cancel₀ b0.ne' ?_
    linear_combination (b * f - d * m) * hu + m * hT
  have id : (b * f - d * m) * (J + k * T - u * (1 - c)) =
      b * (J * f + k * (1 - i)) - m * (J * d + (1 - c) * (1 - i)) + (a - 1) * ((1 - c) * f - k * d) := by
    linear_combination k * hT - (1 - c) * Du
  refine pos_of_mul_pos_right (a := b * f - d * m) ?_ D0.le
  rw [id]
  rcases le_or_gt 0 ((1 - c) * f - k * d) with C1 | C1
  · have c1 : c < 1 := by
      by_contra! h
      linarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ f by linarith), mul_pos k0 d0]
    have h1 := mul_le_mul_of_nonneg_right K C1
    have h2 : 0 < b * (f - d) * (J * d + (1 - c) * (1 - i)) :=
      mul_pos (mul_pos b0 (sub_pos.2 df)) (add_pos (mul_pos J0 d0) (mul_pos (sub_pos.2 c1) j0))
    have h3 : 0 ≤ (b - m) * (J * d + (1 - c) * (1 - i)) * d :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 mb) (add_pos (mul_pos J0 d0) (mul_pos (sub_pos.2 c1) j0)).le) d0.le
    have : 0 < d * (b * (J * f + k * (1 - i)) - m * (J * d + (1 - c) * (1 - i)) + (a - 1) * ((1 - c) * f - k * d)) := by
      linarith
    exact pos_of_mul_pos_right this d0.le
  · have M0 : i * (1 - c) - J * d < 0 := by
      by_contra! h
      have h1 := mul_lt_mul_of_pos_left (show (1 - c) * f < k * d by linarith) i0
      have h2 := mul_le_mul_of_nonneg_right (show J * d ≤ i * (1 - c) by linarith) (show 0 ≤ f by linarith)
      have h3 : d * (J * f) < d * (i * k) := by linarith
      have h4 := lt_of_mul_lt_mul_left h3 d0.le
      have h5 := mul_lt_mul_of_pos_left h4 j0
      have h6 := mul_lt_mul_of_pos_left s1pos i0
      have h7 : 0 < f * (J - i) := mul_pos (by linarith) (sub_pos.2 iJ)
      linarith
    obtain ⟨E1, hE⟩ : ∃ E1, E1 = (J + k) * d + (c - 1) * ((f - 1) + i) := ⟨_, rfl⟩
    have eE : J * d + (1 - c) * (1 - i) - ((1 - c) * f - k * d) = E1 := by rw [hE]; ring
    have rv : f - 1 ≤ i * (m - a) := by linarith
    have am : a ≤ m := by
      have : 0 ≤ i * (m - a) := r0.le.trans rv
      linarith [nonneg_of_mul_nonneg_right this i0]
    have low : b * (J * f + k * (1 - i)) - m * E1 + (1 + (f - 1) / i) * -((1 - c) * f - k * d) ≤
        b * (J * f + k * (1 - i)) - m * (J * d + (1 - c) * (1 - i)) + (a - 1) * ((1 - c) * f - k * d) := by
      have h1 : (f - 1) / i ≤ m - a := (div_le_iff₀ i0).2 (by linarith)
      have h2 := mul_le_mul_of_nonpos_right (show a - 1 ≤ m - 1 - (f - 1) / i by linarith) C1.le
      have e3 : m * (J * d + (1 - c) * (1 - i)) = m * E1 + m * ((1 - c) * f - k * d) := by rw [← eE]; ring
      linarith
    refine lt_of_lt_of_le ?_ low
    have hr0 : 0 ≤ (f - 1) / i := div_nonneg r0.le i0.le
    have C1pos : 0 < -((1 - c) * f - k * d) := by linarith
    have last : 0 < (1 + (f - 1) / i) * -((1 - c) * f - k * d) := mul_pos (by linarith) C1pos
    have JF : 0 < b * (J * f + k * (1 - i)) := mul_pos b0 (add_pos (mul_pos J0 (by linarith)) (mul_pos k0 j0))
    rcases le_or_gt E1 0 with E0 | E0
    · linarith [mul_nonpos_of_nonneg_of_nonpos m0.le E0]
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = J * f + k * (1 - i) - s0 * E1 := ⟨_, rfl⟩
    have h1 : m * E1 ≤ (b * s0 - H) * E1 := mul_le_mul_of_nonneg_right (by linarith) E0.le
    have mid : b * Q - -H * E1 + (1 + (f - 1) / i) * -((1 - c) * f - k * d) ≤
        b * (J * f + k * (1 - i)) - m * E1 + (1 + (f - 1) / i) * -((1 - c) * f - k * d) := by
      rw [hQ]; linarith
    refine lt_of_lt_of_le ?_ mid
    have rg : f - 1 = d * s0 + i * -H := by linarith
    have g0 : 0 < -H := neg_pos.2 H0
    have Jpi : (1 - s0) * i < J := by
      have := mul_lt_mul_of_pos_right (show 1 - s0 < 1 by linarith) i0
      linarith
    have Qb : J + k * (1 - i) + k * d * (1 - s0) + (1 - s0) * (f - 1) * (c - 1) + J * (f - 1) - (1 - s0) * i ≤ Q := by
      have eQ : Q - (J + k * (1 - i) + k * d * (1 - s0) + (1 - s0) * (f - 1) * (c - 1) + J * (f - 1) - (1 - s0) * i) =
          -((J + c - 1) * (f - 1) - k * (i - d)) := by
        have ef : f = 1 - i * H + d * s0 := by linarith
        have ek : k = 1 - J * H - c * s0 := by linarith
        rw [hQ, hE, ef, ek]; ring
      linarith
    obtain ⟨-, Jc⟩ := jc_of i0 J0 k0 big f1 Eb M0 (by
      have h1 : 0 < (J * d + i * c) * (1 - s0) := mul_pos (add_pos (mul_pos J0 d0) (mul_pos i0 c0)) p0
      have h2 : (J * d + i * c) * (1 - s0) = i * k - J * (f - 1) - (i * (1 - c) - J * d) := by linear_combination J * e2 - i * e1
      linarith)
    obtain ⟨Q0, S1⟩ := S_pos i0 i1 d0 J0 k0 s00 g0 p0 f1 df (show f - 1 = d * s0 + i * -H by linarith) Jpi Jc rfl (by linarith) Qb
    have bfi : (f - 1) / i + 1 / i < b := by
      have h2 : (f - 1) / i ≤ m - a := (div_le_iff₀ i0).2 (by linarith)
      have h3 : 1 / i < a := (div_lt_iff₀ i0).2 (by linarith)
      linarith
    have bQ : (f - 1) / i * Q + 1 / i * Q < b * Q := by
      have := mul_lt_mul_of_pos_right bfi Q0; linarith
    have S : 0 < f * Q - i * -H * E1 + (i + (f - 1)) * -((1 - c) * f - k * d) := by
      have eS : f * Q - i * -H * E1 + (i + (f - 1)) * -((1 - c) * f - k * d) =
          f * Q + (i + (f - 1)) * (c - 1) * (1 + d * s0) + k * d * (i + d * s0) - i * -H * J * d := by
        have ef : f = 1 - i * H + d * s0 := by linarith
        rw [hE, ef]; ring
      rw [eS]; exact S1
    have e4 : b * Q - -H * E1 + (1 + (f - 1) / i) * -((1 - c) * f - k * d) =
        (b * Q - ((f - 1) / i * Q + 1 / i * Q)) + (f * Q - i * -H * E1 + (i + (f - 1)) * -((1 - c) * f - k * d)) / i := by
      field_simp
      ring
    rw [e4]
    exact add_pos (sub_pos.2 bQ) (div_pos S i0)

end BothHidden

end MinimalityExtra.PentagonalBipyramid

namespace MinimalityExtra.PentagonalBipyramid.BothHidden

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.EdgeViewOfABipyramid (rename)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

/-! ## The two theorems by a view -/

theorem face_eq {t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x t n) (i j : Fin 7) (hi : i ∈ t := by decide) (hj : j ∈ t := by decide) :
    ⟪n, x i - x 3⟫ = ⟪n, x j - x 3⟫ := FarSideOfAFace.face_eq h i j hi hj

theorem face_lt {t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x t n) (i j : Fin 7) (hi : i ∉ t := by decide) (hj : j ∈ t := by decide) :
    ⟪n, x i - x 3⟫ < ⟪n, x j - x 3⟫ := FarSideOfAFace.face_lt h i j hi hj

theorem sub3 (n : ℝ³) (i j : Fin 7) : ⟪n, x i - x j⟫ = ⟪n, x i - x 3⟫ - ⟪n, x j - x 3⟫ := by
  rw [← inner_sub_right, sub_sub_sub_cancel_right]

theorem evC (R : N.Ring x U V) (n : ℝ³) : N.a * ⟪n, x 2 - x 3⟫ = ⟪n, x 5 - x 3⟫ - N.b * ⟪n, x 4 - x 3⟫ + N.m * ⟪n, x 6 - x 3⟫ := by
  have := (R.ev n).1
  linarith

/-- An apex edge at a narrow vertex, with the apexes exchanged. -/
theorem apexEdge_swapped (R : N.Ring x U V) (L : N.Label) (A3 : N.c * (N.a - 1 - N.m) ≤ N.b * (N.J + N.k - 1))
    (bf : N.b + N.d * N.m < N.b * N.f) (Eb : 0 < (N.J + N.c - 1) * (N.f - 1) - N.k * (N.i - N.d)) : Loc x := by
  have h235 : 0 < ⟪U 2, x 6 - x 1⟫ := by
    have z5 : ⟪U 2, x 5 - x 3⟫ = 0 := by rw [face_eq R.a2 5 3, sub_self, inner_zero_right]
    have z2 : ⟪U 2, x 2 - x 3⟫ = 0 := by rw [face_eq R.a2 2 3, sub_self, inner_zero_right]
    have E0 : ⟪U 2, x 4 - x 3⟫ < 0 := by
      have := face_lt R.a2 4 3; rwa [sub_self, inner_zero_right] at this
    have eC := evC R (U 2)
    rw [z2, z5] at eC
    rw [sub3 (U 2) 6 1, (R.ev (U 2)).2.2, z5]
    have key : 0 < N.m * (⟪U 2, x 6 - x 3⟫ - (N.i * 0 - N.d * ⟪U 2, x 4 - x 3⟫ + N.f * ⟪U 2, x 6 - x 3⟫)) := by
      have e : N.m * (⟪U 2, x 6 - x 3⟫ - (N.i * 0 - N.d * ⟪U 2, x 4 - x 3⟫ + N.f * ⟪U 2, x 6 - x 3⟫)) =
          (N.b * N.f - N.b - N.d * N.m) * -⟪U 2, x 4 - x 3⟫ := by linear_combination (N.f - 1) * eC
      rw [e]; exact mul_pos (by linarith) (neg_pos.2 E0)
    exact pos_of_mul_pos_right key L.m0.le
  have h045 : 0 < ⟪U 4, x 6 - x 1⟫ := by
    have t0 : 0 < ⟪U 4, x 5 - x 3⟫ := by
      have := face_lt R.a4 3 5; rwa [sub_self, inner_zero_right] at this
    have e4 : ⟪U 4, x 4 - x 3⟫ = ⟪U 4, x 5 - x 3⟫ := face_eq R.a4 4 5
    have eA := (R.ev (U 4)).2.1
    rw [face_eq R.a4 0 5, e4] at eA
    rw [sub3 (U 4) 6 1, (R.ev (U 4)).2.2, e4]
    have key : 0 < N.k * (⟪U 4, x 6 - x 3⟫ - (N.i * ⟪U 4, x 5 - x 3⟫ - N.d * ⟪U 4, x 5 - x 3⟫ + N.f * ⟪U 4, x 6 - x 3⟫)) := by
      have e : N.k * (⟪U 4, x 6 - x 3⟫ - (N.i * ⟪U 4, x 5 - x 3⟫ - N.d * ⟪U 4, x 5 - x 3⟫ + N.f * ⟪U 4, x 6 - x 3⟫)) =
          ((N.J + N.c - 1) * (N.f - 1) - N.k * (N.i - N.d)) * ⟪U 4, x 5 - x 3⟫ := by linear_combination (N.f - 1) * eA
      rw [e]; exact mul_pos Eb t0
    exact pos_of_mul_pos_right key L.k0.le
  let σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 6, 5]
  refine Loc.of_comp (σ := σ) (by decide) ?_
  refine bipyramidApexEdgeAtNarrowVertexLocally (fun j => x (σ j)) ![V 0, V 1, V 2, V 3, V 4] ![U 0, U 1, U 2, U 3, U 4]
    (rename R.b0 σ (by decide)) (rename R.b1 σ (by decide)) (rename R.a0 σ (by decide)) (rename R.a1 σ (by decide)) (rename R.a2 σ (by decide))
    (rename R.a4 σ (by decide)) ?_ h235 h045
  change 0 ≤ det3 (x 6 - x 0) (x 5 - x 0) (x 1 - x 0) * det3 (x 6 - x 0) (x 5 - x 0) (x 2 - x 0)
  have sw : ∀ a b c d : ℝ³, det3 b a c * det3 b a d = det3 a b c * det3 a b d := fun a b c d => by simp only [det3]; ring
  rw [sw]
  have a0 := L.a0.ne'
  have hC : x 2 - x 3 = N.a⁻¹ • (x 5 - x 3) + (-N.b * N.a⁻¹) • (x 4 - x 3) + (N.m * N.a⁻¹) • (x 6 - x 3) := by
    have e : x 2 - x 3 = N.a⁻¹ • (N.a • (x 2 - x 3)) := by rw [smul_smul, inv_mul_cancel₀ a0, one_smul]
    rw [e, show N.a • (x 2 - x 3) = (x 5 - x 3) - N.b • (x 4 - x 3) + N.m • (x 6 - x 3) by rw [R.hm]; module]
    module
  have h5 : x 5 - x 0 = (1 - N.J) • (x 5 - x 3) + (-N.c) • (x 4 - x 3) + (-N.k) • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 5) (x 0) (x 3), R.hA]; module
  have h6 : x 6 - x 0 = (-N.J) • (x 5 - x 3) + (-N.c) • (x 4 - x 3) + (1 - N.k) • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 6) (x 0) (x 3), R.hA]; module
  have h1 : x 1 - x 0 = (N.i - N.J) • (x 5 - x 3) + (-N.d - N.c) • (x 4 - x 3) + (N.f - N.k) • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 1) (x 0) (x 3), R.hA, R.hB]; module
  have h2 : x 2 - x 0 = (N.a⁻¹ - N.J) • (x 5 - x 3) + (-N.b * N.a⁻¹ - N.c) • (x 4 - x 3) + (N.m * N.a⁻¹ - N.k) • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 2) (x 0) (x 3), hC, R.hA]; module
  have e1 : det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) = (N.c * (1 - N.i - N.f) - N.d * (N.J + N.k - 1)) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
    rw [h5, h6, h1, FarSideOfAFace.det_comb]; ring
  have e2 : det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) = ((N.c * (N.a - 1 - N.m) - N.b * (N.J + N.k - 1)) * N.a⁻¹) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
    rw [h5, h6, h2, FarSideOfAFace.det_comb]; field_simp; ring
  rw [e1, e2]
  have p : 0 ≤ (N.c * (1 - N.i - N.f) - N.d * (N.J + N.k - 1)) * ((N.c * (N.a - 1 - N.m) - N.b * (N.J + N.k - 1)) * N.a⁻¹) :=
    mul_nonneg_of_nonpos_of_nonpos L.o1.le (mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_pos.2 L.a0).le)
  have := mul_nonneg p (sq_nonneg (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)))
  linarith

/-- An apex edge at a narrow vertex, at the vertex `1`. -/
theorem apexEdge_turned (R : N.Ring x U V) (L : N.Label) (K : N.b * (1 - N.i) ≤ N.d * (N.a - 1)) (am : N.a < N.m)
    (y : ∀ R' : ℝ, (1 - N.i) * R' = N.f - N.d * N.s1 → R' + N.m - N.b * N.s1 < N.a) : Loc x := by
  have h345 : 0 < ⟪U 3, x 6 - x 2⟫ := by
    have z5 : ⟪U 3, x 5 - x 3⟫ = 0 := by rw [face_eq R.a3 5 3, sub_self, inner_zero_right]
    have z4 : ⟪U 3, x 4 - x 3⟫ = 0 := by rw [face_eq R.a3 4 3, sub_self, inner_zero_right]
    have G0 : ⟪U 3, x 6 - x 3⟫ < 0 := by
      have := face_lt R.a3 6 3; rwa [sub_self, inner_zero_right] at this
    have eC := evC R (U 3)
    rw [z4, z5] at eC
    rw [sub3 (U 3) 6 2]
    have key : 0 < N.a * (⟪U 3, x 6 - x 3⟫ - ⟪U 3, x 2 - x 3⟫) := by
      have e : N.a * (⟪U 3, x 6 - x 3⟫ - ⟪U 3, x 2 - x 3⟫) = (N.m - N.a) * -⟪U 3, x 6 - x 3⟫ := by linear_combination -eC
      rw [e]; exact mul_pos (sub_pos.2 am) (neg_pos.2 G0)
    exact pos_of_mul_pos_right key L.a0.le
  have h015 : 0 < ⟪U 0, x 6 - x 2⟫ := by
    obtain ⟨g0, e4, p0⟩ := vals015 R L
    obtain ⟨R', hR⟩ : ∃ R', (1 - N.i) * R' = N.f - N.d * N.s1 := ⟨_, mul_div_cancel₀ _ (sub_pos.2 L.i1).ne'⟩
    have eB := (R.ev (U 0)).2.2
    rw [face_eq R.a0 1 5, e4] at eB
    have et : ⟪U 0, x 5 - x 3⟫ = R' * ⟪U 0, x 6 - x 3⟫ := mul_left_cancel₀ (sub_pos.2 L.i1).ne' (by
      linear_combination eB - ⟪U 0, x 6 - x 3⟫ * hR)
    have eC := evC R (U 0)
    rw [e4, et] at eC
    rw [sub3 (U 0) 6 2]
    have key : 0 < N.a * (⟪U 0, x 6 - x 3⟫ - ⟪U 0, x 2 - x 3⟫) := by
      have e : N.a * (⟪U 0, x 6 - x 3⟫ - ⟪U 0, x 2 - x 3⟫) = (N.a - (R' + N.m - N.b * N.s1)) * ⟪U 0, x 6 - x 3⟫ := by linear_combination -eC
      rw [e]; exact mul_pos (sub_pos.2 (y R' hR)) g0
    exact pos_of_mul_pos_right key L.a0.le
  let σ : Fin 7 → Fin 7 := ![1, 2, 3, 4, 0, 6, 5]
  refine Loc.of_comp (σ := σ) (by decide) ?_
  refine bipyramidApexEdgeAtNarrowVertexLocally (fun j => x (σ j)) ![V 1, V 2, V 3, V 4, V 0] ![U 1, U 2, U 3, U 4, U 0]
    (rename R.b1 σ (by decide)) (rename R.b2 σ (by decide)) (rename R.a1 σ (by decide)) (rename R.a2 σ (by decide)) (rename R.a3 σ (by decide))
    (rename R.a0 σ (by decide)) ?_ h345 h015
  change 0 ≤ det3 (x 6 - x 1) (x 5 - x 1) (x 2 - x 1) * det3 (x 6 - x 1) (x 5 - x 1) (x 3 - x 1)
  have sw : ∀ a b c d : ℝ³, det3 b a c * det3 b a d = det3 a b c * det3 a b d := fun a b c d => by simp only [det3]; ring
  rw [sw]
  have a0 := L.a0.ne'
  have hC : x 2 - x 3 = N.a⁻¹ • (x 5 - x 3) + (-N.b * N.a⁻¹) • (x 4 - x 3) + (N.m * N.a⁻¹) • (x 6 - x 3) := by
    have e : x 2 - x 3 = N.a⁻¹ • (N.a • (x 2 - x 3)) := by rw [smul_smul, inv_mul_cancel₀ a0, one_smul]
    rw [e, show N.a • (x 2 - x 3) = (x 5 - x 3) - N.b • (x 4 - x 3) + N.m • (x 6 - x 3) by rw [R.hm]; module]
    module
  have h5 : x 5 - x 1 = (1 - N.i) • (x 5 - x 3) + N.d • (x 4 - x 3) + (-N.f) • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 5) (x 1) (x 3), R.hB]; module
  have h6 : x 6 - x 1 = (-N.i) • (x 5 - x 3) + N.d • (x 4 - x 3) + (1 - N.f) • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 6) (x 1) (x 3), R.hB]; module
  have h2 : x 2 - x 1 = (N.a⁻¹ - N.i) • (x 5 - x 3) + (-N.b * N.a⁻¹ + N.d) • (x 4 - x 3) + (N.m * N.a⁻¹ - N.f) • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 2) (x 1) (x 3), hC, R.hB]; module
  have h3 : x 3 - x 1 = (-N.i) • (x 5 - x 3) + N.d • (x 4 - x 3) + (-N.f) • (x 6 - x 3) := by
    rw [← neg_sub, R.hB]; module
  have e1 : det3 (x 5 - x 1) (x 6 - x 1) (x 2 - x 1) = ((N.d * (1 + N.m - N.a) - N.b * (N.i + N.f - 1)) * N.a⁻¹) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
    rw [h5, h6, h2, FarSideOfAFace.det_comb]; field_simp; ring
  have e2 : det3 (x 5 - x 1) (x 6 - x 1) (x 3 - x 1) = -N.d * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
    rw [h5, h6, h3, FarSideOfAFace.det_comb]; ring
  rw [e1, e2]
  have le : N.d * (1 + N.m - N.a) - N.b * (N.i + N.f - 1) ≤ 0 := by linarith [L.L0]
  have p : 0 ≤ (N.d * (1 + N.m - N.a) - N.b * (N.i + N.f - 1)) * N.a⁻¹ * -N.d :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg le (inv_pos.2 L.a0).le) (neg_nonpos.2 L.d0.le)
  have := mul_nonneg p (sq_nonneg (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)))
  linarith

/-- The face `126` in numbers. -/
theorem vals126 (R : N.Ring x U V) (L : N.Label) {Nn v : ℝ} (hN : Nn * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a))
    (hv : N.b * v = Nn + N.m - N.a) : 0 < ⟪V 1, x 6 - x 3⟫ ∧ ⟪V 1, x 5 - x 3⟫ = Nn * ⟪V 1, x 6 - x 3⟫ ∧ ⟪V 1, x 4 - x 3⟫ = v * ⟪V 1, x 6 - x 3⟫ := by
  obtain ⟨g0, h1, -⟩ := FarSideOfAFace.vals126 (x := x) (U := U) (V := V)
    ⟨R.a0, R.a1, R.a2, R.a3, R.a4, R.b0, R.b1, R.b2, R.b3, R.b4, R.hm, R.hA, R.hB, R.c0, R.d0, R.iJ, R.J1⟩ L.b0.ne'
  have e5 : ⟪V 1, x 5 - x 3⟫ = Nn * ⟪V 1, x 6 - x 3⟫ := mul_left_cancel₀ (sub_pos.2 L.di).ne' (by
    linear_combination h1 - ⟪V 1, x 6 - x 3⟫ * hN)
  refine ⟨g0, e5, mul_left_cancel₀ L.b0.ne' ?_⟩
  have eC := evC R (V 1)
  rw [face_eq R.b1 2 6] at eC
  linear_combination eC + e5 - ⟪V 1, x 6 - x 3⟫ * hv

/-- The face `126` at the vertex `0`. -/
theorem val126_A (R : N.Ring x U V) (L : N.Label) {Nn v : ℝ} (hN : Nn * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a))
    (hv : N.b * v = Nn + N.m - N.a) : N.J * Nn + N.c * v + N.k < 1 := by
  obtain ⟨g0, e5, e4⟩ := vals126 R L hN hv
  have h := face_lt R.b1 0 6
  rw [(R.ev (V 1)).2.1, e5, e4] at h
  refine lt_of_mul_lt_mul_right (a := ⟪V 1, x 6 - x 3⟫) ?_ g0.le
  linarith

/-- A side across a plane, turned by two. -/
theorem sideAcross_turned (R : N.Ring x U V) (L : N.Label) (A3 : N.c * (N.a - 1 - N.m) ≤ N.b * (N.J + N.k - 1))
    (near : N.m ≤ N.a - 1 + N.b) {Nn v u T : ℝ}
    (hN : Nn * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a)) (hv : N.b * v = Nn + N.m - N.a)
    (hT : T * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1)) (hu : N.b * u = 1 - N.a + N.m * T)
    (s1 : 0 < N.b * N.k - N.m * (1 - N.c)) (s2 : 0 < N.b * N.J + N.c - 1) (s3 : 0 < N.J + N.k * T - u * (1 - N.c))
    (s4 : 0 < N.J * Nn + N.k - v * (1 - N.c)) : Loc x := by
  have h235 : 0 < ⟪U 2, x 4 - x 0⟫ := by
    have z5 : ⟪U 2, x 5 - x 3⟫ = 0 := by rw [face_eq R.a2 5 3, sub_self, inner_zero_right]
    have z2 : ⟪U 2, x 2 - x 3⟫ = 0 := by rw [face_eq R.a2 2 3, sub_self, inner_zero_right]
    have E0 : ⟪U 2, x 4 - x 3⟫ < 0 := by
      have := face_lt R.a2 4 3; rwa [sub_self, inner_zero_right] at this
    have eC := evC R (U 2)
    rw [z2, z5] at eC
    rw [sub3 (U 2) 4 0, (R.ev (U 2)).2.1, z5]
    have key : 0 < N.m * (⟪U 2, x 4 - x 3⟫ - (N.J * 0 + N.c * ⟪U 2, x 4 - x 3⟫ + N.k * ⟪U 2, x 6 - x 3⟫)) := by
      have e : N.m * (⟪U 2, x 4 - x 3⟫ - (N.J * 0 + N.c * ⟪U 2, x 4 - x 3⟫ + N.k * ⟪U 2, x 6 - x 3⟫)) =
          (N.b * N.k - N.m * (1 - N.c)) * -⟪U 2, x 4 - x 3⟫ := by linear_combination N.k * eC
      rw [e]; exact mul_pos s1 (neg_pos.2 E0)
    exact pos_of_mul_pos_right key L.m0.le
  have h236 : 0 < ⟪V 2, x 4 - x 0⟫ := by
    have z6 : ⟪V 2, x 6 - x 3⟫ = 0 := by rw [face_eq R.b2 6 3, sub_self, inner_zero_right]
    have z2 : ⟪V 2, x 2 - x 3⟫ = 0 := by rw [face_eq R.b2 2 3, sub_self, inner_zero_right]
    have E0 : ⟪V 2, x 4 - x 3⟫ < 0 := by
      have := face_lt R.b2 4 3; rwa [sub_self, inner_zero_right] at this
    have eC := evC R (V 2)
    rw [z2, z6] at eC
    rw [sub3 (V 2) 4 0, (R.ev (V 2)).2.1, z6]
    have e : ⟪V 2, x 4 - x 3⟫ - (N.J * ⟪V 2, x 5 - x 3⟫ + N.c * ⟪V 2, x 4 - x 3⟫ + N.k * 0) =
        (N.b * N.J + N.c - 1) * -⟪V 2, x 4 - x 3⟫ := by linear_combination N.J * eC
    rw [e]; exact mul_pos s2 (neg_pos.2 E0)
  have h125 : ⟪U 1, x 4 - x 0⟫ < 0 := by
    have t0 : 0 < ⟪U 1, x 5 - x 3⟫ := by
      have := face_lt R.a1 3 5; rwa [sub_self, inner_zero_right] at this
    have eC := evC R (U 1)
    rw [face_eq R.a1 2 5] at eC
    have eB := (R.ev (U 1)).2.2
    rw [face_eq R.a1 1 5] at eB
    have eG : ⟪U 1, x 6 - x 3⟫ = T * ⟪U 1, x 5 - x 3⟫ := mul_left_cancel₀ (sub_pos.2 L.L0).ne' (by
      linear_combination -N.b * eB + N.d * eC - ⟪U 1, x 5 - x 3⟫ * hT)
    have eE : ⟪U 1, x 4 - x 3⟫ = u * ⟪U 1, x 5 - x 3⟫ := mul_left_cancel₀ L.b0.ne' (by
      linear_combination eC + N.m * eG - ⟪U 1, x 5 - x 3⟫ * hu)
    rw [sub3 (U 1) 4 0, (R.ev (U 1)).2.1, eG, eE]
    have := mul_pos s3 t0
    linarith
  have h126 : ⟪V 1, x 4 - x 0⟫ < 0 := by
    obtain ⟨g0, e5, e4⟩ := vals126 R L hN hv
    rw [sub3 (V 1) 4 0, (R.ev (V 1)).2.1, e5, e4]
    have := mul_pos s4 g0
    linarith
  let σ : Fin 7 → Fin 7 := ![2, 3, 4, 0, 1, 5, 6]
  refine Loc.of_comp (σ := σ) (by decide) ?_
  refine bipyramidWithSideAcrossPlaneLocally (fun j => x (σ j)) ![U 2, U 3, U 4, U 0, U 1] ![V 2, V 3, V 4, V 0, V 1]
    (rename R.a2 σ (by decide)) (rename R.a3 σ (by decide)) (rename R.a4 σ (by decide)) (rename R.a0 σ (by decide)) (rename R.a1 σ (by decide))
    (rename R.b2 σ (by decide)) (rename R.b3 σ (by decide)) (rename R.b4 σ (by decide)) (rename R.b0 σ (by decide)) (rename R.b1 σ (by decide))
    h235 h236 h125 h126 ?_
  change det3 (x 5 - x 2) (x 6 - x 2) (x 4 - x 2) * det3 (x 5 - x 2) (x 6 - x 2) (x 0 - x 2) ≤ 0
  have a0 := L.a0.ne'
  have hC : x 2 - x 3 = N.a⁻¹ • (x 5 - x 3) + (-N.b * N.a⁻¹) • (x 4 - x 3) + (N.m * N.a⁻¹) • (x 6 - x 3) := by
    have e : x 2 - x 3 = N.a⁻¹ • (N.a • (x 2 - x 3)) := by rw [smul_smul, inv_mul_cancel₀ a0, one_smul]
    rw [e, show N.a • (x 2 - x 3) = (x 5 - x 3) - N.b • (x 4 - x 3) + N.m • (x 6 - x 3) by rw [R.hm]; module]
    module
  have h5 : x 5 - x 2 = (1 - N.a⁻¹) • (x 5 - x 3) + (N.b * N.a⁻¹) • (x 4 - x 3) + (-N.m * N.a⁻¹) • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 5) (x 2) (x 3), hC]; module
  have h6 : x 6 - x 2 = (-N.a⁻¹) • (x 5 - x 3) + (N.b * N.a⁻¹) • (x 4 - x 3) + (1 - N.m * N.a⁻¹) • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 6) (x 2) (x 3), hC]; module
  have h4 : x 4 - x 2 = (-N.a⁻¹) • (x 5 - x 3) + (1 + N.b * N.a⁻¹) • (x 4 - x 3) + (-N.m * N.a⁻¹) • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 4) (x 2) (x 3), hC]; module
  have h0 : x 0 - x 2 = (N.J - N.a⁻¹) • (x 5 - x 3) + (N.c + N.b * N.a⁻¹) • (x 4 - x 3) + (N.k - N.m * N.a⁻¹) • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 0) (x 2) (x 3), hC, R.hA]; module
  have e1 : det3 (x 5 - x 2) (x 6 - x 2) (x 4 - x 2) = ((N.m - N.a + 1 - N.b) * N.a⁻¹) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
    rw [h5, h6, h4, FarSideOfAFace.det_comb]; field_simp; ring
  have e2 : det3 (x 5 - x 2) (x 6 - x 2) (x 0 - x 2) = ((N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) * N.a⁻¹) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
    rw [h5, h6, h0, FarSideOfAFace.det_comb]; field_simp; ring
  rw [e1, e2]
  have p : (N.m - N.a + 1 - N.b) * N.a⁻¹ * ((N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) * N.a⁻¹) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_pos.2 L.a0).le)
      (mul_nonneg (by linarith) (inv_pos.2 L.a0).le)
  have := mul_nonpos_of_nonpos_of_nonneg p (sq_nonneg (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)))
  linarith

/-! ## Assembly -/

/-- **The face `046` hidden, `K ≤ 0`, `S₀ ≤ 0` and `4` a center.** Nothing is assumed about the face `045`. -/
theorem low_center (R : N.Ring x U V) (L : N.Label) (c4 : Center x 4)
    (Y : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (K : N.b * (1 - N.i) ≤ N.d * (N.a - 1)) (S0 : N.H + N.m ≤ N.b * N.s0) : Loc x := by
  rcases lt_or_ge N.b N.m with mb | mb
  · exact J_neighbor R L mb
  obtain ⟨H0, z0⟩ := center_low R L c4 S0
  have s01 := s0_lt_one_of_faces R L
  have s00 := L.s10.trans L.s01
  have J0 := L.i0.trans L.iJ
  have i1 := L.iJ.trans L.J1
  have a1 := NarrowB.a_gt_one L K
  have ia := ia_big L.i0 i1 L.d0 L.di K
  have big := L.big
  have bf := bf_big L.d0 L.di L.e2 H0 S0
  have f1 : 1 < N.f := by
    have e := L.e2
    linarith [mul_neg_of_pos_of_neg L.i0 H0, mul_pos L.d0 s00]
  have Q0 := sub_pos.2 L.di
  have P0 := sub_pos.2 L.L0
  have u1 := OneFaceHidden.u_neg a1 L.m0 L.b0 L.L0 K
  obtain ⟨Nn, hN⟩ : ∃ Nn, Nn * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) := ⟨_, div_mul_cancel₀ _ Q0.ne'⟩
  obtain ⟨v, hv⟩ : ∃ v, N.b * v = Nn + N.m - N.a := ⟨_, mul_div_cancel₀ _ L.b0.ne'⟩
  have Nneg : Nn < 0 := by
    have : Nn * (N.i * N.b - N.d) < 0 := by
      rw [hN]; linarith [mul_pos L.d0 L.a0]
    exact neg_of_mul_neg_left this Q0.le
  have iNv : N.i * Nn - N.d * v + N.f = 1 := by
    have : N.b * (N.i * Nn - N.d * v + N.f) = N.b * 1 := by linear_combination hN - N.d * hv
    exact mul_left_cancel₀ L.b0.ne' this
  have vneg : v < 0 → 1 - N.f < N.i * (N.a - N.m) := fun h => by
    have h1 : (N.i * N.b - N.d) * v < 0 := mul_neg_of_pos_of_neg Q0 h
    have e : (N.i * N.b - N.d) * v = 1 - N.f + N.i * (N.m - N.a) := by linear_combination N.i * hv + iNv
    linarith
  rcases le_or_gt (N.c * (N.a - 1 - N.m)) (N.b * (N.J + N.k - 1)) with A3 | A3
  · rcases lt_or_ge 0 ((N.J + N.c - 1) * (N.f - 1) - N.k * (N.i - N.d)) with Eb | Eb
    · exact apexEdge_swapped R L A3 bf Eb
    have e : 1 + N.d ≤ N.i + N.f := by
      by_contra! h
      exact absurd (Eb_pos big L.k0 f1 h.le) (not_lt.2 Eb)
    rcases lt_or_ge v 0 with v0 | v0
    · exact J_ringEdge R L e u1 (vneg v0)
    have Ja : 1 < N.J * N.a := ia.trans (mul_lt_mul_of_pos_right L.iJ L.a0)
    have km := k_small L.b0 J0 L.c0 v0 hv Ja (val126_A R L hN hv)
    obtain ⟨s1, s2⟩ := sa12 L.b0 L.m0 J0 L.k0 s00 s01 L.e1 H0 S0 Y km
    have rv : (N.f - 1) + N.i * (N.a - N.m) ≤ 0 := by
      have h1 : 0 ≤ (N.i * N.b - N.d) * v := mul_nonneg Q0.le v0
      have e' : (N.i * N.b - N.d) * v = 1 - N.f + N.i * (N.m - N.a) := by linear_combination N.i * hv + iNv
      linarith
    obtain ⟨T, hT⟩ : ∃ T, T * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1) := ⟨_, div_mul_cancel₀ _ P0.ne'⟩
    obtain ⟨u, hu⟩ : ∃ u, N.b * u = 1 - N.a + N.m * T := ⟨_, mul_div_cancel₀ _ L.b0.ne'⟩
    have s3 := sa3 L.b0 L.m0 L.i0 L.iJ L.J1 L.d0 L.c0 L.k0 big s00 s01 mb ia f1 L.L0 L.e1 L.e2 e H0 S0 (by
      have h1 := mul_pos L.s10 (add_pos (mul_pos L.c0 (sub_pos.2 i1)) (mul_pos L.d0 (sub_pos.2 L.J1)))
      have := L.es; linarith) K Eb rv hT hu
    have s4 := sa4 L.i0 L.iJ L.J1 L.d0 L.di L.c0 L.k0 big s01 mb ia f1 L.e1 L.e2 e Eb hN Nneg v0 iNv
    exact sideAcross_turned R L A3 (by linarith) hN hv hT hu s1 s2 s3 s4
  · rcases lt_or_ge N.a N.m with am | am
    · refine apexEdge_turned R L K am fun R' hR => ?_
      have e1 := L.R_eq hR
      have T1 := L.T1
      have R1 : 1 < R' := by
        have : (1 - N.i) * 1 < (1 - N.i) * R' := by rw [hR]; linarith
        exact lt_of_mul_lt_mul_left this (sub_pos.2 i1).le
      have h1 : N.c * (1 + N.m - N.a) < N.b * (1 - N.J - N.k) := by linarith
      have Jk : N.J + N.k < 1 := by
        by_contra! h
        linarith [mul_pos L.c0 (show 0 < 1 + N.m - N.a by linarith), mul_nonneg L.b0.le (sub_nonneg.2 h)]
      have h2 : N.c < N.b * (1 - N.J) := by
        have h3 : 0 < N.c * (1 + N.m - N.a) := mul_pos L.c0 (by linarith)
        have : N.c * 1 < N.b * (1 - N.J - N.k) := by
          linarith [mul_pos L.c0 (sub_pos.2 am)]
        linarith [mul_pos L.b0 L.k0]
      have h4 := mul_lt_mul_of_pos_right h2 (sub_pos.2 R1)
      have e2 : N.c * (N.b * N.s1) = N.b * (1 - N.J - N.k) + N.b * (1 - N.J) * (R' - 1) := by linear_combination (-N.b) * e1
      have : N.c * (R' + N.m - N.b * N.s1) < N.c * N.a := by linarith
      exact lt_of_mul_lt_mul_left this L.c0.le
    · have v0 : v < 0 := by
        have : N.b * v < 0 := by rw [hv]; linarith
        exact neg_of_mul_neg_right this L.b0.le
      rcases le_or_gt (1 + N.d) (N.i + N.f) with e | e
      · exact J_ringEdge R L e u1 (vneg v0)
      rcases lt_or_ge ((1 - N.i) * (1 - N.c - N.k)) (N.J * (N.f - N.d)) with side | low
      · exact OneFaceHidden.lemmaV R L K (vneg v0) (by linarith) side
      rcases le_or_gt 1 (N.J + N.k) with Jk | Jk
      · exact J_twoViewsAll R L Jk A3.le
      rcases le_or_gt (N.a * (N.i + N.f - N.d) + N.b) (1 + N.m) with wide | wide
      · exact J_wideAngle R L A3.le wide
      have km : N.k < N.J * N.m := by
        by_contra! h
        have j0 := sub_pos.2 i1
        have h1 : N.J * N.b * N.s0 < N.k := (by
          have := mul_lt_mul_of_pos_left z0 J0; linarith)
        have h2 : N.d * (N.J * N.b * N.s0) < N.d * N.k := mul_lt_mul_of_pos_left h1 L.d0
        have h4 := mul_lt_mul_of_pos_right L.di L.k0
        have h6 : N.J * (N.d * N.s0) < N.i * N.k := lt_of_mul_lt_mul_left (a := N.b) (by linarith) L.b0.le
        -- `Lf ≤ 0` bounds `J d s0` from below
        have fb : (1 - N.i) * (1 - N.k) + N.J * -N.H ≤ N.J * (N.f - 1) := by
          have W1 : (1 - N.i) * (N.c * (1 - N.s0)) + N.J * (1 + -N.H) ≤ N.J * N.d * (1 - N.s0) := by
            have e3 : N.J * (N.d - N.f) - (1 - N.i) * (N.c + N.k - 1) = N.J * N.d * (1 - N.s0) - ((1 - N.i) * (N.c * (1 - N.s0)) + N.J * (1 + -N.H)) := by
              have ef : N.f = 1 - N.i * N.H + N.d * N.s0 := by linarith [L.e2]
              have ek : N.k = 1 - N.J * N.H - N.c * N.s0 := by linarith [L.e1]
              rw [ef, ek]; ring
            linarith
          have h8 := mul_le_mul_of_nonneg_left W1 s00.le
          have ef : N.f = 1 - N.i * N.H + N.d * N.s0 := by linarith [L.e2]
          have ek : N.k = 1 - N.J * N.H - N.c * N.s0 := by linarith [L.e1]
          have e4 : N.J * (N.f - 1) * (1 - N.s0) = N.s0 * (N.J * N.d * (1 - N.s0)) + N.J * (N.i * -N.H) * (1 - N.s0) := by rw [ef]; ring
          have e5 : ((1 - N.i) * (1 - N.k) + N.J * -N.H) * (1 - N.s0) + N.s0 * (N.J * (1 + -N.H)) =
              N.s0 * ((1 - N.i) * (N.c * (1 - N.s0)) + N.J * (1 + -N.H)) + N.J * (N.i * -N.H) * (1 - N.s0) := by rw [ek]; ring
          have h9 : 0 < N.s0 * (N.J * (1 + -N.H)) := mul_pos s00 (mul_pos J0 (by linarith))
          have : 0 < (N.J * (N.f - 1) - ((1 - N.i) * (1 - N.k) + N.J * -N.H)) * (1 - N.s0) := by linarith
          linarith [pos_of_mul_pos_left this (sub_pos.2 s01).le]
        have h10 : (1 - N.i) * (1 - N.k) < N.i * N.k := by
          have e6 : N.J * (N.f - 1) = N.J * (N.d * N.s0) + N.i * (N.J * -N.H) := by
            have ef : N.f = 1 - N.i * N.H + N.d * N.s0 := by linarith [L.e2]
            rw [ef]; ring
          have h11 := mul_le_mul_of_nonneg_right i1.le (mul_nonneg J0.le (neg_nonneg.2 H0.le))
          linarith
        have h12 : 1 - N.i < N.k := by linarith
        have h13 := mul_le_mul_of_nonneg_left L.J1.le L.m0.le
        have h14 := mul_le_mul_of_nonneg_left mb J0.le
        linarith [show N.k < 1 - N.J by linarith, show 1 - N.J < 1 - N.i by linarith [L.iJ]]
      exact MinimalityExtra.bipyramidWithApexOnFarSideOfFaceLocally x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0
        R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.k0 L.i0 L.iJ L.J1 L.di L.L0 L.e1 L.e2 H0.le z0.le (by linarith) km am low Jk
        (by linarith)

/-- The numbers of the theorem, and of the two lemmas for `A₃ < 0 ≤ v` (first) and of the case `A₃ > 0`, `a < m` (second), are satisfiable. -/
example : ∃ a b m i d f J c k H s0 : ℝ, 0 < a ∧ 0 < b ∧ 0 < m ∧ 0 < i ∧ i < J ∧ J < 1 ∧ 0 < c ∧ 0 < d ∧ 0 < k ∧ 0 < s0 ∧ s0 < 1 ∧ d < i * b ∧ d * m < b * f ∧ m ≤ b ∧
    J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧ 1 - c - k + J * (m - b) < 0 ∧ b * (1 - i) ≤ d * (a - 1) ∧ H + m ≤ b * s0 ∧ (1 - i) * k < (1 - J) * f ∧
    c * (a - 1 - m) < b * (J + k - 1) ∧ (J + c - 1) * (f - 1) - k * (i - d) < 0 ∧ f - 1 + i * (a - m) < 0 := by
  refine ⟨5 / 2, 99 / 20, 191 / 40, 33 / 40, 5 / 8, 1 + 33 / 40 * (57 / 40) + 5 / 8 * (33 / 40), 17 / 20, 7 / 20, 1 + 17 / 20 * (57 / 40) - 7 / 20 * (33 / 40), -(57 / 40), 33 / 40, ?_⟩
  norm_num

example : ∃ a b m i d f J c k H s0 : ℝ, 0 < i ∧ i < J ∧ J < 1 ∧ 0 < c ∧ 0 < d ∧ 0 < k ∧ 0 < s0 ∧ s0 < 1 ∧ d < i * b ∧ d * m < b * f ∧ m ≤ b ∧
    J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧ 1 - c - k + J * (m - b) < 0 ∧ b * (1 - i) ≤ d * (a - 1) ∧ H + m ≤ b * s0 ∧ a < m ∧ b * (J + k - 1) < c * (a - 1 - m) := by
  refine ⟨101 / 4, 73, 29, 2 / 5, 57 / 4, 1 + 2 / 5 * (1 / 2) + 57 / 4 * (2 / 5), 1 / 2, 5 / 2, 1 / 4, -(1 / 2), 2 / 5, ?_⟩
  norm_num

end MinimalityExtra.PentagonalBipyramid.BothHidden

namespace MinimalityExtra.PentagonalBipyramid

variable {x : Fin 7 → ℝ³}

/-- The same from `HasBipyramidNumbers`. -/
theorem bipyramid_locallyRupert_of_low_face_with_a_center {a b m i d f J c k H s0 s1 : ℝ} (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1)
    (c4 : Center x 4) (Y : 1 - c - k + J * (m - b) < 0) (K : b * (1 - i) ≤ d * (a - 1))
    (S0 : H + m ≤ b * s0) : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j)) := by
  obtain ⟨U, V, R, L⟩ := exists_ring h
  exact BothHidden.low_center R L c4 Y K S0

end MinimalityExtra.PentagonalBipyramid
