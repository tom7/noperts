module

public import MinimalityExtra.PentagonalBipyramid.NonpositiveHeightNumbers
public import MinimalityExtra.StoppedWall
public import MinimalityExtra.OutlineOverASide
public import MinimalityExtra.BipyramidWithATranslatedView
public import MinimalityExtra.FiveWrongOrders

/-!
# A bipyramid over a pentagon with an apex on the far side of a face, or in its plane

Proof of `BipyramidWithAnApexOnTheFarSideOfAFaceIsLocallyRupert`. Let `w` be the view in the planes of the faces `045` and `125`.
If the face `016` is hidden in this view, a translated view applies (`translated`); otherwise the outline around the side `01` (`around`).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

namespace FarSideOfAFace

open EdgeViewOfABipyramid (rename)
open FiveWrongOrders (Loc)
open PentagonalBipyramid.NonpositiveHeight

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k q s h η : ℝ}

/-- The values of a normal at two points of its face, from the origin `x 3`. -/
theorem face_eq {t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x t n) (i j : Fin 7) (hi : i ∈ t := by decide) (hj : j ∈ t := by decide) :
    ⟪n, x i - x 3⟫ = ⟪n, x j - x 3⟫ := by
  rw [inner_sub_right, inner_sub_right, (h j hj i).1 hi]

theorem face_lt {t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x t n) (i j : Fin 7) (hi : i ∉ t := by decide) (hj : j ∈ t := by decide) :
    ⟪n, x i - x 3⟫ < ⟪n, x j - x 3⟫ := by
  rw [inner_sub_right, inner_sub_right]; linarith [(h j hj i).2 hi]

theorem zero_left {r y : ℝ} (h : r ≠ 0) (e : r * y = 0) : y = 0 := (mul_eq_zero.1 e).resolve_left h
theorem zero_right {r y : ℝ} (h : r ≠ 0) (e : y * r = 0) : y = 0 := (mul_eq_zero.1 e).resolve_right h

/-- The view, as a vector. -/
abbrev vec (x : Fin 7 → ℝ³) (h η : ℝ) : ℝ³ := (x 5 - x 3) - h • (x 4 - x 3) + η • (x 6 - x 3)

theorem inner_vec (n : ℝ³) : ⟪n, vec x h η⟫ = ⟪n, x 5 - x 3⟫ - h * ⟪n, x 4 - x 3⟫ + η * ⟪n, x 6 - x 3⟫ := by
  rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]

abbrev Ring := StoppedWall.Ring

/-- The face `016`, and `s₀ < 1` as `4` is not on it. -/
theorem vals016 (R : Ring x U V a b m i d f J c k) (i0 : 0 < i) {H s0 : ℝ} (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) :
    0 < ⟪V 0, x 6 - x 3⟫ ∧ ⟪V 0, x 4 - x 3⟫ = s0 * ⟪V 0, x 6 - x 3⟫ ∧ ⟪V 0, x 5 - x 3⟫ = H * ⟪V 0, x 6 - x 3⟫ ∧ s0 < 1 := by
  have e := R.ev (V 0)
  have v0 : 0 < ⟪V 0, x 6 - x 3⟫ := by simpa using face_lt R.b0 3 6
  rw [face_eq R.b0 0 6, face_eq R.b0 1 6] at e
  have D : J * d + c * i ≠ 0 := (add_pos (mul_pos (i0.trans R.iJ) R.d0) (mul_pos R.c0 i0)).ne'
  have h1 : ⟪V 0, x 4 - x 3⟫ = s0 * ⟪V 0, x 6 - x 3⟫ := mul_right_cancel₀ D (by
    linear_combination J * e.2.2 - i * e.2.1 + ⟪V 0, x 6 - x 3⟫ * (J * e2 - i * e1))
  refine ⟨v0, h1, mul_right_cancel₀ D ?_, ?_⟩
  · linear_combination -d * e.2.1 - c * e.2.2 - ⟪V 0, x 6 - x 3⟫ * (d * e1 + c * e2)
  · have h2 := face_lt R.b0 4 6
    rw [h1] at h2
    exact lt_of_mul_lt_mul_right (by linarith) v0.le

/-- The view and the face `015`. -/
theorem sign015 (R : Ring x U V a b m i d f J c k) (S : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) (Jk : J + k < 1) : 0 < ⟪U 0, vec x h η⟫ := by
  have e := R.ev (U 0)
  have v0 : 0 < ⟪U 0, x 5 - x 3⟫ := by simpa using face_lt R.a0 3 5
  have v1 := face_lt R.a0 6 5
  rw [face_eq R.a0 0 5, face_eq R.a0 1 5] at e
  have D : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos W.c0 W.j0) (mul_pos W.d0 (sub_pos.2 W.J1))
  obtain ⟨s1, es⟩ : ∃ s1, s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := ⟨_, div_mul_cancel₀ _ D.ne'⟩
  obtain ⟨s10, s1s⟩ := W.s1_mem Jk es
  have h4 : ⟪U 0, x 4 - x 3⟫ = s1 * ⟪U 0, x 6 - x 3⟫ := mul_right_cancel₀ D.ne' (by
    linear_combination (1 - J) * e.2.2 - (1 - i) * e.2.1 - ⟪U 0, x 6 - x 3⟫ * es)
  have g0 : 0 < ⟪U 0, x 6 - x 3⟫ := by
    refine pos_of_mul_pos_right (a := c * s1 + k) ?_ (add_pos (mul_pos W.c0 s10) W.k0).le
    have : (c * s1 + k) * ⟪U 0, x 6 - x 3⟫ = (1 - J) * ⟪U 0, x 5 - x 3⟫ := by linear_combination -e.2.1 - c * h4
    exact this ▸ mul_pos (sub_pos.2 W.J1) v0
  rw [inner_vec, h4]
  have h1 := mul_pos (mul_pos s10 (S.front W).2) g0
  have h2 := mul_pos (mul_pos (show 0 < 1 - s1 by linarith [W.s1]) (show 0 < 1 + η by linarith [S.eta0 W])) g0
  linarith

/-- The face `045` contains the view. -/
theorem sign045 (R : Ring x U V a b m i d f J c k) (S : View a b m i d f J c k h η) (k0 : 0 < k) : ⟪U 4, vec x h η⟫ = 0 := by
  have e := (R.ev (U 4)).2.1
  rw [face_eq R.a4 0 5, face_eq R.a4 4 5] at e
  rw [inner_vec, face_eq R.a4 4 5]
  refine zero_left k0.ne' ?_
  linear_combination -⟪U 4, x 5 - x 3⟫ * S.r1 - η * e

/-- The face `125` contains the view. -/
theorem sign125 (R : Ring x U V a b m i d f J c k) (S : View a b m i d f J c k h η) (b0 : b ≠ 0) (P0 : d * m < b * f) : ⟪U 1, vec x h η⟫ = 0 := by
  have e := R.ev (U 1)
  rw [face_eq R.a1 1 5, face_eq R.a1 2 5] at e
  rw [inner_vec]
  have h1 : (b * (1 - i) - d * (a - 1)) * ⟪U 1, x 5 - x 3⟫ = (b * f - d * m) * ⟪U 1, x 6 - x 3⟫ := by linear_combination b * e.2.2 + d * e.1
  have h2 : (b * f - d * m) * ⟪U 1, x 4 - x 3⟫ = -((a - 1) * f - m * (1 - i)) * ⟪U 1, x 5 - x 3⟫ := mul_left_cancel₀ b0 (by
    linear_combination -(b * f - d * m) * e.1 - m * h1)
  refine zero_left (sub_pos.2 P0).ne' ?_
  linear_combination ⟪U 1, x 5 - x 3⟫ * S.r2 - h * h2 - η * h1

/-- The face `046` is hidden. -/
theorem sign046 (R : Ring x U V a b m i d f J c k) (S : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) : ⟪V 4, vec x h η⟫ < 0 := by
  have e := (R.ev (V 4)).2.1
  have v0 : 0 < ⟪V 4, x 6 - x 3⟫ := by simpa using face_lt R.b4 3 6
  rw [face_eq R.b4 0 6, face_eq R.b4 4 6] at e
  rw [inner_vec, face_eq R.b4 4 6]
  have h1 := mul_neg_of_pos_of_neg v0 (S.hidden046 W).2
  exact neg_of_mul_neg_right (a := J) (by linarith) W.J0.le

theorem vals126 (R : Ring x U V a b m i d f J c k) (b0 : b ≠ 0) : 0 < ⟪V 1, x 6 - x 3⟫ ∧
    (i * b - d) * ⟪V 1, x 5 - x 3⟫ = (b * (1 - f) + d * (m - a)) * ⟪V 1, x 6 - x 3⟫ ∧ (i * b - d) * ⟪V 1, x 4 - x 3⟫ = (1 - f + i * (m - a)) * ⟪V 1, x 6 - x 3⟫ := by
  have e := R.ev (V 1)
  rw [face_eq R.b1 1 6, face_eq R.b1 2 6] at e
  have h1 : (i * b - d) * ⟪V 1, x 5 - x 3⟫ = (b * (1 - f) + d * (m - a)) * ⟪V 1, x 6 - x 3⟫ := by linear_combination -b * e.2.2 - d * e.1
  exact ⟨by simpa using face_lt R.b1 3 6, h1, mul_left_cancel₀ b0 (by linear_combination -(i * b - d) * e.1 + h1)⟩

/-- The face `126` is hidden. -/
theorem sign126 (R : Ring x U V a b m i d f J c k) (S : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) (am : m ≤ a) : ⟪V 1, vec x h η⟫ < 0 := by
  obtain ⟨v0, h1, h2⟩ := vals126 R W.b0.ne'
  rw [inner_vec]
  have h3 := mul_neg_of_pos_of_neg v0 (S.hidden126 W am)
  exact neg_of_mul_neg_right (a := i * b - d) (by linarith [congrArg (h * ·) h2]) (sub_pos.2 W.di).le

theorem det_comb (p e g : ℝ³) (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    det3 (a1 • p + a2 • e + a3 • g) (b1 • p + b2 • e + b3 • g) (c1 • p + c2 • e + c3 • g) =
      (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) * det3 p e g := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The determinant of the three basis vectors is not zero, as `3 4 5` is a face without `6`. -/
theorem det_ne (R : Ring x U V a b m i d f J c k) : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 := by
  have h5 : ⟪U 3, x 5 - x 3⟫ = 0 := by simpa using face_eq R.a3 5 3
  have h4 : ⟪U 3, x 4 - x 3⟫ = 0 := by simpa using face_eq R.a3 4 3
  have h6 : ⟪U 3, x 6 - x 3⟫ < 0 := by simpa using face_lt R.a3 6 3
  have g5 : ⟪V 3, x 5 - x 3⟫ < 0 := by simpa using face_lt R.b3 5 3
  have g4 : ⟪V 3, x 4 - x 3⟫ = 0 := by simpa using face_eq R.b3 4 3
  have l0 : 0 < ⟪U 4, x 4 - x 3⟫ := by simpa using face_lt R.a4 3 4
  intro z
  -- a linear relation between the columns, tested with three forms
  have key : ∀ n n' n'' : ℝ³, det3 n n' n'' * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) =
      ⟪n, x 5 - x 3⟫ * (⟪n', x 4 - x 3⟫ * ⟪n'', x 6 - x 3⟫ - ⟪n', x 6 - x 3⟫ * ⟪n'', x 4 - x 3⟫) -
        ⟪n, x 4 - x 3⟫ * (⟪n', x 5 - x 3⟫ * ⟪n'', x 6 - x 3⟫ - ⟪n', x 6 - x 3⟫ * ⟪n'', x 5 - x 3⟫) +
        ⟪n, x 6 - x 3⟫ * (⟪n', x 5 - x 3⟫ * ⟪n'', x 4 - x 3⟫ - ⟪n', x 4 - x 3⟫ * ⟪n'', x 5 - x 3⟫) := fun n n' n'' => by
    simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  have := key (U 3) (V 3) (U 4)
  rw [z, h5, h4, g4] at this
  have p := mul_pos_of_neg_of_neg h6 (mul_neg_of_neg_of_pos g5 l0)
  linarith

/-- The two turns. -/
theorem turns (R : Ring x U V a b m i d f J c k) (S : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) (km : k < J * m) :
    0 < det3 (x 2 - x 1) (x 3 - x 2) (-vec x h η) * det3 (x 3 - x 2) (x 4 - x 3) (-vec x h η) := by
  have a0 : 0 < a := by linarith [W.a1]
  have hC : x 2 - x 3 = a⁻¹ • (x 5 - x 3) + (-b * a⁻¹) • (x 4 - x 3) + (m * a⁻¹) • (x 6 - x 3) := by
    have := R.hm
    have e : x 2 - x 3 = a⁻¹ • (a • (x 2 - x 3)) := by rw [smul_smul, inv_mul_cancel₀ a0.ne', one_smul]
    rw [e, show a • (x 2 - x 3) = (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) by rw [this]; module]
    module
  have h1 : x 2 - x 1 = (a⁻¹ - i) • (x 5 - x 3) + (-b * a⁻¹ + d) • (x 4 - x 3) + (m * a⁻¹ - f) • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 2) (x 1) (x 3), hC, R.hB]; module
  have h2 : x 3 - x 2 = (-a⁻¹) • (x 5 - x 3) + (b * a⁻¹) • (x 4 - x 3) + (-m * a⁻¹) • (x 6 - x 3) := by
    rw [← neg_sub, hC]; module
  have h3 : x 4 - x 3 = (0 : ℝ) • (x 5 - x 3) + (1 : ℝ) • (x 4 - x 3) + (0 : ℝ) • (x 6 - x 3) := by module
  have h4 : -vec x h η = (-1 : ℝ) • (x 5 - x 3) + h • (x 4 - x 3) + (-η) • (x 6 - x 3) := by simp only [vec]; module
  have e1 : det3 (x 2 - x 1) (x 3 - x 2) (-vec x h η) = a⁻¹ * -(b * f - d * m - (i * b - d) * η - (f - i * m) * h) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
    rw [h1, h2, h4, det_comb]; ring
  have e2 : det3 (x 3 - x 2) (x 4 - x 3) (-vec x h η) = a⁻¹ * (η - m) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
    have := det_comb (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) (-a⁻¹) (b * a⁻¹) (-m * a⁻¹) 0 1 0 (-1) h (-η)
    rw [← h3, ← h2, ← h4] at this
    rw [this]; ring
  have t1 := S.turn W
  have t2 : η < m := lt_of_mul_lt_mul_left ((S.eta_lt W).trans km) W.J0.le
  have D := det_ne R
  rw [e1, e2]
  have p : 0 < (a⁻¹ * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)) ^ 2 * ((b * f - d * m - (i * b - d) * η - (f - i * m) * h) * (m - η)) :=
    mul_pos (pow_pos (inv_pos.2 a0) 2 |> fun _ => by positivity) (mul_pos t1 (sub_pos.2 t2))
  linarith

/-- The point on the side `01` from which all faces at `6` are hidden or edge-on in the direction to `5`. -/
theorem point (R : Ring x U V a b m i d f J c k) (W : Shape a b m i d f J c k q s) (am : m ≤ a) (v16 : ⟪V 0, x 5 - x 3⟫ ≤ ⟪V 0, x 6 - x 3⟫) :
    ∃ T ∈ segment ℝ (x 0) (x 1), ⟪V 3, x 5 - T⟫ ≤ 0 ∧ ⟪V 4, x 5 - T⟫ ≤ 0 ∧ ⟪V 0, x 5 - T⟫ ≤ 0 ∧ ⟪V 1, x 5 - T⟫ ≤ 0 ∧ ⟪V 2, x 5 - T⟫ ≤ 0 := by
  have S0 := W.sum0
  have t0 := W.slack
  have tc := W.slack_le
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = J * (d - f) - (1 - i) * (c + k - 1) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = J + c + k - 1 := ⟨_, rfl⟩
  rw [← hS] at S0
  rw [← hκ] at t0
  rw [← hκ, ← hS] at tc
  have ζ0 : 0 < κ + S := by linarith
  have pq : κ / (κ + S) + S / (κ + S) = 1 := by rw [← add_div, div_self ζ0.ne']
  have val : ∀ n : ℝ³, (κ + S) * ⟪n, x 5 - ((κ / (κ + S)) • x 0 + (S / (κ + S)) • x 1)⟫ = (κ + S) * ⟪n, x 5 - x 3⟫ - κ * ⟪n, x 0 - x 3⟫ - S * ⟪n, x 1 - x 3⟫ := fun n => by
    have e : (κ + S) • (x 5 - ((κ / (κ + S)) • x 0 + (S / (κ + S)) • x 1)) = (κ + S) • (x 5 - x 3) - κ • (x 0 - x 3) - S • (x 1 - x 3) := by
      rw [smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ζ0.ne', mul_div_cancel₀ _ ζ0.ne']; module
    rw [← real_inner_smul_right, e, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  have fin : ∀ n : ℝ³, (κ + S) * ⟪n, x 5 - x 3⟫ - κ * ⟪n, x 0 - x 3⟫ - S * ⟪n, x 1 - x 3⟫ ≤ 0 → ⟪n, x 5 - ((κ / (κ + S)) • x 0 + (S / (κ + S)) • x 1)⟫ ≤ 0 := fun n h => by
    rw [← val] at h
    exact nonpos_of_mul_nonpos_right h ζ0
  refine ⟨_, ⟨κ / (κ + S), S / (κ + S), div_nonneg t0 ζ0.le, div_nonneg S0.le ζ0.le, pq, rfl⟩, fin _ ?_, fin _ ?_, fin _ ?_, fin _ ?_, fin _ ?_⟩
  · have e := R.ev (V 3)
    have g4 : ⟪V 3, x 4 - x 3⟫ = 0 := by simpa using face_eq R.b3 4 3
    have g6 : ⟪V 3, x 6 - x 3⟫ = 0 := by simpa using face_eq R.b3 6 3
    have g5 : ⟪V 3, x 5 - x 3⟫ < 0 := by simpa using face_lt R.b3 5 3
    rw [e.2.1, e.2.2, g4, g6]
    have h1 : 0 ≤ κ * (1 - J) + S * (1 - i) := add_nonneg (mul_nonneg t0 (sub_pos.2 W.J1).le) (mul_pos S0 W.j0).le
    linarith [mul_nonneg h1 (neg_pos.2 g5).le]
  · have e := R.ev (V 4)
    rw [face_eq R.b4 0 6, face_eq R.b4 4 6] at e
    rw [e.2.2, face_eq R.b4 0 6]
    refine le_of_eq (zero_left W.J0.ne' ?_)
    rw [hκ, hS]
    linear_combination -(J * (d - f) - (1 - i) * (c + k - 1) + (J + c + k - 1) * (1 - i)) * e.2.1
  · rw [face_eq R.b0 0 6, face_eq R.b0 1 6]
    linarith [mul_nonneg ζ0.le (sub_nonneg.2 v16)]
  · obtain ⟨v0, h1, h2⟩ := vals126 R W.b0.ne'
    rw [face_eq R.b1 1 6, (R.ev (V 1)).2.1]
    have Q0 := sub_pos.2 W.di
    refine nonpos_of_mul_nonpos_right (a := i * b - d) ?_ Q0
    have N0 := W.N0 am
    have T0 : 0 ≤ f - 1 + i * (a - m) := add_nonneg (sub_pos.2 W.f1).le (mul_nonneg W.i0.le (sub_nonneg.2 am))
    have db : 0 < b - d := by linarith [W.di, mul_pos W.j0 W.b0]
    have p1 := mul_le_mul_of_nonneg_right tc T0
    have p2 := mul_nonneg S0.le (mul_pos db (sub_pos.2 W.f1)).le
    have p3 := mul_nonneg S0.le (mul_nonneg (mul_pos W.d0 W.j0).le (sub_nonneg.2 am))
    have p4 := mul_pos S0 Q0
    have p5 := mul_nonneg (mul_nonneg t0 (sub_pos.2 W.J1).le) (neg_pos.2 N0).le
    have p6 := mul_nonneg (mul_nonneg t0 W.k0.le) Q0.le
    have key : (κ + S) * (b * (1 - f) + d * (m - a)) - κ * (J * (b * (1 - f) + d * (m - a)) + c * (1 - f + i * (m - a)) + k * (i * b - d)) - S * (i * b - d) ≤ 0 := by linarith
    have e : (i * b - d) * ((κ + S) * ⟪V 1, x 5 - x 3⟫ - κ * (J * ⟪V 1, x 5 - x 3⟫ + c * ⟪V 1, x 4 - x 3⟫ + k * ⟪V 1, x 6 - x 3⟫) - S * ⟪V 1, x 6 - x 3⟫) =
        ⟪V 1, x 6 - x 3⟫ * ((κ + S) * (b * (1 - f) + d * (m - a)) - κ * (J * (b * (1 - f) + d * (m - a)) + c * (1 - f + i * (m - a)) + k * (i * b - d)) - S * (i * b - d)) := by
      linear_combination (κ + S - κ * J) * h1 - κ * c * h2
    rw [e]; exact mul_nonpos_of_nonneg_of_nonpos v0.le key
  · have e := R.ev (V 2)
    have g2 : ⟪V 2, x 2 - x 3⟫ = 0 := by simpa using face_eq R.b2 2 3
    have g6 : ⟪V 2, x 6 - x 3⟫ = 0 := by simpa using face_eq R.b2 6 3
    have g4 : ⟪V 2, x 4 - x 3⟫ < 0 := by simpa using face_lt R.b2 4 3
    rw [g2, g6] at e
    rw [e.2.1, e.2.2]
    have h5 : ⟪V 2, x 5 - x 3⟫ = b * ⟪V 2, x 4 - x 3⟫ := by linear_combination e.1
    rw [h5]
    have h1 : 0 ≤ κ * (b * (1 - J)) + S * (b * (1 - i)) := add_nonneg (mul_nonneg t0 (mul_pos W.b0 (sub_pos.2 W.J1)).le) (mul_pos S0 (mul_pos W.b0 W.j0)).le
    linarith [mul_nonneg (add_nonneg h1 (sub_nonneg.2 tc)) (neg_pos.2 g4).le]

/-- **The first case**: the face `016` is not hidden in the view. -/
theorem around (R : Ring x U V a b m i d f J c k) (S : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) (am : m ≤ a) (km : k < J * m) (Jk : J + k < 1)
    (v16 : ⟪V 0, x 5 - x 3⟫ ≤ ⟪V 0, x 6 - x 3⟫) (side : 0 ≤ ⟪V 0, vec x h η⟫) : Loc x := by
  obtain ⟨T, hT, h3, h4, h0, h1, h2⟩ := point R W am v16
  let σ : Fin 7 → Fin 7 := ![3, 4, 0, 1, 2, 5, 6]
  refine Loc.of_comp (σ := σ) (by decide) ?_
  exact bipyramidWithAnOutlineAroundASideIsLocallyRupert (fun j => x (σ j)) ![U 3, U 4, U 0, U 1, U 2] ![V 3, V 4, V 0, V 1, V 2]
    (rename R.a3 σ (by decide)) (rename R.a4 σ (by decide)) (rename R.a0 σ (by decide)) (rename R.a1 σ (by decide)) (rename R.a2 σ (by decide))
    (rename R.b3 σ (by decide)) (rename R.b4 σ (by decide)) (rename R.b0 σ (by decide)) (rename R.b1 σ (by decide)) (rename R.b2 σ (by decide)) (-vec x h η)
    (by change ⟪U 1, _⟫ = 0; rw [inner_neg_right, sign125 R S W.b0.ne' W.P0, neg_zero]) (by change ⟪U 4, _⟫ = 0; rw [inner_neg_right, sign045 R S W.k0, neg_zero])
    (by change ⟪U 0, _⟫ < 0; rw [inner_neg_right]; linarith [sign015 R S W Jk]) (by change ⟪V 0, _⟫ ≤ 0; rw [inner_neg_right]; linarith)
    (by change 0 < ⟪V 1, _⟫; rw [inner_neg_right]; linarith [sign126 R S W am]) (by change 0 < ⟪V 4, _⟫; rw [inner_neg_right]; linarith [sign046 R S W])
    (turns R S W km) ⟨T, hT, fun j => by fin_cases j <;> assumption⟩

/-- **The second case**: the face `016` is hidden in the view. -/
theorem translated (R : Ring x U V a b m i d f J c k) (S : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) (am : m ≤ a) (Jk : J + k < 1)
    (wide : 1 + m < a * (i + f - d) + b) (side : -q - s * h + η < 0) : Loc x := by
  have D : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos W.c0 W.j0) (mul_pos W.d0 (sub_pos.2 W.J1))
  have P0 := sub_pos.2 W.P0
  have Q0 := sub_pos.2 W.di
  have b0 := W.b0
  have k0 := W.k0
  have j0 := W.j0
  have f1 := W.f1
  obtain ⟨s1, es⟩ : ∃ s1, s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := ⟨_, div_mul_cancel₀ _ D.ne'⟩
  obtain ⟨R', hR⟩ : ∃ R', (1 - i) * R' = f - d * s1 := ⟨_, mul_div_cancel₀ _ j0.ne'⟩
  obtain ⟨G, hG⟩ : ∃ G, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := ⟨_, div_mul_cancel₀ _ P0.ne'⟩
  obtain ⟨N, hN⟩ : ∃ N, N * (i * b - d) = b * (1 - f) + d * (m - a) := ⟨_, div_mul_cancel₀ _ Q0.ne'⟩
  obtain ⟨B1, B2⟩ := S.bounds W am wide Jk side (W.s1_mem Jk es).2 hR
  have hu : (m * G + 1 - a) / b * (b * f - d * m) = -((a - 1) * f - m * (1 - i)) := by
    rw [div_mul_eq_mul_div, div_eq_iff b0.ne']; linear_combination m * hG
  have hv : (N + m - a) / b * (i * b - d) = 1 - f + i * (m - a) := by
    rw [div_mul_eq_mul_div, div_eq_iff b0.ne']; linear_combination hN
  have u0 : (m * G + 1 - a) / b < 0 := neg_of_mul_neg_left (hu ▸ neg_neg_of_pos W.u0) P0.le
  have v0 : (N + m - a) / b < 0 := neg_of_mul_neg_left (b := i * b - d) (by rw [hv]; linarith [mul_nonneg W.i0.le (sub_nonneg.2 am)]) Q0.le
  have g1 : 1 - (m * G + 1 - a) / b * h + G * η = 0 := by
    refine zero_right P0.ne' ?_
    linear_combination S.r2 - h * hu + η * hG
  have g2 : 1 - h + (1 - J - c) / k * η = 0 := by
    have e : k * ((1 - J - c) / k) = 1 - J - c := mul_div_cancel₀ _ k0.ne'
    refine zero_left k0.ne' ?_
    linear_combination -S.r1 + η * e
  have n1 : N - (N + m - a) / b * h + η < 0 := by
    refine neg_of_mul_neg_left (b := i * b - d) ?_ Q0.le
    have e : (N - (N + m - a) / b * h + η) * (i * b - d) = b * (1 - f) + d * (m - a) - (1 - f + i * (m - a)) * h + (i * b - d) * η := by linear_combination hN - h * hv
    rw [e]; exact S.hidden126 W am
  have n2 : m / b * h < η := by rw [div_mul_eq_mul_div, div_lt_iff₀ b0]; linarith [S.hidden235 W]
  obtain ⟨h', t, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := exists_step (F := (1 - J - c) / k) W.s0 u0 g1 g2 (S.front W).2 side n1 n2 B1 B2
  exact bipyramidWithATranslatedViewIsLocallyRupert x U V a b m i d f J c k (-q) s s1 R' G N h' η t
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB W.c0 W.d0 W.iJ W.J1 (by linear_combination W.hk) (by linear_combination W.hf) es hR hG hN
    (by linarith [mul_pos j0 (sub_pos.2 Jk), mul_pos (sub_pos.2 W.J1) (sub_pos.2 f1), mul_pos W.i0 (sub_pos.2 W.J1)]) (by linarith [W.fd, W.iJ, W.J1]) v0
    (S.eta0 W) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (.inr ⟨f1.le, c11⟩)

end FarSideOfAFace

open FarSideOfAFace PentagonalBipyramid.NonpositiveHeight in
theorem bipyramidWithAnApexOnTheFarSideOfAFaceIsLocallyRupert : BipyramidWithAnApexOnTheFarSideOfAFaceIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 k0 i0 iJ J1 di P0 e1 e2 H0 front delta km am low Jk wide
  have R : FarSideOfAFace.Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  obtain ⟨g0, g4, g5, s1⟩ := vals016 R i0 e1 e2
  have J0 := i0.trans iJ
  have W : Shape a b m i d f J c k (-H) s0 := {
    i0 := i0, iJ := iJ, J1 := J1, c0 := c0, d0 := d0, k0 := k0, s1 := s1, di := di, P0 := P0, low := low
    b0 := pos_of_mul_pos_right (d0.trans di) i0.le
    q0 := neg_nonneg.2 H0
    s0 := pos_of_mul_pos_right (a := c) (by linarith [mul_nonneg J0.le (neg_nonneg.2 H0)]) c0.le
    hk := by linear_combination e1
    hf := by linear_combination e2
    narrow := by linarith
    delta := by linarith }
  obtain ⟨h, η, S⟩ := W.exists_view
  have e : ⟪V 0, vec x h η⟫ = (H - s0 * h + η) * ⟪V 0, x 6 - x 3⟫ := by rw [inner_vec, g4, g5]; ring
  rcases le_or_gt 0 (H - s0 * h + η) with side | side
  · exact around R S W am km Jk (by rw [g5]; linarith [mul_nonneg (neg_nonneg.2 H0) g0.le]) (e ▸ mul_nonneg side g0.le)
  · exact translated R S W am Jk (by linarith) (by linarith)

/-- The conditions on the numbers hold for the two examples; in the first one the face `016` is hidden in the view, in the second one it is visible. -/
example : ∃ a b m i d f J c k H s0 : ℝ, 0 < c ∧ 0 < d ∧ 0 < k ∧ 0 < i ∧ i < J ∧ J < 1 ∧ d < i * b ∧ d * m < b * f ∧ J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧
    H < 0 ∧ b * s0 ≤ H + m ∧ b * (J + k - 1) < c * (a - 1 - m) ∧ k < J * m ∧ m ≤ a ∧ J * (f - d) ≤ (1 - i) * (1 - c - k) ∧ J + k < 1 ∧ 1 + m < b + a * (i + f - d) := by
  refine ⟨8, 7, 5, 3 / 4, 4, 22 / 7, 9 / 10, 4, 1 / 12, ((1 - 22 / 7) * 4 + (1 - 1 / 12) * 4) / (3 / 4 * 4 + 9 / 10 * 4), (3 / 4 * (1 - 1 / 12) - 9 / 10 * (1 - 22 / 7)) / (3 / 4 * 4 + 9 / 10 * 4), ?_⟩
  norm_num

example : ∃ a b m i d f J c k H s0 : ℝ, 0 < c ∧ 0 < d ∧ 0 < k ∧ 0 < i ∧ i < J ∧ J < 1 ∧ d < i * b ∧ d * m < b * f ∧ J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧
    H < 0 ∧ b * s0 ≤ H + m ∧ b * (J + k - 1) < c * (a - 1 - m) ∧ k < J * m ∧ m ≤ a ∧ J * (f - d) ≤ (1 - i) * (1 - c - k) ∧ J + k < 1 ∧ 1 + m < b + a * (i + f - d) := by
  refine ⟨3, 11, 7 / 3, 1 / 2, 5, 2, 3 / 4, 5, 1 / 13, ((1 - 2) * 5 + (1 - 1 / 13) * 5) / (1 / 2 * 5 + 3 / 4 * 5), (1 / 2 * (1 - 1 / 13) - 3 / 4 * (1 - 2)) / (1 / 2 * 5 + 3 / 4 * 5), ?_⟩
  norm_num

end MinimalityExtra
