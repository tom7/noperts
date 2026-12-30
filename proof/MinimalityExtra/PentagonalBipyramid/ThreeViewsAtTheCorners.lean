module

public import MinimalityExtra.RowsOfABipyramidOutline
public import MinimalityExtra.BipyramidWithAPentagonView
public import MinimalityExtra.BipyramidWithASecondPentagonView

/-!
# A bipyramid over a pentagon: three views that cancel, with all views at named places

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`. The letters are those of `ValuesAnyG`.

- `row_apcq`, `row_aedq`: the rows of the outlines `A P C Q` and `A E D Q`, also at limits of their views.
- `cancel_apcq_aedq`: two views with the outline `A P C Q` and one with the outline `A E D Q`.
- `cancel_behind`: the same outlines, with other views; one of them is the view from `3` to `2`.
- `cancel_apcq_bpdq_bpeq`: the outlines `A P C Q`, `B P D Q` and `B P E Q`.

The solid is not assumed to be anything else than a bipyramid with its ten faces; no length or angle occurs.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace ThreeViewsAtTheCorners

open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view inner_view small limit view_pos view_neg ne_zero_of_pos ValuesAnyG)
open BipyramidOutlineRows (form row_lim back faces)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s σ R G N X Y Z t : ℝ}

/-- The coordinates of `A P C Q`. -/
noncomputable def pAPCQ (a b m J c k : ℝ) : Fin (1 + 3) → Fin 3 → ℝ := ![![J, c, k], ![1, 0, 0], ![1 / a, -b / a, m / a], ![0, 0, 1]]

/-- The turn forms of `A P C Q` on `t e - X p - Z g`: The coefficients of `A`, `C`, and of `P`, `Q`, up to positive factors. -/
theorem form_apcq (a0 : 0 < a) (hA : 0 ≤ (a - 1 - m) * t + b * (X + Z)) (hC : 0 ≤ (J + k - 1) * t + c * (X + Z))
    (hP : 0 ≤ J * ((a - 1 - m) * t + b * (X + Z)) + ((J + k - 1) * t + c * (X + Z)) + (c * (a - 1 - m) - b * (J + k - 1)) * X)
    (hQ : 0 ≤ k * ((a - 1 - m) * t + b * (X + Z)) + m * ((J + k - 1) * t + c * (X + Z)) + (c * (a - 1 - m) - b * (J + k - 1)) * Z) :
    ∀ j, 0 ≤ form (pAPCQ a b m J c k) j (-X) t (-Z) := by
  intro j
  refine nonneg_of_mul_nonneg_right (a := a) ?_ a0
  fin_cases j
  · exact le_of_le_of_eq hQ (by simp [form, pAPCQ]; field_simp; ring)
  · exact le_of_le_of_eq hA (by simp [form, pAPCQ]; field_simp; ring)
  · exact le_of_le_of_eq hP (by simp [form, pAPCQ]; field_simp; ring)
  · exact le_of_le_of_eq (mul_nonneg a0.le hC) (by simp [form, pAPCQ, a0.ne']; field_simp; ring)

/-- A row of the outline `A P C Q`, at a view `e - X p - Z g` or at a limit on the walls `045`, `235`, `236`, `016`. If the view is on the wall `045`, then `F < 0` is used. -/
theorem row_apcq (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s R H s0 G N)
    (R0 : 0 < R) (sr : s < m / b) (hX : 1 / b ≤ X) (hZ : m / b ≤ Z) (h4 : 0 ≤ -X + 1 + (1 - J - c) / k * -Z) (h4' : (1 - J - c) / k < 0 ∨ 0 < -X + 1 + (1 - J - c) / k * -Z)
    (h9 : 0 < (1 - c - k) / J * -X + 1 + -Z) (h1 : -X + (m * G + 1 - a) / b * 1 + G * -Z < 0) (h6 : N * -X + (N + m - a) / b * 1 + -Z < 0)
    (h5 : H * -X + s0 * 1 + -Z ≤ 0) {z0 z1 z2 : ℝ} (hz : ∀ j, 0 ≤ form (pAPCQ a b m J c k) j z0 z1 z2) : 0 ≤ ⟪view x (-X) 1 (-Z), view x z0 z1 z2⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have X0 : 0 < X := (one_div_pos.2 b0).trans_le hX
  -- the direction in which the view is moved
  obtain ⟨L, L1, LH, LF⟩ : ∃ L : ℝ, 0 < L ∧ 0 < H + L ∧ ((1 - J - c) / k < 0 → 0 < -1 + (1 - J - c) / k * -L) := by
    by_cases F0 : (1 - J - c) / k < 0
    · refine ⟨|H| + 1 + 2 / -((1 - J - c) / k), ?_, ?_, fun _ => ?_⟩
      · have := div_pos two_pos (neg_pos.2 F0); positivity
      · have := div_pos two_pos (neg_pos.2 F0); linarith [neg_abs_le H]
      · have h : -((1 - J - c) / k) * (2 / -((1 - J - c) / k)) = 2 := mul_div_cancel₀ _ (neg_pos.2 F0).ne'
        have := mul_nonneg (neg_pos.2 F0).le (add_nonneg (abs_nonneg H) zero_le_one)
        linarith
    · exact ⟨|H| + 1, by positivity, by linarith [neg_abs_le H], fun h => absurd h F0⟩
  have key := row_lim (r := ![0, 5, 2, 6]) (by decide) hL (pAPCQ a b m J c k) (fun j => ?_)
    (u0 := fun ε => -(X + ε)) (u1 := fun _ => 1) (u2 := fun ε => -(Z + L * ε)) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1 ?_ hz
  · simpa using key
  · fin_cases j
    · simp [view, W.hA, pAPCQ]
    · simp [view, pAPCQ]
    · exact back W
    · simp [view, pAPCQ]
  · have p4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(X + ε) + 1 + (1 - J - c) / k * -(Z + L * ε) := by
      rcases h4' with F0 | h
      · filter_upwards [self_mem_nhdsWithin] with ε (ε0 : 0 < ε)
        have := mul_pos ε0 (LF F0)
        linarith
      · exact small (by fun_prop) (by simpa using h)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * -(X + ε) + 1 + -(Z + L * ε) := small (by fun_prop) (by simpa using h9)
    have p1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-(X + ε) + (m * G + 1 - a) / b * 1 + G * -(Z + L * ε)) := small (by fun_prop) (by simp at h1 ⊢; linarith)
    have p6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(N * -(X + ε) + (N + m - a) / b * 1 + -(Z + L * ε)) := small (by fun_prop) (by simp at h6 ⊢; linarith)
    filter_upwards [p1, p4, p6, p9, self_mem_nhdsWithin] with ε q1 q4 q6 q9 (ε0 : 0 < ε)
    have Lε := mul_pos L1 ε0
    have P2 := view_pos Vs.u2 (vp := -(X + ε)) (ve := 1) (vg := -(Z + L * ε)) (by linarith)
    refine outline_of W (ne_zero_of_pos P2) _ ![4, 2, 7, 9] ![0, 1, 6, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u4 q4, P2, view_pos Vs.v2 (by linarith), view_pos Vs.v4 q9]
    · fin_cases j
      exacts [view_neg Vs.u0 (by have := mul_pos R0 (add_pos X0 ε0); linarith), view_neg Vs.u1 (by linarith), view_neg Vs.v1 (by linarith),
        view_neg Vs.v0 (by have := mul_pos ε0 LH; linarith)]
  · refine pos_of_mul_pos_right (a := a) ?_ a0.le
    have h1 : 1 ≤ b * X := by rwa [div_le_iff₀' b0] at hX
    have h2 : m ≤ b * Z := by rwa [div_le_iff₀' b0] at hZ
    exact lt_of_lt_of_eq (show 0 < (a - 1 - m) + b * (X + Z) by linarith) (by simp [form, pAPCQ]; field_simp; ring)

/-- A view `t e - X p + Y g` with the outline `A E D Q`, at the wall `045` (and perhaps at the walls `345`, `236`): `g` rises. -/
theorem row_aedq (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s R H s0 G N)
    (F0 : (1 - J - c) / k < 0) (X0 : 0 < X) (Y0 : 0 ≤ Y) (h4 : -X + t + (1 - J - c) / k * Y ≤ 0) (h7 : X ≤ t / b)
    (h5 : H * -X + s0 * t + Y < 0) (h9 : 0 < (1 - c - k) / J * -X + t + Y) : 0 ≤ ⟪view x (-X) t Y, view x 0 0 1⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  obtain ⟨L, L1, LF⟩ : ∃ L : ℝ, 0 < L ∧ 1 + (1 - J - c) / k * L < 0 := by
    refine ⟨2 / -((1 - J - c) / k), div_pos two_pos (neg_pos.2 F0), ?_⟩
    have h : -((1 - J - c) / k) * (2 / -((1 - J - c) / k)) = 2 := mul_div_cancel₀ _ (neg_pos.2 F0).ne'
    linarith
  have key := row_lim (r := ![0, 4, 3, 6]) (by decide) hL ![![J, c, k], ![0, 1, 0], ![0, 0, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun _ => -X) (u1 := fun ε => t + ε) (u2 := fun ε => Y + L * ε) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form]; linarith) (z0 := 0) (z1 := 0) (z2 := 1) (fun j => ?_)
  · simpa using key
  · fin_cases j <;> simp [view, W.hA]
  · have p5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(H * -X + s0 * (t + ε) + (Y + L * ε)) := small (by fun_prop) (by simp at h5 ⊢; linarith)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * -X + (t + ε) + (Y + L * ε) := small (by fun_prop) (by simpa using h9)
    filter_upwards [p5, p9, self_mem_nhdsWithin] with ε q5 q9 (ε0 : 0 < ε)
    have P9 := view_pos Vs.v4 (vp := -X) (ve := t + ε) (vg := Y + L * ε) q9
    have bε := div_pos ε0 b0
    refine outline_of W (ne_zero_of_pos P9) _ ![9, 8, 8, 9] ![4, 3, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [P9, view_pos Vs.v3 (by linarith), view_pos Vs.v3 (by linarith), P9]
    · fin_cases j
      exacts [view_neg Vs.u4 (by have := mul_neg_of_pos_of_neg ε0 LF; linarith), view_neg Vs.u3 (by have := mul_pos L1 ε0; linarith),
        view_neg Vs.v2 (by rw [add_div]; linarith), view_neg Vs.v0 (by linarith)]
  · fin_cases j <;> simp [form] <;> linarith

/-- **Two views with the outline `A P C Q` and one with `A E D Q`.** The views are `w' = e - X p - r g` with `r = m / b`, on the walls `045` and `235`, then `w = w' - D g`, and `T = w' + ν (A - P)` on the wall `045`. -/
theorem cancel_apcq_aedq (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s R H s0 G N) (I1 : (1 - c - k) / J < 1)
    (R0 : 0 < R) (sr : s < m / b) (F0 : (1 - J - c) / k < 0) (Δ : b * (J + k - 1) < c * (a - 1 - m)) {D ν : ℝ}
    (wall : X = 1 + (1 - J - c) / k * -(m / b)) (hX : 1 / b ≤ X) (h5 : H * -X + s0 * 1 + -(m / b) ≤ 0)
    (h1 : -X + (m * G + 1 - a) / b * 1 + G * -(m / b) < 0) (h1' : -X + (m * G + 1 - a) / b * 1 + G * -(m / b + D) < 0)
    (h6 : N * -X + (N + m - a) / b * 1 + -(m / b) < 0) (h9 : 0 < (1 - c - k) / J * -X + 1 + -(m / b + D))
    (T3 : m / b ≤ k * ν) (T7 : X + (1 - J) * ν ≤ (1 + c * ν) / b) (T5 : H * -(X + (1 - J) * ν) + s0 * (1 + c * ν) + (k * ν - m / b) < 0)
    (D0 : 0 < D) (D1 : ν * (c * (a - 1 - m) - b * (J + k - 1)) < b * D) (D2 : ν * (c * (a - 1 - m) - b * (J + k - 1)) < (J * b + c) * D) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have Δ0 := sub_pos.2 Δ
  have X0 : 0 < X := (one_div_pos.2 b0).trans_le hX
  have ν0 : 0 < ν := pos_of_mul_pos_right ((div_pos m0 b0).trans_le T3) k0.le
  have kF : k * ((1 - J - c) / k) = 1 - J - c := mul_div_cancel₀ _ k0.ne'
  have JI : J * ((1 - c - k) / J) = 1 - c - k := mul_div_cancel₀ _ J0.ne'
  -- the view `w`: `A - P` rises
  have r1 := row_apcq W hL Vs R0 sr hX (le_add_of_nonneg_right D0.le) (h4 := by linarith [mul_neg_of_neg_of_pos F0 D0]) (.inl F0) h9 h1' (by linarith) (by linarith)
    (form_apcq (X := 1 - J) (t := c) (Z := -k) a0 (by linarith) (by linarith) (by linarith) (by linarith))
  -- the view `T`: `g` rises
  have r3 := row_aedq W hL Vs F0 (X := X + (1 - J) * ν) (t := 1 + c * ν) (Y := k * ν - m / b) (add_pos X0 (mul_pos (sub_pos.2 W.J1) ν0)) (sub_nonneg.2 T3)
    (le_of_eq (by linear_combination -wall + ν * kF)) T7 T5 (by have := mul_pos ν0 (sub_pos.2 I1); linarith [congrArg (ν * ·) JI])
  -- the view `w'`: `w - T` rises, strictly
  have r2 : 0 < ⟪view x (-X) 1 (-(m / b)), view x ((1 - J) * ν) (-(c * ν)) (-(D + k * ν))⟫ := by
    have cell := fun {z0 z1 z2 : ℝ} => row_apcq W hL Vs R0 sr hX le_rfl (le_of_eq (by rw [wall]; ring)) (.inl F0) (by linarith) h1 h6 h5 (z0 := z0) (z1 := z1) (z2 := z2)
    have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (a - 1 - m) * (-(c * ν) - ε) + b * ((-((1 - J) * ν) - ε * X) + (D + k * ν - ε * (m / b))) := small (by fun_prop) (by simp; linarith)
    have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (J + k - 1) * (-(c * ν) - ε) + c * ((-((1 - J) * ν) - ε * X) + (D + k * ν - ε * (m / b))) :=
      small (by fun_prop) (by simp; linarith [mul_pos c0 D0])
    have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < J * ((a - 1 - m) * (-(c * ν) - ε) + b * ((-((1 - J) * ν) - ε * X) + (D + k * ν - ε * (m / b)))) +
        ((J + k - 1) * (-(c * ν) - ε) + c * ((-((1 - J) * ν) - ε * X) + (D + k * ν - ε * (m / b)))) + (c * (a - 1 - m) - b * (J + k - 1)) * (-((1 - J) * ν) - ε * X) :=
      small (by fun_prop) (by simp; linarith)
    have e4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < k * ((a - 1 - m) * (-(c * ν) - ε) + b * ((-((1 - J) * ν) - ε * X) + (D + k * ν - ε * (m / b)))) +
        m * ((J + k - 1) * (-(c * ν) - ε) + c * ((-((1 - J) * ν) - ε * X) + (D + k * ν - ε * (m / b)))) + (c * (a - 1 - m) - b * (J + k - 1)) * (D + k * ν - ε * (m / b)) :=
      small (by fun_prop) (by simp; linarith [mul_pos (mul_pos k0 b0) D0, mul_pos (mul_pos m0 c0) D0, mul_pos Δ0 D0])
    obtain ⟨ε, q1, q2, q3, q4, ε0 : 0 < ε⟩ := (e1.and (e2.and (e3.and (e4.and self_mem_nhdsWithin)))).exists
    have h := cell (form_apcq a0 q1.le q2.le q3.le q4.le)
    have w0 : view x (-X) 1 (-(m / b)) ≠ 0 := ne_zero_of_pos (n := V 3) (view_pos Vs.v3 (by linarith))
    have e : view x (-(-((1 - J) * ν) - ε * X)) (-(c * ν) - ε) (-(D + k * ν - ε * (m / b))) = view x ((1 - J) * ν) (-(c * ν)) (-(D + k * ν)) - ε • view x (-X) 1 (-(m / b)) := by
      unfold view; module
    rw [e, inner_sub_right, real_inner_smul_right] at h
    linarith [mul_pos ε0 (real_inner_self_pos.2 w0)]
  have e1 : view x (-(1 - J)) c (- -k) = view x (J - 1) c k := by rw [neg_neg, neg_sub]
  rw [e1] at r1
  -- the sum is zero
  have r1' := mul_nonneg ν0.le r1
  have r3' := mul_nonneg D0.le r3
  simp only [view, one_smul, zero_smul, zero_add] at r1' r2 r3'
  generalize x 5 - x 3 = p at *
  generalize x 4 - x 3 = e at *
  generalize x 6 - x 3 = g at *
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p e, real_inner_comm p g, real_inner_comm e g] at r1' r2 r3'
  linarith

/-- **The view from `3` to `2`.** The views are `w' = e - p / b - r g` with `r = m / b`, this is the direction from `3` to `2`; then `w = w' - D g`; and `T = (1 + s) (e - p / b)`, on the walls `345` and `236`.
Write `Δ = c (a - 1 - m) - b (J + k - 1)`. -/
theorem cancel_behind (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k σ R H s0 G N) (G0 : 0 ≤ G)
    (R0 : 0 < R) (sr : σ < m / b) (b1 : b ≤ 1) (Jc : 1 < J + c) (Δ : b * (J + k - 1) < c * (a - 1 - m))
    (A1 : (1 - b) * k + m * (1 - J - c) < 0) (A2 : 1 - c - k + J * (m - b) < 0) (h : b * s0 < H) {D s : ℝ} (s00 : 0 ≤ s)
    (hC : c * m ≤ (c - b * (1 - J - k)) * s) (hQ : m * (c * (a - 1 - m) - b * (J + k - 1)) ≤ k * b * ((a - m) * s - m) + m * ((c - b * (1 - J - k)) * s - c * m))
    (D0 : 0 ≤ D) (hD : (a - m) * s - m < b * D) (hD' : b * D < b - m - (1 - c - k) / J) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have Δ0 := sub_pos.2 Δ
  have F0 : (1 - J - c) / k < 0 := div_neg_of_neg_of_pos (by linarith) k0
  have eF : k * ((1 - J - c) / k) = 1 - J - c := mul_div_cancel₀ _ k0.ne'
  have eI : J * ((1 - c - k) / J) = 1 - c - k := mul_div_cancel₀ _ J0.ne'
  have Ib : (1 - c - k) / J < b - m := by rw [div_lt_iff₀ J0]; linarith
  obtain ⟨F, hF⟩ : ∃ F, F = (1 - J - c) / k := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = (1 - c - k) / J := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / b := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = m / b := ⟨_, rfl⟩
  have y0 : 0 < y := hy ▸ one_div_pos.2 b0
  have by1 : b * y = 1 := by rw [hy]; exact mul_div_cancel₀ _ b0.ne'
  have br : b * r = m := by rw [hr]; exact mul_div_cancel₀ _ b0.ne'
  have r0 : 0 < r := hr ▸ div_pos m0 b0
  have bu : b * ((m * G + 1 - a) / b) = m * G + 1 - a := mul_div_cancel₀ _ b0.ne'
  have bv : b * ((N + m - a) / b) = N + m - a := mul_div_cancel₀ _ b0.ne'
  rw [← hI] at Ib eI hD'
  rw [← hF] at eF
  have F0' : F < 0 := hF ▸ F0
  have neg : ∀ {t : ℝ}, b * t < 0 → t < 0 := fun h => neg_of_mul_neg_right h b0.le
  have pos : ∀ {t : ℝ}, 0 < b * t → 0 < t := fun h => pos_of_mul_pos_right h b0.le
  have u4 : 0 < -y + 1 + F * -r := by
    refine pos (pos_of_mul_pos_right (a := k) ?_ k0.le)
    linarith [congrArg (k * ·) by1, congrArg (k * F * ·) br, congrArg (m * ·) eF]
  have v4 : 0 < I * -y + 1 + -(r + D) := pos (by linarith [congrArg (I * ·) by1])
  have v4' : 0 < I * -y + 1 + -r := by linarith
  have u1 : -y + (m * G + 1 - a) / b * 1 + G * -(r + D) < 0 := neg (by linarith [congrArg (G * ·) br, mul_nonneg b0.le (mul_nonneg G0 D0)])
  have u1' : -y + (m * G + 1 - a) / b * 1 + G * -r < 0 := neg (by linarith [congrArg (G * ·) br])
  have v1 : N * -y + (N + m - a) / b * 1 + -r < 0 := neg (by linarith [congrArg (N * ·) by1])
  have v0 : H * -y + s0 * 1 + -r ≤ 0 := nonpos_of_mul_nonpos_right (a := b) (by linarith [congrArg (H * ·) by1]) b0
  have key := fun {D' z0 z1 z2 : ℝ} (hD : 0 ≤ D') => row_apcq W hL Vs R0 sr (X := y) (Z := r + D') hy.ge (hr ▸ le_add_of_nonneg_right hD)
    (by rw [← hF]; linarith [mul_nonneg (neg_pos.2 F0').le hD]) (.inl F0) (z0 := z0) (z1 := z1) (z2 := z2)
  -- the view `w`: `T - w'`
  have g0 : 0 ≤ (a - m) * s - m := nonneg_of_mul_nonneg_right (a := c) (by linarith [mul_nonneg Δ0.le s00]) c0
  have t1 : 0 ≤ (a - 1 - m) * s + b * (y * s + -r) := by linarith [congrArg (s * ·) by1]
  have nn : ∀ {t : ℝ}, 0 ≤ b * t → 0 ≤ t := fun h => nonneg_of_mul_nonneg_right h b0
  have t2 : 0 ≤ (J + k - 1) * s + c * (y * s + -r) := nn (by linarith [congrArg (c * s * ·) by1, congrArg (c * ·) br])
  have t4 : 0 ≤ k * ((a - 1 - m) * s + b * (y * s + -r)) + m * ((J + k - 1) * s + c * (y * s + -r)) + (c * (a - 1 - m) - b * (J + k - 1)) * -r := by
    have e1 : (a - 1 - m) * s + b * (y * s + -r) = (a - m) * s - m := by linear_combination s * by1 - br
    refine nn ?_
    rw [e1]
    linarith [congrArg (c * s * m * ·) by1, congrArg (c * m * ·) br, congrArg ((c * (a - 1 - m) - b * (J + k - 1)) * ·) br]
  have r1 := key D0 (by rw [← hI]; exact v4) u1 (by linarith) (by linarith)
    (form_apcq (X := y * s) (t := s) (Z := -r) a0 t1 t2 (add_nonneg (add_nonneg (mul_nonneg J0.le t1) t2) (mul_nonneg Δ0.le (mul_nonneg y0.le s00))) t4)
  -- the view `T`: `g` rises
  have r3 := row_aedq W hL Vs F0 (X := y * (1 + s)) (t := 1 + s) (Y := 0) (by positivity) le_rfl
    (by have : 1 ≤ y := by { rw [hy]; exact (one_le_div b0).2 b1 }
        linarith [mul_nonneg (sub_nonneg.2 this) (show 0 ≤ 1 + s by linarith)]) (le_of_eq (by rw [hy]; ring))
    (by have : H * -y + s0 < 0 := neg (by linarith [congrArg (H * ·) by1])
        linarith [mul_pos (neg_pos.2 this) (show 0 < 1 + s by linarith)])
    (by have : 0 < I * -y + 1 := by linarith
        rw [← hI]; linarith [mul_pos this (show 0 < 1 + s by linarith)])
  -- the view `w'`: `w - T`, strictly
  have r2 : 0 < ⟪view x (-y) 1 (-r), view x (y * s) (-s) (-(r + D))⟫ := by
    have g1 : 0 < b * D - ((a - m) * s - m) := by linarith
    have ys : 0 ≤ y * s := by positivity
    have f2 : 0 < (J + k - 1) * -s + c * (-(y * s) + (r + D)) := by
      refine pos ?_
      linarith [mul_pos c0 g1, mul_nonneg Δ0.le s00, congrArg (c * s * ·) by1, congrArg (c * ·) br]
    have f3 : 0 < J * ((a - 1 - m) * -s + b * (-(y * s) + (r + D))) + ((J + k - 1) * -s + c * (-(y * s) + (r + D))) + (c * (a - 1 - m) - b * (J + k - 1)) * -(y * s) := by
      refine pos ?_
      linarith [mul_pos c0 g1, mul_pos b0 (mul_pos J0 g1), congrArg (c * s * ·) by1, congrArg (c * ·) br, congrArg (b * J * s * ·) by1, congrArg (b * J * ·) br, congrArg ((c * (a - 1 - m) - b * (J + k - 1)) * s * ·) by1]
    have f4 : 0 < k * ((a - 1 - m) * -s + b * (-(y * s) + (r + D))) + m * ((J + k - 1) * -s + c * (-(y * s) + (r + D))) + (c * (a - 1 - m) - b * (J + k - 1)) * (r + D) := by
      have := mul_pos k0 g1
      have := mul_pos m0 f2
      have := mul_nonneg Δ0.le (add_nonneg r0.le D0)
      linarith [congrArg (k * s * ·) by1, congrArg (k * ·) br]
    have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (a - 1 - m) * (-s - ε) + b * ((-(y * s) - ε * y) + (r + D - ε * r)) := small (by fun_prop) (by simp; linarith [congrArg (s * ·) by1])
    have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (J + k - 1) * (-s - ε) + c * ((-(y * s) - ε * y) + (r + D - ε * r)) := small (by fun_prop) (by simp; linarith)
    have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < J * ((a - 1 - m) * (-s - ε) + b * ((-(y * s) - ε * y) + (r + D - ε * r))) +
        ((J + k - 1) * (-s - ε) + c * ((-(y * s) - ε * y) + (r + D - ε * r))) + (c * (a - 1 - m) - b * (J + k - 1)) * (-(y * s) - ε * y) := small (by fun_prop) (by simp; linarith)
    have e4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < k * ((a - 1 - m) * (-s - ε) + b * ((-(y * s) - ε * y) + (r + D - ε * r))) +
        m * ((J + k - 1) * (-s - ε) + c * ((-(y * s) - ε * y) + (r + D - ε * r))) + (c * (a - 1 - m) - b * (J + k - 1)) * (r + D - ε * r) := small (by fun_prop) (by simp; linarith)
    obtain ⟨ε, q1, q2, q3, q4, ε0 : 0 < ε⟩ := (e1.and (e2.and (e3.and (e4.and self_mem_nhdsWithin)))).exists
    have h := key le_rfl (by rw [← hI]; linarith) (by linarith) (by linarith) (by linarith) (form_apcq a0 q1.le q2.le q3.le q4.le)
    have w0 : view x (-y) 1 (-r) ≠ 0 := ne_zero_of_pos (n := V 3) (view_pos Vs.v3 (by linarith))
    have e : view x (-(-(y * s) - ε * y)) (-s - ε) (-(r + D - ε * r)) = view x (y * s) (-s) (-(r + D)) - ε • view x (-y) 1 (-r) := by
      unfold view; module
    rw [add_zero, e, inner_sub_right, real_inner_smul_right] at h
    linarith [mul_pos ε0 (real_inner_self_pos.2 w0)]
  have r3' := mul_nonneg D0 r3
  simp only [view, one_smul, zero_smul, zero_add, add_zero, neg_neg] at r1 r2 r3'
  generalize x 5 - x 3 = p at *
  generalize x 4 - x 3 = e at *
  generalize x 6 - x 3 = g at *
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p e, real_inner_comm p g, real_inner_comm e g] at r1 r2 r3'
  linarith

/-- **The outlines `A P C Q`, `B P D Q`, `B P E Q`.** With `η = 1 - J - k > 0` and `t = (c s - η) / η`, the views are `w = t (e - X p - Z g)`, then `s g - e` and `t e`. The only condition which is not a sign is
`η (1 - s) < (c s - η) (X + Z - 1)`: the view `w` has to be far enough. -/
theorem cancel_apcq_bpdq_bpeq (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s R H s0 G N)
    (R1 : 1 < R) (H1 : H < 1) (s1 : 0 < s) (sr : s < m / b) (Δ : b * (J + k - 1) < c * (a - 1 - m)) (l1 : 1 ≤ i + f) (l2 : i + f < 1 + d)
    (η0 : J + k < 1) (hu : (m * G + 1 - a) / b < 0) (hu' : (m * G + 1 - a) / b < G * s) (hv : (N + m - a) / b < 0)
    (hX : 1 / b ≤ X) (hZ : m / b ≤ Z) (h4 : 0 < -X + 1 + (1 - J - c) / k * -Z) (h9 : 0 < (1 - c - k) / J * -X + 1 + -Z)
    (h1 : -X + (m * G + 1 - a) / b * 1 + G * -Z < 0) (h6 : N * -X + (N + m - a) / b * 1 + -Z < 0) (h5 : H * -X + s0 * 1 + -Z ≤ 0)
    (cs : 1 - J - k < c * s) (main : (1 - J - k) * (1 - s) < (c * s - (1 - J - k)) * (X + Z - 1)) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J0 : 0 < J := i0.trans W.iJ
  have η1 : 0 < 1 - J - k := by linarith
  have X0 : 0 < X := (one_div_pos.2 b0).trans_le hX
  have Z0 : 0 < Z := (div_pos m0 b0).trans_le hZ
  obtain ⟨t, ht⟩ : ∃ t, t = (c * s - (1 - J - k)) / (1 - J - k) := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ div_pos (sub_pos.2 cs) η1
  have ηt : (1 - J - k) * (1 + t) = c * s := by rw [ht]; field_simp; ring
  have τ0 : 0 < (a - 1 - m) + b * s := by
    refine pos_of_mul_pos_right (a := c) ?_ c0.le
    linarith [mul_pos b0 (sub_pos.2 cs)]
  have τt : 0 < (a - 1 - m) * (1 + t) + b * s := by
    refine pos_of_mul_pos_right (a := c) ?_ c0.le
    have := mul_pos (sub_pos.2 Δ) (show 0 < 1 + t by linarith)
    linarith [congrArg (b * ·) ηt]
  have main' : 1 - s < t * (X + Z - 1) := by
    refine lt_of_mul_lt_mul_left (a := 1 - J - k) ?_ η1.le
    have : (1 - J - k) * (t * (X + Z - 1)) = (c * s - (1 - J - k)) * (X + Z - 1) := by linear_combination (X + Z - 1) * ηt
    linarith
  -- the view `w`
  have r1 := row_apcq W hL Vs (one_pos.trans R1) sr hX hZ h4.le (.inr h4) h9 h1 h6 h5
    (form_apcq (X := 0) (t := 1 + t) (Z := s) a0 (by linarith) (by linarith) (by have := mul_pos J0 τt; linarith)
      (by have := mul_pos k0 τt; have := mul_pos (sub_pos.2 Δ) s1; linarith [congrArg (m * ·) ηt]))
  -- the view `e - s g`
  have r2 := SecondPentagonView.rows_bpdq W hL Vs R1 H1 (y := 0) (z0 := t * X) (z1 := 0) (z2 := t * Z) le_rfl (one_div_pos.2 b0) (by linarith) (by linarith) (by linarith) (by linarith) (by
      have h0 := mul_pos t0 X0
      have h2 := mul_pos t0 Z0
      intro j
      fin_cases j
      · exact le_of_le_of_eq (mul_pos d0 h2).le (by simp [form])
      · exact le_of_eq (by simp [form])
      · exact le_of_le_of_eq (mul_pos d0 h0).le (by simp [form])
      · exact le_of_le_of_eq (add_pos (mul_pos d0 h0) (mul_pos d0 h2)).le (by simp [form]; ring))
  -- the view `e`, strictly
  have r3 : 0 < ⟪view x 0 1 0, view x (t * X) (-(1 + t)) (s + t * Z)⟫ := by
    have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < t * X + (-(1 + t) - ε) + (s + t * Z) := small (by fun_prop) (by simp; linarith)
    obtain ⟨ε, q1, ε0 : 0 < ε⟩ := (e1.and self_mem_nhdsWithin).exists
    have h := PentagonView.rows_bpeq W hL Vs s1.le R1 (y := 0) (g := fun ε => ε) (z0 := t * X) (z1 := -(1 + t) - ε) (z2 := s + t * Z) continuous_id rfl (fun _ h => h)
      (by linarith) (by linarith) (by linarith) le_rfl (by
        have h0 := mul_pos t0 X0
        have h2 := add_pos s1 (mul_pos t0 Z0)
        have l0 : 0 < 1 + d - i - f := by linarith
        have f0 : 0 < f := by linarith [W.iJ, W.J1]
        intro j
        fin_cases j
        · exact le_of_le_of_eq (add_pos (mul_pos f0 q1) (mul_pos l0 h2)).le (by simp [form]; ring)
        · exact le_of_le_of_eq q1.le (by simp [form]; ring)
        · exact le_of_le_of_eq (add_pos (mul_pos i0 q1) (mul_pos l0 h0)).le (by simp [form]; ring)
        · exact le_of_le_of_eq (add_pos (mul_pos d0 q1) (mul_pos l0 (show 0 < 1 + t + ε by linarith))).le (by simp [form]; ring))
    have w0 : view x 0 1 0 ≠ 0 := ne_zero_of_pos (n := V 0) (view_pos Vs.v0 (by linarith [Vs.ss]))
    have e : view x (t * X) (-(1 + t) - ε) (s + t * Z) = view x (t * X) (-(1 + t)) (s + t * Z) - ε • view x 0 1 0 := by
      unfold view; module
    rw [e, inner_sub_right, real_inner_smul_right] at h
    linarith [mul_pos ε0 (real_inner_self_pos.2 w0)]
  have r1' := mul_nonneg t0.le r1
  have r3' := mul_pos t0 r3
  simp only [view, one_smul, zero_smul, zero_add, add_zero, mul_zero, sub_zero, neg_zero] at r1' r2 r3'
  generalize x 5 - x 3 = p at *
  generalize x 4 - x 3 = e at *
  generalize x 6 - x 3 = g at *
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p e, real_inner_comm p g, real_inner_comm e g] at r1' r2 r3'
  linarith

end ThreeViewsAtTheCorners

end MinimalityExtra
