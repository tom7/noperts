module

public import MinimalityExtra
public import MinimalityExtra.BipyramidWithAPentagonView
public import MinimalityExtra.PentagonalBipyramid.Statements3

/-!
# A bipyramid over a pentagon with a translated view

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`,
and `view x u v w = u p + v e + w g`.

- `ringRow`: a row of the view `w = p - h e + η g`, with the outline `0 1 2 5`; `ringForms` are two such rows, `w·(s g - e) ≥ 0` and `w·(p - x 0) ≥ 0`.
- `apexRow`: a row of the view `y = w + t e`, with the outline `1 5 4 6`; `apexForms` are two such rows, `d y·e ≥ (i + f - 1) y·g` and `y·(g - x 1) ≥ 0`.
- `solid`: with the two rows of the view `e` (outline `1 5 4 6`) these contradict the last inequality. The theorem for one image of the solid.
- `bipyramidWithTranslatedViewLocally`: the theorem.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace TranslatedView

open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view small view_pos view_neg ne_zero_of_pos)
open SweepThroughAFace (ValuesAnyG)
open Minimality.TricappedViews (off)
open BipyramidOutlineRows (form row back faces)
open PentagonView (rows_bpeq)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N h η t z0 z1 z2 : ℝ}

/-- The vertex `2` is strictly under the face `015`. -/
theorem under (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) : 0 < (a - 1) * R + b * s1 - m := by
  have a0 : 0 < a := W.pos.1
  have h := off W.a0 2 5 (by decide) (by decide)
  have e : x 2 - x 5 = view x (1 / a - 1) (-b / a) (m / a) := by
    rw [← sub_sub_sub_cancel_right (x 2) (x 5) (x 3), back W]; unfold view; module
  obtain ⟨t, t0, hv⟩ := Vs.u0
  rw [e, hv] at h
  have h' := neg_of_mul_neg_right h t0.le
  have e' : R * (1 / a - 1) + s1 * (-b / a) + m / a = -((a - 1) * R + b * s1 - m) / a := by field_simp; ring
  rw [e', div_neg_iff] at h'
  rcases h' with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact absurd h2 (not_lt.2 a0.le)
  · linarith

/-- The view `p - h e + η g`, with the outline `0 1 2 5`. -/
theorem ringRow (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : (1 - i) * R = f - d * s1) (R1 : 1 < R) (s10 : 0 ≤ s1) (η0 : 0 < η) (h1 : 0 < 1 - h + η) (hG : 0 < 1 - (m * G + 1 - a) / b * h + G * η) (hF : 1 - h + (1 - J - c) / k * η < 0)
    (hH : H - s0 * h + η < 0) (hN : N - (N + m - a) / b * h + η < 0) (hr : m / b * h < η)
    (hz : ∀ j, 0 ≤ form ![![J, c, k], ![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0]] j z0 z1 z2) : 0 ≤ ⟪view x 1 (-h) η, view x z0 z1 z2⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have q0 : 0 < R + s1 * -h + η := by
    have s11 : s1 < 1 := Vs.ss.trans Vs.s01
    rcases le_total h 0 with h' | h'
    · have := mul_nonneg s10 (neg_nonneg.2 h')
      linarith
    · have := mul_le_of_le_one_left h' s11.le
      linarith
  have P0 : 0 < ⟪U 0, view x 1 (-h) η⟫ := view_pos Vs.u0 (by linarith)
  have P1 : 0 < ⟪U 1, view x 1 (-h) η⟫ := view_pos Vs.u1 (by linarith)
  have ho : HasOutline x (view x 1 (-h) η) ![0, 1, 2, 5] := by
    refine outline_of W (ne_zero_of_pos P0) _ ![0, 1, 1, 0] ![5, 6, 2, 4] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [P0, P1, P1, P0]
    · fin_cases j
      exacts [view_neg Vs.v0 (by linarith), view_neg Vs.v1 (by linarith), view_neg Vs.u2 (by linarith), view_neg Vs.u4 (by linarith)]
  refine row (r := ![0, 1, 2, 5]) (by decide) hL ![![J, c, k], ![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0]] (fun j => ?_) ho 3 ?_ hz
  · fin_cases j
    · simp [view, W.hA]
    · simp [view, W.hB, sub_eq_add_neg, add_comm]
    · exact back W
    · simp [view]
  · have j0 : 0 < 1 - i := by linarith [W.iJ, W.J1]
    have J0 : 0 < 1 - J := sub_pos.2 W.J1
    have D : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos W.c0 j0) (mul_pos W.d0 J0)
    have ek : k = (1 - J) * R - c * s1 := by
      have h' : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * hR - es
      have := (mul_eq_zero.1 h').resolve_left j0.ne'
      linarith
    have ef : f = (1 - i) * R + d * s1 := by linarith
    have e : form ![![J, c, k], ![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0]] 3 1 (-h) η = (c * (1 - i) + d * (1 - J)) * (R + s1 * -h + η) := by
      simp [form]; rw [ek, ef]; ring
    exact (mul_pos D q0).trans_eq e.symm

/-- The rows `w·(s₁ g - e) ≥ 0` and `w·(p - x 0) ≥ 0` of the outline `0 1 2 5`. -/
theorem ringForms (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : (1 - i) * R = f - d * s1) :
    (∀ j, 0 ≤ form ![![J, c, k], ![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0]] j 0 (-1) s1) ∧
      ∀ j, 0 ≤ form ![![J, c, k], ![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0]] j (1 - J) (-c) (-k) := by
  obtain ⟨a0, -⟩ := W.pos
  have j0 : 0 < 1 - i := by linarith [W.iJ, W.J1]
  have J0 : 0 < 1 - J := sub_pos.2 W.J1
  have iJ : 0 < J - i := sub_pos.2 W.iJ
  have X0 := under W Vs
  have ek : k = (1 - J) * R - c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * hR - es
    have := (mul_eq_zero.1 h).resolve_left j0.ne'
    linarith
  have ef : f = (1 - i) * R + d * s1 := by linarith
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have e0 : form ![![J, c, k], ![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0]] 0 0 (-1) s1 = (J - i) * ((a - 1) * R + b * s1 - m) / a := by
      simp [form]; rw [ek, ef]; field_simp; ring
    have e1 : form ![![J, c, k], ![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0]] 1 0 (-1) s1 = (1 - i) * ((a - 1) * R + b * s1 - m) / a := by
      simp [form]; rw [ef]; field_simp; ring
    have e2 : form ![![J, c, k], ![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0]] 2 0 (-1) s1 = (1 - J) * ((a - 1) * R + b * s1 - m) / a := by
      simp [form]; rw [ek]; field_simp; ring
    have e3 : form ![![J, c, k], ![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0]] 3 0 (-1) s1 = 0 := by
      simp [form]; rw [ek, ef]; ring
    fin_cases j
    exacts [(div_nonneg (mul_nonneg iJ.le X0.le) a0.le).trans_eq e0.symm, (div_nonneg (mul_nonneg j0.le X0.le) a0.le).trans_eq e1.symm,
      (div_nonneg (mul_nonneg J0.le X0.le) a0.le).trans_eq e2.symm, e3.symm.le]
  · have D : 0 ≤ c * (1 - i) + d * (1 - J) := (add_pos (mul_pos W.c0 j0) (mul_pos W.d0 J0)).le
    have q : 0 ≤ (c * (1 - i) + d * (1 - J)) * ((a - 1) * R + b * s1 - m) / a := div_nonneg (mul_nonneg D X0.le) a0.le
    have e0 : form ![![J, c, k], ![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0]] 0 (1 - J) (-c) (-k)
        = (c * (1 - i) + d * (1 - J)) * ((a - 1) * R + b * s1 - m) / a := by
      simp [form]; rw [ek, ef]; field_simp; ring
    have e1 : form ![![J, c, k], ![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0]] 1 (1 - J) (-c) (-k)
        = (c * (1 - i) + d * (1 - J)) * ((a - 1) * R + b * s1 - m) / a := by
      simp [form]; rw [ek, ef]; field_simp; ring
    have e2 : form ![![J, c, k], ![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0]] 2 (1 - J) (-c) (-k) = 0 := by
      simp [form]; ring
    have e3 : form ![![J, c, k], ![i, -d, f], ![1 / a, -b / a, m / a], ![1, 0, 0]] 3 (1 - J) (-c) (-k) = 0 := by
      simp [form]; ring
    fin_cases j
    exacts [q.trans_eq e0.symm, q.trans_eq e1.symm, e2.symm.le, e3.symm.le]


/-- The view `p + (t - h) e + η g`, with the outline `1 5 4 6`. -/
theorem apexRow (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (s10 : 0 ≤ s1) (R1 : 1 < R) (η0 : 0 < η) (t0 : 0 < t) (h1 : 0 < 1 - h + η) (vN : (N + m - a) / b < 0) (hN : N - (N + m - a) / b * h + η < 0)
    (hu : 1 + (m * G + 1 - a) / b * (t - h) + G * η < 0) (hF : 0 < 1 + t - h + (1 - J - c) / k * η) (hH : 0 < H + s0 * (t - h) + η)
    (hI : 0 < (1 - c - k) / J + t - h + η)
    (hz : ∀ j, 0 ≤ form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j z0 z1 z2) : 0 ≤ ⟪view x 1 (t - h) η, view x z0 z1 z2⟫ := by
  have q0 : 0 < R + s1 * (t - h) + η := by
    have s11 : s1 < 1 := Vs.ss.trans Vs.s01
    have := mul_nonneg s10 t0.le
    rcases le_total h 0 with h' | h'
    · have := mul_nonneg s10 (neg_nonneg.2 h')
      linarith
    · have := mul_le_of_le_one_left h' s11.le
      linarith
  have P0 : 0 < ⟪U 0, view x 1 (t - h) η⟫ := view_pos Vs.u0 (by linarith)
  have ho : HasOutline x (view x 1 (t - h) η) ![1, 5, 4, 6] := by
    have vt := mul_nonpos_of_nonpos_of_nonneg vN.le t0.le
    refine outline_of W (ne_zero_of_pos P0) _ ![0, 4, 9, 5] ![1, 3, 8, 6] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [P0, view_pos Vs.u4 (by linarith), view_pos Vs.v4 (by linarith), view_pos Vs.v0 (by linarith)]
    · fin_cases j
      exacts [view_neg Vs.u1 (by linarith), view_neg Vs.u3 (by linarith), view_neg Vs.v3 (by linarith), view_neg Vs.v1 (by linarith)]
  refine row (r := ![1, 5, 4, 6]) (by decide) hL ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] (fun j => ?_) ho 1 ?_ hz
  · fin_cases j <;> simp [view, W.hB, sub_eq_add_neg, add_comm]
  · have e : form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 1 1 (t - h) η = 1 + (t - h) + η := by
      simp [form]; ring
    exact (show (0 : ℝ) < 1 + (t - h) + η by linarith).trans_eq e.symm

/-- The rows `y·(d e - (i + f - 1) g) ≥ 0` and `y·(g - x 1) ≥ 0` of the outline `1 5 4 6`. -/
theorem apexForms (W : Ring x U V a b m i d f J c k) (fd : i + f ≤ 1 + d) :
    (∀ j, 0 ≤ form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j 0 d (1 - i - f)) ∧
      ∀ j, 0 ≤ form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j (-i) d (1 - f) := by
  have q : 0 ≤ 1 + d - i - f := by linarith
  have i0 : 0 ≤ i := W.pos.2.2.2.2.1.le
  have j0 : 0 ≤ 1 - i := by linarith [W.iJ, W.J1]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have e0 : form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 0 0 d (1 - i - f) = (1 - i) * (1 + d - i - f) := by
      simp [form]; ring
    have e1 : form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 1 0 d (1 - i - f) = 1 + d - i - f := by
      simp [form]; ring
    have e2 : form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 2 0 d (1 - i - f) = i * (1 + d - i - f) := by
      simp [form]; ring
    have e3 : form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 3 0 d (1 - i - f) = 0 := by
      simp [form]; ring
    fin_cases j
    exacts [(mul_nonneg j0 q).trans_eq e0.symm, q.trans_eq e1.symm, (mul_nonneg i0 q).trans_eq e2.symm, e3.symm.le]
  · fin_cases j <;> simp [form] <;> nlinarith [q, i0, j0, mul_nonneg i0 q, mul_nonneg W.d0.le q, mul_nonneg j0 q]

/-- The scalar product of two views. -/
theorem inner_views (u0 u1 u2 v0 v1 v2 : ℝ) : ⟪view x u0 u1 u2, view x v0 v1 v2⟫ =
    u0 * v0 * ⟪x 5 - x 3, x 5 - x 3⟫ + (u0 * v1 + u1 * v0) * ⟪x 4 - x 3, x 5 - x 3⟫ + (u0 * v2 + u2 * v0) * ⟪x 5 - x 3, x 6 - x 3⟫
      + u1 * v1 * ⟪x 4 - x 3, x 4 - x 3⟫ + (u1 * v2 + u2 * v1) * ⟪x 4 - x 3, x 6 - x 3⟫ + u2 * v2 * ⟪x 6 - x 3, x 6 - x 3⟫ := by
  simp only [view, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (x 4 - x 3) (x 5 - x 3), real_inner_comm (x 5 - x 3) (x 6 - x 3), real_inner_comm (x 4 - x 3) (x 6 - x 3)]
  ring

/-- The theorem for one solid, without the linear map. -/
theorem solid (W : Ring x U V a b m i d f J c k) (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : (1 - i) * R = f - d * s1) (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1))
    (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) (lab : (1 - i) * k ≤ (1 - J) * f) (fd : i + f ≤ 1 + d) (v0 : (N + m - a) / b < 0)
    (η0 : 0 < η) (h1 : 0 < 1 - h + η) (wG : 0 < 1 - (m * G + 1 - a) / b * h + G * η) (wF : 1 - h + (1 - J - c) / k * η < 0) (wH : H - s0 * h + η < 0)
    (wN : N - (N + m - a) / b * h + η < 0) (wr : m / b * h < η)
    (yu : 1 + (m * G + 1 - a) / b * (t - h) + G * η < 0) (yF : 0 < 1 + t - h + (1 - J - c) / k * η) (yH : 0 < H + s0 * (t - h) + η)
    (yI : 0 < (1 - c - k) / J + t - h + η)
    (main : s1 * (1 + d - i - f) * t < (i + f - 1 - d * s1) * (1 - h + η) ∨ 1 ≤ f ∧ s1 * (1 + d - i - f) * t < (R - 1) * (1 - h + η)) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have j0 : 0 < 1 - i := by linarith [W.iJ, W.J1]
  have J1 := W.J1
  obtain ⟨R1, Vs, -⟩ := faces W es hR hH hA hG hN
  have s10 : 0 ≤ s1 := by
    have : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (by linarith))
    exact nonneg_of_mul_nonneg_left (es ▸ sub_nonneg.2 lab) this
  have s11 : s1 < 1 := Vs.ss.trans Vs.s01
  have t0 : 0 < t := by linarith
  have e0 : x 4 - x 3 ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  have Y0 : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := real_inner_self_pos.2 e0
  have u0 : (m * G + 1 - a) / b < 0 := by
    refine neg_of_mul_neg_left (b := t) ?_ t0.le
    linarith
  have bp : ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j z0 z1 z2) → 0 ≤ ⟪view x 0 1 0, view x z0 z1 z2⟫ :=
    fun z0 z1 z2 hz => rows_bpeq W hL Vs s10 R1 (y := 0) (g := fun ε => ε) (by fun_prop) rfl (fun _ h => h) (by linarith) (by linarith) (by simp) le_rfl hz
  have YM := bp 1 (-1) 0 (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have YS := bp 0 (-1) 1 (fun j => by fin_cases j <;> simp [form] <;> linarith)
  obtain ⟨wf1, wf2⟩ := ringForms W Vs es hR
  obtain ⟨yf1, yf2⟩ := apexForms W fd
  have wr1 := ringRow W hL Vs es hR R1 s10 η0 h1 wG wF wH wN wr wf1
  have wr2 := ringRow W hL Vs es hR R1 s10 η0 h1 wG wF wH wN wr wf2
  have yr1 := apexRow W hL Vs s10 R1 η0 t0 h1 v0 wN yu yF yH yI yf1
  have yr2 := apexRow W hL Vs s10 R1 η0 t0 h1 v0 wN yu yF yH yI yf2
  rw [inner_views] at YM YS wr1 wr2 yr1 yr2
  generalize ⟪x 5 - x 3, x 5 - x 3⟫ = P at YM YS wr1 wr2 yr1 yr2
  generalize ⟪x 4 - x 3, x 5 - x 3⟫ = M at YM YS wr1 wr2 yr1 yr2
  generalize ⟪x 5 - x 3, x 6 - x 3⟫ = X at YM YS wr1 wr2 yr1 yr2
  generalize ⟪x 4 - x 3, x 4 - x 3⟫ = Y at YM YS wr1 wr2 yr1 yr2 Y0
  generalize ⟪x 4 - x 3, x 6 - x 3⟫ = S at YM YS wr1 wr2 yr1 yr2
  generalize ⟪x 6 - x 3, x 6 - x 3⟫ = Z at YM YS wr1 wr2 yr1 yr2
  have MY : Y ≤ M := by linarith
  have SY : Y ≤ S := by linarith
  -- `w·p`, `w·e`, `w·g`
  obtain ⟨wp, hwp⟩ : ∃ q, q = P - h * M + η * X := ⟨_, rfl⟩
  obtain ⟨we, hwe⟩ : ∃ q, q = M - h * Y + η * S := ⟨_, rfl⟩
  obtain ⟨wg, hwg⟩ : ∃ q, q = X - h * S + η * Z := ⟨_, rfl⟩
  have h2 : we ≤ s1 * wg := by rw [hwg, hwe]; linear_combination wr1
  have h3 : (1 - h + η) * Y ≤ we := by
    have h4 := mul_le_mul_of_nonneg_left SY η0.le
    have h5 : 0 ≤ (M - Y) + h * 0 := by linarith
    rw [hwe]; linear_combination MY + h4
  have we0 : 0 < we := (mul_pos h1 Y0).trans_le h3
  rcases main with main | ⟨f1, main⟩
  · have h6 : (i + f - 1) * (wg + t * S) ≤ d * (we + t * Y) := by rw [hwg, hwe]; linear_combination yr1
    have l0 : d * s1 < i + f - 1 := by
      by_contra h'
      have h4 : 0 ≤ s1 * (1 + d - i - f) * t := by
        have : d * s1 ≤ d := mul_le_of_le_one_right d0.le s11.le
        exact mul_nonneg (mul_nonneg s10 (by linarith [not_lt.1 h'])) t0.le
      have h5 : (i + f - 1 - d * s1) * (1 - h + η) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h']) h1.le
      linarith
    have L0' : 0 ≤ i + f - 1 := (mul_nonneg d0.le s10).trans l0.le
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left SY t0.le) L0'
    have h5 := mul_le_mul_of_nonneg_left h6 s10
    have h7 := mul_le_mul_of_nonneg_left h2 L0'
    have h8 := mul_le_mul_of_nonneg_left h3 (sub_pos.2 l0).le
    have h9 := mul_le_mul_of_nonneg_left h4 s10
    have h10 := mul_lt_mul_of_pos_right main Y0
    linarith
  · have pa : c * we + k * wg ≤ (1 - J) * wp := by rw [hwp, hwe, hwg]; linear_combination wr2
    have qb : i * (wp + t * M) + (f - 1) * (wg + t * S) - d * (we + t * Y) ≤ 0 := by rw [hwp, hwe, hwg]; linear_combination yr2
    have l0 : 0 < 1 - J := sub_pos.2 J1
    have ek : (1 - J) * R = k + c * s1 := by
      have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * hR - es
      have := (mul_eq_zero.1 h).resolve_left j0.ne'
      linarith
    have coef : 0 ≤ i * k + (1 - J) * (f - 1) := add_nonneg (mul_nonneg i0.le k0.le) (mul_nonneg l0.le (by linarith))
    have X1 : (R - 1) * we ≤ s1 * (i * wp + (f - 1) * wg - d * we) := by
      refine le_of_mul_le_mul_left ?_ l0
      have h4 := mul_le_mul_of_nonneg_left h2 coef
      have h5 := mul_le_mul_of_nonneg_left pa (mul_nonneg s10 i0.le)
      have e : (1 - J) * ((R - 1) * we) = (i * (c * s1 + k) + (1 - J) * (f - 1) - (1 - J) * d * s1) * we := by
        linear_combination we * (i * ek + (1 - J) * hR)
      linear_combination h4 + h5 + e
    have h4 := mul_le_mul_of_nonneg_left MY i0.le
    have h5 := mul_le_mul_of_nonneg_left SY (sub_nonneg.2 f1)
    have X2 : i * wp + (f - 1) * wg - d * we ≤ t * (d + 1 - i - f) * Y := by
      have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) t0.le
      linear_combination qb + h6
    have h7 := mul_le_mul_of_nonneg_left X2 s10
    have h8 := mul_le_mul_of_nonneg_left h3 (sub_pos.2 R1).le
    have h9 := mul_lt_mul_of_pos_right main Y0
    linarith

/-- The hypotheses hold together: the example of the theorem. -/
example : ∃ H s0 s1 G N : ℝ, (477/512 : ℝ) * H + 39/16 * s0 + 81/4096 = 1 ∧ 333/512 * H - 427/64 * s0 + 189/32 = 1 ∧
    s1 * (39/16 * (1 - 333/512) + 427/64 * (1 - 477/512)) = (1 - 477/512) * (189/32) - (1 - 333/512) * (81/4096) ∧
    G * (179/16 * (189/32) - 427/64 * (35/4)) = 179/16 * (1 - 333/512) - 427/64 * (12 - 1) ∧
    N * (333/512 * (179/16) - 427/64) = 179/16 * (1 - 189/32) + 427/64 * (35/4 - 12) ∧
    (1 - 333/512 : ℝ) * (81/4096) ≤ (1 - 477/512) * (189/32) ∧ (333/512 : ℝ) + 189/32 ≤ 1 + 427/64 ∧ (N + 35/4 - 12) / (179/16) < 0 ∧
    0 < 1 + G * (3/200) ∧ (1 : ℝ) + (1 - 477/512 - 39/16) / (81/4096) * (3/200) < 0 ∧ H + 3/200 < 0 ∧ N + 3/200 < 0 ∧
    1 + (35/4 * G + 1 - 12) / (179/16) * 2 + G * (3/200) < 0 ∧ (0 : ℝ) < 1 + 2 + (1 - 477/512 - 39/16) / (81/4096) * (3/200) ∧ 0 < H + s0 * 2 + 3/200 ∧
    (0 : ℝ) < (1 - 39/16 - 81/4096) / (477/512) + 2 + 3/200 ∧
    s1 * (1 + 427/64 - 333/512 - 189/32) * 2 < (333/512 + 189/32 - 1 - 427/64 * s1) * (1 + 3/200) := by
  refine ⟨-1420571/2045016, 1213643/1817792, 832221/2743616, -569175/63056, -627280/4951, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num

/-- The hypotheses of the second kind hold together: the second example of the theorem. -/
example : ∃ H s0 s1 R G N : ℝ, (7109/10000 : ℝ) * H + 23281/10000 * s0 + 1089/10000 = 1 ∧ 6543/10000 * H - 28906/10000 * s0 + 21641/10000 = 1 ∧
    s1 * (23281/10000 * (1 - 6543/10000) + 28906/10000 * (1 - 7109/10000)) = (1 - 7109/10000) * (21641/10000) - (1 - 6543/10000) * (1089/10000) ∧
    (1 - 6543/10000) * R = 21641/10000 - 28906/10000 * s1 ∧
    G * (163125/10000 * (21641/10000) - 28906/10000 * (120312/10000)) = 163125/10000 * (1 - 6543/10000) - 28906/10000 * (2125/100 - 1) ∧
    N * (6543/10000 * (163125/10000) - 28906/10000) = 163125/10000 * (1 - 21641/10000) + 28906/10000 * (120312/10000 - 2125/100) ∧
    (1 - 6543/10000 : ℝ) * (1089/10000) ≤ (1 - 7109/10000) * (21641/10000) ∧ (6543/10000 : ℝ) + 21641/10000 ≤ 1 + 28906/10000 ∧
    (N + 120312/10000 - 2125/100) / (163125/10000) < 0 ∧ (0 : ℝ) < 1 - 6/100 + 53/1000 ∧
    0 < 1 - (120312/10000 * G + 1 - 2125/100) / (163125/10000) * (6/100) + G * (53/1000) ∧
    (1 : ℝ) - 6/100 + (1 - 7109/10000 - 23281/10000) / (1089/10000) * (53/1000) < 0 ∧ H - s0 * (6/100) + 53/1000 < 0 ∧
    N - (N + 120312/10000 - 2125/100) / (163125/10000) * (6/100) + 53/1000 < 0 ∧ (120312/10000 : ℝ) / (163125/10000) * (6/100) < 53/1000 ∧
    1 + (120312/10000 * G + 1 - 2125/100) / (163125/10000) * (21/10 - 6/100) + G * (53/1000) < 0 ∧
    (0 : ℝ) < 1 + 21/10 - 6/100 + (1 - 7109/10000 - 23281/10000) / (1089/10000) * (53/1000) ∧ 0 < H + s0 * (21/10 - 6/100) + 53/1000 ∧
    (0 : ℝ) < (1 - 23281/10000 - 1089/10000) / (7109/10000) + 21/10 - 6/100 + 53/1000 ∧ (1 : ℝ) ≤ 21641/10000 ∧
    s1 * (1 + 28906/10000 - 6543/10000 - 21641/10000) * (21/10) < (R - 1) * (1 - 6/100 + 53/1000) := by
  refine ⟨-1918965/51117191, 20151506/51117191, 58799458/164049663, 535302755/164049663, -587726875/5827717, -4563724453/778266875,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num

end TranslatedView

open StoppedWall (Ring) in
theorem bipyramidWithTranslatedViewLocally : BipyramidWithTranslatedViewLocally := by
  intro y U V a b m i d f J c k H s0 s1 R G N h η t a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es eR eG eN lab fd v0 η0 h1 wG wF wH wN wr yu yF yH yI main A
  have W : Ring y U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact TranslatedView.solid (W.map A) e1 e2 es eR eG eN lab fd v0 η0 h1 wG wF wH wN wr yu yF yH yI main

end MinimalityExtra
