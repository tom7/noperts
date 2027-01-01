module

public import MinimalityExtra
public import MinimalityExtra.BipyramidWithATranslatedView
public import MinimalityExtra.PentagonalBipyramid.Statements3

/-!
# A bipyramid over a pentagon with two limit views and a square

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`,
and `view x u v w = u p + v e + w g`.

- `apexRow`: the view `e + X p - Z g` has the outline `0 5 3 4`, or is a limit of such views.
- `edgeRow`: a limit view `e + t p` of the outline `2 5 4 6`.
- `ringRow`: a limit view `h = g + δ e` of the outline `2 5 4 6`.
- `solid`: the rows of the four views and `|p - e|² ≥ 0` contradict the last inequalities. The theorem for one image of the solid.
- `bipyramidTwoLimitViewsAndSquareLocally`: the theorem.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace TwoLimitViews

open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view small view_pos view_neg ne_zero_of_pos)
open SweepThroughAFace (ValuesAnyG)
open BipyramidOutlineRows (form row_lim back faces)
open TranslatedView (under inner_views)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N δ t X Z : ℝ}

/-- The views `e + X p - Z g` and their limits, with the outline `0 5 3 4`. -/
theorem apexRow (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (X0 : 0 ≤ X) (Z0 : 0 < Z) (zr : b * Z ≤ m) (cJ : 1 ≤ J + c) (ck : 1 < c + k) (h0 : R * X + s1 < Z) (h9 : 1 + (1 - c - k) / J * X ≤ Z) {z0 z1 z2 : ℝ}
    (hz : ∀ j, 0 ≤ form ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 1, 0]] j z0 z1 z2) : 0 ≤ ⟪view x X 1 (-Z), view x z0 z1 z2⟫ := by
  obtain ⟨-, b0, -, k0, i0, -, -, -⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have I0 : (1 - c - k) / J < 0 := div_neg_of_neg_of_pos (by linarith) J0
  have F0 : (1 - J - c) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) k0.le
  have zr' : Z ≤ m / b := by rw [le_div_iff₀ b0]; linarith
  obtain ⟨I, hI⟩ : ∃ I, I = (1 - c - k) / J := ⟨_, rfl⟩
  rw [← hI] at I0 h9
  have key := row_lim (r := ![0, 5, 3, 4]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 1, 0]] (fun j => ?_)
    (u0 := fun ε => X + ε) (u1 := fun _ => 1) (u2 := fun ε => -(Z + I / 2 * ε)) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form]; exact Z0) hz
  · simpa using key
  · fin_cases j <;> simp [view, W.hA]
  · have p0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(R * (X + ε) + s1 * 1 + -(Z + I / 2 * ε)) := small (by fun_prop) (by simp; linarith)
    have p3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z + I / 2 * ε := small (by fun_prop) (by simp; exact Z0)
    have p4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < X + ε + 1 + (1 - J - c) / k * -(Z + I / 2 * ε) := small (by fun_prop) (by
      have := mul_nonpos_of_nonpos_of_nonneg F0 Z0.le
      simp; linarith)
    filter_upwards [p0, p3, p4, self_mem_nhdsWithin] with ε q0 q3 q4 (ε0 : 0 < ε)
    have Iε : I * ε < 0 := mul_neg_of_neg_of_pos I0 ε0
    have P3 := view_pos Vs.u3 (vp := X + ε) (ve := 1) (vg := -(Z + I / 2 * ε)) (by linarith)
    refine outline_of W (ne_zero_of_pos P3) _ ![4, 3, 3, 4] ![0, 2, 8, 9] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u4 q4, P3, P3, view_pos Vs.u4 q4]
    · have v2 : -(m / b) * 1 - -(Z + I / 2 * ε) < 0 := by linarith
      have v4 : (1 - c - k) / J * (X + ε) + 1 + -(Z + I / 2 * ε) < 0 := by
        rw [← hI]; linear_combination h9 + (1 / 2 : ℝ) * Iε
      fin_cases j
      exacts [view_neg Vs.u0 (by linarith), view_neg Vs.u2 v2, view_neg Vs.v3 (by linarith), view_neg Vs.v4 v4]

/-- A limit view of the outline `2 5 4 6`. -/
theorem cpeqRow (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) {u0 u1 u2 : ℝ → ℝ} (c0 : Continuous u0) (c1 : Continuous u1)
    (c2 : Continuous u2) (ho : ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasOutline x (view x (u0 ε) (u1 ε) (u2 ε)) ![2, 5, 4, 6]) (pos : 0 < u0 0 + u1 0 + u2 0)
    (B : 0 ≤ a - 1 + b - m) {z0 z1 z2 : ℝ}
    (hz : (z0 = 0 ∧ z1 = -1 ∧ z2 = 1) ∨ (z0 = 1 ∧ z1 = -1 ∧ z2 = 0) ∨ (z0 = a - 1 ∧ z1 = b ∧ z2 = -m)) :
    0 ≤ ⟪view x (u0 0) (u1 0) (u2 0), view x z0 z1 z2⟫ := by
  have a0 : 0 < a := W.pos.1
  have q : 0 ≤ (a - 1 + b - m) / a := div_nonneg B a0.le
  refine row_lim (r := ![2, 5, 4, 6]) (by decide) hL ![![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] (fun j => ?_) c0 c1 c2 ho 1 ?_
    (fun j => ?_)
  · fin_cases j
    · exact back W
    · simp [view]
    · simp [view]
    · simp [view]
  · have e : form ![![1 / a, -b / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 1 (u0 0) (u1 0) (u2 0) = u0 0 + u1 0 + u2 0 := by
      simp [form]; ring
    exact pos.trans_eq e.symm
  · rcases hz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_cases j <;> simp [form] <;> field_simp <;> nlinarith [mul_nonneg a0.le B]

/-- The view `e + t p`, a limit of views with the outline `2 5 4 6`. -/
theorem edgeRow (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (cJ : 1 ≤ J + c) (t0 : 0 < t) (tu : 0 < t + (m * G + 1 - a) / b) (tv : 0 < N * t + (N + m - a) / b) (tI : 0 < 1 + (1 - c - k) / J * t)
    (B : 0 ≤ a - 1 + b - m) {z0 z1 z2 : ℝ}
    (hz : (z0 = 0 ∧ z1 = -1 ∧ z2 = 1) ∨ (z0 = 1 ∧ z1 = -1 ∧ z2 = 0) ∨ (z0 = a - 1 ∧ z1 = b ∧ z2 = -m)) :
    0 ≤ ⟪view x t 1 0, view x z0 z1 z2⟫ := by
  obtain ⟨-, b0, m0, k0, -, -, -, -⟩ := W.pos
  have mb : 0 < m / b := div_pos m0 b0
  have F0 : (1 - J - c) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) k0.le
  refine cpeqRow W hL (u0 := fun _ => t) (u1 := fun _ => 1) (u2 := fun ε => ε) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    (by linarith) B hz
  have p1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < t + (m * G + 1 - a) / b * 1 + G * ε := small (by fun_prop) (by simp; linarith)
  have p4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < t + 1 + (1 - J - c) / k * ε := small (by fun_prop) (by simp; linarith)
  have p6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * t + (N + m - a) / b * 1 + ε := small (by fun_prop) (by simp; linarith)
  have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * t + 1 + ε := small (by fun_prop) (by simp; linarith)
  filter_upwards [p1, p4, p6, p9, self_mem_nhdsWithin] with ε q1 q4 q6 q9 (ε0 : 0 < ε)
  have P1 := view_pos Vs.u1 (vp := t) (ve := 1) (vg := ε) q1
  refine outline_of W (ne_zero_of_pos P1) _ ![1, 4, 9, 6] ![2, 3, 8, 7] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
  · fin_cases j
    exacts [P1, view_pos Vs.u4 q4, view_pos Vs.v4 q9, view_pos Vs.v1 q6]
  · have v7 : -t - 1 / b < 0 := by
      have := one_div_pos.2 b0
      linarith
    fin_cases j
    exacts [view_neg Vs.u2 (by linarith), view_neg Vs.u3 (by linarith), view_neg Vs.v3 (by linarith), view_neg Vs.v2 v7]

/-- The view `g + δ e`, a limit of views with the outline `2 5 4 6`. -/
theorem ringRow (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (ck : 1 < c + k) (δ0 : 0 ≤ δ) (hδ : δ * k = J + c - 1) (gu : 0 < G + (m * G + 1 - a) / b * δ) (vv : 0 < 1 + (N + m - a) / b * δ)
    (B : 0 ≤ a - 1 + b - m) {z0 z1 z2 : ℝ}
    (hz : (z0 = 0 ∧ z1 = -1 ∧ z2 = 1) ∨ (z0 = 1 ∧ z1 = -1 ∧ z2 = 0) ∨ (z0 = a - 1 ∧ z1 = b ∧ z2 = -m)) :
    0 ≤ ⟪view x 0 δ 1, view x z0 z1 z2⟫ := by
  obtain ⟨-, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have mb : 0 < m / b := div_pos m0 b0
  have I0 : (1 - c - k) / J < 0 := div_neg_of_neg_of_pos (by linarith) J0
  have F : (1 - J - c) / k = -δ := by rw [div_eq_iff k0.ne']; linear_combination hδ
  refine cpeqRow W hL (u0 := fun ε => ε) (u1 := fun _ => δ) (u2 := fun _ => 1) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    (by linarith) B hz
  have p1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε + (m * G + 1 - a) / b * δ + G * 1 := small (by fun_prop) (by simp; linarith)
  have p6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * ε + (N + m - a) / b * δ + 1 := small (by fun_prop) (by simp; linarith)
  have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * ε + δ + 1 := small (by fun_prop) (by simp; linarith)
  filter_upwards [p1, p6, p9, self_mem_nhdsWithin] with ε q1 q6 q9 (ε0 : 0 < ε)
  have P1 := view_pos Vs.u1 (vp := ε) (ve := δ) (vg := 1) q1
  refine outline_of W (ne_zero_of_pos P1) _ ![1, 4, 9, 6] ![2, 3, 8, 7] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
  · have q4 : 0 < ε + δ + (1 - J - c) / k * 1 := by rw [F]; linarith
    fin_cases j
    exacts [P1, view_pos Vs.u4 q4, view_pos Vs.v4 q9, view_pos Vs.v1 q6]
  · have v2 : -(m / b) * δ - 1 < 0 := by
      have := mul_nonneg mb.le δ0
      linarith
    have v7 : -ε - δ / b < 0 := by
      have := div_nonneg δ0 b0.le
      linarith
    fin_cases j
    exacts [view_neg Vs.u2 v2, view_neg Vs.u3 (by norm_num), view_neg Vs.v3 (by linarith), view_neg Vs.v2 v7]

set_option maxHeartbeats 1000000 in
-- four views and their rows in one context
/-- The theorem for one solid, without the linear map. -/
theorem solid (W : Ring x U V a b m i d f J c k) {x0 z0 l X Z σ τ μ : ℝ} (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : (1 - i) * R = f - d * s1)
    (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hN : N * (i * b - d) = b * (1 - f) + d * (m - a))
    (lab : (1 - i) * k ≤ (1 - J) * f) (cJ : 1 ≤ J + c) (ck : 1 < c + k) (mb : m ≤ b) (hδ : δ * k = J + c - 1)
    (x00 : 0 ≤ x0) (zr : b * z0 ≤ m) (h0 : R * x0 + s1 < z0) (h9 : 1 + (1 - c - k) / J * x0 ≤ z0)
    (hl : 1 + (1 - c - k) / J * l = m / b) (h0l : R * l + s1 < m / b)
    (t0 : 0 < t) (tu : 0 < t + (m * G + 1 - a) / b) (tv : 0 < N * t + (N + m - a) / b) (tI : 0 < 1 + (1 - c - k) / J * t)
    (gu : 0 < G + (m * G + 1 - a) / b * δ) (vv : 0 < 1 + (N + m - a) / b * δ)
    (hx : X * (1 + δ * z0) = x0) (hz : Z * (1 + δ * z0) = z0) (hσ : σ * (1 + m / b * δ + l) = (1 + t) * l)
    (hτ : τ = (1 + t) * (1 / (1 + δ) - m / b / (1 + m / b * δ + l)))
    (μ0 : 0 ≤ μ) (m1 : μ * (1 + σ) ≤ 1 + X) (m2 : 0 ≤ X - t + μ * (t - σ))
    (w1 : k / J * Z * (a - 1 + b + m * δ) < (k / J * (1 + X) - μ * τ) * m)
    (w2 : (k / J + Z - μ / (1 + δ)) * (a - 1 + b + m * δ) ≤ (k / J * (1 + X) - μ * τ) * (b + m * δ)) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have j0 : 0 < 1 - i := by linarith [W.iJ]
  obtain ⟨R1, Vs, -⟩ := faces W es hR hH hA hG hN
  have s10 : 0 ≤ s1 := by
    have : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (by linarith))
    exact nonneg_of_mul_nonneg_left (es ▸ sub_nonneg.2 lab) this
  have s11 : s1 < 1 := Vs.ss.trans Vs.s01
  have r0 : 0 < m / b := div_pos m0 b0
  have r1 : m / b ≤ 1 := by rw [div_le_one b0]; exact mb
  have δ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left (show 0 ≤ δ * k by linarith) k0
  have B0 : 0 < a - 1 + b - m := by
    have h := under W Vs
    by_contra h'
    have h1 : (a - 1) * R ≤ a - 1 := by
      have := mul_nonpos_of_nonpos_of_nonneg (show a - 1 ≤ 0 by linarith) (show 0 ≤ R - 1 by linarith)
      linear_combination this
    have h2 : b * s1 < b := by
      have := mul_lt_mul_of_pos_left s11 b0
      linarith
    linarith
  have I0 : (1 - c - k) / J < 0 := div_neg_of_neg_of_pos (by linarith) J0
  have l0 : 0 ≤ l := by
    by_contra h
    have := mul_pos_of_neg_of_neg I0 (not_le.1 h)
    linarith
  have z00 : 0 < z0 := by
    have : 0 ≤ R * x0 := mul_nonneg (zero_le_one.trans R1.le) x00
    linarith
  -- the four views
  have q3 : ∀ z0' z1 z2 : ℝ, (z0' = 0 ∧ z1 = -1 ∧ z2 = 1) ∨ (z0' = 1 ∧ z1 = -1 ∧ z2 = 0) ∨ (z0' = a - 1 ∧ z1 = b ∧ z2 = -m) →
      0 ≤ ⟪view x t 1 0, view x z0' z1 z2⟫ := fun _ _ _ h => edgeRow W hL Vs cJ t0 tu tv tI B0.le h
  have h3 : ∀ z0' z1 z2 : ℝ, (z0' = 0 ∧ z1 = -1 ∧ z2 = 1) ∨ (z0' = 1 ∧ z1 = -1 ∧ z2 = 0) ∨ (z0' = a - 1 ∧ z1 = b ∧ z2 = -m) →
      0 ≤ ⟪view x 0 δ 1, view x z0' z1 z2⟫ := fun _ _ _ h => ringRow W hL Vs ck δ0 hδ gu vv B0.le h
  have yg := q3 0 (-1) 1 (.inl ⟨rfl, rfl, rfl⟩)
  have yp := q3 1 (-1) 0 (.inr (.inl ⟨rfl, rfl, rfl⟩))
  have hp := h3 1 (-1) 0 (.inr (.inl ⟨rfl, rfl, rfl⟩))
  have hC := h3 (a - 1) b (-m) (.inr (.inr ⟨rfl, rfl, rfl⟩))
  have l9 : 1 + (1 - c - k) / J * l ≤ m / b := hl.le
  have wl := apexRow W hL Vs l0 r0 (mul_div_cancel₀ m b0.ne').le cJ ck h0l l9 (z0 := 1) (z1 := 0) (z2 := 0)
    (fun j => by
      have J1' : 0 ≤ 1 - J := by linarith
      fin_cases j <;> simp [form] <;> linarith)
  have wz := apexRow W hL Vs x00 z00 zr cJ ck h0 h9 (z0 := -J) (z1 := 1 - c) (z2 := -k)
    (fun j => by fin_cases j <;> simp [form] <;> nlinarith [k0, c0])
  have sq : 0 ≤ ⟪view x 1 (-1) 0, view x 1 (-1) 0⟫ := real_inner_self_nonneg
  have h0' : view x 0 δ 1 ≠ 0 := by
    intro h
    have e : x 6 - x 3 = -(δ • (x 4 - x 3)) := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← h]; unfold view; module
    exact Δ (by rw [e]; simp [det3]; ring)
  have H0 : 0 < ⟪view x 0 δ 1, view x 0 δ 1⟫ := real_inner_self_pos.2 h0'
  rw [inner_views] at yg yp hp hC wl wz sq H0
  generalize ⟪x 5 - x 3, x 5 - x 3⟫ = P at yg yp hp hC wl wz sq H0
  generalize ⟪x 4 - x 3, x 5 - x 3⟫ = M at yg yp hp hC wl wz sq H0
  generalize ⟪x 4 - x 3, x 4 - x 3⟫ = Y at yg yp hp hC wl wz sq H0
  generalize ⟪x 5 - x 3, x 6 - x 3⟫ = X0 at yg yp hp hC wl wz sq H0
  generalize ⟪x 4 - x 3, x 6 - x 3⟫ = S0 at yg yp hp hC wl wz sq H0
  generalize ⟪x 6 - x 3, x 6 - x 3⟫ = Z0 at yg yp hp hC wl wz sq H0
  -- the letters `p·h`, `e·h`, `h·h`
  obtain ⟨Ph, ePh⟩ : ∃ q, X0 = q - δ * M := ⟨X0 + δ * M, by ring⟩
  obtain ⟨S, eS⟩ : ∃ q, S0 = q - δ * Y := ⟨S0 + δ * Y, by ring⟩
  obtain ⟨n, en⟩ : ∃ q, Z0 = q - 2 * δ * S + δ ^ 2 * Y := ⟨Z0 + 2 * δ * S - δ ^ 2 * Y, by ring⟩
  subst en
  subst eS
  subst ePh
  have n0 : 0 < n := by linear_combination H0
  have L : 0 ≤ Ph - S := by linear_combination hp
  have C : 0 ≤ (a - 1) * Ph + b * S - m * (n - δ * S) := by linear_combination hC
  have PD : 0 ≤ M + l * P - m / b * (Ph - δ * M) := by linear_combination wl
  have QE : 0 ≤ S + t * Ph - (1 + δ) * (Y + t * M) := by linear_combination yg
  have PE : 0 ≤ (M - Y) + t * (P - M) := by linear_combination yp
  have SQ : 0 ≤ (P - M) - (M - Y) := by linear_combination sq
  have ec : c = 1 - J + δ * k := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = k / J := ⟨_, rfl⟩
  have q0 : 0 < q := hq ▸ div_pos k0 J0
  have ek : k = q * J := by rw [hq]; field_simp
  rw [← hq] at w1 w2
  have D : 0 < 1 + δ * z0 := by
    have := mul_nonneg δ0 z00.le
    linarith
  have EA : (M - Y) + X * (P - M) - Z * (Ph - S) + q * (S + X * Ph - Z * n) ≤ 0 := by
    obtain ⟨D', hD'⟩ : ∃ q, q = 1 + δ * z0 := ⟨_, rfl⟩
    rw [← hD'] at D hx hz
    refine nonpos_of_mul_nonpos_right (a := J * D') ?_ (mul_pos J0 D)
    rw [← hx, ← hz] at wz
    rw [ec, ek] at wz
    have u1 : (1 : ℝ) = D' - δ * (Z * D') := by linear_combination -hD' + δ * hz
    linear_combination wz + (-J * M + (J - δ * (q * J)) * Y - q * J * (S - δ * Y)) * u1
  obtain ⟨r, hr⟩ : ∃ r, r = m / b := ⟨_, rfl⟩
  rw [← hr] at PD hσ hτ r0
  have K0 : 0 < 1 + r * δ + l := by
    have := mul_nonneg r0.le δ0
    linarith
  have δ1 : 0 < 1 + δ := by linarith
  have low : (Ph - S) / (1 + δ) - τ * Ph ≤ (M - Y) + σ * (P - M) := by
    have h1 : 0 ≤ M + (l * (P - M) - r * Ph) / (1 + r * δ + l) := by
      have e : M + (l * (P - M) - r * Ph) / (1 + r * δ + l) = (M + l * P - r * (Ph - δ * M)) / (1 + r * δ + l) := by
        field_simp; ring
      rw [e]; exact div_nonneg PD K0.le
    have h2 : 0 ≤ (S + t * Ph - (1 + δ) * (Y + t * M)) / (1 + δ) := div_nonneg QE δ1.le
    have es' : σ = (1 + t) * l / (1 + r * δ + l) := by rw [eq_div_iff K0.ne']; exact hσ
    have e : (M - Y) + σ * (P - M) - ((Ph - S) / (1 + δ) - τ * Ph)
        = (1 + t) * (M + (l * (P - M) - r * Ph) / (1 + r * δ + l)) + (S + t * Ph - (1 + δ) * (Y + t * M)) / (1 + δ) := by
      rw [es', hτ]; field_simp; ring
    have := mul_nonneg (show 0 ≤ 1 + t by linarith) h1
    linarith
  have mult : μ * ((M - Y) + σ * (P - M)) ≤ (M - Y) + X * (P - M) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 1 + t by linarith)
    have h1 := mul_nonneg (sub_nonneg.2 m1) PE
    have h2 := mul_nonneg m2 SQ
    linear_combination h1 + h2
  have h1 := mul_le_mul_of_nonneg_left low μ0
  have key : (q * (1 + X) - μ * τ) * Ph - (q + Z - μ / (1 + δ)) * (Ph - S) - q * Z * n ≤ 0 := by
    have e : μ * ((Ph - S) / (1 + δ) - τ * Ph) = μ / (1 + δ) * (Ph - S) - μ * τ * Ph := by ring
    linear_combination EA + mult + h1 + e
  have B1 : 0 < a - 1 + b + m * δ := by
    have := mul_nonneg m0.le δ0
    linarith
  have Z00 : 0 ≤ Z := by
    refine nonneg_of_mul_nonneg_left (b := 1 + δ * z0) ?_ D
    linarith
  have W0 : 0 < q * (1 + X) - μ * τ := by
    refine pos_of_mul_pos_left (lt_of_le_of_lt ?_ w1) m0.le
    exact mul_nonneg (mul_nonneg q0.le Z00) B1.le
  have h13 : m * n + (b + m * δ) * (Ph - S) ≤ (a - 1 + b + m * δ) * Ph := by linear_combination C
  have h2 := mul_le_mul_of_nonneg_left h13 W0.le
  have h3 := mul_le_mul_of_nonneg_left key B1.le
  have h4 := mul_le_mul_of_nonneg_right w2 L
  have h5 := mul_lt_mul_of_pos_right w1 n0
  linarith

/-- The hypotheses hold together: the example of the theorem. -/
example : ∃ H s0 s1 R G N δ l x z σ τ : ℝ, (23/64 : ℝ) * H + 343/512 * s0 + 311/512 = 1 ∧ 115/512 * H - 13/128 * s0 + 405/512 = 1 ∧
    s1 * (343/512 * (1 - 115/512) + 13/128 * (1 - 23/64)) = (1 - 23/64) * (405/512) - (1 - 115/512) * (311/512) ∧
    (1 - 115/512) * R = 405/512 - 13/128 * s1 ∧
    G * (267/256 * (405/512) - 13/128 * (231/256)) = 267/256 * (1 - 115/512) - 13/128 * (61/32 - 1) ∧
    N * (115/512 * (267/256) - 13/128) = 267/256 * (1 - 405/512) + 13/128 * (231/256 - 61/32) ∧
    (1 - 115/512 : ℝ) * (311/512) ≤ (1 - 23/64) * (405/512) ∧ δ * (311/512) = 23/64 + 343/512 - 1 ∧
    (267/256 : ℝ) * (301/500) ≤ 231/256 ∧ R * (13/25) + s1 < 301/500 ∧ (1 : ℝ) + (1 - 343/512 - 311/512) / (23/64) * (13/25) ≤ 301/500 ∧
    1 + (1 - 343/512 - 311/512) / (23/64) * l = (231/256) / (267/256) ∧ R * l + s1 < (231/256) / (267/256) ∧
    0 < 4/25 + (231/256 * G + 1 - 61/32) / (267/256) ∧ 0 < N * (4/25) + (N + 231/256 - 61/32) / (267/256) ∧ (0 : ℝ) < 1 + (1 - 343/512 - 311/512) / (23/64) * (4/25) ∧
    0 < G + (231/256 * G + 1 - 61/32) / (267/256) * δ ∧ 0 < 1 + (N + 231/256 - 61/32) / (267/256) * δ ∧
    x * (1 + δ * (301/500)) = 13/25 ∧ z * (1 + δ * (301/500)) = 301/500 ∧ σ * (1 + (231/256) / (267/256) * δ + l) = (1 + 4/25) * l ∧
    τ = (1 + 4/25) * (1 / (1 + δ) - (231/256) / (267/256) / (1 + (231/256) / (267/256) * δ + l)) ∧
    (6/5) * (1 + σ) ≤ 1 + x ∧ 0 ≤ x - 4/25 + 6/5 * (4/25 - σ) ∧
    (311/512) / (23/64) * z * (61/32 - 1 + 267/256 + 231/256 * δ) < ((311/512) / (23/64) * (1 + x) - 6/5 * τ) * (231/256) ∧
    ((311/512) / (23/64) + z - (6/5) / (1 + δ)) * (61/32 - 1 + 267/256 + 231/256 * δ) ≤ ((311/512) / (23/64) * (1 + x) - 6/5 * τ) * (267/256 + 231/256 * δ) := by
  refine ⟨47153/49013, 149/2131, 9373/153227, 155087/153227, 93935/96123, 15205/17393, 15/311, 1104/6319, 16172/32003, 93611/160015, 4978488/29881975,
    8414727/29881975, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num

end TwoLimitViews

open StoppedWall (Ring) in
theorem bipyramidTwoLimitViewsAndSquareLocally : BipyramidTwoLimitViewsAndSquareLocally := by
  intro y U V a b m i d f J c k H s0 s1 R G N δ x0 z0 t l x z σ τ μ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es eR eG eN lab cJ ck mb hδ x00 zr h0 h9
    hl h0l t0 tu tv tI gu vv hx hz hσ hτ μ0 m1 m2 w1 w2 A
  have W : Ring y U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact TwoLimitViews.solid (W.map A) e1 e2 es eR eG eN lab cJ ck mb hδ x00 zr h0 h9 hl h0l t0 tu tv tI gu vv hx hz hσ hτ μ0 m1 m2 w1 w2

end MinimalityExtra
