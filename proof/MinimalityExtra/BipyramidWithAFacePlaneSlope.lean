module

public import MinimalityExtra
public import MinimalityExtra.BipyramidWithAPentagonView

/-!
# A bipyramid over a pentagon: two slopes along the face plane `C D P`

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`.

- `slope`: `p·g` is small, from two views in the plane of the face `C D P`.
- `cancel`, `cancel₂`: the scalar rows contradict each other (with and without the rows of the view `e`).
- `rows_left`, `row_corner`: the views with the outline `0 5 3 6`.
- `rows_plane`, `plane_three`: the views in the plane of the face `C D P`, with the outline `2 3 4 6`.
- The rows of the view `e` are those of `MinimalityExtra.PentagonView.rows_bpeq`.

Proof of `BipyramidWithAFacePlaneSlopeIsLocallyRupert` and `BipyramidWithTwoSlopesAlongAFacePlaneIsLocallyRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace FacePlaneSlope

open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view small view_pos view_neg ne_zero_of_pos)
open SweepThroughAFace (ValuesAnyG)
open BipyramidOutlineRows (form row_lim back faces)
open PentagonView (rows_bpeq)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N : ℝ}

/-- **The slope along the plane.** `T = p·g` is small compared with `P' = |p|² / b`. -/
theorem slope {b m r s l L E W Y T Z P P' : ℝ} (b0 : 0 < b) (r0 : 0 < r) (rb : r * b = m) (r1 : r ≤ 1) (s1' : s < 1) (lL : l < L) (hP : P = b * P')
    (h1 : 0 ≤ s * T - W) (h2 : 0 ≤ r * T - W) (h5 : 0 ≤ E + l * W - r * Y) (h6 : 0 ≤ W + l * P - r * T - b * (E + l * W - r * Y) + m * (Y + l * T - r * Z))
    (h7 : 0 ≤ E + L * W - r * Y - (Y + L * T - r * Z)) : T ≤ l / (r * (L - l) * (1 - s)) * P' := by
  have m0 : 0 < m := rb ▸ mul_pos r0 b0
  have lL' : 0 < L - l := sub_pos.2 lL
  have s2 : 0 < 1 - s := sub_pos.2 s1'
  have mb : m ≤ b := by
    rw [← rb]; exact mul_le_of_le_one_left b0.le r1
  have hE : 0 ≤ (b - m) * (E + l * W - r * Y) := mul_nonneg (sub_nonneg.2 mb) h5
  have D : m * ((E + l * W - r * Y) - (Y + l * T - r * Z)) ≤ l * P := by linarith
  have S : (L - l) * ((1 - s) * T) ≤ (E + l * W - r * Y) - (Y + l * T - r * Z) := by
    have := mul_le_mul_of_nonneg_left (show (1 - s) * T ≤ T - W by linarith) lL'.le
    linarith
  have TM : T * (r * (L - l) * (1 - s)) ≤ l * P' := by
    have h := (mul_le_mul_of_nonneg_left S m0.le).trans D
    refine le_of_mul_le_mul_left ?_ b0
    rw [← rb, hP] at h
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (mul_pos r0 lL') s2)]; exact TM

/-- **The cancellation with two outlines.** The letters are those of `cancel`, and `t = 1 - k - c r`. -/
theorem cancel₂ {b m J c k r s l L t E W Y T Z P : ℝ} (b0 : 0 < b) (r0 : 0 < r) (rb : r * b = m) (c0 : 0 ≤ c) (sr : s ≤ r) (s1' : s < 1)
    (r1 : r ≤ 1) (lL : l < L) (ht : k + c * r + t = 1) (t0 : 0 ≤ t) (tJ : t ≤ J) (cU : (1 - c / b) * t ^ 2 ≤ (t + c * (r - s)) * (J - c * l))
    (rho : t ≤ 1)
    (main : t * ((r - s) * (J - t) + ((1 - t) * t + c * (r - s)) / b) * (l / (r * (L - l) * (1 - s))) < (t + c * (r - s)) * (J - c * l) - t ^ 2 * J)
    (P0 : 0 < P)
    (h1 : 0 ≤ s * T - W) (h2 : 0 ≤ r * T - W)
    (h3 : 0 ≤ (J - 1) * W - (J - 1) * s * T + c * E - c * s * Y + k * Y - k * s * Z)
    (h4 : 0 ≤ J * W - J * P / b - J * s * T + c * E - c * W / b - c * s * Y - (1 - k) * Y + (1 - k) * T / b + (1 - k) * s * Z)
    (h4' : 0 ≤ J * W - J * P / b - J * r * T + c * E - c * W / b - c * r * Y - (1 - k) * Y + (1 - k) * T / b + (1 - k) * r * Z)
    (h5 : 0 ≤ E + l * W - r * Y) (h6 : 0 ≤ W + l * P - r * T - b * (E + l * W - r * Y) + m * (Y + l * T - r * Z))
    (h7 : 0 ≤ E + L * W - r * Y - (Y + L * T - r * Z)) : False := by
  obtain ⟨P', hP⟩ : ∃ P', P = b * P' := ⟨P / b, (mul_div_cancel₀ _ b0.ne').symm⟩
  have P'0 : 0 < P' := pos_of_mul_pos_right (hP ▸ P0) b0.le
  have TM := slope b0 r0 rb r1 s1' lL hP h1 h2 h5 h6 h7
  have ek : k = 1 - c * r - t := by linarith
  have rs : 0 ≤ r - s := sub_nonneg.2 sr
  obtain ⟨u, hu⟩ : ∃ u, u = r * T - W := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = r * Z - Y := ⟨_, rfl⟩
  obtain ⟨e0, he⟩ : ∃ e0, e0 = E - r * Y := ⟨_, rfl⟩
  have u0 : 0 ≤ u := hu ▸ h2
  -- the row of `C`
  have h11 : e0 + r * v ≤ l * P' + (l - 1 / b) * u := by
    have e : W + l * P - r * T - b * (E + l * W - r * Y) + m * (Y + l * T - r * Z) = b * (l * P' + (l - 1 / b) * u - (e0 + r * v)) := by
      rw [hu, hv, he, hP, ← rb]; field_simp; ring
    rw [e] at h6
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h6 b0)
  have h11' := mul_le_mul_of_nonneg_left h11 c0
  have A : (J - c * l) * (P' + u) ≤ t * (v + T / b) := by
    have e : J * W - J * P / b - J * r * T + c * E - c * W / b - c * r * Y - (1 - k) * Y + (1 - k) * T / b + (1 - k) * r * Z =
        t * (v + T / b) - (J - c * l) * (P' + u) - c * (l * P' + (l - 1 / b) * u - (e0 + r * v)) := by
      rw [hu, hv, he, hP, ek]; field_simp; ring
    rw [e] at h4'
    linarith
  have B : c * (r - s) * v ≤ (c * l - (1 - t) * J) * P' + (t - (J - c * l) - c * t / b) * u + ((r - s) * (J - t) + (1 - t) * t / b) * T := by
    have h := add_nonneg (mul_nonneg (sub_nonneg.2 rho) h4) (mul_nonneg t0 h3)
    have e : (1 - t) * (J * W - J * P / b - J * s * T + c * E - c * W / b - c * s * Y - (1 - k) * Y + (1 - k) * T / b + (1 - k) * s * Z) +
          t * ((J - 1) * W - (J - 1) * s * T + c * E - c * s * Y + k * Y - k * s * Z) =
        (c * l - (1 - t) * J) * P' + (t - (J - c * l) - c * t / b) * u + ((r - s) * (J - t) + (1 - t) * t / b) * T - c * (r - s) * v
          - c * (l * P' + (l - 1 / b) * u - (e0 + r * v)) := by
      rw [hu, hv, he, hP, ek]; field_simp; ring
    rw [e] at h
    linarith
  have sum := add_le_add (mul_le_mul_of_nonneg_left A (mul_nonneg c0 rs)) (mul_le_mul_of_nonneg_left B t0)
  have Uc : 0 ≤ ((t + c * (r - s)) * (J - c * l) - (1 - c / b) * t ^ 2) * u := mul_nonneg (sub_nonneg.2 cU) u0
  obtain ⟨B1, hB⟩ : ∃ B1, B1 = t * ((r - s) * (J - t) + ((1 - t) * t + c * (r - s)) / b) := ⟨_, rfl⟩
  have key : ((t + c * (r - s)) * (J - c * l) - t ^ 2 * J) * P' ≤ B1 * T := by
    have e : B1 * T - ((t + c * (r - s)) * (J - c * l) - t ^ 2 * J) * P' =
        (c * (r - s) * (t * (v + T / b)) + t * ((c * l - (1 - t) * J) * P' + (t - (J - c * l) - c * t / b) * u + ((r - s) * (J - t) + (1 - t) * t / b) * T))
          - (c * (r - s) * ((J - c * l) * (P' + u)) + t * (c * (r - s) * v))
          + ((t + c * (r - s)) * (J - c * l) - (1 - c / b) * t ^ 2) * u := by
      rw [hB]; field_simp; ring
    linarith
  have B0 : 0 ≤ B1 := by
    rw [hB]
    refine mul_nonneg t0 (add_nonneg (mul_nonneg rs (sub_nonneg.2 tJ)) (div_nonneg ?_ b0.le))
    exact add_nonneg (mul_nonneg (sub_nonneg.2 rho) t0) (mul_nonneg c0 rs)
  have h12 := mul_le_mul_of_nonneg_left TM B0
  rw [← hB] at main
  have h13 := mul_lt_mul_of_pos_right main P'0
  linarith

/-- **The cancellation.** `E = |e|²`, `W = e·p`, `Y = e·g`, `T = p·g`, `Z = |g|²`, `P = |p|²`. -/
theorem cancel {b m J c k r s l L E W Y T Z P : ℝ} (b0 : 0 < b) (r0 : 0 < r) (rb : r * b = m) (c0 : 0 ≤ c) (s00 : 0 ≤ s) (sr : s ≤ r) (s1' : s < 1)
    (r1 : r ≤ 1) (ck : 1 ≤ c + k) (kr : k + c * r ≤ 1) (l0 : 0 ≤ l) (lL : l < L) (cJ : c ≤ b * (J + (c + k - 1) + s * (1 - k - c * r) / r))
    (main : (s * (c - c * s - (1 - k) * (1 - s / r) - c / b) + (1 - k) / b + (1 - k) * s * l / r) * (l / (r * (L - l) * (1 - s))) + (1 - k) * s * l / r ^ 2 < J)
    (E0 : 0 < E) (P0 : 0 < P)
    (h1 : 0 ≤ s * T - W) (h2 : 0 ≤ r * T - W)
    (h4 : 0 ≤ J * W - J * P / b - J * s * T + c * E - c * W / b - c * s * Y - (1 - k) * Y + (1 - k) * T / b + (1 - k) * s * Z)
    (h5 : 0 ≤ E + l * W - r * Y) (h6 : 0 ≤ W + l * P - r * T - b * (E + l * W - r * Y) + m * (Y + l * T - r * Z))
    (h7 : 0 ≤ E + L * W - r * Y - (Y + L * T - r * Z)) (h8 : E ≤ W) (h9 : E ≤ Y) : False := by
  have m0 : 0 < m := rb ▸ mul_pos r0 b0
  have k1 : 0 ≤ 1 - k := by linarith [mul_nonneg c0 r0.le]
  have T0 : 0 < T := by
    have h : 0 < s * T := by linarith
    exact pos_of_mul_pos_right h s00
  obtain ⟨P', hP⟩ : ∃ P', P = b * P' := ⟨P / b, (mul_div_cancel₀ _ b0.ne').symm⟩
  have P'0 : 0 < P' := pos_of_mul_pos_right (hP ▸ P0) b0.le
  -- `V ≤ l T + l P' / r`
  have VT : r * (r * Z - Y) ≤ r * (l * T) + l * P' := by
    have h : m * -(Y + l * T - r * Z) ≤ l * P := by
      have := mul_nonneg b0.le h5
      linarith
    refine le_of_mul_le_mul_left ?_ b0
    rw [← rb, hP] at h
    linarith
  have K0 : 0 ≤ c * s + (1 - k) * (1 - s / r) := by
    have : s / r ≤ 1 := (div_le_one r0).2 sr
    exact add_nonneg (mul_nonneg c0 s00) (mul_nonneg k1 (by linarith))
  obtain ⟨cK, hcK⟩ : ∃ cK, cK = c - c * s - (1 - k) * (1 - s / r) := ⟨_, rfl⟩
  have cK' : cK = (c + k - 1) + s * (1 - k - c * r) / r := by rw [hcK]; field_simp; ring
  have cK0 : 0 ≤ cK := by
    rw [cK']
    exact add_nonneg (by linarith) (div_nonneg (mul_nonneg s00 (by linarith)) r0.le)
  have coef : 0 ≤ J - c / b + cK := by
    have : c / b ≤ J + cK := by
      rw [div_le_iff₀' b0, cK', ← add_assoc]; exact cJ
    linarith
  -- the row of the corner
  have EY : c * E - (c * s + (1 - k) * (1 - s / r)) * Y ≤ cK * W := by
    have h1 := mul_le_mul_of_nonneg_left h9 K0
    have h2 := mul_le_mul_of_nonneg_left h8 cK0
    have e : c * E = cK * E + (c * s + (1 - k) * (1 - s / r)) * E := by rw [hcK]; ring
    linarith
  have corner : J * P' ≤ (J - c / b + cK) * W + ((1 - k) / b - J * s) * T + (1 - k) * s / r * (r * Z - Y) := by
    have e : J * W - J * P / b - J * s * T + c * E - c * W / b - c * s * Y - (1 - k) * Y + (1 - k) * T / b + (1 - k) * s * Z =
        ((J - c / b) * W + ((1 - k) / b - J * s) * T + (1 - k) * s / r * (r * Z - Y)) + (c * E - (c * s + (1 - k) * (1 - s / r)) * Y) - J * P' := by
      rw [hP]; field_simp; ring
    rw [e] at h4
    linarith
  have h10 := mul_le_mul_of_nonneg_left (sub_nonneg.1 h1) coef
  have h11 : (1 - k) * s / r * (r * Z - Y) ≤ (1 - k) * s / r * (l * T + l * P' / r) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg k1 s00) r0.le)
    refine le_of_mul_le_mul_left ?_ r0
    have e : r * (l * T + l * P' / r) = r * (l * T) + l * P' := by field_simp
    rw [e]; exact VT
  obtain ⟨B, hB⟩ : ∃ B, B = s * (cK - c / b) + (1 - k) / b + (1 - k) * s * l / r := ⟨_, rfl⟩
  have sum : J * P' ≤ B * T + (1 - k) * s * l / r ^ 2 * P' := by
    have e : (J - c / b + cK) * (s * T) + ((1 - k) / b - J * s) * T + (1 - k) * s / r * (l * T + l * P' / r) = B * T + (1 - k) * s * l / r ^ 2 * P' := by
      rw [hB]; field_simp; ring
    linarith
  have B0 : 0 ≤ B := by
    have h : c * s ≤ 1 - k := by
      have := mul_le_mul_of_nonneg_left sr c0
      linarith
    have e : B = s * cK + ((1 - k) - c * s) / b + (1 - k) * s * l / r := by rw [hB]; ring
    rw [e]
    exact add_nonneg (add_nonneg (mul_nonneg s00 cK0) (div_nonneg (sub_nonneg.2 h) b0.le)) (div_nonneg (mul_nonneg (mul_nonneg k1 s00) l0) r0.le)
  have TM' := slope b0 r0 rb r1 s1' lL hP h1 h2 h5 h6 h7
  have h12 := mul_le_mul_of_nonneg_left TM' B0
  rw [← hcK, ← hB] at main
  have h13 := mul_lt_mul_of_pos_right main P'0
  linarith

/-- The views `e - z g` with `s0 < z ≤ m / b`, with the outline `0 5 3 6`. -/
theorem rows_left (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (F1 : (1 - J - c) / k < 1) (s10 : 0 ≤ s1)
    {z : ℝ} (sz : s0 < z) (zr : z ≤ m / b) (z1 : z < 1) {z0 z1' z2 : ℝ}
    (hz : ∀ j, 0 ≤ form ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] j z0 z1' z2) : 0 ≤ ⟪view x 0 1 (-z), view x z0 z1' z2⟫ := by
  obtain ⟨-, b0, -, -, -, -, -, -⟩ := W.pos
  have c0 := W.c0
  have s00 : 0 < s0 := s10.trans_lt Vs.ss
  have z00 : 0 < z := s00.trans sz
  have ss := Vs.ss
  have Fz : (1 - J - c) / k * z < 1 := by
    have := mul_lt_mul_of_pos_right F1 z00
    linarith
  have key := row_lim (r := ![0, 5, 3, 6]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun ε => -ε) (u1 := fun _ => 1) (u2 := fun ε => -z + ε) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form]) (z0 := z0) (z1 := z1') (z2 := z2) hz
  · simpa using key
  · fin_cases j <;> simp [view, W.hA]
  · have p0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(R * -ε + s1 * 1 + (-z + ε)) := small (by fun_prop) (by simp; linarith)
    have p3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-z + ε) := small (by fun_prop) (by simpa using z00)
    have p4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -ε + 1 + (1 - J - c) / k * (-z + ε) := small (by fun_prop) (by simp; linarith)
    have p5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(H * -ε + s0 * 1 + (-z + ε)) := small (by fun_prop) (by simp; linarith)
    have p7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-(-ε) - 1 / b) := small (by fun_prop) (by simpa using b0)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * -ε + 1 + (-z + ε) := small (by fun_prop) (by simp; linarith)
    filter_upwards [p0, p3, p4, p5, p7, p9, self_mem_nhdsWithin] with ε q0 q3 q4 q5 q7 q9 (ε0 : 0 < ε)
    have v2 : -(m / b) * 1 - (-z + ε) < 0 := by linarith
    have P3 := view_pos Vs.u3 (vp := -ε) (ve := 1) (vg := -z + ε) q3
    refine outline_of W (ne_zero_of_pos P3) _ ![4, 3, 8, 9] ![0, 2, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u4 q4, P3, view_pos Vs.v3 (by linarith), view_pos Vs.v4 q9]
    · fin_cases j
      exacts [view_neg Vs.u0 (by linarith), view_neg Vs.u2 v2, view_neg Vs.v2 (by rw [show -(-ε) - 1 / b = -(-(-(-ε) - 1 / b)) by ring]; linarith),
        view_neg Vs.v0 (by linarith)]

/-- The view `e - p / b - s g`, with the outline `0 5 3 6`: the direction from `6` to `0` rises. -/
theorem row_corner (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (s10 : 0 ≤ s1) (R1 : 1 < R) (H0 : 0 < H) (ck : 1 ≤ c + k) {s : ℝ} (ss' : s0 < s) (sr : s ≤ m / b) (s1' : s < 1) (Fs : b * s * (1 - J - c) < k * (b - 1)) :
    0 ≤ ⟪view x (-1 / b) 1 (-s), view x J c (k - 1)⟫ := by
  obtain ⟨-, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have J1 := W.J1
  have s00 : 0 < s0 := s10.trans_lt Vs.ss
  have s0' : 0 < s := s00.trans ss'
  have ss := Vs.ss
  have ib : 0 < 1 / b := div_pos one_pos b0
  have F4 : 0 < -1 / b + 1 + (1 - J - c) / k * -s := by
    have e : -1 / b + 1 + (1 - J - c) / k * -s = (k * (b - 1) - b * s * (1 - J - c)) / (b * k) := by field_simp; ring
    rw [e]; exact div_pos (sub_pos.2 Fs) (mul_pos b0 k0)
  have I0 : (1 - c - k) / J ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) J0.le
  have V4 : 0 < (1 - c - k) / J * (-1 / b) + 1 + -s := by
    have := mul_nonneg_of_nonpos_of_nonpos I0 (show -1 / b ≤ 0 by rw [neg_div]; linarith)
    linarith
  have key := row_lim (r := ![0, 5, 3, 6]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun ε => -1 / b + ε) (u1 := fun _ => 1) (u2 := fun ε => -s + ε) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form]) (z0 := J) (z1 := c) (z2 := k - 1) (fun j => ?_)
  · simpa using key
  · fin_cases j <;> simp [view, W.hA]
  · have m1 : -1 / b = -(1 / b) := by ring
    have hR : 0 < R / b := div_pos (one_pos.trans R1) b0
    have hH : 0 < H / b := div_pos H0 b0
    have p0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(R * (-1 / b + ε) + s1 * 1 + (-s + ε)) := small (by fun_prop) (by
      have e : R * (-1 / b) = -(R / b) := by ring
      simp only [add_zero, e]; linarith)
    have p3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-s + ε) := small (by fun_prop) (by simpa using s0')
    have p4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (-1 / b + ε) + 1 + (1 - J - c) / k * (-s + ε) := small (by fun_prop) (by simpa only [add_zero] using F4)
    have p5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(H * (-1 / b + ε) + s0 * 1 + (-s + ε)) := small (by fun_prop) (by
      have e : H * (-1 / b) = -(H / b) := by ring
      simp only [add_zero, e]; linarith)
    have p8 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-1 / b + ε) := small (by fun_prop) (by simp only [add_zero, m1]; linarith)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * (-1 / b + ε) + 1 + (-s + ε) := small (by fun_prop) (by simpa only [add_zero] using V4)
    filter_upwards [p0, p3, p4, p5, p8, p9, self_mem_nhdsWithin] with ε q0 q3 q4 q5 q8 q9 (ε0 : 0 < ε)
    have v2 : -(m / b) * 1 - (-s + ε) < 0 := by linarith
    have v3 : 0 < -(-s + ε) := q3
    have v7 : -(-1 / b + ε) - 1 / b < 0 := by rw [m1]; linarith
    have P3 := view_pos Vs.u3 (vp := -1 / b + ε) (ve := 1) (vg := -s + ε) v3
    refine outline_of W (ne_zero_of_pos P3) _ ![4, 3, 8, 9] ![0, 2, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u4 q4, P3, view_pos Vs.v3 q8, view_pos Vs.v4 q9]
    · fin_cases j
      exacts [view_neg Vs.u0 (by linarith), view_neg Vs.u2 v2, view_neg Vs.v2 v7, view_neg Vs.v0 (by linarith)]
  · fin_cases j <;> simp [form] <;> linarith

/-- The views `e + t p - (m / b) g` in the plane of the face `235`, with the outline `2 3 4 6`. -/
theorem rows_plane (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    {r t : ℝ} (rb : r * b = m) (t0 : 0 < t) (tN : a < N * (b * t + 1)) (tI : r < 1 + (1 - c - k) / J * t)
    {z0 z1 z2 : ℝ} (hz : ∀ j, 0 ≤ form ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] j z0 z1 z2) :
    0 ≤ ⟪view x t 1 (-r), view x z0 z1 z2⟫ := by
  obtain ⟨a0, b0, m0, -, -, -, -, -⟩ := W.pos
  have r0 : 0 < r := pos_of_mul_pos_left (rb ▸ m0) b0.le
  have er : m / b = r := by rw [← rb, mul_div_cancel_right₀ _ b0.ne']
  have V1 : 0 < N * t + (N + m - a) / b * 1 + -r := by
    have e : N * t + (N + m - a) / b * 1 + -r = (N * (b * t + 1) - a) / b := by rw [← rb]; field_simp; ring
    rw [e]; exact div_pos (sub_pos.2 tN) b0
  have key := row_lim (r := ![2, 3, 4, 6]) (by decide) hL ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun _ => t) (u1 := fun _ => 1) (u2 := fun ε => -r - ε) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form]; positivity) (z0 := z0) (z1 := z1) (z2 := z2) hz
  · simpa using key
  · fin_cases j
    · simpa using back W
    all_goals simp [view]
  · have p3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-r - ε) := small (by fun_prop) (by simpa using r0)
    have p6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * t + (N + m - a) / b * 1 + (-r - ε) := small (by fun_prop) (by simpa only [sub_zero] using V1)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * t + 1 + (-r - ε) := small (by fun_prop) (by simp; linarith)
    filter_upwards [p3, p6, p9, self_mem_nhdsWithin] with ε q3 q6 q9 (ε0 : 0 < ε)
    have v2 : 0 < -(m / b) * 1 - (-r - ε) := by rw [er]; linarith
    have v7 : -t - 1 / b < 0 := by
      have := div_pos one_pos b0
      linarith
    have v8 : -t < 0 := by linarith
    have P2 := view_pos Vs.u2 (vp := t) (ve := 1) (vg := -r - ε) v2
    refine outline_of W (ne_zero_of_pos P2) _ ![2, 3, 9, 6] ![7, 8, 8, 7] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [P2, view_pos Vs.u3 q3, view_pos Vs.v4 q9, view_pos Vs.v1 q6]
    · fin_cases j
      exacts [view_neg Vs.v2 v7, view_neg Vs.v3 v8, view_neg Vs.v3 v8, view_neg Vs.v2 v7]

/-- The three rows of the views in the plane of the face `235`. -/
theorem plane_three (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    {r l L : ℝ} (rb : r * b = m) (r1 : r < 1) (l0 : 0 < l) (lN : a < N * (b * l + 1)) (lL : l < L) (LI : r < 1 + (1 - c - k) / J * L)
    (I0 : (1 - c - k) / J ≤ 0) (N0 : 0 < N) :
    0 ≤ ⟪view x l 1 (-r), view x 0 1 0⟫ ∧ 0 ≤ ⟪view x l 1 (-r), view x 1 (-b) m⟫ ∧ 0 ≤ ⟪view x L 1 (-r), view x 0 1 (-1)⟫ := by
  obtain ⟨a0, b0, -, -, -, -, -, -⟩ := W.pos
  have L0' : 0 < L := l0.trans lL
  have pl : ∀ t, 0 < t → a < N * (b * t + 1) → r < 1 + (1 - c - k) / J * t →
      ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]] j z0 z1 z2) → 0 ≤ ⟪view x t 1 (-r), view x z0 z1 z2⟫ :=
    fun t t0 tN tI _ _ _ h => rows_plane W hL Vs rb t0 tN tI h
  have lI : r < 1 + (1 - c - k) / J * l := by
    have := mul_le_mul_of_nonpos_left lL.le I0
    linarith
  have LN : a < N * (b * L + 1) := lN.trans (mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_left lL b0]) N0)
  have ia : 0 < 1 / a := div_pos one_pos a0
  have hbm : 0 ≤ b - m := sub_nonneg.2 (by rw [← rb]; exact mul_le_of_le_one_left b0.le r1.le)
  have h5 := pl l l0 lN lI 0 1 0 (fun j => by
    fin_cases j <;> simp [form, div_eq_mul_inv] <;> first | positivity | linarith [inv_nonneg.2 a0.le, mul_nonneg (inv_nonneg.2 a0.le) hbm])
  have h6 := pl l l0 lN lI (1 / a) (-b / a) (m / a) (fun j => by
    fin_cases j <;> simp [form, div_eq_mul_inv] <;> ring_nf <;> first | positivity | linarith [inv_nonneg.2 a0.le, mul_nonneg (inv_nonneg.2 a0.le) hbm])
  have h7 := pl L L0' LN LI 0 1 (-1) (fun j => by
    fin_cases j <;> simp [form, div_eq_mul_inv] <;> ring_nf <;> first | positivity | linarith [inv_nonneg.2 a0.le, mul_nonneg (inv_nonneg.2 a0.le) hbm])
  replace h6 : 0 ≤ ⟪view x l 1 (-r), view x 1 (-b) m⟫ := by
    have e : view x (1 / a) (-b / a) (m / a) = a⁻¹ • view x 1 (-b) m := by
      unfold view; match_scalars <;> ring
    rw [e, real_inner_smul_right] at h6
    exact nonneg_of_mul_nonneg_right h6 (inv_pos.2 a0)
  exact ⟨h5, h6, h7⟩

/-- The theorem for one solid, without the linear map. -/
theorem solid (W : Ring x U V a b m i d f J c k) {r s l L : ℝ}
    (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) (hH : i * H - d * s0 + f = 1) (hA : J * H + c * s0 + k = 1) (rb : r * b = m)
    (lab : (1 - i) * k ≤ (1 - J) * f) (fd : i + f ≤ 1 + d) (hu : m * (1 - i) < (a - 1) * f) (v0' : N + m < a)
    (ss' : s0 < s) (sr : s < r) (ck : 1 ≤ c + k) (kr : k + c * r ≤ 1) (Fs : b * s * (1 - J - c) < k * (b - 1))
    (l0' : 0 ≤ l) (lN : a < N * (b * l + 1)) (lH : r < H * l + s0) (lL : l < L) (LI : r < 1 + (1 - c - k) / J * L)
    (cJ : c ≤ b * (J + (c + k - 1) + s * (1 - k - c * r) / r))
    (main : (s * (c - c * s - (1 - k) * (1 - s / r) - c / b) + (1 - k) / b + (1 - k) * s * l / r) * (l / (r * (L - l) * (1 - s))) + (1 - k) * s * l / r ^ 2 < J) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have j0 : 0 < 1 - i := by linarith [W.iJ]
  have f0 : 0 < f := by
    have h : 0 < (1 - J) * f := by
      have := mul_pos j0 k0
      linarith
    exact pos_of_mul_pos_right h (sub_pos.2 J1).le
  have a1 : 1 < a := by
    have h : 0 < (a - 1) * f := (mul_pos m0 j0).trans hu
    have := pos_of_mul_pos_left h f0.le
    linarith
  have den : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))
  obtain ⟨s1, es⟩ : ∃ s1, s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := ⟨_, div_mul_cancel₀ _ den.ne'⟩
  obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨(f - d * s1) / (1 - i), by field_simp⟩
  have s10 : 0 ≤ s1 := nonneg_of_mul_nonneg_left (es ▸ sub_nonneg.2 lab) den
  obtain ⟨G, hG⟩ : ∃ G, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  obtain ⟨R1, Vs, F1⟩ := faces W es hR hH hA hG hN
  have u0 : (m * G + 1 - a) / b < 0 := by
    have e : (b * f - d * m) * (m * G + 1 - a) = b * (m * (1 - i) - (a - 1) * f) := by linear_combination m * hG
    have h := neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg b0 (sub_neg.2 hu)) L0.le
    exact div_neg_of_neg_of_pos h b0
  have v0 : (N + m - a) / b < 0 := div_neg_of_neg_of_pos (by linarith) b0
  have er : m / b = r := by rw [← rb, mul_div_cancel_right₀ _ b0.ne']
  have r0 : 0 < r := pos_of_mul_pos_left (rb ▸ m0) b0.le
  have s00 : 0 < s0 := s10.trans_lt Vs.ss
  have s0' : 0 < s := s00.trans ss'
  have I0 : (1 - c - k) / J ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) J0.le
  have r1 : r < 1 := by
    have := mul_nonpos_of_nonpos_of_nonneg I0 (l0'.trans lL.le)
    linarith
  have N0 : 0 < N := by
    have h : 0 ≤ b * l + 1 := by
      have := mul_nonneg b0.le l0'
      linarith
    exact pos_of_mul_pos_left (a0.trans lN) h
  have H0 : 0 < H := by
    have h : 0 < H * l := by linarith
    exact pos_of_mul_pos_left h l0'
  have l0 : 0 < l := pos_of_mul_pos_right (show 0 < H * l by linarith) H0.le
  have L0' : 0 < L := l0.trans lL
  -- the rows
  have left : ∀ z, s0 < z → z ≤ r → ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] j z0 z1 z2) →
      0 ≤ ⟪view x 0 1 (-z), view x z0 z1 z2⟫ := fun z h1 h2 _ _ _ h =>
    rows_left W hL Vs F1 s10 h1 (er ▸ h2) (h2.trans_lt r1) h
  have h1 := left s ss' sr.le (-1) 0 0 (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have h2 := left r (ss'.trans sr) le_rfl (-1) 0 0 (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have h4 := row_corner W hL Vs s10 R1 H0 ck ss' (er.symm ▸ sr.le) (sr.trans r1) Fs
  obtain ⟨h5, h6, h7⟩ := plane_three W hL Vs rb r1 l0 lN lL LI I0 N0
  have side : ∀ z0 z1 z2 : ℝ, 0 ≤ z0 + z1 + z2 → 0 ≤ (1 - f + d) * z0 + i * z1 + i * z2 → 0 ≤ d * z0 + (f - 1 + i) * z1 + d * z2 →
      0 ≤ f * z0 + f * z1 + (1 - i + d) * z2 → ∀ j, 0 ≤ form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j z0 z1 z2 := by
    intro z0 z1 z2 h0 h1 h2 h3 j
    fin_cases j
    · exact le_of_le_of_eq h3 (by simp [form]; ring)
    · exact le_of_le_of_eq h0 (by simp [form]; ring)
    · exact le_of_le_of_eq h1 (by simp [form]; ring)
    · exact le_of_le_of_eq h2 (by simp [form]; ring)
  have h8 := rows_bpeq W hL Vs s10 R1 (y := 0) (z0 := 1) (z1 := -1) (z2 := 0) (g := fun ε => ε) continuous_id rfl (fun ε h => h)
    (by linarith) (by linarith) (by simp) le_rfl (side _ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  have h9 := rows_bpeq W hL Vs s10 R1 (y := 0) (z0 := 0) (z1 := -1) (z2 := 1) (g := fun ε => ε) continuous_id rfl (fun ε h => h)
    (by linarith) (by linarith) (by simp) le_rfl (side _ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  have Δe : x 4 - x 3 ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  have Δp : x 5 - x 3 ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  simp only [view] at h1 h2 h4 h5 h6 h7 h8 h9
  generalize x 5 - x 3 = p at h1 h2 h4 h5 h6 h7 h8 h9 Δp
  generalize x 6 - x 3 = g at h1 h2 h4 h5 h6 h7 h8 h9
  generalize x 4 - x 3 = e at h1 h2 h4 h5 h6 h7 h8 h9 Δe
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p e, real_inner_comm p g,
    real_inner_comm e g] at h1 h2 h4 h5 h6 h7 h8 h9
  refine cancel (b := b) (m := m) (J := J) (c := c) (k := k) (r := r) (s := s) (l := l) (L := L) (E := ⟪e, e⟫) (W := ⟪p, e⟫) (Y := ⟪e, g⟫)
    (T := ⟪p, g⟫) (Z := ⟪g, g⟫) (P := ⟪p, p⟫) b0 r0 rb c0.le s0'.le sr.le (sr.trans r1) r1.le ck kr l0.le lL cJ main
    (real_inner_self_pos.2 Δe) (real_inner_self_pos.2 Δp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination h1
  · linear_combination h2
  · linear_combination h4
  · linear_combination h5
  · linear_combination h6
  · linear_combination h7
  · linear_combination h8
  · linear_combination h9

/-- The theorem with two outlines for one solid, without the linear map. -/
theorem solid₂ (W : Ring x U V a b m i d f J c k) {r s l L t : ℝ}
    (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) (hH : i * H - d * s0 + f = 1) (hA : J * H + c * s0 + k = 1) (rb : r * b = m)
    (lab : (1 - i) * k ≤ (1 - J) * f) (ss' : s0 < s) (sr : s ≤ r) (ck : 1 ≤ c + k) (Fs : b * s * (1 - J - c) < k * (b - 1)) (Fr : b * r * (1 - J - c) < k * (b - 1))
    (l0' : 0 ≤ l) (lN : a < N * (b * l + 1)) (lH : r < H * l + s0) (lL : l < L) (LI : r < 1 + (1 - c - k) / J * L)
    (ht : k + c * r + t = 1) (t0 : 0 ≤ t) (tJ : t ≤ J) (cU : (1 - c / b) * t ^ 2 ≤ (t + c * (r - s)) * (J - c * l))
    (main : t * ((r - s) * (J - t) + ((1 - t) * t + c * (r - s)) / b) * (l / (r * (L - l) * (1 - s))) < (t + c * (r - s)) * (J - c * l) - t ^ 2 * J) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have j0 : 0 < 1 - i := by linarith [W.iJ]
  have f0 : 0 < f := by
    have h : 0 < (1 - J) * f := by
      have := mul_pos j0 k0
      linarith
    exact pos_of_mul_pos_right h (sub_pos.2 J1).le
  have den : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))
  obtain ⟨s1, es⟩ : ∃ s1, s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := ⟨_, div_mul_cancel₀ _ den.ne'⟩
  obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨(f - d * s1) / (1 - i), by field_simp⟩
  have s10 : 0 ≤ s1 := nonneg_of_mul_nonneg_left (es ▸ sub_nonneg.2 lab) den
  obtain ⟨G, hG⟩ : ∃ G, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  obtain ⟨R1, Vs, F1⟩ := faces W es hR hH hA hG hN
  have er : m / b = r := by rw [← rb, mul_div_cancel_right₀ _ b0.ne']
  have r0 : 0 < r := pos_of_mul_pos_left (rb ▸ m0) b0.le
  have s00 : 0 < s0 := s10.trans_lt Vs.ss
  have s0' : 0 < s := s00.trans ss'
  have I0 : (1 - c - k) / J ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) J0.le
  have r1 : r < 1 := by
    have := mul_nonpos_of_nonpos_of_nonneg I0 (l0'.trans lL.le)
    linarith
  have N0 : 0 < N := by
    have h : 0 ≤ b * l + 1 := by
      have := mul_nonneg b0.le l0'
      linarith
    exact pos_of_mul_pos_left (a0.trans lN) h
  have H0 : 0 < H := by
    have h : 0 < H * l := by linarith
    exact pos_of_mul_pos_left h l0'
  have l0 : 0 < l := pos_of_mul_pos_right (show 0 < H * l by linarith) H0.le
  have L0' : 0 < L := l0.trans lL
  -- the rows
  have left : ∀ z, s0 < z → z ≤ r → ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] j z0 z1 z2) →
      0 ≤ ⟪view x 0 1 (-z), view x z0 z1 z2⟫ := fun z h1 h2 _ _ _ h =>
    rows_left W hL Vs F1 s10 h1 (er ▸ h2) (h2.trans_lt r1) h
  have h1 := left s ss' sr (-1) 0 0 (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have h2 := left r (ss'.trans_le sr) le_rfl (-1) 0 0 (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have h3 := left s ss' sr (J - 1) c k (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have h4 := row_corner W hL Vs s10 R1 H0 ck ss' (er.symm ▸ sr) (sr.trans_lt r1) Fs
  have h4' := row_corner W hL Vs s10 R1 H0 ck (ss'.trans_le sr) er.symm.le r1
    Fr
  obtain ⟨h5, h6, h7⟩ := plane_three W hL Vs rb r1 l0 lN lL LI I0 N0
  have Δp : x 5 - x 3 ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  simp only [view] at h1 h2 h3 h4 h4' h5 h6 h7
  generalize x 5 - x 3 = p at h1 h2 h3 h4 h4' h5 h6 h7 Δp
  generalize x 6 - x 3 = g at h1 h2 h3 h4 h4' h5 h6 h7
  generalize x 4 - x 3 = e at h1 h2 h3 h4 h4' h5 h6 h7
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p e, real_inner_comm p g,
    real_inner_comm e g] at h1 h2 h3 h4 h4' h5 h6 h7
  refine cancel₂ (b := b) (m := m) (J := J) (c := c) (k := k) (r := r) (s := s) (l := l) (L := L) (t := t) (E := ⟪e, e⟫) (W := ⟪p, e⟫) (Y := ⟪e, g⟫)
    (T := ⟪p, g⟫) (Z := ⟪g, g⟫) (P := ⟪p, p⟫) b0 r0 rb c0.le sr (sr.trans_lt r1) r1.le lL ht t0 tJ cU
    (by linarith [mul_nonneg c0.le r0.le]) main (real_inner_self_pos.2 Δp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4
  · linear_combination h4'
  · linear_combination h5
  · linear_combination h6
  · linear_combination h7

end FacePlaneSlope

open FacePlaneSlope StoppedWall in
theorem bipyramidWithAFacePlaneSlopeIsLocallyRupert : BipyramidWithAFacePlaneSlopeIsLocallyRupert := by
  intro x U V a b m i d f J c k N H s0 r s l L U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 hN hH hJ rb lab fd hu v0 ss sr ck kr Fs
    l0 lN lH lL LI cJ main A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact solid (W.map A) hN hH hJ rb lab fd hu v0 ss sr ck kr Fs l0 lN lH lL LI cJ main

open FacePlaneSlope StoppedWall in
theorem bipyramidWithTwoSlopesAlongAFacePlaneIsLocallyRupert : BipyramidWithTwoSlopesAlongAFacePlaneIsLocallyRupert := by
  intro x U V a b m i d f J c k N H s0 r s l L t U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 hN hH hJ rb lab ss sr ck Fs Fr
    l0 lN lH lL LI ht t0 tJ cU main A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact solid₂ (W.map A) hN hH hJ rb lab ss sr ck Fs Fr l0 lN lH lL LI ht t0 tJ cU main

/-- **An example** which satisfies all the inequalities: `a = 57`, `b = 60`, `m = 56`, `i = 8 / 17`, `d = 17 / 30`, `f = 13 / 24`, `J = 11 / 12`, `c = 14 / 15`, `k = 2 / 29`, with `s = 1 / 20`, `l = 6 / 5`, `L = 11 / 5`.
Here `x 3 = 0` and `p`, `e`, `g` are the unit vectors. -/
private theorem bipyramidWithAFacePlaneSlopeExample :
    let x : Fin 7 → ℝ³ := ![!₂[11 / 12, 14 / 15, 2 / 29], !₂[8 / 17, -(17 / 30), 13 / 24], !₂[1 / 57, -(20 / 19), 56 / 57], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j)) := by
  intro x
  have face : ∀ (t : Finset (Fin 7)) (n0 n1 n2 v : ℝ),
      (∀ j : Fin 7, (j ∈ t → n0 * x j 0 + n1 * x j 1 + n2 * x j 2 = v) ∧ (j ∉ t → n0 * x j 0 + n1 * x j 1 + n2 * x j 2 < v)) →
      IsOuterNormal x t !₂[n0, n1, n2] := by
    intro t n0 n1 n2 v h
    refine PairOfOutlines.isOuterNormal v fun j => ?_
    have e : ⟪!₂[n0, n1, n2], x j⟫ = n0 * x j 0 + n1 * x j 1 + n2 * x j 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
    rw [e]; exact h j
  have vec : ∀ (p q : ℝ³), p 0 = q 0 → p 1 = q 1 → p 2 = q 2 → p = q := fun p q h0 h1 h2 => by
    ext j; fin_cases j
    exacts [h0, h1, h2]
  refine bipyramidWithAFacePlaneSlopeIsLocallyRupert x
    ![!₂[96662 / 96077, 6125 / 384308, 1], !₂[1, -(350 / 391), 16 / 391], !₂[0, -(14 / 15), -1], !₂[0, 0, -1], !₂[1, 1, -(493 / 40)]]
    ![!₂[169558 / 170143, 12775 / 680572, 1], !₂[13736 / 14111, -(25 / 56444), 1], !₂[-1, -(1 / 60), 0], !₂[-1, 0, 0], !₂[-(4 / 1595), 1, 1]]
    (57) (60) (56) (8 / 17) (17 / 30) (13 / 24) (11 / 12) (14 / 15) (2 / 29) (13736 / 14111) (169558 / 170143) (12775 / 680572) (14 / 15) (1 / 20) (6 / 5) (11 / 5)
    (face _ _ _ _ (96662 / 96077) ?_)
    (face _ _ _ _ (1) ?_)
    (face _ _ _ _ (0) ?_)
    (face _ _ _ _ (0) ?_)
    (face _ _ _ _ (1) ?_)
    (face _ _ _ _ (1) ?_)
    (face _ _ _ _ (1) ?_)
    (face _ _ _ _ (0) ?_)
    (face _ _ _ _ (0) ?_)
    (face _ _ _ _ (1) ?_)
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 
  iterate 10
    · intro j; fin_cases j <;> simp [x] <;> norm_num
  iterate 3
    · refine vec _ _ ?_ ?_ ?_ <;> norm_num [x]

/-- **An example** for the two outlines: `a = 57`, `b = 60`, `m = 56`, `i = 8 / 17`, `d = 17 / 30`, `f = 13 / 24`, `J = 11 / 12`, `c = 14 / 15`, `k = 2 / 29`, with `s = 1 / 20`, `l = 24 / 25`, `L = 12`.
Here `x 3 = 0` and `p`, `e`, `g` are the unit vectors. -/
private theorem bipyramidWithTwoSlopesAlongAFacePlaneExample :
    let x : Fin 7 → ℝ³ := ![!₂[11 / 12, 14 / 15, 2 / 29], !₂[8 / 17, -(17 / 30), 13 / 24], !₂[1 / 57, -(20 / 19), 56 / 57], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j)) := by
  intro x
  have face : ∀ (t : Finset (Fin 7)) (n0 n1 n2 v : ℝ),
      (∀ j : Fin 7, (j ∈ t → n0 * x j 0 + n1 * x j 1 + n2 * x j 2 = v) ∧ (j ∉ t → n0 * x j 0 + n1 * x j 1 + n2 * x j 2 < v)) →
      IsOuterNormal x t !₂[n0, n1, n2] := by
    intro t n0 n1 n2 v h
    refine PairOfOutlines.isOuterNormal v fun j => ?_
    have e : ⟪!₂[n0, n1, n2], x j⟫ = n0 * x j 0 + n1 * x j 1 + n2 * x j 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
    rw [e]; exact h j
  have vec : ∀ (p q : ℝ³), p 0 = q 0 → p 1 = q 1 → p 2 = q 2 → p = q := fun p q h0 h1 h2 => by
    ext j; fin_cases j
    exacts [h0, h1, h2]
  refine bipyramidWithTwoSlopesAlongAFacePlaneIsLocallyRupert x
    ![!₂[96662 / 96077, 6125 / 384308, 1], !₂[1, -(350 / 391), 16 / 391], !₂[0, -(14 / 15), -1], !₂[0, 0, -1], !₂[1, 1, -(493 / 40)]]
    ![!₂[169558 / 170143, 12775 / 680572, 1], !₂[13736 / 14111, -(25 / 56444), 1], !₂[-1, -(1 / 60), 0], !₂[-1, 0, 0], !₂[-(4 / 1595), 1, 1]]
    (57) (60) (56) (8 / 17) (17 / 30) (13 / 24) (11 / 12) (14 / 15) (2 / 29) (13736 / 14111) (169558 / 170143) (12775 / 680572) (14 / 15) (1 / 20) (24 / 25) (12) (391 / 6525)
    (face _ _ _ _ (96662 / 96077) ?_)
    (face _ _ _ _ (1) ?_)
    (face _ _ _ _ (0) ?_)
    (face _ _ _ _ (0) ?_)
    (face _ _ _ _ (1) ?_)
    (face _ _ _ _ (1) ?_)
    (face _ _ _ _ (1) ?_)
    (face _ _ _ _ (0) ?_)
    (face _ _ _ _ (0) ?_)
    (face _ _ _ _ (1) ?_)
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 
  iterate 10
    · intro j; fin_cases j <;> simp [x] <;> norm_num
  iterate 3
    · refine vec _ _ ?_ ?_ ?_ <;> norm_num [x]

end MinimalityExtra
