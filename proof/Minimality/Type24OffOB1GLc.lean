module

public import Minimality.Type24OffOB1IJ64G
public import Minimality.Type24OffOB1IJ64D

/-!
# Type 24 off-`OB1`: the `GLc` disjunct of `J64GL` is empty given `J64RL` (job GLC-LEAN)

nopert229 notes/HOLE24-CENSUS-1130.md, section 8 (GLCORNER).  On the `64` right-angle tie with the right angle `0 4 3`,
`5 < 2` along `u0 = x0 - x3` and `c = ⟪x4 - x0, x5 - x0⟫ ≤ 0`:
* `glc_n8_false`: the `346` branch (`N8 ∥ e4`, `j64g_c8`) is empty on the valley alone;
* `glc_n7_neg`: `⟪N7, w25⟫ < 0` once `5` is at or below `2` along `-N4` (or `c = 0` with the valley), by a sum-of-nonnegative-
  terms identity (`glc_alg`) in the orthogonal frame `x4 - x0`, `x3 - x4`, `x6 - x4` (`glc_orth3`);
* `glc_false`: the `GLc` disjunct together with `J64RL` is empty.
The `6 ≤ 2` letter of the disjunct is not needed.
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- Three pairwise orthogonal nonzero vectors span `ℝ³`. -/
theorem glc_orth3 (e u v y : ℝ³) (he : e ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (heu : ⟪e, u⟫ = 0)
    (hev : ⟪e, v⟫ = 0) (huv : ⟪u, v⟫ = 0) : ∃ p q r : ℝ, y = p • e + q • u + r • v := by
  have li : LinearIndependent ℝ ![e, u, v] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_
    · intro i; fin_cases i <;> simpa
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [heu, hev, huv, real_inner_comm]
  have hs := li.span_eq_top_of_card_eq_finrank' (by simp)
  have hy : y ∈ Submodule.span ℝ (Set.range ![e, u, v]) := by rw [hs]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  refine ⟨c 0, c 1, c 2, ?_⟩
  rw [← hc, Fin.sum_univ_three]; rfl


/-- **GLc, `N8` branch is empty** (`N8 = k e4`, `k > 0`). -/
theorem glc_n8_false (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)
    (h25 : ⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫)
    (r : 0 < ⟪x 5 - x 4, w25 x⟫) (h8 : 0 ≤ ⟪F.N 8, w25 x⟫) : False := by
  have c8 := j64g_c8 F h4 hra (w25 x)
  have hA : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have P0 := F.neg 8 0 (by decide)
  have hF : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hle : ⟪x 0 - x 4, w25 x⟫ ≤ 0 := by
    by_contra hc; push Not at hc
    linarith only [mul_pos hc (by linarith : (0 : ℝ) < -F.f 8 (x 0)), mul_nonneg hA.le h8, P0,
      c8, hc, hA, h8]
  have iw := j64g_iw25 (x := x)
  have hal0 : 0 < ⟪x 2 - x 5, x 0 - x 3⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm] at h25 ⊢; linarith
  have hbe0 : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm] at hv2 ⊢; linarith
  have hD : ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 5 - x 0, x 3 - x 0⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm] at hv3 ⊢; linarith
  have hE : ⟪x 4 - x 0, x 3 - x 0⟫ = ⟪x 4 - x 0, x 4 - x 0⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm] at hra ⊢; linarith
  have q1 : ⟪x 0 - x 4, x 0 - x 5⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
  have q2 : ⟪x 0 - x 4, x 0 - x 3⟫ = ⟪x 4 - x 0, x 3 - x 0⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
  have q3 : ⟪x 5 - x 4, x 0 - x 5⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ - ⟪x 5 - x 0, x 5 - x 0⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
  have q4 : ⟪x 5 - x 4, x 0 - x 3⟫ = ⟪x 4 - x 0, x 3 - x 0⟫ - ⟪x 5 - x 0, x 3 - x 0⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
  rw [iw (x 0 - x 4), q1, q2, hE] at hle
  rw [iw (x 5 - x 4), q3, q4, hE] at r
  generalize ⟪x 2 - x 5, x 0 - x 3⟫ = al at *
  generalize ⟪x 2 - x 5, x 5 - x 0⟫ = be at *
  generalize ⟪x 4 - x 0, x 5 - x 0⟫ = c at *
  generalize ⟪x 4 - x 0, x 4 - x 0⟫ = E at *
  generalize ⟪x 5 - x 0, x 5 - x 0⟫ = F5 at *
  generalize ⟪x 5 - x 0, x 3 - x 0⟫ = D at *
  nlinarith only [mul_nonneg hbe0 (sub_nonneg.mpr hD), mul_pos hal0 hF, hle, r, hbe0, hD, hal0, hF]


/-- Pure real core of `glc_n7_neg`. -/
theorem glc_alg (E U V p q r a b n1 n2 : ℝ) (hE : 0 < E) (hU : 0 < U) (hr : 0 < r)
    (a0 : a ≤ 0) (b0 : 0 < b) (hQ : 0 ≤ q - b) (hal : 0 < -((p - a) * E + (q - b) * U))
    (g2 : (p - 1) * n1 + (q - 1) * n2 + r * n2 = 0) (g4 : 0 < n2) :
    0 < (-((p - a) * E + (q - b) * U)) * (a * n1 + b * n2 + 0 * n2) +
      ((p - a) * a * E + (q - b) * b * U + (r - 0) * 0 * V) * (n1 + n2) := by
  have g2' : (1 - p) * n1 = (q + r - 1) * n2 := by linarith
  have hEp : 0 < (a - p) * E - (q - b) * U := by linarith
  have hP : 0 < a - p := by
    by_contra hh; push Not at hh
    linarith [mul_nonneg hE.le (by linarith : (0 : ℝ) ≤ p - a), mul_nonneg hU.le hQ]
  have hβ : 0 ≤ (p - a) * a * E + (q - b) * b * U := by
    linarith [mul_nonneg (mul_nonneg hP.le (by linarith : (0 : ℝ) ≤ -a)) hE.le, mul_nonneg (mul_nonneg hQ b0.le) hU.le]
  have hT : (1 - p) * ((-((p - a) * E + (q - b) * U)) * (a * n1 + b * n2 + 0 * n2) +
      ((p - a) * a * E + (q - b) * b * U + (r - 0) * 0 * V) * (n1 + n2)) =
      n2 * ((-((p - a) * E + (q - b) * U)) * (a * (q + r - 1) + b * (1 - p)) +
      ((p - a) * a * E + (q - b) * b * U) * (q + r - p)) := by
    linear_combination ((-((p - a) * E + (q - b) * U)) * a + ((p - a) * a * E + (q - b) * b * U)) * g2'
  have hZ : (-((p - a) * E + (q - b) * U)) * (a * (q + r - 1) + b * (1 - p)) +
      ((p - a) * a * E + (q - b) * b * U) * (q + r - p) =
      r * U * (q - b) * (-a + b) + (-a + b) * (-((p - a) * E + (q - b) * U)) +
      (-((p - a) * E + (q - b) * U)) * b * (a - p) +
      ((p - a) * a * E + (q - b) * b * U) * (-a + b + (a - p)) + (q - b) ^ 2 * U * (-a + b) := by ring
  have hAb : 0 < -a + b := by linarith
  have hZp : 0 < (-((p - a) * E + (q - b) * U)) * (a * (q + r - 1) + b * (1 - p)) +
      ((p - a) * a * E + (q - b) * b * U) * (q + r - p) := by
    rw [hZ]
    have t1 : 0 ≤ r * U * (q - b) * (-a + b) := by positivity
    have t2 : 0 < (-a + b) * (-((p - a) * E + (q - b) * U)) := mul_pos hAb hal
    have t3 : 0 < (-((p - a) * E + (q - b) * U)) * b * (a - p) := mul_pos (mul_pos hal b0) hP
    have t4 : 0 ≤ ((p - a) * a * E + (q - b) * b * U) * (-a + b + (a - p)) :=
      mul_nonneg hβ (by linarith)
    have t5 : 0 ≤ (q - b) ^ 2 * U * (-a + b) := by positivity
    linarith
  have hTp : 0 < (-((p - a) * E + (q - b) * U)) * (a * n1 + b * n2 + 0 * n2) +
      ((p - a) * a * E + (q - b) * b * U + (r - 0) * 0 * V) * (n1 + n2) := by
    have := mul_pos g4 hZp
    rw [← hT] at this
    exact pos_of_mul_pos_right this (by linarith)
  exact hTp

set_option maxHeartbeats 1000000 in
/-- **GLc, `N7` branch is negative**: `5 < 2` along `u0`, `c ≤ 0`, `5` at or below `2` along `-N4` give
`⟪N7, w25⟫ < 0`. -/
theorem glc_n7_neg (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hc : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0)
    (h25 : ⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫)
    (hq : ⟪x 5, -F.N 4⟫ ≤ ⟪x 2, -F.N 4⟫ ∨
      (⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)) : ⟪F.N 7, w25 x⟫ < 0 := by
  have hp1 := j64g_p F h4 hra
  have hb0 := j64e5_43 F hra
  have hinj : ∀ a b : Fin 7, a ≠ b → x a - x b ≠ 0 := fun a b h => ViewGen.sub_ne_zero_of_ne F h
  have i7 := j64g_iw25 (x := x) (F.N 7)
  have d3 : ∀ a b : Fin 7, ⟪F.N 3, x a - x b⟫ = F.f 3 (x a) - F.f 3 (x b) := fun a b => F.inner_sub 3 a b
  -- the frame
  obtain ⟨e, he⟩ : ∃ e, e = x 4 - x 0 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = x 3 - x 4 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = x 6 - x 4 := ⟨_, rfl⟩
  have hx4 : x 4 = x 0 + e := by rw [he]; abel
  have hx3 : x 3 = x 0 + e + u := by rw [he, hu]; abel
  have hx6 : x 6 = x 0 + e + v := by rw [he, hv]; abel
  have e0 : e ≠ 0 := by rw [he]; exact hinj 4 0 (by decide)
  have u0 : u ≠ 0 := by rw [hu]; exact hinj 3 4 (by decide)
  have v0 : v ≠ 0 := by rw [hv]; exact hinj 6 4 (by decide)
  have heu : ⟪e, u⟫ = 0 := by
    rw [he, hu, ← neg_eq_zero, ← inner_neg_left]; rw [neg_sub]; exact hra
  have hev : ⟪e, v⟫ = 0 := by rw [he, hv, real_inner_comm]; exact h4
  have h63 := j64g_63 F h4 h5
  have huv : ⟪u, v⟫ = 0 := by
    have : x 0 - x 3 = -(e + u) := by rw [hx3]; abel
    rw [this, inner_neg_right, inner_add_right, ← hv] at h63
    have hve' : ⟪v, e⟫ = 0 := by rw [real_inner_comm]; exact hev
    rw [hve'] at h63; rw [real_inner_comm]; linarith
  have hE : 0 < ⟪e, e⟫ := real_inner_self_pos.mpr e0
  have hU : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr u0
  have hV : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr v0
  have hue : ⟪u, e⟫ = 0 := by rw [real_inner_comm]; exact heu
  have hve : ⟪v, e⟫ = 0 := by rw [real_inner_comm]; exact hev
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  obtain ⟨p, q, r, hx2⟩ := glc_orth3 e u v (x 2 - x 0) e0 u0 v0 heu hev huv
  obtain ⟨a, b, s, hx5⟩ := glc_orth3 e u v (x 5 - x 0) e0 u0 v0 heu hev huv
  have X2 : x 2 = x 0 + (p • e + q • u + r • v) := by rw [← hx2]; abel
  have X5 : x 5 = x 0 + (a • e + b • u + s • v) := by rw [← hx5]; abel
  -- scalar facts
  have ec : ⟪e, x 5 - x 0⟫ = a * ⟪e, e⟫ := by
    rw [hx5]; simp only [inner_add_right, real_inner_smul_right, heu, hev]; ring
  have ub : ⟪u, x 5 - x 0⟫ = b * ⟪u, u⟫ := by
    rw [hx5]; simp only [inner_add_right, real_inner_smul_right, hue, huv]; ring
  have vs : ⟪v, x 5 - x 0⟫ = s * ⟪v, v⟫ := by
    rw [hx5]; simp only [inner_add_right, real_inner_smul_right, hve, hvu]; ring
  have s0 : s = 0 := by
    have : ⟪v, x 5 - x 0⟫ = 0 := by rw [hv]; exact h5
    rw [vs] at this
    exact (mul_eq_zero.mp this).resolve_right hV.ne'
  have a0 : a ≤ 0 := by
    have : ⟪e, x 5 - x 0⟫ ≤ 0 := by rw [he]; exact hc
    rw [ec] at this; nlinarith only [this, hE]
  have b0 : 0 < b := by
    have : 0 < ⟪u, x 5 - x 0⟫ := by
      rw [hu]; simp only [inner_sub_left] at hb0 ⊢; linarith
    rw [ub] at this; nlinarith only [this, hU]
  have p1 : p < 1 := by
    have : x 2 - x 4 = (p - 1) • e + q • u + r • v := by rw [hx4]; rw [X2]; module
    have h' : x 0 - x 4 = -e := by rw [hx4]; abel
    rw [this, h'] at hp1
    simp only [inner_neg_right, inner_add_left, real_inner_smul_left, hue, hve] at hp1
    nlinarith only [hp1, hE]
  -- N3
  have hr : 0 < r := by
    have n3e : ⟪F.N 3, e⟫ = 0 := by rw [he]; exact j64g_z F (by decide) (by decide)
    have n3u : ⟪F.N 3, u⟫ = 0 := by rw [hu]; exact j64g_z F (by decide) (by decide)
    have n3v : ⟪F.N 3, v⟫ < 0 := by rw [hv]; exact j64g_dn F (by decide) (by decide)
    have n32 : ⟪F.N 3, x 2 - x 0⟫ < 0 := j64g_dn F (by decide) (by decide)
    rw [hx2] at n32
    simp only [inner_add_right, real_inner_smul_right, n3e, n3u] at n32
    by_contra hh; push Not at hh
    linarith [mul_nonneg_of_nonpos_of_nonpos hh n3v.le]
  -- N4
  have hQ : 0 ≤ q - b := by
    have e25 : x 2 - x 5 = (p - a) • e + (q - b) • u + (r - s) • v := by rw [X2, X5]; module
    rcases hq with hq | ⟨hc0, hv2⟩
    · have n4e : ⟪F.N 4, e⟫ = 0 := by rw [he]; exact j64g_z F (by decide) (by decide)
      have n4v : ⟪F.N 4, v⟫ = 0 := by rw [hv]; exact j64g_z F (by decide) (by decide)
      have n4u : ⟪F.N 4, u⟫ < 0 := by rw [hu]; exact j64g_dn F (by decide) (by decide)
      have : ⟪F.N 4, x 2 - x 5⟫ ≤ 0 := by
        simp only [inner_neg_right, inner_sub_right, real_inner_comm] at hq ⊢; linarith
      rw [e25] at this
      simp only [inner_add_right, real_inner_smul_right, n4e, n4v] at this
      by_contra hh; push Not at hh
      linarith [mul_pos_of_neg_of_neg (by linarith : q - b < 0) n4u]
    · have a00 : a = 0 := by
        have : ⟪e, x 5 - x 0⟫ = 0 := by rw [he]; exact hc0
        rw [ec] at this
        exact (mul_eq_zero.mp this).resolve_right hE.ne'
      have hb2 : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
        simp only [inner_sub_left] at hv2 ⊢; linarith
      rw [e25, hx5] at hb2
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, heu, hev, hue, hve,
        hvu, huv] at hb2
      rw [s0, a00] at hb2
      by_contra hh; push Not at hh
      have m := mul_pos (mul_pos (by linarith : 0 < -(q - b)) b0) hU
      linarith
  -- N7
  have e25 : x 2 - x 5 = (p - a) • e + (q - b) • u + (r - s) • v := by rw [X2, X5]; module
  have g1 : ⟪F.N 7, v⟫ = ⟪F.N 7, u⟫ := by
    have h := j64g_z F (t := 7) (a := 6) (b := 3) (by decide) (by decide)
    have : x 6 - x 3 = v - u := by rw [hx6, hx3]; abel
    rw [this, inner_sub_right] at h; linarith
  have g2 : (p - 1) * ⟪F.N 7, e⟫ + (q - 1) * ⟪F.N 7, u⟫ + r * ⟪F.N 7, v⟫ = 0 := by
    have h := j64g_z F (t := 7) (a := 2) (b := 3) (by decide) (by decide)
    have : x 2 - x 3 = (p - 1) • e + (q - 1) • u + r • v := by rw [X2, hx3]; module
    rw [this] at h
    simpa only [inner_add_right, real_inner_smul_right] using h
  have g3 : 0 < ⟪F.N 7, e⟫ + ⟪F.N 7, u⟫ := by
    have h := j64g_dn F (t := 7) (a := 0) (b := 3) (by decide) (by decide)
    have : x 0 - x 3 = -(e + u) := by rw [hx3]; abel
    rw [this, inner_neg_right, inner_add_right] at h; linarith
  have g4 : 0 < ⟪F.N 7, u⟫ := by
    have h := j64g_dn F (t := 7) (a := 4) (b := 3) (by decide) (by decide)
    have : x 4 - x 3 = -u := by rw [hx3, hx4]; abel
    rw [this, inner_neg_right] at h; linarith
  have i05 : ⟪F.N 7, x 0 - x 5⟫ = -(a * ⟪F.N 7, e⟫ + b * ⟪F.N 7, u⟫ + s * ⟪F.N 7, v⟫) := by
    have : x 0 - x 5 = -(a • e + b • u + s • v) := by rw [X5]; abel
    rw [this, inner_neg_right]; simp only [inner_add_right, real_inner_smul_right]
  have i03 : ⟪F.N 7, x 0 - x 3⟫ = -(⟪F.N 7, e⟫ + ⟪F.N 7, u⟫) := by
    have : x 0 - x 3 = -(e + u) := by rw [hx3]; abel
    rw [this, inner_neg_right, inner_add_right]
  have al : ⟪x 2 - x 5, x 0 - x 3⟫ = -((p - a) * ⟪e, e⟫ + (q - b) * ⟪u, u⟫) := by
    have : x 0 - x 3 = -(e + u) := by rw [hx3]; abel
    rw [this, e25, inner_neg_right]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, heu, hue, hve, hvu]; ring
  have be : ⟪x 2 - x 5, x 5 - x 0⟫ = (p - a) * a * ⟪e, e⟫ + (q - b) * b * ⟪u, u⟫ + (r - s) * s * ⟪v, v⟫ := by
    rw [e25, hx5]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, heu, hev, hue, hve, hvu,
      huv]; ring
  have hal : 0 < -((p - a) * ⟪e, e⟫ + (q - b) * ⟪u, u⟫) := by rw [← al]; simp only [inner_sub_left, inner_sub_right] at h25 ⊢; linarith
  rw [i7, i05, i03, al, be]
  rw [hx5] at ec
  generalize ⟪F.N 7, e⟫ = n1 at *
  generalize ⟪F.N 7, u⟫ = n2 at *
  generalize ⟪F.N 7, v⟫ = n3 at *
  generalize ⟪e, e⟫ = E at *
  generalize ⟪u, u⟫ = U at *
  generalize ⟪v, v⟫ = V at *
  subst s0

  rw [g1] at g2
  have := glc_alg E U V p q r a b n1 n2 hE hU hr a0 b0 hQ hal g2 g4
  linarith


/-- **GLc is empty given `J64RL`**: the `GLc` disjunct of `J64GL` (`5 < 2`, `6 ≤ 2` along `u0`, `c ≤ 0`,
`⟪N7, w25⟫ ≥ 0` or `x54 > 0` with `⟪N8, w25⟫ ≥ 0`) contradicts `J64RL`, on the `J64GL` premises. -/
theorem glc_false (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)
    (h25 : ⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫)
    (hc : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0)
    (hG : 0 ≤ ⟪F.N 7, w25 x⟫ ∨ (0 < ⟪x 5 - x 4, w25 x⟫ ∧ 0 ≤ ⟪F.N 8, w25 x⟫))
    (hR : J64RL F) : False := by
  rcases hG with h7 | ⟨r, h8⟩
  · have key : ⟪x 5, -F.N 4⟫ ≤ ⟪x 2, -F.N 4⟫ ∨
        (⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) := by
      rcases hc.lt_or_eq with hc' | hc'
      · rcases (hR h4 h5 hra).1 with h | h | h
        · exact absurd h (not_le.mpr hc')
        · rcases hw with hw | hw <;> linarith [h.1, h.2]
        · exact Or.inl h.2
      · exact Or.inr ⟨hc', hv2⟩
    exact absurd h7 (not_le.mpr (glc_n7_neg F h4 h5 hra hc h25 key))
  · exact glc_n8_false F h4 hra hv2 hv3 h25 r h8

end Minimality.T24.OSpec
