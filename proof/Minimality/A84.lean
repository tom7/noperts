module

public import Minimality.A81

@[expose] public section

set_option autoImplicit false

/-!
# A84: the 126 caps on leaf b

On the leaf-b context with `tau <= 0` (CoreRestDomain, q, r <= 1, Residue236, s, t < 1) and `¬ LexAny`:
`b + c >= 1 + a mu` and `e + f >= 1 + d mu`, `mu = [(Y + k) i + (X + k) j] / (X Y - k^2)`
(`Gm x`: `G = Gm 0 0`, `-i = Gm 0 1`, `-j = Gm 0 2`, `X = Gm 1 1`, `-k = Gm 1 2`, `Y = Gm 2 2`).
View `V = oblX0 x 3 * Tv - tau * Wv` (lies on the segment `T -> W0`, `A`-coordinate 0, `z2 = z6`), lex view `(V, Wv, x2 - x6)`.
-/

namespace Minimality.A84

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A80

variable {x : Fin 7 → ℝ³}

/-- `mu = [(Y + k) i + (X + k) j] / (X Y - k^2)`. -/
noncomputable def muCap (x : Fin 7 → ℝ³) : ℝ :=
  ((Gm x 2 2 + -Gm x 1 2) * (-Gm x 0 1) + (Gm x 1 1 + -Gm x 1 2) * (-Gm x 0 2)) /
    (Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2)

/-- The view `V = p T - tau W0` (a nonnegative combination of `T` and `W0`). -/
noncomputable def Vc (x : Fin 7 → ℝ³) : ℝ³ := oblX0 x 3 • A65.Tv x + (-A65.tau x) • A65.Wv x

theorem pure_cap {X Y k i j β γ u : ℝ} (hYk : 0 < Y + k)
    (hβ : 0 < β) (hD : β * (X + k) = γ * (Y + k)) (hu : u = β * X - γ * k)
    (hu0 : 0 < u) :
    0 < X * Y - k ^ 2 ∧ β * i + γ * j = ((Y + k) * i + (X + k) * j) / (X * Y - k ^ 2) * u := by
  subst hu
  have h1 : (β * X - γ * k) * (Y + k) = β * (X * Y - k ^ 2) := by linear_combination k * hD
  have h2 : (X + k) * (β * X - γ * k) = γ * (X * Y - k ^ 2) := by linear_combination X * hD
  have hΔ : 0 < X * Y - k ^ 2 := by
    by_contra h; push Not at h
    linarith only [h1, mul_pos hu0 hYk, mul_nonneg hβ.le (neg_nonneg.2 h)]
  refine ⟨hΔ, ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hΔ.ne']
  linear_combination (-i) * h1 + (-j) * h2

theorem Wv_eq : A65.Wv x = WallEdges.Wv x := by
  unfold A65.Wv WallEdges.Wv WallEdges.lam
  rw [footVec_eq]; module

theorem lam_range (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) :
    0 < WallEdges.mm x ∧ 0 < WallEdges.hh x ∧ 0 < WallEdges.lam x ∧ WallEdges.lam x < 1 := by
  obtain ⟨l1, l2⟩ := U36g.lam_bounds F hCR.1 (Wire60.holeRows_of_qr hCR hq hr)
  have hy := TailK1aClose.yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← hy.2.1]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← hy.2.2]; exact hr
  unfold WallEdges.mm WallEdges.hh WallEdges.lam
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem N_frame (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (α β γ : ℝ) :
    ⟪F.N k, α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)⟫ =
      α * (F.f k (x 0) - F.f k (x 1)) + β * (F.f k (x 2) - F.f k (x 1)) +
        γ * (F.f k (x 6) - F.f k (x 1)) := by
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub]

/-- `n1 = beta * f1(x2)`, `n0 = gamma * f0(x6)` on the frame. -/
private theorem n0_frame (F : S0xFac 9 s0x_S24 x) (α β γ : ℝ) :
    ⟪F.N 0, α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)⟫ = γ * F.f 0 (x 6) := by
  rw [N_frame, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]; ring

private theorem n1_frame (F : S0xFac 9 s0x_S24 x) (α β γ : ℝ) :
    ⟪F.N 1, α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)⟫ = β * F.f 1 (x 2) := by
  rw [N_frame, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]; ring

/-- Facet signs at `W0`. -/
theorem W_signs (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) :
    ⟪F.N 0, A65.Wv x⟫ < 0 ∧ ⟪F.N 1, A65.Wv x⟫ < 0 ∧ ⟪F.N 2, A65.Wv x⟫ ≤ 0 ∧
      0 < ⟪F.N 3, A65.Wv x⟫ ∧ ⟪F.N 4, A65.Wv x⟫ ≤ 0 ∧ ⟪F.N 5, A65.Wv x⟫ < 0 ∧
      0 < ⟪F.N 6, A65.Wv x⟫ ∧ ⟪F.N 7, A65.Wv x⟫ = 0 ∧ 0 < ⟪F.N 8, A65.Wv x⟫ := by
  obtain ⟨hm, hh, hl0, hl1⟩ := lam_range F hCR hq hr
  have Tt := M4.type24OfFac F
  have p0 : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have hW := Wv_eq (x := x)
  have hrep := WallEdges.Wv_rep F
  have hsub : WallEdges.Wv x = (x 3 - x 2) - WallEdges.lam x • (x 6 - x 2) := rfl
  have e3 : ∀ k : Fin 9, ⟪F.N k, A65.Wv x⟫ =
      (F.f k (x 3) - F.f k (x 2)) - WallEdges.lam x * (F.f k (x 6) - F.f k (x 2)) := by
    intro k
    rw [hW, hsub, inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW, hrep, n0_frame]; linarith only [mul_pos hh (neg_pos.2 (F.neg 0 6 (by decide))), hh]
  · rw [hW, hrep, n1_frame]; linarith only [mul_pos hm (neg_pos.2 (F.neg 1 2 (by decide)))]
  · have := hR.1
    rw [show ⟪F.N 2, A65.Wv x⟫ = -⟪F.N 2, footVec (x 2) (x 6) (x 3)⟫ by
      unfold A65.Wv; rw [inner_neg_right]]
    linarith
  · rw [e3, F.zero 3 3 (by decide)]
    linarith only [mul_pos (sub_pos.2 hl1) (neg_pos.2 (F.neg 3 2 (by decide))),
      mul_pos hl0 (neg_pos.2 (F.neg 3 6 (by decide))), hl1, hl0]
  · have := hR.2.1
    rw [show ⟪F.N 4, A65.Wv x⟫ = -⟪F.N 4, footVec (x 2) (x 6) (x 3)⟫ by
      unfold A65.Wv; rw [inner_neg_right]]
    linarith
  · rw [hW, hrep, N_frame, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
    linarith only [mul_pos p0 (neg_pos.2 (F.neg 5 0 (by decide)))]
  · rw [e3, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]
    linarith only [mul_pos hl0 (neg_pos.2 (F.neg 6 6 (by decide)))]
  · rw [e3, F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring
  · rw [e3, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]
    linarith only [mul_pos (sub_pos.2 hl1) (neg_pos.2 (F.neg 8 2 (by decide)))]

private theorem Vc_inner (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, Vc x⟫ = oblX0 x 3 * ⟪F.N k, A65.Tv x⟫ + (-A65.tau x) * ⟪F.N k, A65.Wv x⟫ := by
  unfold Vc; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

private theorem Vc_dep (v : Fin 7) :
    ⟪x v, Vc x⟫ = oblX0 x 3 * ⟪x v, A65.Tv x⟫ + (-A65.tau x) * ⟪x v, A65.Wv x⟫ := by
  unfold Vc; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- Frame form of `V`: `A`-coordinate zero. -/
private theorem Vc_frame (F : S0xFac 9 s0x_S24 x) :
    Vc x = (oblX0 x 3 * (A65.nu x * oblX2 x 4 + A65.rho x * oblX2 x 5) + (-A65.tau x) * WallEdges.mm x) •
        (x 2 - x 1) +
      (oblX0 x 3 * (A65.nu x * oblX6 x 4 + A65.rho x * oblX6 x 5) + (-A65.tau x) * WallEdges.hh x) •
        (x 6 - x 1) := by
  unfold Vc
  rw [Tv_frame F, Wv_eq, WallEdges.Wv_rep F]; module

/-- Facet signs at `V`. -/
private theorem V_signs (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : A65.tau x ≤ 0) :
    ⟪F.N 0, Vc x⟫ < 0 ∧ ⟪F.N 1, Vc x⟫ < 0 ∧ ⟪F.N 2, Vc x⟫ < 0 ∧ 0 ≤ ⟪F.N 3, Vc x⟫ ∧
      ⟪F.N 4, Vc x⟫ < 0 ∧ ⟪F.N 5, Vc x⟫ = 0 ∧ 0 < ⟪F.N 6, Vc x⟫ ∧ 0 < ⟪F.N 7, Vc x⟫ ∧
      0 < ⟪F.N 8, Vc x⟫ := by
  obtain ⟨t0, t1, t2, t3, t4, t6, t7, t8⟩ := T_signs F hCR hq hr hR hs1 ht1
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8⟩ := W_signs F hCR hq hr hR
  have Tt := M4.type24OfFac F
  have p0 : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have ha : 0 ≤ -A65.tau x := by linarith
  have n5T := n5_T F
  have n5W : ⟪F.N 5, A65.Wv x⟫ = oblX0 x 3 * F.f 5 (x 0) := by
    rw [Wv_eq, WallEdges.Wv_rep F, N_frame, F.zero 5 1 (by decide), F.zero 5 2 (by decide),
      F.zero 5 6 (by decide)]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Vc_inner]
  · linarith only [mul_pos p0 (neg_pos.2 t0), mul_nonneg ha (neg_nonneg.2 w0.le), p0, t0, ha, w0]
  · linarith only [mul_pos p0 (neg_pos.2 t1), mul_nonneg ha (neg_nonneg.2 w1.le), p0, t1, ha, w1]
  · linarith only [mul_pos p0 (neg_pos.2 t2), mul_nonneg ha (neg_nonneg.2 w2), p0, t2, ha, w2]
  · rw [t3]; linarith only [mul_nonneg ha w3.le, ha, w3]
  · linarith only [mul_pos p0 (neg_pos.2 t4), mul_nonneg ha (neg_nonneg.2 w4), p0, t4, ha, w4]
  · rw [n5T, n5W]; ring
  · linarith only [mul_pos p0 t6, mul_nonneg ha w6.le, p0, t6, ha, w6]
  · rw [w7]; linarith only [mul_pos p0 t7, p0, t7]
  · linarith only [mul_pos p0 t8, mul_nonneg ha w8.le, p0, t8, ha, w8]

/-- `D = x2 - x6` is orthogonal to `V` and `W0`; `z2 = z6` at both. -/
private theorem V_tie (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) :
    ⟪x 6, Vc x⟫ = ⟪x 2, Vc x⟫ ∧ ⟪x 6, A65.Wv x⟫ = ⟪x 2, A65.Wv x⟫ := by
  obtain ⟨-, -, -, hDW, -, -⟩ := frame_orth F hCR hq hr hR
  rw [inner_sub_left] at hDW
  have hW : ⟪x 6, A65.Wv x⟫ = ⟪x 2, A65.Wv x⟫ := by linarith
  refine ⟨?_, hW⟩
  rw [Vc_dep, Vc_dep, hW, ← T_z26 (x := x)]

private theorem V_depth45 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : A65.tau x ≤ 0) :
    ⟪x 0, Vc x⟫ < ⟪x 4, Vc x⟫ ∧ ⟪x 0, Vc x⟫ < ⟪x 5, Vc x⟫ := by
  obtain ⟨d4, d5⟩ := depth_45 F hCR hq hr hR hs1 ht1
  obtain ⟨m4, m5⟩ := MW_pos F hCR hR
  have Tt := M4.type24OfFac F
  have p0 : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have ha : 0 ≤ -A65.tau x := by linarith
  rw [inner_sub_left] at m4 m5
  rw [Vc_dep, Vc_dep, Vc_dep]
  constructor
  · linarith only [mul_pos p0 (sub_pos.2 d4), mul_nonneg ha m4.le, p0, d4, ha, m4]
  · linarith only [mul_pos p0 (sub_pos.2 d5), mul_nonneg ha m5.le, p0, d5, ha, m5]

theorem V_low (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : A65.tau x ≤ 0) (v : Fin 7)
    (hμ : oblX2 x v + oblX6 x v < 1 + oblX0 x v * muCap x) : ⟪x v, Vc x⟫ < ⟪x 6, Vc x⟫ := by
  obtain ⟨s0, s1, -⟩ := V_signs F hCR hq hr hR hs1 ht1 hτ
  obtain ⟨tV, -⟩ := V_tie F hCR hq hr hR
  obtain ⟨hm, hh, hl0, hl1⟩ := lam_range F hCR hq hr
  obtain ⟨T0, T1, -⟩ := T_signs F hCR hq hr hR hs1 ht1
  have hx := H24.SAT.inj_of_fac F
  have Tt := M4.type24OfFac F
  have p0 : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have ha : 0 ≤ -A65.tau x := by linarith
  have hρ : 0 < A65.rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < A65.nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  have hfr := Vc_frame F
  set β := oblX0 x 3 * (A65.nu x * oblX2 x 4 + A65.rho x * oblX2 x 5) + (-A65.tau x) * WallEdges.mm x
    with hβdef
  set γ := oblX0 x 3 * (A65.nu x * oblX6 x 4 + A65.rho x * oblX6 x 5) + (-A65.tau x) * WallEdges.hh x
    with hγdef
  have n1V : ⟪F.N 1, Vc x⟫ = β * F.f 1 (x 2) := by
    rw [hfr, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 1 1 (by decide), F.zero 1 6 (by decide)]; ring
  have n0V : ⟪F.N 0, Vc x⟫ = γ * F.f 0 (x 6) := by
    rw [hfr, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 0 1 (by decide), F.zero 0 2 (by decide)]; ring
  have hβ : 0 < β := by
    by_contra h; push Not at h
    linarith only [mul_nonneg_of_nonpos_of_nonpos h (F.neg 1 2 (by decide)).le, s1, n1V, h]
  have hγ : 0 < γ := by
    by_contra h; push Not at h
    linarith only [mul_nonneg_of_nonpos_of_nonpos h (F.neg 0 6 (by decide)).le, s0, n0V, h]
  have hV0 : Vc x ≠ 0 := fun h => by rw [h, inner_zero_right] at s1; exact lt_irrefl _ s1
  -- Gram inner products of `V`
  obtain ⟨c00, c01, c02, c11, c12, c22⟩ := A81.gm_in x
  have cm := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  have eA : ⟪x 0 - x 1, Vc x⟫ = β * Gm x 0 1 + γ * Gm x 0 2 := by
    rw [hfr, inner_add_right, real_inner_smul_right, real_inner_smul_right, c01, c02]
  have eB : ⟪x 2 - x 1, Vc x⟫ = β * Gm x 1 1 + γ * Gm x 1 2 := by
    rw [hfr, inner_add_right, real_inner_smul_right, real_inner_smul_right, c11, c12]
  have eC : ⟪x 6 - x 1, Vc x⟫ = β * Gm x 1 2 + γ * Gm x 2 2 := by
    rw [hfr, inner_add_right, real_inner_smul_right, real_inner_smul_right, cm, c12, c22]
  have htie : ⟪x 6 - x 1, Vc x⟫ = ⟪x 2 - x 1, Vc x⟫ := by
    rw [inner_sub_left, inner_sub_left]; linarith only [tV]
  have hVV := congrArg (fun w => ⟪w, Vc x⟫) hfr
  simp only [inner_add_left, real_inner_smul_left] at hVV
  have hVV2 : ⟪Vc x, Vc x⟫ = (β + γ) * ⟪x 2 - x 1, Vc x⟫ := by rw [hVV, htie]; ring
  have hpos := real_inner_self_pos.2 hV0
  have hB0 : 0 < ⟪x 2 - x 1, Vc x⟫ := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (add_pos hβ hγ).le h
    linarith only [hpos, hVV2, this]
  have hu : 0 < β * Gm x 1 1 + γ * Gm x 1 2 := by rw [← eB]; exact hB0
  obtain ⟨-, -, g11, -, i0, j0, k0, -⟩ := A81.ingredients F hCR hq hr
  have hY : 0 < Gm x 2 2 := by
    rw [c22]; exact real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (show (6 : Fin 7) ≠ 1 by decide)))
  have hD : β * (Gm x 1 1 + -Gm x 1 2) = γ * (Gm x 2 2 + -Gm x 1 2) := by linarith only [eC, eB, htie]
  have P := pure_cap (X := Gm x 1 1) (Y := Gm x 2 2) (k := -Gm x 1 2) (i := -Gm x 0 1)
    (j := -Gm x 0 2) (β := β) (γ := γ) (u := β * Gm x 1 1 + γ * Gm x 1 2) (by linarith only [k0, hY])
    hβ hD (by ring) hu
  have P2 : β * (-Gm x 0 1) + γ * (-Gm x 0 2) = muCap x * (β * Gm x 1 1 + γ * Gm x 1 2) := P.2
  have eC' : ⟪x 6 - x 1, Vc x⟫ = β * Gm x 1 1 + γ * Gm x 1 2 := by rw [htie, eB]
  have h1 := dep_obl F v (Vc x)
  rw [eA, eB, eC'] at h1
  have h2 : ⟪x v, Vc x⟫ - ⟪x 6, Vc x⟫ = ⟪x v - x 1, Vc x⟫ - ⟪x 6 - x 1, Vc x⟫ := by
    rw [inner_sub_left, inner_sub_left]; ring
  have key : ⟪x v, Vc x⟫ - ⟪x 6, Vc x⟫ =
      (β * Gm x 1 1 + γ * Gm x 1 2) * (oblX2 x v + oblX6 x v - (1 + oblX0 x v * muCap x)) := by
    rw [h2, h1, eC']
    linear_combination (-(oblX0 x v)) * P2
  have : (β * Gm x 1 1 + γ * Gm x 1 2) * (oblX2 x v + oblX6 x v - (1 + oblX0 x v * muCap x)) < 0 :=
    mul_neg_of_pos_of_neg hu (by linarith only [hμ])
  linarith only [key, this]

private theorem V_rowsU (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : A65.tau x ≤ 0) (e : ℝ³) :
    ∀ k ∈ ({3, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N k, Vc x⟫ ⟪F.N k, A65.Wv x⟫ ⟪F.N k, e⟫ := by
  obtain ⟨-, -, -, v3, -, -, v6, v7, v8⟩ := V_signs F hCR hq hr hR hs1 ht1 hτ
  obtain ⟨-, -, -, w3, -, -, -, -, -⟩ := W_signs F hCR hq hr hR
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rcases v3.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, Or.inl w3⟩
  · exact Or.inl v6
  · exact Or.inl v7
  · exact Or.inl v8

private theorem V_rowsD (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : A65.tau x ≤ 0) (e : ℝ³) :
    ∀ k ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)),
      LexPos3 (-⟪F.N k, Vc x⟫) (-⟪F.N k, A65.Wv x⟫) (-⟪F.N k, e⟫) := by
  obtain ⟨v0, v1, v2, -, v4, v5, -, -, -⟩ := V_signs F hCR hq hr hR hs1 ht1 hτ
  obtain ⟨-, -, -, -, -, w5, -, -, -⟩ := W_signs F hCR hq hr hR
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact lp_neg v0
  · exact lp_neg v1
  · exact lp_neg v2
  · exact lp_neg v4
  · exact lex_dn_tie v5 w5

theorem cap126_4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : A65.tau x ≤ 0) (hL : ¬ Gen.LexAny F) :
    1 + oblX0 x 4 * muCap x ≤ oblX2 x 4 + oblX6 x 4 := by
  by_contra hlt; push Not at hlt
  apply hL
  have z46 := V_low F hCR hq hr hR hs1 ht1 hτ 4 hlt
  obtain ⟨d4, d5⟩ := V_depth45 F hCR hq hr hR hs1 ht1 hτ
  obtain ⟨tV, tW⟩ := V_tie F hCR hq hr hR
  obtain ⟨-, -, -, -, -, -, -, -, -⟩ := W_signs F hCR hq hr hR
  have hx := H24.SAT.inj_of_fac F
  have hDD : ⟪x 6, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ := by
    have := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (show (2 : Fin 7) ≠ 6 by decide)))
    rw [inner_sub_left] at this; linarith
  refine gen_closer F rimP (by norm_num) rimP_inj {3, 6, 7, 8} {0, 1, 2, 4, 5} rimP_cyc (Vc x)
    (A65.Wv x) (x 2 - x 6) (V_rowsU F hCR hq hr hR hs1 ht1 hτ _) (V_rowsD F hCR hq hr hR hs1 ht1 hτ _)
    prsLow4 ?_ prs_ok.1
  intro p hp
  simp only [prsLow4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ll_of_lt d4
  · exact ll_of_lt z46
  · exact ll3 tV tW hDD
  · exact ll_of_lt d5

theorem cap126_5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : A65.tau x ≤ 0) (hL : ¬ Gen.LexAny F) :
    1 + oblX0 x 5 * muCap x ≤ oblX2 x 5 + oblX6 x 5 := by
  by_contra hlt; push Not at hlt
  apply hL
  have z56 := V_low F hCR hq hr hR hs1 ht1 hτ 5 hlt
  obtain ⟨d4, d5⟩ := V_depth45 F hCR hq hr hR hs1 ht1 hτ
  obtain ⟨tV, tW⟩ := V_tie F hCR hq hr hR
  have hx := H24.SAT.inj_of_fac F
  have hDD : ⟪x 2, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫ := by
    have := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (show (6 : Fin 7) ≠ 2 by decide)))
    rw [inner_sub_left] at this; linarith
  have z52 : ⟪x 5, Vc x⟫ < ⟪x 2, Vc x⟫ := by rw [← tV]; exact z56
  refine gen_closer F rimP (by norm_num) rimP_inj {3, 6, 7, 8} {0, 1, 2, 4, 5} rimP_cyc (Vc x)
    (A65.Wv x) (x 6 - x 2) (V_rowsU F hCR hq hr hR hs1 ht1 hτ _) (V_rowsD F hCR hq hr hR hs1 ht1 hτ _)
    prsLow5 ?_ prs_ok.2.1
  intro p hp
  simp only [prsLow5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ll_of_lt d5
  · exact ll_of_lt z52
  · exact ll3 tV.symm tW.symm hDD
  · exact ll_of_lt d4

end Minimality.A84
