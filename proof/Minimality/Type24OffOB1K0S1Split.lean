module

public import MathlibSubset
public import Minimality.Type24OffOB1K0A130P

/-!
# Type24OffOB1K0S1Split

K0 tie stratum s = 1 (t = 1, k0DK = 0, s = 1) off vmGa x = 1: two Split letters with a metric-free depth view u = (1/A, -T/B, s |g-1|/(2A)) in the orthogonal frame at x4 (k0s1_gt_cell for g > 1, k0s1_lt_cell for g < 1; frame and facet covector lemmas k0s1_pre, k0s1_f0..f8); cover k0s1_close.  No lex view exists at some faces of this stratum (RISK-OFFOB1-1201 K0 TIE s = 1 OBSTRUCTION CHECK), so Split leaves are needed.  vmGa x = 1 is open.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec

/-! Orthogonal-frame algebra (no solid). -/

private theorem k0s1_frame_det (eA eB eC : ℝ³) (p0 p1 p2 q0 q1 q2 r0 r1 r2 : ℝ) :
    Split.det3 (p0 • eA + p1 • eB + p2 • eC) (q0 • eA + q1 • eB + q2 • eC)
        (r0 • eA + r1 • eB + r2 • eC) =
      Split.det3 eA eB eC *
        (p0 * (q1 * r2 - q2 * r1) - p1 * (q0 * r2 - q2 * r0) + p2 * (q0 * r1 - q1 * r0)) := by
  simp only [Split.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem k0s1_frame_inner (eA eB eC : ℝ³) (hAB : ⟪eA, eB⟫ = 0) (hAC : ⟪eA, eC⟫ = 0)
    (hBC : ⟪eB, eC⟫ = 0) (p0 p1 p2 r0 r1 r2 : ℝ) :
    ⟪p0 • eA + p1 • eB + p2 • eC, r0 • eA + r1 • eB + r2 • eC⟫ =
      p0 * r0 * ⟪eA, eA⟫ + p1 * r1 * ⟪eB, eB⟫ + p2 * r2 * ⟪eC, eC⟫ := by
  have hBA : ⟪eB, eA⟫ = 0 := by rw [real_inner_comm]; exact hAB
  have hCA : ⟪eC, eA⟫ = 0 := by rw [real_inner_comm]; exact hAC
  have hCB : ⟪eC, eB⟫ = 0 := by rw [real_inner_comm]; exact hBC
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hAB, hAC,
    hBC, hBA, hCA, hCB]
  ring

private theorem k0s1_frame_det_sq (eA eB eC : ℝ³) (hAB : ⟪eA, eB⟫ = 0) (hAC : ⟪eA, eC⟫ = 0)
    (hBC : ⟪eB, eC⟫ = 0) :
    Split.det3 eA eB eC ^ 2 = ⟪eA, eA⟫ * ⟪eB, eB⟫ * ⟪eC, eC⟫ := by
  have hBA : ⟪eB, eA⟫ = 0 := by rw [real_inner_comm]; exact hAB
  have e : Split.det3 eA eB eC ^ 2 =
      ⟪eA, eA⟫ * ⟪eB, eB⟫ * ⟪eC, eC⟫ + 2 * ⟪eA, eB⟫ * ⟪eB, eC⟫ * ⟪eA, eC⟫
        - ⟪eA, eA⟫ * ⟪eB, eC⟫ ^ 2 - ⟪eB, eB⟫ * ⟪eA, eC⟫ ^ 2 - ⟪eC, eC⟫ * ⟪eA, eB⟫ ^ 2 := by
    simp only [Split.det3, Split.inner3]
    ring
  rw [e, hAB, hAC, hBC]; ring

/-- Split rows from frame coordinates: `X i = x4 + Y0 i eA + Y1 i eB + Y2 i eC`, `u = u0 eA + u1 eB + u2 eC`;
the rows are the coordinate rows (depth `Σ D_k ΔY_k u_k`, rise = coordinate determinant). -/
theorem k0s1_rows_frame {k : ℕ} (X : ZMod k → ℝ³) (x4 eA eB eC : ℝ³) (hAB : ⟪eA, eB⟫ = 0)
    (hAC : ⟪eA, eC⟫ = 0) (hBC : ⟪eB, eC⟫ = 0) (hA : 0 < ⟪eA, eA⟫) (hB : 0 < ⟪eB, eB⟫)
    (hC : 0 < ⟪eC, eC⟫) (Y0 Y1 Y2 : ZMod k → ℝ)
    (hX : ∀ i, X i = x4 + (Y0 i • eA + Y1 i • eB + Y2 i • eC)) (u0 u1 u2 : ℝ) (a c : ZMod k) (σ' : ℝ)
    (hrows : ∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i + 1) → j ≠ c →
      0 < σ' * ((⟪eA, eA⟫ * (Y0 j - Y0 c) * u0 + ⟪eB, eB⟫ * (Y1 j - Y1 c) * u1 +
          ⟪eC, eC⟫ * (Y2 j - Y2 c) * u2) *
        ((Y0 (i + 1) - Y0 i) * ((Y1 (a + 1) - Y1 a) * u2 - (Y2 (a + 1) - Y2 a) * u1) -
          (Y1 (i + 1) - Y1 i) * ((Y0 (a + 1) - Y0 a) * u2 - (Y2 (a + 1) - Y2 a) * u0) +
          (Y2 (i + 1) - Y2 i) * ((Y0 (a + 1) - Y0 a) * u1 - (Y1 (a + 1) - Y1 a) * u0)))) :
    Split.SplitRows X (u0 • eA + u1 • eB + u2 • eC) a c (σ' * Split.det3 eA eB eC) := by
  intro i j hia hj hjc
  have hD : 0 < Split.det3 eA eB eC ^ 2 := by
    rw [k0s1_frame_det_sq eA eB eC hAB hAC hBC]; positivity
  have hd : ∀ p q : ZMod k, X p - X q = (Y0 p - Y0 q) • eA + (Y1 p - Y1 q) • eB + (Y2 p - Y2 q) • eC := by
    intro p q; rw [hX p, hX q]; module
  rw [hd j c, hd (i + 1) i, hd (a + 1) a, k0s1_frame_inner eA eB eC hAB hAC hBC,
    k0s1_frame_det eA eB eC]
  have := hrows i j hia hj hjc
  convert mul_pos hD this using 1
  ring

/-! Facet values on the frame (stratum t = 1, s = 1, DK = 0: be = al = 1). -/

section Facets
variable {x : Fin 7 → ℝ³}

private theorem k0s1_Nu (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (u0 u1 u2 : ℝ) :
    ⟪F.N t, u0 • (x 0 - x 4) + u1 • (x 3 - x 4) + u2 • (x 6 - x 4)⟫ =
      u0 * (F.f t (x 0) - F.f t (x 4)) + u1 * (F.f t (x 3) - F.f t (x 4)) +
        u2 * (F.f t (x 6) - F.f t (x 4)) := by
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub]

/-- The two frame relations of the stratum, as facet equations. -/
private theorem k0s1_rel (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hbe : vmBe x = 1) (hal : vmAl x = 1) (k : Fin 9) :
    F.f k (x 5) - F.f k (x 4) = (F.f k (x 3) - F.f k (x 4)) + (F.f k (x 0) - F.f k (x 4)) ∧
    F.f k (x 2) - F.f k (x 4) = (F.f k (x 0) - F.f k (x 4)) + (F.f k (x 3) - F.f k (x 4)) +
      vmGa x * (F.f k (x 6) - F.f k (x 4)) := by
  have e5 := w_e5 F hdec k
  have e2 := w_e2 F hc hRA hdec k
  rw [hal, hbe] at e2
  constructor <;> linarith only [e5, e2]

theorem k0s1_f0 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hbe : vmBe x = 1) (hal : vmAl x = 1) (hg : 0 < vmGa x) :
    ∃ P c : ℝ, 0 < c ∧ c < P ∧ ∀ u0 u1 u2 : ℝ,
      ⟪F.N 0, u0 • (x 0 - x 4) + u1 • (x 3 - x 4) + u2 • (x 6 - x 4)⟫ =
        P * u0 - vmGa x * c * u1 + c * u2 := by
  obtain ⟨r5, r2⟩ := k0s1_rel F hc hRA hdec hbe hal 0
  have z0 := F.zero 0 0 (by decide)
  have z2 := F.zero 0 2 (by decide)
  have n4 := F.neg 0 4 (by decide)
  have n5 := F.neg 0 5 (by decide)
  have n6 := F.neg 0 6 (by decide)
  have hL1 : F.f 0 (x 3) - F.f 0 (x 4) = -(vmGa x * (F.f 0 (x 6) - F.f 0 (x 4))) := by linarith
  have hc0 : 0 < F.f 0 (x 6) - F.f 0 (x 4) := by
    have : 0 < vmGa x * (F.f 0 (x 6) - F.f 0 (x 4)) := by linarith only [r5, r2, z2, n5]
    exact (mul_pos_iff_of_pos_left hg).1 this
  refine ⟨-F.f 0 (x 4), F.f 0 (x 6) - F.f 0 (x 4), hc0, by linarith, fun u0 u1 u2 => ?_⟩
  rw [k0s1_Nu, z0, hL1]; ring

theorem k0s1_f1 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hbe : vmBe x = 1) (hal : vmAl x = 1) :
    ∃ m n : ℝ, 0 < m ∧ vmGa x * m < n ∧ ∀ u0 u1 u2 : ℝ,
      ⟪F.N 1, u0 • (x 0 - x 4) + u1 • (x 3 - x 4) + u2 • (x 6 - x 4)⟫ = m * u0 - n * u1 + m * u2 := by
  obtain ⟨r5, r2⟩ := k0s1_rel F hc hRA hdec hbe hal 1
  have z0 := F.zero 1 0 (by decide)
  have z6 := F.zero 1 6 (by decide)
  have n4 := F.neg 1 4 (by decide)
  have n2 := F.neg 1 2 (by decide)
  rw [z0, z6] at r2
  refine ⟨-F.f 1 (x 4), F.f 1 (x 4) - F.f 1 (x 3), by linarith, ?_, fun u0 u1 u2 => ?_⟩
  · linarith
  · rw [k0s1_Nu, z0, z6]; ring

theorem k0s1_f2 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hbe : vmBe x = 1) (hal : vmAl x = 1) (hg : 0 < vmGa x) :
    ∃ P : ℝ, 0 < P ∧ ∀ u0 u1 u2 : ℝ,
      ⟪F.N 2, u0 • (x 0 - x 4) + u1 • (x 3 - x 4) + u2 • (x 6 - x 4)⟫ = P * u0 := by
  obtain ⟨r5, r2⟩ := k0s1_rel F hc hRA hdec hbe hal 2
  have z0 := F.zero 2 0 (by decide)
  have z2 := F.zero 2 2 (by decide)
  have z5 := F.zero 2 5 (by decide)
  have n4 := F.neg 2 4 (by decide)
  have h3 : F.f 2 (x 3) - F.f 2 (x 4) = 0 := by linarith
  have h6 : F.f 2 (x 6) - F.f 2 (x 4) = 0 := by
    have : vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hg.ne'
  refine ⟨-F.f 2 (x 4), by linarith, fun u0 u1 u2 => ?_⟩
  rw [k0s1_Nu, z0, h3, h6]; ring

theorem k0s1_f3 (F : S0xFac 9 s0x_S24 x) :
    ∃ c : ℝ, 0 < c ∧ ∀ u0 u1 u2 : ℝ,
      ⟪F.N 3, u0 • (x 0 - x 4) + u1 • (x 3 - x 4) + u2 • (x 6 - x 4)⟫ = -(c * u2) := by
  have z0 := F.zero 3 0 (by decide)
  have z3 := F.zero 3 3 (by decide)
  have z4 := F.zero 3 4 (by decide)
  have n6 := F.neg 3 6 (by decide)
  refine ⟨-F.f 3 (x 6), by linarith, fun u0 u1 u2 => ?_⟩
  rw [k0s1_Nu, z0, z3, z4]; ring

theorem k0s1_f4 (F : S0xFac 9 s0x_S24 x) :
    ∃ b : ℝ, 0 < b ∧ ∀ u0 u1 u2 : ℝ,
      ⟪F.N 4, u0 • (x 0 - x 4) + u1 • (x 3 - x 4) + u2 • (x 6 - x 4)⟫ = -(b * u1) := by
  have z0 := F.zero 4 0 (by decide)
  have z4 := F.zero 4 4 (by decide)
  have z6 := F.zero 4 6 (by decide)
  have n3 := F.neg 4 3 (by decide)
  refine ⟨-F.f 4 (x 3), by linarith, fun u0 u1 u2 => ?_⟩
  rw [k0s1_Nu, z0, z4, z6]; ring

/-- Facet 5 `{1, 2, 6}`: `a5 = (a4 - 1) (-f5(x0)) >= 0` and `b5 = (alpha5 - 1) f5(x0) <= 0` from `a4, alpha5 >= 1`. -/
theorem k0s1_f5 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hbe : vmBe x = 1) (hal : vmAl x = 1) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < c ∧ a - b = (1 - vmGa x) * c ∧ ∀ u0 u1 u2 : ℝ,
      ⟪F.N 5, u0 • (x 0 - x 4) + u1 • (x 3 - x 4) + u2 • (x 6 - x 4)⟫ = a * u0 - b * u1 + c * u2 := by
  obtain ⟨r5, r2⟩ := k0s1_rel F hc hRA hdec hbe hal 5
  have z2 := F.zero 5 2 (by decide)
  have z6 := F.zero 5 6 (by decide)
  have z1 := F.zero 5 1 (by decide)
  have n0 := F.neg 5 0 (by decide)
  have n4 := F.neg 5 4 (by decide)
  have e4 := fac_eval F 5 4
  have e5 := fac_eval F 5 5
  rw [z1, z2, z6] at e4 e5
  have hf4 : F.f 5 (x 4) = oblX0 x 4 * F.f 5 (x 0) := by rw [e4]; ring
  have hf5 : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by rw [e5]; ring
  have ha : 0 ≤ F.f 5 (x 0) - F.f 5 (x 4) := by rw [hf4]; nlinarith only [h4, n0]
  have hb : 0 ≤ F.f 5 (x 4) - F.f 5 (x 3) := by
    have : F.f 5 (x 4) - F.f 5 (x 3) = F.f 5 (x 0) - F.f 5 (x 5) := by linarith
    rw [this, hf5]; nlinarith only [h5, n0]
  refine ⟨F.f 5 (x 0) - F.f 5 (x 4), F.f 5 (x 4) - F.f 5 (x 3), -F.f 5 (x 4), ha, hb, by linarith, ?_,
    fun u0 u1 u2 => ?_⟩
  · rw [z6] at r2
    linarith
  · rw [k0s1_Nu, z6]; ring

theorem k0s1_f6 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hbe : vmBe x = 1) (hal : vmAl x = 1) (hg : 0 < vmGa x) :
    ∃ P : ℝ, 0 < P ∧ ∀ u0 u1 u2 : ℝ,
      ⟪F.N 6, u0 • (x 0 - x 4) + u1 • (x 3 - x 4) + u2 • (x 6 - x 4)⟫ = P * u1 := by
  obtain ⟨r5, r2⟩ := k0s1_rel F hc hRA hdec hbe hal 6
  have z2 := F.zero 6 2 (by decide)
  have z3 := F.zero 6 3 (by decide)
  have z5 := F.zero 6 5 (by decide)
  have n4 := F.neg 6 4 (by decide)
  have h0 : F.f 6 (x 0) - F.f 6 (x 4) = 0 := by linarith
  have h6 : F.f 6 (x 6) - F.f 6 (x 4) = 0 := by
    have : vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hg.ne'
  refine ⟨-F.f 6 (x 4), by linarith, fun u0 u1 u2 => ?_⟩
  rw [k0s1_Nu, z3, h0, h6]; ring

theorem k0s1_f7 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hbe : vmBe x = 1) (hal : vmAl x = 1) :
    ∃ P : ℝ, 0 < P ∧ ∀ u0 u1 u2 : ℝ,
      ⟪F.N 7, u0 • (x 0 - x 4) + u1 • (x 3 - x 4) + u2 • (x 6 - x 4)⟫ =
        P * (-(vmGa x * u0) + u1 + u2) := by
  obtain ⟨r5, r2⟩ := k0s1_rel F hc hRA hdec hbe hal 7
  have z2 := F.zero 7 2 (by decide)
  have z3 := F.zero 7 3 (by decide)
  have z6 := F.zero 7 6 (by decide)
  have n4 := F.neg 7 4 (by decide)
  have h0 : F.f 7 (x 0) - F.f 7 (x 4) = vmGa x * F.f 7 (x 4) := by
    rw [z2, z3, z6] at r2; linarith
  refine ⟨-F.f 7 (x 4), by linarith, fun u0 u1 u2 => ?_⟩
  rw [k0s1_Nu, z3, z6, h0]; ring

theorem k0s1_f8 (F : S0xFac 9 s0x_S24 x) :
    ∃ c : ℝ, 0 < c ∧ ∀ u0 u1 u2 : ℝ,
      ⟪F.N 8, u0 • (x 0 - x 4) + u1 • (x 3 - x 4) + u2 • (x 6 - x 4)⟫ = -(c * u0) := by
  have z3 := F.zero 8 3 (by decide)
  have z4 := F.zero 8 4 (by decide)
  have z6 := F.zero 8 6 (by decide)
  have n0 := F.neg 8 0 (by decide)
  refine ⟨-F.f 8 (x 0), by linarith, fun u0 u1 u2 => ?_⟩
  rw [k0s1_Nu, z3, z4, z6]; ring

end Facets

/-! Row lemma for the g > 1 letter (pure reals). -/

/-- Frame coordinates of the cycle `(0, 4, 6, 2, 5)` (columns: eA, eB, eC). -/
def gtY0 : ZMod 5 → ℝ := ![1, 0, 0, 1, 1]
def gtY1 : ZMod 5 → ℝ := ![0, 0, 0, 1, 1]
def gtY2 (g : ℝ) : ZMod 5 → ℝ := ![0, 0, 1, g, 0]

private theorem zm5_cases : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
private theorem zm5_s1 : (1 : ZMod 5) + 1 = 2 := rfl
private theorem zm5_s2 : (2 : ZMod 5) + 1 = 3 := rfl
private theorem zm5_s3 : (3 : ZMod 5) + 1 = 4 := rfl
private theorem zm5_s4 : (4 : ZMod 5) + 1 = 0 := rfl
private theorem gtY0_0 : gtY0 0 = 1 := rfl
private theorem gtY0_1 : gtY0 1 = 0 := rfl
private theorem gtY0_2 : gtY0 2 = 0 := rfl
private theorem gtY0_3 : gtY0 3 = 1 := rfl
private theorem gtY0_4 : gtY0 4 = 1 := rfl
private theorem gtY1_0 : gtY1 0 = 0 := rfl
private theorem gtY1_1 : gtY1 1 = 0 := rfl
private theorem gtY1_2 : gtY1 2 = 0 := rfl
private theorem gtY1_3 : gtY1 3 = 1 := rfl
private theorem gtY1_4 : gtY1 4 = 1 := rfl
private theorem gtY2_0 (g : ℝ) : gtY2 g 0 = 0 := rfl
private theorem gtY2_1 (g : ℝ) : gtY2 g 1 = 0 := rfl
private theorem gtY2_2 (g : ℝ) : gtY2 g 2 = 1 := rfl
private theorem gtY2_3 (g : ℝ) : gtY2 g 3 = g := rfl
private theorem gtY2_4 (g : ℝ) : gtY2 g 4 = 0 := rfl

private theorem k0s1_gt_rows (A B C u0 u1 u2 g T τ : ℝ) (hg : 1 < g) (hτ : 0 < τ)
    (hT : T = 2 + (1 + g) * τ) (hz0 : A * u0 = 1) (hz1 : B * u1 = -T) (hz2 : C * u2 = τ)
    (hu0 : 0 < u0) (hu2 : 0 < u2) (hr2 : 0 < (g - 1) * u0 - u2) :
    ∀ i j : ZMod 5, i ≠ 4 → (j = i ∨ j = i + 1) → j ≠ 3 →
      0 < (1 : ℝ) * ((A * (gtY0 j - gtY0 3) * u0 + B * (gtY1 j - gtY1 3) * u1 +
          C * (gtY2 g j - gtY2 g 3) * u2) *
        ((gtY0 (i + 1) - gtY0 i) * ((gtY1 (4 + 1) - gtY1 4) * u2 - (gtY2 g (4 + 1) - gtY2 g 4) * u1) -
          (gtY1 (i + 1) - gtY1 i) * ((gtY0 (4 + 1) - gtY0 4) * u2 - (gtY2 g (4 + 1) - gtY2 g 4) * u0) +
          (gtY2 g (i + 1) - gtY2 g i) * ((gtY0 (4 + 1) - gtY0 4) * u1 - (gtY1 (4 + 1) - gtY1 4) * u0))) := by
  have hg0 : 0 < g := by linarith
  have e0 : ∀ d : ℝ, A * d * u0 = d := fun d => by linear_combination d * hz0
  have e1 : ∀ d : ℝ, B * d * u1 = -(d * T) := fun d => by linear_combination d * hz1
  have e2 : ∀ d : ℝ, C * d * u2 = d * τ := fun d => by linear_combination d * hz2
  intro i j hia hj hjc
  simp only [e0, e1, e2]
  have d1 : 0 < T - g * τ := by rw [hT]; nlinarith only [hτ]
  have d2 : 0 < T - 1 - g * τ := by rw [hT]; linarith only [hτ]
  have d3 : 0 < T - 1 - (g - 1) * τ := by rw [hT]; nlinarith
  have dg : 0 < g * τ := mul_pos hg0 hτ
  have hgu0 : 0 < g * u0 := mul_pos hg0 hu0
  rcases zm5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zm5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hia (by decide)
    | exact absurd hjc (by decide)
    | exact absurd hj (by decide)
    | (simp [zm5_s1, zm5_s2, zm5_s3, zm5_s4, gtY0_0, gtY0_1, gtY0_2, gtY0_3, gtY0_4, gtY1_0, gtY1_1,
        gtY1_2, gtY1_3, gtY1_4, gtY2_0, gtY2_1, gtY2_2, gtY2_3, gtY2_4]
       linarith only [mul_pos d1 hu2, mul_pos d1 hu0, mul_pos d1 hr2, mul_pos d1 hgu0,
         mul_pos d2 hu2, mul_pos d2 hu0, mul_pos d2 hr2, mul_pos d2 hgu0, mul_pos d3 hu2,
         mul_pos d3 hu0, mul_pos d3 hr2, mul_pos d3 hgu0, mul_pos dg hu2, mul_pos dg hu0,
         mul_pos dg hr2, mul_pos dg hgu0, d1, hu2, d2, hu0, d3, hr2, dg])

/-- Frame coordinates of the cycle `(2, 5, 3, 4, 6)`. -/
def ltY0 : ZMod 5 → ℝ := ![1, 1, 0, 0, 0]
def ltY1 : ZMod 5 → ℝ := ![1, 1, 1, 0, 0]
def ltY2 (g : ℝ) : ZMod 5 → ℝ := ![g, 0, 0, 0, 1]
private theorem ltY0_0 : ltY0 0 = 1 := rfl
private theorem ltY0_1 : ltY0 1 = 1 := rfl
private theorem ltY0_2 : ltY0 2 = 0 := rfl
private theorem ltY0_3 : ltY0 3 = 0 := rfl
private theorem ltY0_4 : ltY0 4 = 0 := rfl
private theorem ltY1_0 : ltY1 0 = 1 := rfl
private theorem ltY1_1 : ltY1 1 = 1 := rfl
private theorem ltY1_2 : ltY1 2 = 1 := rfl
private theorem ltY1_3 : ltY1 3 = 0 := rfl
private theorem ltY1_4 : ltY1 4 = 0 := rfl
private theorem ltY2_0 (g : ℝ) : ltY2 g 0 = g := rfl
private theorem ltY2_1 (g : ℝ) : ltY2 g 1 = 0 := rfl
private theorem ltY2_2 (g : ℝ) : ltY2 g 2 = 0 := rfl
private theorem ltY2_3 (g : ℝ) : ltY2 g 3 = 0 := rfl
private theorem ltY2_4 (g : ℝ) : ltY2 g 4 = 1 := rfl

private theorem k0s1_lt_rows (A B C u0 u1 u2 g T τ : ℝ) (hg : g < 1) (hg0 : 0 < g) (hτ : 0 < τ)
    (hT : T = 2 + (1 + g) * τ) (hz0 : A * u0 = 1) (hz1 : B * u1 = -T) (hz2 : C * u2 = -τ)
    (hu0 : 0 < u0) (hu2 : 0 < -u2) (hr4 : 0 < (1 - g) * u0 + u2) :
    ∀ i j : ZMod 5, i ≠ 2 → (j = i ∨ j = i + 1) → j ≠ 4 →
      0 < (1 : ℝ) * ((A * (ltY0 j - ltY0 4) * u0 + B * (ltY1 j - ltY1 4) * u1 +
          C * (ltY2 g j - ltY2 g 4) * u2) *
        ((ltY0 (i + 1) - ltY0 i) * ((ltY1 (2 + 1) - ltY1 2) * u2 - (ltY2 g (2 + 1) - ltY2 g 2) * u1) -
          (ltY1 (i + 1) - ltY1 i) * ((ltY0 (2 + 1) - ltY0 2) * u2 - (ltY2 g (2 + 1) - ltY2 g 2) * u0) +
          (ltY2 g (i + 1) - ltY2 g i) * ((ltY0 (2 + 1) - ltY0 2) * u1 - (ltY1 (2 + 1) - ltY1 2) * u0))) := by
  have e0 : ∀ d : ℝ, A * d * u0 = d := fun d => by linear_combination d * hz0
  have e1' : ∀ d : ℝ, B * d * u1 = -(d * T) := fun d => by linear_combination d * hz1
  have e2' : ∀ d : ℝ, C * d * u2 = -(d * τ) := fun d => by linear_combination d * hz2
  intro i j hia hj hjc
  simp only [e0, e1', e2']
  have e1 : 0 < T - 1 - (1 - g) * τ := by rw [hT]; nlinarith only [hg, hg0, hτ]
  have e2 : 0 < T - 1 - τ := by rw [hT]; nlinarith only [hg, hg0, hT, e1]
  have e3 : 0 < T - τ := by rw [hT]; nlinarith only [hg, hg0, hT, e1]
  have e4 : 0 < τ := hτ
  have hgu0 : 0 < g * u0 := mul_pos hg0 hu0
  rcases zm5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zm5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hia (by decide)
    | exact absurd hjc (by decide)
    | exact absurd hj (by decide)
    | (simp [zm5_s1, zm5_s2, zm5_s3, zm5_s4, ltY0_0, ltY0_1, ltY0_2, ltY0_3, ltY0_4, ltY1_0, ltY1_1, ltY1_2, ltY1_3, ltY1_4, ltY2_0, ltY2_1, ltY2_2, ltY2_3, ltY2_4]
       linarith only [mul_pos e1 hgu0, mul_pos e1 hu2, mul_pos e1 hu0, mul_pos e1 hr4,
         mul_pos e2 hgu0, mul_pos e2 hu2, mul_pos e2 hu0, mul_pos e2 hr4, mul_pos e3 hgu0,
         mul_pos e3 hu2, mul_pos e3 hu0, mul_pos e3 hr4, mul_pos e4 hgu0, mul_pos e4 hu2,
         mul_pos e4 hu0, mul_pos e4 hr4, e1, hgu0, e2, hu2, e4, hu0, hr4])

/-! The stratum: normal form of the frame (D1). -/

section Pre
variable {x : Fin 7 → ℝ³}

/-- D1: on the stratum `s = t = 1`, `DK = 0` (chord 64, right angle at `x4`): `be = al = 1`, `ga > 0`,
`Y5 = Y0 + Y3`, `Y2 = (1, 1, g)` in the orthogonal frame at `x4`. -/
theorem k0s1_pre (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hDK0 : k0DK x = 0) :
    vmBe x = 1 ∧ vmAl x = 1 ∧ 0 < vmGa x ∧
      x 5 = x 4 + ((1 : ℝ) • (x 0 - x 4) + (1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4)) ∧
      x 2 = x 4 + ((1 : ℝ) • (x 0 - x 4) + (1 : ℝ) • (x 3 - x 4) + vmGa x • (x 6 - x 4)) := by
  have ha4 := vm_a4_pos F
  have hk0 : 0 < k0c2 x := hB3
  obtain ⟨r1, r2, r3⟩ := w_rel F hkJ hc hRA hdec one_pos
  have hc2d : k0c2 x = oblX0 x 4 + k0DK x := by unfold k0c2 k0DK; ring
  have h2 : k0c2 x = oblX0 x 4 := by rw [hc2d, hDK0]; ring
  have hbe1 : vmBe x = 1 := by
    rw [h2] at r2
    have : oblX0 x 4 * vmBe x = oblX0 x 4 * 1 := by linarith
    exact mul_left_cancel₀ ha4.ne' this
  have hal1 : vmAl x = 1 := by
    rw [h2] at r1
    have : oblX0 x 4 * vmAl x = oblX0 x 4 * 1 := by linarith
    exact mul_left_cancel₀ ha4.ne' this
  have hγ := a130p_gam F hc hRA hdec
  refine ⟨hbe1, hal1, hγ, ?_, ?_⟩
  · linear_combination (norm := module) (-1 : ℝ) • hdec
  · have e := vm_span F hc hRA hdec (x 2 - x 4)
    have hE : ⟪x 2 - x 4, x 0 - x 4⟫ / vmA x = 1 := hal1
    have hF : ⟪x 2 - x 4, x 3 - x 4⟫ / vmB x = 1 := hbe1
    rw [hE, hF] at e
    have hG : ⟪x 2 - x 4, x 6 - x 4⟫ / vmC x = vmGa x := rfl
    rw [hG] at e
    linear_combination (norm := module) e

end Pre

section Cells
variable {x : Fin 7 → ℝ³}

def gtC : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
def ltC : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
def gtPat : Fin 9 → Bool := fun t => decide (t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 5)
def ltPat : Fin 9 → Bool := fun t => decide (t ≠ 6 ∧ t ≠ 7 ∧ t ≠ 8)
private theorem gtC_0 : gtC 0 = 0 := rfl
private theorem gtC_1 : gtC 1 = 4 := rfl
private theorem gtC_2 : gtC 2 = 6 := rfl
private theorem gtC_3 : gtC 3 = 2 := rfl
private theorem gtC_4 : gtC 4 = 5 := rfl
private theorem ltC_0 : ltC 0 = 2 := rfl
private theorem ltC_1 : ltC 1 = 5 := rfl
private theorem ltC_2 : ltC 2 = 3 := rfl
private theorem ltC_3 : ltC 3 = 4 := rfl
private theorem ltC_4 : ltC 4 = 6 := rfl
private theorem fin9_cases : ∀ t : Fin 9, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by decide

/-- The `g > 1` letter as an open-cell split view (strict facings). -/
private theorem k0s1_gt_cell (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (h5 : 1 ≤ oblX0 x 5) (hDK0 : k0DK x = 0)
    (hg1 : 1 < vmGa x) : OpenCellSplit F := by
  obtain ⟨hbe, hal, hg0, v5, v2⟩ := k0s1_pre F hkJ hc hRA hdec hB3 hDK0
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  obtain ⟨P0, c0, hc0, hcP, f0⟩ := k0s1_f0 F hc hRA hdec hbe hal hg0
  obtain ⟨m1, n1, hm1, hmn, f1⟩ := k0s1_f1 F hc hRA hdec hbe hal
  obtain ⟨P2, hP2, f2⟩ := k0s1_f2 F hc hRA hdec hbe hal hg0
  obtain ⟨c3, hc3, f3⟩ := k0s1_f3 F
  obtain ⟨b4, hb4, f4⟩ := k0s1_f4 F
  obtain ⟨a5, b5, c5, ha5, hb5, hc5, hab5, f5⟩ := k0s1_f5 F hc hRA hdec hbe hal h4 h5
  obtain ⟨P6, hP6, f6⟩ := k0s1_f6 F hc hRA hdec hbe hal hg0
  obtain ⟨P7, hP7, f7⟩ := k0s1_f7 F hc hRA hdec hbe hal
  obtain ⟨c8, hc8, f8⟩ := k0s1_f8 F
  have hn1 : 0 < n1 := by linarith only [mul_pos hg0 hm1, hmn, hg0, hm1]
  have hX : ∀ i, x (gtC i) = x 4 + (gtY0 i • (x 0 - x 4) + gtY1 i • (x 3 - x 4) +
      gtY2 (vmGa x) i • (x 6 - x 4)) := by
    intro i
    rcases zm5_cases i with rfl | rfl | rfl | rfl | rfl
    · rw [gtC_0, gtY0_0, gtY1_0, gtY2_0 (vmGa x)]; module
    · rw [gtC_1, gtY0_1, gtY1_1, gtY2_1 (vmGa x)]; module
    · rw [gtC_2, gtY0_2, gtY1_2, gtY2_2 (vmGa x)]; module
    · rw [gtC_3, gtY0_3, gtY1_3, gtY2_3 (vmGa x)]; linear_combination (norm := module) v2
    · rw [gtC_4, gtY0_4, gtY1_4, gtY2_4 (vmGa x)]; linear_combination (norm := module) v5
  set g := vmGa x with hgdef
  set eA := x 0 - x 4 with heA
  set eB := x 3 - x 4 with heB
  set eC := x 6 - x 4 with heC
  have hAd : vmA x = ⟪eA, eA⟫ := rfl
  have hBd : vmB x = ⟪eB, eB⟫ := rfl
  have hCd : vmC x = ⟪eC, eC⟫ := rfl
  set u0 : ℝ := 1 / ⟪eA, eA⟫ with hu0d
  set τ : ℝ := ⟪eC, eC⟫ * ((g - 1) / (2 * ⟪eA, eA⟫)) with hτd
  set T : ℝ := 2 + (1 + g) * τ with hTd
  set u1 : ℝ := -T / ⟪eB, eB⟫ with hu1d
  set u2 : ℝ := (g - 1) / (2 * ⟪eA, eA⟫) with hu2d
  rw [hAd] at hA; rw [hBd] at hB; rw [hCd] at hC
  have hu0 : 0 < u0 := by positivity
  have hu2 : 0 < u2 := div_pos (by linarith) (by positivity)
  have hτ : 0 < τ := mul_pos hC hu2
  have hT0 : 0 < T := by rw [hTd]; nlinarith only [hτ, hg1]
  have hu1 : u1 < 0 := div_neg_of_neg_of_pos (by linarith) hB
  have hr2 : 0 < (g - 1) * u0 - u2 := by
    have : (g - 1) * u0 - u2 = (g - 1) / (2 * ⟪eA, eA⟫) := by rw [hu0d, hu2d]; field_simp; ring
    rw [this]; exact div_pos (by linarith) (by positivity)
  have hz0 : ⟪eA, eA⟫ * u0 = 1 := by rw [hu0d]; field_simp
  have hz1 : ⟪eB, eB⟫ * u1 = -T := by rw [hu1d]; field_simp
  have hz2 : ⟪eC, eC⟫ * u2 = τ := by rw [hτd, hu2d]
  clear_value u0 u1 u2 τ T g eA eB eC
  have hrows := k0s1_rows_frame (fun i => x (gtC i)) (x 4) eA eB eC hRA hAC hBC hA hB hC gtY0 gtY1
    (gtY2 g) hX u0 u1 u2 4 3 1 (k0s1_gt_rows _ _ _ u0 u1 u2 g T τ hg1 hτ hTd hz0 hz1 hz2 hu0 hu2 hr2)
  refine ⟨5, inferInstance, gtC, gtPat, u0 • eA + u1 • eB + u2 • eC, 4, 3, 1 * Split.det3 eA eB eC,
    by norm_num, by decide, by decide, ?_, by decide, by decide, hrows⟩
  intro t
  rcases fin9_cases t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [f0]
    exact ⟨fun _ => by linarith [mul_pos (hc0.trans hcP) hu0, mul_pos (mul_pos hg0 hc0) (neg_pos.2 hu1), mul_pos hc0 hu2],
      fun h => absurd h (by decide)⟩
  · rw [f1]
    exact ⟨fun _ => by linarith [mul_pos hm1 hu0, mul_pos hn1 (neg_pos.2 hu1), mul_pos hm1 hu2],
      fun h => absurd h (by decide)⟩
  · rw [f2]
    exact ⟨fun _ => mul_pos hP2 hu0, fun h => absurd h (by decide)⟩
  · rw [f3]
    exact ⟨fun h => absurd h (by decide), fun _ => by linarith [mul_pos hc3 hu2]⟩
  · rw [f4]
    exact ⟨fun _ => by linarith [mul_pos hb4 (neg_pos.2 hu1)], fun h => absurd h (by decide)⟩
  · rw [f5]
    exact ⟨fun _ => by linarith [mul_nonneg ha5 hu0.le, mul_nonneg hb5 (neg_nonneg.2 hu1.le), mul_pos hc5 hu2],
      fun h => absurd h (by decide)⟩
  · rw [f6]
    exact ⟨fun h => absurd h (by decide), fun _ => mul_neg_of_pos_of_neg hP6 hu1⟩
  · rw [f7]
    exact ⟨fun h => absurd h (by decide), fun _ => mul_neg_of_pos_of_neg hP7 (by linarith [hr2, hu0, hu1])⟩
  · rw [f8]
    exact ⟨fun h => absurd h (by decide), fun _ => by linarith [mul_pos hc8 hu0]⟩

/-- The `g < 1` letter as an open-cell split view (strict facings). -/
private theorem k0s1_lt_cell (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0))
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (h5 : 1 ≤ oblX0 x 5) (hDK0 : k0DK x = 0)
    (hg1 : vmGa x < 1) : OpenCellSplit F := by
  obtain ⟨hbe, hal, hg0, v5, v2⟩ := k0s1_pre F hkJ hc hRA hdec hB3 hDK0
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  obtain ⟨P0, c0, hc0, hcP, f0⟩ := k0s1_f0 F hc hRA hdec hbe hal hg0
  obtain ⟨m1, n1, hm1, hmn, f1⟩ := k0s1_f1 F hc hRA hdec hbe hal
  obtain ⟨P2, hP2, f2⟩ := k0s1_f2 F hc hRA hdec hbe hal hg0
  obtain ⟨c3, hc3, f3⟩ := k0s1_f3 F
  obtain ⟨b4, hb4, f4⟩ := k0s1_f4 F
  obtain ⟨a5, b5, c5, ha5, hb5, hc5, hab5, f5⟩ := k0s1_f5 F hc hRA hdec hbe hal h4 h5
  obtain ⟨P6, hP6, f6⟩ := k0s1_f6 F hc hRA hdec hbe hal hg0
  obtain ⟨P7, hP7, f7⟩ := k0s1_f7 F hc hRA hdec hbe hal
  obtain ⟨c8, hc8, f8⟩ := k0s1_f8 F
  have hn1 : 0 < n1 := by linarith only [mul_pos hg0 hm1, hmn, hg0, hm1]
  have hX : ∀ i, x (ltC i) = x 4 + (ltY0 i • (x 0 - x 4) + ltY1 i • (x 3 - x 4) +
      ltY2 (vmGa x) i • (x 6 - x 4)) := by
    intro i
    rcases zm5_cases i with rfl | rfl | rfl | rfl | rfl
    · rw [ltC_0, ltY0_0, ltY1_0, ltY2_0 (vmGa x)]; linear_combination (norm := module) v2
    · rw [ltC_1, ltY0_1, ltY1_1, ltY2_1 (vmGa x)]; linear_combination (norm := module) v5
    · rw [ltC_2, ltY0_2, ltY1_2, ltY2_2 (vmGa x)]; module
    · rw [ltC_3, ltY0_3, ltY1_3, ltY2_3 (vmGa x)]; module
    · rw [ltC_4, ltY0_4, ltY1_4, ltY2_4 (vmGa x)]; module
  set g := vmGa x with hgdef
  set eA := x 0 - x 4 with heA
  set eB := x 3 - x 4 with heB
  set eC := x 6 - x 4 with heC
  have hAd : vmA x = ⟪eA, eA⟫ := rfl
  have hBd : vmB x = ⟪eB, eB⟫ := rfl
  have hCd : vmC x = ⟪eC, eC⟫ := rfl
  set u0 : ℝ := 1 / ⟪eA, eA⟫ with hu0d
  set τ : ℝ := ⟪eC, eC⟫ * ((1 - g) / (2 * ⟪eA, eA⟫)) with hτd
  set T : ℝ := 2 + (1 + g) * τ with hTd
  set u1 : ℝ := -T / ⟪eB, eB⟫ with hu1d
  set u2 : ℝ := -((1 - g) / (2 * ⟪eA, eA⟫)) with hu2d
  rw [hAd] at hA; rw [hBd] at hB; rw [hCd] at hC
  have hu0 : 0 < u0 := by positivity
  have hq : 0 < (1 - g) / (2 * ⟪eA, eA⟫) := div_pos (by linarith) (by positivity)
  have hu2 : 0 < -u2 := by rw [hu2d, neg_neg]; exact hq
  have hτ : 0 < τ := by rw [hτd]; exact mul_pos hC hq
  have hu1 : u1 < 0 := div_neg_of_neg_of_pos (by rw [hTd]; nlinarith only [hτ, hg1, hg0]) hB
  have hr4 : 0 < (1 - g) * u0 + u2 := by
    have : (1 - g) * u0 + u2 = (1 - g) / (2 * ⟪eA, eA⟫) := by rw [hu0d, hu2d]; field_simp; ring
    rw [this]; exact hq
  have hz0 : ⟪eA, eA⟫ * u0 = 1 := by rw [hu0d]; field_simp
  have hz1 : ⟪eB, eB⟫ * u1 = -T := by rw [hu1d]; field_simp
  have hz2 : ⟪eC, eC⟫ * u2 = -τ := by rw [hτd, hu2d]; ring
  clear_value u0 u1 u2 τ T g eA eB eC
  have hrows := k0s1_rows_frame (fun i => x (ltC i)) (x 4) eA eB eC hRA hAC hBC hA hB hC ltY0 ltY1
    (ltY2 g) hX u0 u1 u2 2 4 1 (k0s1_lt_rows _ _ _ u0 u1 u2 g T τ hg1 hg0 hτ hTd hz0 hz1 hz2 hu0 hu2 hr4)
  refine ⟨5, inferInstance, ltC, ltPat, u0 • eA + u1 • eB + u2 • eC, 2, 4, 1 * Split.det3 eA eB eC,
    by norm_num, by decide, by decide, ?_, by decide, by decide, hrows⟩
  have hq1 : 0 < u0 + u2 := by linarith only [mul_pos hg0 hu0, hr4, hg0, hu0]
  intro t
  rcases fin9_cases t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [f0]
    exact ⟨fun _ => by linarith only [mul_pos hc0 hq1, mul_pos (sub_pos.2 hcP) hu0, mul_pos (mul_pos hg0 hc0) (neg_pos.2 hu1), hc0, hq1, hcP, hu0, hg0, hu1],
      fun h => absurd h (by decide)⟩
  · rw [f1]
    exact ⟨fun _ => by linarith [mul_pos hm1 hq1, mul_pos hn1 (neg_pos.2 hu1)],
      fun h => absurd h (by decide)⟩
  · rw [f2]
    exact ⟨fun _ => mul_pos hP2 hu0, fun h => absurd h (by decide)⟩
  · rw [f3]
    exact ⟨fun _ => by linarith [mul_pos hc3 hu2], fun h => absurd h (by decide)⟩
  · rw [f4]
    exact ⟨fun _ => by linarith [mul_pos hb4 (neg_pos.2 hu1)], fun h => absurd h (by decide)⟩
  · rw [f5]
    have e := congrArg (fun r => r * u0) hab5
    exact ⟨fun _ => by linarith [mul_nonneg hb5 hu0.le, mul_nonneg hb5 (neg_nonneg.2 hu1.le), mul_pos hc5 hr4, e],
      fun h => absurd h (by decide)⟩
  · rw [f6]
    exact ⟨fun h => absurd h (by decide), fun _ => mul_neg_of_pos_of_neg hP6 hu1⟩
  · rw [f7]
    exact ⟨fun h => absurd h (by decide), fun _ => mul_neg_of_pos_of_neg hP7 (by linarith [mul_pos hg0 hu0, hu1, hu2])⟩
  · rw [f8]
    exact ⟨fun h => absurd h (by decide), fun _ => by linarith [mul_pos hc8 hu0]⟩

/-- The cover of the stratum `t = 1 ∧ k0DK x = 0 ∧ s = 1` of `K0AsmRest2` off `vmGa x = 1` (all `x = C / A`, no `xW` split):
a Split letter for `vmGa x < 1` and one for `1 < vmGa x` (RISK-OFFOB1-1201 K0 TIE s = 1 SPLIT SPEC).  `vmGa x = 1` is open. -/
theorem k0s1_close (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (h5 : 1 ≤ oblX0 x 5) (ht1 : t = 1) (hDK0 : k0DK x = 0) (hs1 : s = 1) (hg : vmGa x ≠ 1) :
    Gen.SplitAny F := by
  subst ht1 hs1
  rcases lt_or_gt_of_ne hg with h | h
  · exact splitAny_of_openCellSplit (k0s1_lt_cell F hkJ hc hRA hdec hB3 h4 h5 hDK0 h)
  · exact splitAny_of_openCellSplit (k0s1_gt_cell F hkJ hc hRA hdec hB3 h4 h5 hDK0 h)

end Cells

end Minimality.T24.OSpec
