module
public import Minimality.Type24HoleStatement
public import Minimality.HiddenCapFree
public import Minimality.EdgePlane
public import Minimality.Type24BeltCell
public import Minimality.SplitEdgePlane
public import Minimality.EdgePlaneHidden
public import Minimality.Type24SplitFamily
public import Minimality.Type24LexEP
public import Minimality.Type24TwoCone

/-!
# `w_D` cell (`rD = ![0, 1, 2, 3, 6]`, vertices `4, 5` hidden, Carbon A84 Section 1)

* `FR1` (`wd_seven_facets`, `wd_cellAt_iff`, `hidden_in_rD_of_cell`, `WDCertAt`): automatic
  7-of-9 facet reduction at `wD x beta gamma = capView x (-1) (-beta) gamma` under `CbarIn x`,
  `beta > 0`, `gamma > 0`, `omega4 x * beta + gamma < 1`, and `HiddenInTriangles` for vertices
  `4` and `5` on `rD = ![0, 1, 2, 3, 6]` with `(U_D, D_D) = ({1, 5, 7}, {0, 2, 3, 4, 6, 8})`.
* `FR2`, `FR3`: the per-certificate leaves, `TwoConeResidue'''` and the `det3` frame lemmas were
  deleted (11-27 pass 2); `Type24Cell` (`wdCert_cellCert`) covers them.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.DeepC

namespace Minimality.T24.TwoCone

/-! ## FR1: Cell `(U_D, D_D)`, 7-facet reduction, and hidden vertices `4, 5` -/

/-- Rim `rD = ![0, 1, 2, 3, 6]` (reverse of `0.6.3.2.1`). -/
def rD : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 6]

theorem rD_inj : Function.Injective rD := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- Up facets `{1, 5, 7}` (`016, 126, 236 > 0`) of the `w_D` cell. -/
def U_D : Finset (Fin 9) := {1, 5, 7}

/-- View `w_D(x, β, γ) := capView x (-1) (-β) γ`. -/
noncomputable def wD (x : Fin 7 → ℝ³) (beta gamma : ℝ) : ℝ³ :=
  capView x (-1) (-beta) gamma

/-- Shared 3-facet hidden-vertex helper: if vertex `v` is coplanar with `(p0, p1)` on `t0`
(off `p2`), `(p1, p2)` on `t1` (off `p0`), and `(p2, p0)` on `t2` (off `p1`), and all three
facets satisfy `⟪F.N t, w⟫ < 0`, then `x v` lies strictly inside `(x p0, x p1, x p2)` or
`(x p0, x p2, x p1)` in `w^⊥`. -/
theorem hidden_of_three_facets {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {w : ℝ³}
    (v p0 p1 p2 : Fin 7) (t0 t1 t2 : Fin 9)
    (hv0 : v ∈ s0x_S24 t0) (hp00 : p0 ∈ s0x_S24 t0) (hp10 : p1 ∈ s0x_S24 t0) (hp20 : p2 ∉ s0x_S24 t0)
    (hv1 : v ∈ s0x_S24 t1) (hp11 : p1 ∈ s0x_S24 t1) (hp21 : p2 ∈ s0x_S24 t1) (hp01 : p0 ∉ s0x_S24 t1)
    (hv2 : v ∈ s0x_S24 t2) (hp22 : p2 ∈ s0x_S24 t2) (hp02 : p0 ∈ s0x_S24 t2) (hp12 : p1 ∉ s0x_S24 t2)
    (ht0 : ⟪F.N t0, w⟫ < 0) (ht1 : ⟪F.N t1, w⟫ < 0) (ht2 : ⟪F.N t2, w⟫ < 0) :
    ∃ p ∈ ({x p0, x p1, x p2} : Finset ℝ³),
      ∃ q ∈ ({x p0, x p1, x p2} : Finset ℝ³),
      ∃ r ∈ ({x p0, x p1, x p2} : Finset ℝ³),
      0 < Split.det3 (q - p) (r - p) w ∧ 0 < Split.det3 (q - p) (x v - p) w ∧
      0 < Split.det3 (r - q) (x v - q) w ∧ 0 < Split.det3 (p - r) (x v - r) w := by
  let e0 := x p0 - x v
  let e1 := x p1 - x v
  let e2 := x p2 - x v
  have hf_lt : ∀ (t : Fin 9) (q : Fin 7), v ∈ s0x_S24 t → q ∉ s0x_S24 t →
      ⟪F.N t, x q - x v⟫ < 0 := by
    intro t q hvt hq
    rw [F.inner_sub t q v, F.zero t v hvt, sub_zero]; exact F.neg t q hq
  have h0t0 : ⟪F.N t0, e0⟫ = 0 := by rw [F.inner_sub t0 p0 v, F.zero t0 p0 hp00, F.zero t0 v hv0, sub_self]
  have h1t0 : ⟪F.N t0, e1⟫ = 0 := by rw [F.inner_sub t0 p1 v, F.zero t0 p1 hp10, F.zero t0 v hv0, sub_self]
  have h1t1 : ⟪F.N t1, e1⟫ = 0 := by rw [F.inner_sub t1 p1 v, F.zero t1 p1 hp11, F.zero t1 v hv1, sub_self]
  have h2t1 : ⟪F.N t1, e2⟫ = 0 := by rw [F.inner_sub t1 p2 v, F.zero t1 p2 hp21, F.zero t1 v hv1, sub_self]
  have h2t2 : ⟪F.N t2, e2⟫ = 0 := by rw [F.inner_sub t2 p2 v, F.zero t2 p2 hp22, F.zero t2 v hv2, sub_self]
  have h0t2 : ⟪F.N t2, e0⟫ = 0 := by rw [F.inner_sub t2 p0 v, F.zero t2 p0 hp02, F.zero t2 v hv2, sub_self]
  have hne : Split.det3 e0 e1 e2 ≠ 0 := by
    have hcr : cross e0 e1 ≠ 0 := by
      intro h0
      have he0_ne : e0 ≠ 0 := by
        intro he0
        have hlt := hf_lt t1 p0 hv1 hp01
        change ⟪F.N t1, e0⟫ < 0 at hlt
        rw [he0, inner_zero_right] at hlt
        exact lt_irrefl 0 hlt
      have he1_span : ∃ c : ℝ, e1 = c • e0 := by
        have hid : ⟪e0, e0⟫ • e1 - ⟪e0, e1⟫ • e0 = 0 := by
          ext i; fin_cases i <;> dsimp
          · have hc1 := congrArg (fun u : ℝ³ => u 1) h0
            have hc2 := congrArg (fun u : ℝ³ => u 2) h0
            simp only [Split.cross_1, Split.cross_2, PiLp.zero_apply] at hc1 hc2
            simp only [Split.inner3]
            linear_combination -e0 1 * hc2 + e0 2 * hc1
          · have hc0 := congrArg (fun u : ℝ³ => u 0) h0
            have hc2 := congrArg (fun u : ℝ³ => u 2) h0
            simp only [Split.cross_0, Split.cross_2, PiLp.zero_apply] at hc0 hc2
            simp only [Split.inner3]
            linear_combination -e0 2 * hc0 + e0 0 * hc2
          · have hc0 := congrArg (fun u : ℝ³ => u 0) h0
            have hc1 := congrArg (fun u : ℝ³ => u 1) h0
            simp only [Split.cross_0, Split.cross_1, PiLp.zero_apply] at hc0 hc1
            simp only [Split.inner3]
            linear_combination -e0 0 * hc1 + e0 1 * hc0
        have hnn : ⟪e0, e0⟫ ≠ 0 := inner_self_ne_zero.mpr he0_ne
        refine ⟨⟪e0, e1⟫ / ⟪e0, e0⟫, ?_⟩
        have h1 : ⟪e0, e0⟫ • e1 = ⟪e0, e1⟫ • e0 := sub_eq_zero.mp hid
        calc e1 = (1 / ⟪e0, e0⟫) • (⟪e0, e0⟫ • e1) := by rw [smul_smul, one_div_mul_cancel hnn, one_smul]
          _ = (1 / ⟪e0, e0⟫) • (⟪e0, e1⟫ • e0) := by rw [h1]
          _ = (⟪e0, e1⟫ / ⟪e0, e0⟫) • e0 := by rw [smul_smul]; ring_nf
      obtain ⟨c, hc⟩ := he1_span
      have hlt2 := hf_lt t2 p1 hv2 hp12
      change ⟪F.N t2, e1⟫ < 0 at hlt2
      rw [hc, real_inner_smul_right, h0t2, mul_zero] at hlt2
      exact lt_irrefl 0 hlt2
    intro h0
    have horth : ∀ r : ℝ³, ⟪r, e0⟫ = 0 → ⟪r, e1⟫ = 0 → ⟪r, cross e0 e1⟫ = 0 → r = 0 := by
      intro r hr0 hr1 hrc
      have hid : ⟪cross e0 e1, cross e0 e1⟫ * ⟪r, r⟫ =
          ⟪r, e0⟫ * Split.det3 e1 (cross e0 e1) r - ⟪r, e1⟫ * Split.det3 e0 (cross e0 e1) r +
          ⟪r, cross e0 e1⟫ * Split.det3 e0 e1 r := by
        have hbin : Split.det3 e0 e1 (cross e0 e1) = ⟪cross e0 e1, cross e0 e1⟫ := by
          simp only [Split.det3, Split.inner3, Split.cross_0, Split.cross_1, Split.cross_2]
        rw [← hbin]
        simp only [Split.det3, Split.inner3]; ring
      rw [hr0, hr1, hrc, zero_mul, zero_mul, zero_mul, sub_zero, add_zero] at hid
      have hcc : ⟪cross e0 e1, cross e0 e1⟫ ≠ 0 := inner_self_ne_zero.mpr hcr
      exact inner_self_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hcc)
    have hNt0_ne : ⟪F.N t0, cross e0 e1⟫ ≠ 0 := by
      intro h0'
      have hN0 := horth (F.N t0) h0t0 h1t0 h0'
      have hlt := hf_lt t0 p2 hv0 hp20
      change ⟪F.N t0, e2⟫ < 0 at hlt
      rw [hN0, inner_zero_left] at hlt
      exact lt_irrefl 0 hlt
    have hprop0 : ⟪F.N t0, cross e0 e1⟫ • cross e0 e1 - ⟪cross e0 e1, cross e0 e1⟫ • F.N t0 = 0 :=
      horth _
        (by rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, h0t0, mul_zero,
          show ⟪cross e0 e1, e0⟫ = 0 by simp only [Split.inner3, Split.cross_0, Split.cross_1, Split.cross_2]; ring,
          mul_zero, sub_self])
        (by rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, h1t0, mul_zero,
          show ⟪cross e0 e1, e1⟫ = 0 by simp only [Split.inner3, Split.cross_0, Split.cross_1, Split.cross_2]; ring,
          mul_zero, sub_self])
        (by rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]; ring)
    have hdot := congrArg (fun u => ⟪u, e2⟫) hprop0
    rw [inner_zero_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hdot
    have hce2 : ⟪cross e0 e1, e2⟫ = Split.det3 e0 e1 e2 := by
      simp only [Split.inner3, Split.det3, Split.cross_0, Split.cross_1, Split.cross_2]
    rw [hce2, h0, mul_zero, zero_sub, neg_eq_zero] at hdot
    have hcc : ⟪cross e0 e1, cross e0 e1⟫ ≠ 0 := inner_self_ne_zero.mpr hcr
    have hN2 := (mul_eq_zero.mp hdot).resolve_left hcc
    have hlt := hf_lt t0 p2 hv0 hp20
    change ⟪F.N t0, e2⟫ < 0 at hlt
    exact hlt.ne hN2
  have hcross_eq : ∀ (t : Fin 9) (u1 u2 : ℝ³) (hu : ⟪F.N t, u1⟫ = 0) (hv : ⟪F.N t, u2⟫ = 0)
      (q0 : Fin 7) (hq0 : ⟪F.N t, x q0 - x v⟫ < 0)
      (hdq : Split.det3 u1 u2 (x q0 - x v) ≠ 0),
      Split.det3 u1 u2 w * ⟪F.N t, x q0 - x v⟫ = Split.det3 u1 u2 (x q0 - x v) * ⟪F.N t, w⟫ := by
    intro t u1 u2 hu hv q0 hq0 hdq
    have hcr : cross u1 u2 ≠ 0 := by
      intro hc0
      apply hdq
      rw [Split.det3_eq_minimality, det3, hc0, inner_zero_left]
    have horth : ∀ r : ℝ³, ⟪r, u1⟫ = 0 → ⟪r, u2⟫ = 0 → ⟪r, cross u1 u2⟫ = 0 → r = 0 := by
      intro r hru hrv hrc
      have hid : ⟪cross u1 u2, cross u1 u2⟫ * ⟪r, r⟫ =
          ⟪r, u1⟫ * Split.det3 u2 (cross u1 u2) r - ⟪r, u2⟫ * Split.det3 u1 (cross u1 u2) r +
          ⟪r, cross u1 u2⟫ * Split.det3 u1 u2 r := by
        have hbin : Split.det3 u1 u2 (cross u1 u2) = ⟪cross u1 u2, cross u1 u2⟫ := by
          simp only [Split.det3, Split.inner3, Split.cross_0, Split.cross_1, Split.cross_2]
        rw [← hbin]
        simp only [Split.det3, Split.inner3]; ring
      rw [hru, hrv, hrc, zero_mul, zero_mul, zero_mul, sub_zero, add_zero] at hid
      have hcc : ⟪cross u1 u2, cross u1 u2⟫ ≠ 0 := inner_self_ne_zero.mpr hcr
      exact inner_self_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hcc)
    have hprop : ⟪F.N t, cross u1 u2⟫ • cross u1 u2 - ⟪cross u1 u2, cross u1 u2⟫ • F.N t = 0 :=
      horth _
        (by rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hu, mul_zero,
          show ⟪cross u1 u2, u1⟫ = 0 by simp only [Split.inner3, Split.cross_0, Split.cross_1, Split.cross_2]; ring,
          mul_zero, sub_self])
        (by rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hv, mul_zero,
          show ⟪cross u1 u2, u2⟫ = 0 by simp only [Split.inner3, Split.cross_0, Split.cross_1, Split.cross_2]; ring,
          mul_zero, sub_self])
        (by rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]; ring)
    have h1 := congrArg (fun r => ⟪r, x q0 - x v⟫) hprop
    have h2 := congrArg (fun r => ⟪r, w⟫) hprop
    rw [inner_zero_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at h1 h2
    have hd1 : ⟪cross u1 u2, x q0 - x v⟫ = Split.det3 u1 u2 (x q0 - x v) := by
      simp only [Split.inner3, Split.det3, Split.cross_0, Split.cross_1, Split.cross_2]
    have hd2 : ⟪cross u1 u2, w⟫ = Split.det3 u1 u2 w := by
      simp only [Split.inner3, Split.det3, Split.cross_0, Split.cross_1, Split.cross_2]
    rw [hd1] at h1; rw [hd2] at h2
    have hcc : ⟪cross u1 u2, cross u1 u2⟫ ≠ 0 := inner_self_ne_zero.mpr hcr
    have h01 : ⟪F.N t, cross u1 u2⟫ * Split.det3 u1 u2 (x q0 - x v) =
        ⟪cross u1 u2, cross u1 u2⟫ * ⟪F.N t, x q0 - x v⟫ := sub_eq_zero.mp h1
    have h02 : ⟪F.N t, cross u1 u2⟫ * Split.det3 u1 u2 w =
        ⟪cross u1 u2, cross u1 u2⟫ * ⟪F.N t, w⟫ := sub_eq_zero.mp h2
    have hmul : ⟪cross u1 u2, cross u1 u2⟫ * (Split.det3 u1 u2 w * ⟪F.N t, x q0 - x v⟫) =
        ⟪cross u1 u2, cross u1 u2⟫ * (Split.det3 u1 u2 (x q0 - x v) * ⟪F.N t, w⟫) := by
      calc ⟪cross u1 u2, cross u1 u2⟫ * (Split.det3 u1 u2 w * ⟪F.N t, x q0 - x v⟫)
          = Split.det3 u1 u2 w * (⟪cross u1 u2, cross u1 u2⟫ * ⟪F.N t, x q0 - x v⟫) := by ring
        _ = Split.det3 u1 u2 w * (⟪F.N t, cross u1 u2⟫ * Split.det3 u1 u2 (x q0 - x v)) := by rw [← h01]
        _ = (⟪F.N t, cross u1 u2⟫ * Split.det3 u1 u2 w) * Split.det3 u1 u2 (x q0 - x v) := by ring
        _ = (⟪cross u1 u2, cross u1 u2⟫ * ⟪F.N t, w⟫) * Split.det3 u1 u2 (x q0 - x v) := by rw [h02]
        _ = ⟪cross u1 u2, cross u1 u2⟫ * (Split.det3 u1 u2 (x q0 - x v) * ⟪F.N t, w⟫) := by ring
    exact mul_left_cancel₀ hcc hmul
  have hd01 : Split.det3 e0 e1 w * ⟪F.N t0, e2⟫ = Split.det3 e0 e1 e2 * ⟪F.N t0, w⟫ :=
    hcross_eq t0 e0 e1 h0t0 h1t0 p2 (hf_lt t0 p2 hv0 hp20) hne
  have hne12 : Split.det3 e1 e2 e0 ≠ 0 := by
    rwa [show Split.det3 e1 e2 e0 = Split.det3 e0 e1 e2 by simp only [Split.det3]; ring]
  have hd12 : Split.det3 e1 e2 w * ⟪F.N t1, e0⟫ = Split.det3 e1 e2 e0 * ⟪F.N t1, w⟫ :=
    hcross_eq t1 e1 e2 h1t1 h2t1 p0 (hf_lt t1 p0 hv1 hp01) hne12
  have hne20 : Split.det3 e2 e0 e1 ≠ 0 := by
    rwa [show Split.det3 e2 e0 e1 = Split.det3 e0 e1 e2 by simp only [Split.det3]; ring]
  have hd20 : Split.det3 e2 e0 w * ⟪F.N t2, e1⟫ = Split.det3 e2 e0 e1 * ⟪F.N t2, w⟫ :=
    hcross_eq t2 e2 e0 h2t2 h0t2 p1 (hf_lt t2 p1 hv2 hp12) hne20
  have heq12 : Split.det3 e1 e2 e0 = Split.det3 e0 e1 e2 := by
    simp only [Split.det3]; ring
  have heq20 : Split.det3 e2 e0 e1 = Split.det3 e0 e1 e2 := by
    simp only [Split.det3]; ring
  have hlt_t0 : ⟪F.N t0, e2⟫ < 0 := hf_lt t0 p2 hv0 hp20
  have hlt_t1 : ⟪F.N t1, e0⟫ < 0 := hf_lt t1 p0 hv1 hp01
  have hlt_t2 : ⟪F.N t2, e1⟫ < 0 := hf_lt t2 p1 hv2 hp12
  have hsum : Split.det3 e0 e1 w + Split.det3 e1 e2 w + Split.det3 e2 e0 w =
      Split.det3 (x p1 - x p0) (x p2 - x p0) w := by
    dsimp only [e0, e1, e2]
    simp only [Split.det3, PiLp.sub_apply]; ring
  have hp0m : x p0 ∈ ({x p0, x p1, x p2} : Finset ℝ³) := by simp
  have hp1m : x p1 ∈ ({x p0, x p1, x p2} : Finset ℝ³) := by simp
  have hp2m : x p2 ∈ ({x p0, x p1, x p2} : Finset ℝ³) := by simp
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have h01 : Split.det3 e0 e1 w < 0 := by nlinarith
    have h12 : Split.det3 e1 e2 w < 0 := by rw [heq12] at hd12; nlinarith
    have h20 : Split.det3 e2 e0 w < 0 := by rw [heq20] at hd20; nlinarith
    refine ⟨x p0, hp0m, x p2, hp2m, x p1, hp1m, ?_, ?_, ?_, ?_⟩
    · have : Split.det3 (x p2 - x p0) (x p1 - x p0) w = -(Split.det3 (x p1 - x p0) (x p2 - x p0) w) := by
        simp only [Split.det3, PiLp.sub_apply]; ring
      linarith
    · have : Split.det3 (x p2 - x p0) (x v - x p0) w = -(Split.det3 e2 e0 w) := by
        dsimp only [e0, e2]; simp only [Split.det3, PiLp.sub_apply]; ring
      linarith
    · have : Split.det3 (x p1 - x p2) (x v - x p2) w = -(Split.det3 e1 e2 w) := by
        dsimp only [e1, e2]; simp only [Split.det3, PiLp.sub_apply]; ring
      linarith
    · have : Split.det3 (x p0 - x p1) (x v - x p1) w = -(Split.det3 e0 e1 w) := by
        dsimp only [e0, e1]; simp only [Split.det3, PiLp.sub_apply]; ring
      linarith
  · have h01 : 0 < Split.det3 e0 e1 w := by nlinarith
    have h12 : 0 < Split.det3 e1 e2 w := by rw [heq12] at hd12; nlinarith
    have h20 : 0 < Split.det3 e2 e0 w := by rw [heq20] at hd20; nlinarith
    refine ⟨x p0, hp0m, x p1, hp1m, x p2, hp2m, by linarith, ?_, ?_, ?_⟩
    · have : Split.det3 (x p1 - x p0) (x v - x p0) w = Split.det3 e0 e1 w := by
        dsimp only [e0, e1]; simp only [Split.det3, PiLp.sub_apply]; ring
      linarith
    · have : Split.det3 (x p2 - x p1) (x v - x p1) w = Split.det3 e1 e2 w := by
        dsimp only [e1, e2]; simp only [Split.det3, PiLp.sub_apply]; ring
      linarith
    · have : Split.det3 (x p0 - x p2) (x v - x p2) w = Split.det3 e2 e0 w := by
        dsimp only [e0, e2]; simp only [Split.det3, PiLp.sub_apply]; ring
      linarith

/-! ## FR2: `w_D` leaf, `π_24` twin, hole facts, and `TwoConeResidue'''` -/

/-! ## FR3: Rim determinants on `rD = ![0, 1, 2, 3, 6]`, edge `6 → 0` -/

/-! ## FS1: `w_D6` cell (`rD6 = ![0, 1, 2, 3, 4, 6]`, vertex `5` hidden) -/

/-- Rim `rD6 = ![0, 1, 2, 3, 4, 6]` (reverse of `0.6.4.3.2.1`). -/
def rD6 : ZMod 6 → Fin 7 := ![0, 1, 2, 3, 4, 6]

theorem rD6_inj : Function.Injective rD6 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- Up facets `{1, 5, 7, 8}` (`016, 126, 236, 346 > 0`) of the `w_D6` cell. -/
def U_D6 : Finset (Fin 9) := {1, 5, 7, 8}

end Minimality.T24.TwoCone
