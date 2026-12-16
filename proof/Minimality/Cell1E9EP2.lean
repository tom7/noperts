import Minimality.Cell1E9EP
import Minimality.SideAWire

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E9EP

namespace Minimality.Cell1E9EP2

variable {x : Fin 7 → ℝ³}

/-- the rim test `cr` in the oblique coordinates of `x` -/
noncomputable def crO (x : Fin 7 → ℝ³) (w0 w1 w2 : ℝ) (A B m : Fin 7) : ℝ :=
  cr (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) w0 w1 w2 A B m

theorem det_crO (F : S0xFac 9 s0x_S24 x) (A B m : Fin 7) (w0 w1 w2 : ℝ) :
    Split.det3 (x B - x A) (x m - x A) (capView x w0 w1 w2) = det24 x * crO x w0 w1 w2 A B m := by
  rw [det_edge F, crimF_obl F]; rfl

theorem crO_cyc (x : Fin 7 → ℝ³) (w0 w1 w2 : ℝ) (A B m : Fin 7) :
    crO x w0 w1 w2 A B m = crO x w0 w1 w2 B m A := by
  simp only [crO, cr, crimF, cd3]; ring

theorem crO_swap (x : Fin 7 → ℝ³) (w0 w1 w2 : ℝ) (A B m : Fin 7) :
    crO x w0 w1 w2 A B m = - crO x w0 w1 w2 A m B := by
  simp only [crO, cr, crimF, cd3]; ring

theorem crO_smul (x : Fin 7 → ℝ³) (σ w0 w1 w2 : ℝ) (A B m : Fin 7) :
    crO x (σ * w0) (σ * w1) (σ * w2) A B m = σ * crO x w0 w1 w2 A B m := by
  simp only [crO, cr, crimF, cd3]; ring

theorem crO_eps (x : Fin 7 → ℝ³) (o3 Z ε : ℝ) (A B m : Fin 7) :
    crO x 1 (o3 - Z + ε) Z A B m = crO x 1 (o3 - Z) Z A B m + ε * crO x 0 1 0 A B m := by
  simp only [crO, cr, crimF, cd3]; ring

/-- edge `{0,6}` separates `2` from `4` in the projection when `cr 0 2 6 > 0` and `cr 6 4 0 > 0`:
neither orientation of `0 -> 6` can be an edge of a strict rim, at any view `σ w`. -/
theorem no_edge06 (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 σ : ℝ)
    (h26 : 0 < crO x w0 w1 w2 0 2 6) (h640 : 0 < crO x w0 w1 w2 6 4 0) :
    ¬ (0 < Split.det3 (x 6 - x 0) (x 2 - x 0) (capView x (σ * w0) (σ * w1) (σ * w2)) ∧
        0 < Split.det3 (x 6 - x 0) (x 4 - x 0) (capView x (σ * w0) (σ * w1) (σ * w2))) ∧
    ¬ (0 < Split.det3 (x 0 - x 6) (x 2 - x 6) (capView x (σ * w0) (σ * w1) (σ * w2)) ∧
        0 < Split.det3 (x 0 - x 6) (x 4 - x 6) (capView x (σ * w0) (σ * w1) (σ * w2))) := by
  have key : ∀ D c1 c2 : ℝ, 0 < c1 → 0 < c2 → ¬ (0 < D * -c1 ∧ 0 < D * c2) ∧ ¬ (0 < D * c1 ∧ 0 < D * -c2) := by
    intro D c1 c2 h1 h2
    have := mul_pos h1 h2
    constructor <;> rintro ⟨u1, u2⟩ <;> nlinarith [mul_pos u1 u2, mul_nonneg (sq_nonneg D) this.le]
  obtain ⟨k1, k2⟩ := key (det24 x * σ) _ _ h26 h640
  constructor
  · rintro ⟨u1, u2⟩
    rw [det_crO F, crO_smul, crO_swap x w0 w1 w2 0 6 2] at u1
    rw [det_crO F, crO_smul, crO_cyc x w0 w1 w2 0 6 4] at u2
    exact k1 ⟨by linarith, by linarith⟩
  · rintro ⟨u1, u2⟩
    rw [det_crO F, crO_smul, crO_cyc x w0 w1 w2 6 0 2] at u1
    rw [det_crO F, crO_smul, crO_swap x w0 w1 w2 6 0 4] at u2
    exact k2 ⟨by linarith, by linarith⟩

def lab0625 : ZMod 4 → Fin 7 := ![0, 6, 2, 5]
def lab0526 : ZMod 4 → Fin 7 := ![0, 5, 2, 6]

theorem not_strict_of_edge06 (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 σ : ℝ)
    (h26 : 0 < crO x w0 w1 w2 0 2 6) (h640 : 0 < crO x w0 w1 w2 6 4 0) :
    ¬ Split.StrictRimN x (capView x (σ * w0) (σ * w1) (σ * w2)) lab0625 ∧
    ¬ Split.StrictRimN x (capView x (σ * w0) (σ * w1) (σ * w2)) lab0526 := by
  obtain ⟨n1, n2⟩ := no_edge06 F w0 w1 w2 σ h26 h640
  constructor
  · intro h
    have e0 : lab0625 0 = 0 := by decide
    have e1 : lab0625 (0 + 1) = 6 := by decide
    have q1 := h 2 0 (by decide) (by decide)
    have q2 := h 4 0 (by decide) (by decide)
    rw [e0, e1] at q1 q2
    exact n1 ⟨q1, q2⟩
  · intro h
    have e0 : lab0526 3 = 6 := by decide
    have e1 : lab0526 (3 + 1) = 0 := by decide
    have q1 := h 2 3 (by decide) (by decide)
    have q2 := h 4 3 (by decide) (by decide)
    rw [e0, e1] at q1 q2
    exact n2 ⟨q1, q2⟩

/-- At the E9'_EP view family `w'(ε) = (1, o3 - z*, z*) + ε e1`, `z* = F1a/Dd`: when the `V2` row
`crow 6 4 0` is positive (`z* < z_V2`), `0-6-2-5` (either orientation, any scaling of the view) is never a
strict rim, for all small `ε > 0`. -/
theorem rim0625_not_strict (F : S0xFac 9 s0x_S24 x) (ho3 : 0 < omega3 x) (hD : 0 < Dd x)
    (r1 : 0 < crow x 6 4 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ σ : ℝ,
      ¬ Split.StrictRimN x (capView x (σ * 1) (σ * (omega3 x - F1a x / Dd x + ε)) (σ * (F1a x / Dd x))) lab0625 ∧
      ¬ Split.StrictRimN x (capView x (σ * 1) (σ * (omega3 x - F1a x / Dd x + ε)) (σ * (F1a x / Dd x))) lab0526 := by
  have hr := row_pos hD _ _ _ r1
  have h640 : 0 < crO x 1 (omega3 x - F1a x / Dd x) (F1a x / Dd x) 6 4 0 := hr
  filter_upwards [ev_pos_aff _ (crO x 0 1 0 6 4 0) h640, self_mem_nhdsWithin] with ε h1 h2
  have hε : 0 < ε := h2
  intro σ
  refine not_strict_of_edge06 F 1 (omega3 x - F1a x / Dd x + ε) (F1a x / Dd x) σ ?_ ?_
  · rw [crO_eps]
    have : crO x 1 (omega3 x - F1a x / Dd x) (F1a x / Dd x) 0 2 6 = 1 + omega3 x := v026 _ _ _ _ _ _ _ _ _ _ _
    have h2 : crO x 0 1 0 0 2 6 = 1 := by
      simp [crO, cr, crimF, cd3, xi0, xi1, xi2]
    rw [this, h2]; linarith
  · rw [crO_eps]; exact h1

/-- Facet `046` (index 4) at a cone view, against the V2 test: `b * <N_046, w> = - m * cr 6 4 0`
with `m = -f_046(x1) > 0`.  So at the view `w = (1, o3 - z, z)` itself, facet `046` is positive iff `cr 6 4 0 < 0`
iff `z > z_V2`: the sign claimed in A554 sec. 1 (`046 : b (o4+1)(z_V2 - z*) > 0`) is reversed. -/
theorem facet046_eq (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 : ℝ) :
    oblX2 x 4 * ⟪F.N 4, capView x w0 w1 w2⟫ = F.f 4 (x 1) * crO x w0 w1 w2 6 4 0 := by
  have hz0 := F.zero 4 0 (by decide)
  have hz4 := F.zero 4 4 (by decide)
  have hz6 := F.zero 4 6 (by decide)
  have ev := T24.M4.fac_eval F 4 4
  have i0 := F.inner_sub 4 0 1
  have i2 := F.inner_sub 4 2 1
  have i6 := F.inner_sub 4 6 1
  have ex : ⟪F.N 4, capView x w0 w1 w2⟫ =
      w0 * ⟪F.N 4, x 0 - x 1⟫ + w1 * ⟪F.N 4, x 2 - x 1⟫ + w2 * ⟪F.N 4, x 6 - x 1⟫ := by
    simp only [capView, inner_add_right, real_inner_smul_right]
  rw [ex, i0, i2, i6, hz0, hz6]
  rw [hz4, hz0, hz6] at ev
  simp only [crO, cr, crimF, cd3, xi0, xi1, xi2]
  simp
  linear_combination (-w1) * ev

theorem facet046_neg_of_V2 (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 : ℝ)
    (h640 : 0 < crO x w0 w1 w2 6 4 0) : ⟪F.N 4, capView x w0 w1 w2⟫ < 0 := by
  have hb : 0 < oblX2 x 4 := (T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
  have hf : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have := facet046_eq F w0 w1 w2
  have h2 : oblX2 x 4 * ⟪F.N 4, capView x w0 w1 w2⟫ < 0 := by rw [this]; exact mul_neg_of_neg_of_pos hf h640
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hb.le hc]

end Minimality.Cell1E9EP2
