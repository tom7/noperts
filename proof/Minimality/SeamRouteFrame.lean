module

public import Minimality.SeamRouteLits
public import Minimality.HeadLeafR
public import Minimality.K02General
public import Minimality.TailLam2Neg

@[expose] public section

set_option autoImplicit false

namespace Minimality.SeamRoute3

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.MidQuad
  Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly
  Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0 Minimality.MidG0Seam
  Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet

/-! ### Pure real algebra -/

/-- `a6 = det (Y4 - Y0, Y5 - Y0, Y6 - Y0)`. -/
def A6 (a b c d e f : ℝ) : ℝ := (a + c - 1) * e - b * (d + f - 1)

/-- `Delta_v = e (p + r) - (q - 1)(d + f - 1) = s a6 + (d + e + f - 1)` (no hypothesis). -/
theorem Dv_eq {a b c d e f s t p q r : ℝ} (hp : p = 1 + s * (a - 1) + t * (d - 1))
    (hq : q = s * b + t * e) (hr : r = s * c + t * f) :
    e * (p + r) - (q - 1) * (d + f - 1) = s * A6 a b c d e f + (d + e + f - 1) := by
  subst hp hq hr; unfold A6; ring

/-! ### Frame glue -/

theorem coords3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    frameY x 1 0 2 6 3 0 = 1 + s * (frameY x 1 0 2 6 4 0 - 1) + t * (frameY x 1 0 2 6 5 0 - 1) ∧
    frameY x 1 0 2 6 3 1 = s * frameY x 1 0 2 6 4 1 + t * frameY x 1 0 2 6 5 1 ∧
    frameY x 1 0 2 6 3 2 = s * frameY x 1 0 2 6 4 2 + t * frameY x 1 0 2 6 5 2 := by
  have H := facts_of_fac F hs ht hx3
  have hx := H.hx3
  have e0 := congrFun hx 0
  have e1 := congrFun hx 1
  have e2 := congrFun hx 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at e0 e1 e2
  simp at e0 e1 e2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem gdet_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    gdet x = frameY x 1 0 2 6 4 1 * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 2)
      - (frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1) * (frameY x 1 0 2 6 3 1 - 1) := by
  have H := facts_of_fac F hs ht hx3
  unfold gdet
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
  simp
  ring

theorem facts_poly {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < A6 (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) ∧
    0 < Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0 := by
  constructor
  · have h := H.a6
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6] at h
    simp at h
    unfold A6; nlinarith [h]
  · have h := H.f1
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY2] at h
    simp at h
    nlinarith [h]

theorem fF34_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2))) :
    0 < ⟪F.N 5, x 4 - x 3⟫ := by
  have hE := frameE_det_ne F
  have D := fd_of F hx3
  obtain ⟨c1, c2, c3⟩ := coords3 F (by linarith) ht hx3
  have hp : frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0 := by
    by_contra h
    push Not at h
    refine hS ⟨h, ?_, ?_, Or.inr ?_⟩
    · nlinarith [mul_pos (sub_pos.2 hs) D.hb, mul_pos ht D.he]
    · nlinarith [mul_pos (sub_pos.2 hs) D.hc, mul_pos ht D.hf]
    · nlinarith [mul_pos (sub_pos.2 hs) D.hc, mul_pos ht D.hf]
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have e : ∀ v, F.f 5 (x v) = oblX0 x v * F.f 5 (x 0) := by
    intro v
    rw [Minimality.T24.M4.fac_eval F 5 v, F.zero 5 1 (by decide), F.zero 5 2 (by decide),
      F.zero 5 6 (by decide)]
    ring
  rw [F.inner_sub, e 4, e 3, ← (Minimality.HeadLeafR.eo hE 4).1, ← (Minimality.HeadLeafR.eo hE 3).1]
  nlinarith [mul_pos (sub_pos.2 hp) (neg_pos.2 h0)]

/-! ### Satisfiability: the derived inequalities at `xe` (`s = 26/25`, `t = 56/25`) -/

end Minimality.SeamRoute3
