module

public import Minimality.Type24OffOB1Res34
public import Minimality.Type24OffOB1J0LetG

/-!
# Type24OffOB1J0LetH

J0 letter j0res_vbcm_s: V_BC^- (a131_VBCm_4rim) with the facet-2 sign hypothesis C gamma (1 - s) + B n_C2 < 0 in place of 1 < s and n_C2 <= 0 (a strict generalization); closes 19 of 20 regime IV and 2 regime I in-piece RES faces (RISK-OFFOB1-1201 J0 IN-PIECE RES FACES).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! J0 IN-PIECE RES FACES, regime IV (and 2 regime I faces): `a131_VBCm_4rim` without the hypothesis `1 < s`
(scratch spec, nopert229/notes/RISK-OFFOB1-1201.md, section "J0 IN-PIECE RES FACES (2026-12-02)").  In the landed proof
`1 < s` is used by no step (the facet signs of the view `j0lbV` come from `hn2`, `hc0`, `hb1`, `ha5`, `hf6`). -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

set_option maxHeartbeats 4000000 in
theorem j0res_vfacets (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hf2 : vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s < 0)
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)))
    (hf6 : -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x) :
    ⟪F.N 0, j0lbV x⟫ < 0 ∧ ⟪F.N 1, j0lbV x⟫ < 0 ∧ ⟪F.N 2, j0lbV x⟫ < 0 ∧ ⟪F.N 3, j0lbV x⟫ < 0 ∧
    ⟪F.N 4, j0lbV x⟫ < 0 ∧ ⟪F.N 5, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 6, j0lbV x⟫ ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧
    ⟪F.N 8, j0lbV x⟫ = 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc h3 hd
  have ha4 := vm_a4_pos F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- f0
    have g : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    have c4 : F.f 0 (x 4) = oblX6 x 4 * F.f 0 (x 6) := by
      have e := fac_eval F 0 4
      rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
    have c5 : F.f 0 (x 5) = oblX6 x 5 * F.f 0 (x 6) := by
      have e := fac_eval F 0 5
      rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 0
    rw [F.zero 0 0 (by decide), c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) + vmB x * (1 - oblX6 x 4) := by nlinarith
    have eq : vmC x * (F.f 0 (x 3) - F.f 0 (x 4)) + vmB x * (F.f 0 (x 6) - F.f 0 (x 4)) =
        F.f 0 (x 6) * (vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) + vmB x * (1 - oblX6 x 4)) := by
      have hB' : F.f 0 (x 3) - F.f 0 (x 4) = F.f 0 (x 6) * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) := by
        rw [c4]; linear_combination (-1) * e5
      rw [c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f1
    have g : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    have c4 : F.f 1 (x 4) = oblX2 x 4 * F.f 1 (x 2) := by
      have e := fac_eval F 1 4
      rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
    have c5 : F.f 1 (x 5) = oblX2 x 5 * F.f 1 (x 2) := by
      have e := fac_eval F 1 5
      rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 1
    rw [F.zero 1 0 (by decide), c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) - vmB x * oblX2 x 4 := by nlinarith
    have hB' : F.f 1 (x 3) - F.f 1 (x 4) = F.f 1 (x 2) * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) := by
      rw [c4]; linear_combination (-1) * e5
    have eq : vmC x * (F.f 1 (x 3) - F.f 1 (x 4)) + vmB x * (F.f 1 (x 6) - F.f 1 (x 4)) =
        F.f 1 (x 2) * (vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) - vmB x * oblX2 x 4) := by
      rw [F.zero 1 6 (by decide), c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f2
    have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    have e5 := w_e5 F hd 2
    have e2 := w_e2 F hc h3 hd 2
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at e5
    rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2
    apply j0lb_vneg F
    have hP : 0 < -F.f 2 (x 4) := neg_pos.2 f4
    have hB' : F.f 2 (x 3) - F.f 2 (x 4) = (1 - s) * (-F.f 2 (x 4)) := by linarith
    have hh : vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) = (-F.f 2 (x 4)) * a131nC2 x s := by
      unfold a131nC2
      linear_combination (-1) * e2 - vmBe x * hB'
    have key : vmGa x * (vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4))) =
        (-F.f 2 (x 4)) * (vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s) := by
      linear_combination vmC x * vmGa x * hB' + vmB x * hh
    have : vmGa x * (vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4))) < 0 := by
      rw [key]
      exact mul_neg_of_pos_of_neg hP hf2
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hga.le hn]
  · -- f3
    have g : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
    apply j0lb_vneg F
    rw [F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
    nlinarith [mul_pos hB (neg_pos.2 g)]
  · -- f4
    have g : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    apply j0lb_vneg F
    rw [F.zero 4 6 (by decide), F.zero 4 4 (by decide)]
    nlinarith [mul_pos hC (neg_pos.2 g)]
  · -- f5
    have g : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    have c4 : F.f 5 (x 4) = oblX0 x 4 * F.f 5 (x 0) := by
      have e := fac_eval F 5 4
      rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
    have c5 : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by
      have e := fac_eval F 5 5
      rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 5
    rw [c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) - vmB x * oblX0 x 4 := by nlinarith
    have hB' : F.f 5 (x 3) - F.f 5 (x 4) =
        F.f 5 (x 0) * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) := by
      rw [c4]; linear_combination (-1) * e5
    have eq : vmC x * (F.f 5 (x 3) - F.f 5 (x 4)) + vmB x * (F.f 5 (x 6) - F.f 5 (x 4)) =
        F.f 5 (x 0) * (vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) - vmB x * oblX0 x 4) := by
      rw [F.zero 5 6 (by decide), c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f6
    have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
    have e5 := w_e5 F hd 6
    have e2 := w_e2 F hc h3 hd 6
    rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
    rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
    apply j0lb_vpos F
    have hP : 0 < -F.f 6 (x 4) := neg_pos.2 f4
    have hn := j0lb_f6nC (P := -F.f 6 (x 4)) (α := vmAl x) (β := vmBe x) (γ := vmGa x) (s := s) (t := t)
      (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
      (by linear_combination e5) (by linear_combination e2)
    have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
    have key : (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) =
        (-F.f 6 (x 4)) * (vmC x * ((s + t - 1) * vmGa x) +
          vmB x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x)) := by
      rw [F.zero 6 3 (by decide)]
      linear_combination vmB x * hn
    have hbr : 0 < vmC x * ((s + t - 1) * vmGa x) + vmB x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x) := by
      have h6' := hf6; unfold a131nC6 at h6'; linarith
    have : 0 < (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) := by
      rw [key]; exact mul_pos hP hbr
    exact (mul_pos_iff_of_pos_left hmg).1 this
  · -- f7
    have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
    apply j0lb_vpos F
    rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
    nlinarith [mul_pos hB (neg_pos.2 f4), mul_pos hC (neg_pos.2 f4)]
  · -- f8
    have e := j0lb_vpair F 8
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e
    have : ⟪F.N 8, j0lbV x⟫ * (vmB x * vmC x) = 0 := by rw [e]; ring
    exact (mul_eq_zero.1 this).resolve_right (mul_pos hB hC).ne'

theorem j0res_vbcm_s (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t)
        (ht1 : 1 < t) (hf2 : vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s < 0) (hbe : 1 ≤ t * vmBe x)
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)))
    (hf6 : -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := sub_pos.2 hst
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
    j0res_vfacets F hRA hd hm0 hf2 hc0 hb1 ha5 hf6
  obtain ⟨l52, l53, l36⟩ := j0lb_vlex F hRA hd ht1 hbe
  refine lexAny_of_view F j0lbLV (j0lbFrV x) j0lbRimV ({6, 7} : Finset (Fin 9))
    ({0, 1, 2, 3, 4, 5, 8} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (3, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos),
      (7, 0, .pos), (8, 0, .zero)]
    ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ [] trivial [] trivial [[(5, 2)], [(5, 3)], [(3, 6)]]
    ⟨l52, l53, l36⟩ (by decide)


end Minimality.T24.OSpec
