module

public import Minimality.Type24OffOB1K0Close2

/-!
# Type24OffOB1K0RA4063

ResK0K leaf T2: lexAny_of_v4063_ra. View 4:063 = lex(x0-x4, x6-x4, x3-x4) at vertex 4, rim (0,6,3,5), U = {0,1,2,5,6,7}, Dn = {3,4,8}. Orthogonality from K0Ch64 and hRA; e_B = x3-x4 = (1-s-t)e_A + t(x5-x4) gives t<x5-x4,e_A> = (s+t-1)|e_A|^2 > 0. Lex facts z3<z6<z0, z6<z5 follow from the first two coordinates. Facet 5 sign from fac_eval with a4 > 1; facet 6 from the Radon identity x3-x5 = (1-t)(x0-x5)+s(x4-x0) and t > 1; facet 7 from h7. Facets 0,1,2,3,4,8 come from membership. (workflow k0-leaves-v2: haiku:PROVED).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

theorem v4063_eq_of (u w e : ℝ³) (h : ⟪u - w, e⟫ = 0) : ⟪u, e⟫ = ⟪w, e⟫ := by
  rw [inner_sub_left] at h; linarith

theorem v4063_eq_of' (u w e : ℝ³) (h : ⟪e, u - w⟫ = 0) : ⟪u, e⟫ = ⟪w, e⟫ := by
  rw [real_inner_comm] at h; exact v4063_eq_of u w e h

theorem v4063_vec1 {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 3 - x 4 = (1 - s - t) • (x 0 - x 4) + t • (x 5 - x 4) := by
  rw [show x 3 - x 4 = (x 3 - x 0) + (x 0 - x 4) by abel, hdec]; module

theorem v4063_vec5 {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 3 - x 5 = (1 - t) • (x 0 - x 5) + s • (x 4 - x 0) := by
  rw [show x 3 - x 5 = (x 3 - x 0) + (x 0 - x 5) by abel, hdec]; module

theorem v4063_fA5 (F : S0xFac 9 s0x_S24 x) (h4 : 1 < oblX0 x 4) : 0 < ⟪F.N 5, x 0 - x 4⟫ := by
  have e4 := fac_eval F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e4
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  rw [← F.hN 5 (x 0) (x 4), e4]
  nlinarith [mul_pos (sub_pos.2 h4) (neg_pos.2 h0)]

theorem v4063_fA6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht1 : 1 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 0 < ⟪F.N 6, x 0 - x 4⟫ := by
  have hv := v4063_vec5 (x := x) hdec
  have e3 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    have h := F.hN 6 (x 3) (x 5)
    rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide), sub_self] at h
    exact h.symm
  have e1 : ⟪F.N 6, x 0 - x 5⟫ = F.f 6 (x 0) := by
    have h := F.hN 6 (x 0) (x 5)
    rw [F.zero 6 5 (by decide), sub_zero] at h
    exact h.symm
  have e2 : ⟪F.N 6, x 4 - x 0⟫ = -⟪F.N 6, x 0 - x 4⟫ := by
    rw [← inner_neg_right, neg_sub]
  have e5 : ⟪F.N 6, x 3 - x 5⟫ = (1 - t) * ⟪F.N 6, x 0 - x 5⟫ + s * ⟪F.N 6, x 4 - x 0⟫ := by
    rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [e1, e3, e2] at e5
  have h6 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have key : s * ⟪F.N 6, x 0 - x 4⟫ = (t - 1) * (-F.f 6 (x 0)) := by linear_combination e5
  have hp : 0 < s * ⟪F.N 6, x 0 - x 4⟫ := by
    rw [key]; exact mul_pos (sub_pos.2 ht1) (neg_pos.2 h6)
  by_contra hc
  have hG := not_lt.1 hc
  nlinarith [mul_nonneg hs.le (neg_nonneg.2 hG)]

theorem v4063_fA7 (F : S0xFac 9 s0x_S24 x) (h7 : F.f 7 (x 4) < F.f 7 (x 0)) :
    0 < ⟪F.N 7, x 0 - x 4⟫ := by
  rw [← F.hN 7 (x 0) (x 4)]; linarith

theorem v4063_lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) :
    LexLt3 (lexZ F ![.pair 0 4, .pair 6 4, .pair 3 4] (![0, 0, 0] : Fin 3 → ℝ³) 3)
      (lexZ F ![.pair 0 4, .pair 6 4, .pair 3 4] (![0, 0, 0] : Fin 3 → ℝ³) 6) ∧
    LexLt3 (lexZ F ![.pair 0 4, .pair 6 4, .pair 3 4] (![0, 0, 0] : Fin 3 → ℝ³) 6)
      (lexZ F ![.pair 0 4, .pair 6 4, .pair 3 4] (![0, 0, 0] : Fin 3 → ℝ³) 0) ∧
    LexLt3 (lexZ F ![.pair 0 4, .pair 6 4, .pair 3 4] (![0, 0, 0] : Fin 3 → ℝ³) 6)
      (lexZ F ![.pair 0 4, .pair 6 4, .pair 3 4] (![0, 0, 0] : Fin 3 → ℝ³) 5) := by
  have hc' : ⟪x 6 - x 4, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 4, x 5 - x 0⟫ = 0 := hc
  have hA : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hC : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hCA : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, hc'.1, neg_zero]
  have hCx5 : ⟪x 6 - x 4, x 5 - x 4⟫ = 0 := by
    rw [show x 5 - x 4 = (x 5 - x 0) + (x 0 - x 4) by abel, inner_add_right, hc'.2, hCA, add_zero]
  have vec1 := v4063_vec1 (x := x) hdec
  have hCB : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by
    rw [vec1, inner_add_right, real_inner_smul_right, real_inner_smul_right, hCA, hCx5]; ring
  have e : ⟪x 0 - x 4, x 3 - x 4⟫ = (1 - s - t) * ⟪x 0 - x 4, x 0 - x 4⟫ + t * ⟪x 0 - x 4, x 5 - x 4⟫ := by
    rw [vec1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have ha5 : t * ⟪x 0 - x 4, x 5 - x 4⟫ = (s + t - 1) * ⟪x 0 - x 4, x 0 - x 4⟫ := by
    linear_combination hRA - e
  have hp5 : 0 < ⟪x 0 - x 4, x 5 - x 4⟫ := by
    nlinarith [mul_pos (sub_pos.2 hst) hA, ht]
  have c3 : ⟪x 3, x 6 - x 4⟫ = ⟪x 4, x 6 - x 4⟫ := v4063_eq_of' _ _ _ hCB
  have c6 : ⟪x 6, x 6 - x 4⟫ = ⟪x 4, x 6 - x 4⟫ + ⟪x 6 - x 4, x 6 - x 4⟫ := by
    have h : ⟪x 6 - x 4, x 6 - x 4⟫ = ⟪x 6, x 6 - x 4⟫ - ⟪x 4, x 6 - x 4⟫ := by rw [inner_sub_left]
    linarith
  have a3 : ⟪x 3, x 0 - x 4⟫ = ⟪x 4, x 0 - x 4⟫ := v4063_eq_of' _ _ _ hRA
  have a6 : ⟪x 6, x 0 - x 4⟫ = ⟪x 4, x 0 - x 4⟫ := v4063_eq_of _ _ _ hCA
  have a0 : ⟪x 0, x 0 - x 4⟫ = ⟪x 4, x 0 - x 4⟫ + ⟪x 0 - x 4, x 0 - x 4⟫ := by
    have h : ⟪x 0 - x 4, x 0 - x 4⟫ = ⟪x 0, x 0 - x 4⟫ - ⟪x 4, x 0 - x 4⟫ := by rw [inner_sub_left]
    linarith
  have a5 : ⟪x 5, x 0 - x 4⟫ = ⟪x 4, x 0 - x 4⟫ + ⟪x 0 - x 4, x 5 - x 4⟫ := by
    have h : ⟪x 5 - x 4, x 0 - x 4⟫ = ⟪x 5, x 0 - x 4⟫ - ⟪x 4, x 0 - x 4⟫ := by rw [inner_sub_left]
    have hcm := real_inner_comm (x 0 - x 4) (x 5 - x 4)
    linarith
  have c0 : ⟪x 0, x 6 - x 4⟫ = ⟪x 4, x 6 - x 4⟫ := v4063_eq_of' _ _ _ hCA
  refine ⟨?_, ?_, ?_⟩
  · show LexLt3 (⟪x 3, x 0 - x 4⟫, ⟪x 3, x 6 - x 4⟫, ⟪x 3, x 3 - x 4⟫)
      (⟪x 6, x 0 - x 4⟫, ⟪x 6, x 6 - x 4⟫, ⟪x 6, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    refine ⟨by linarith, Or.inl (by linarith)⟩
  · show LexLt3 (⟪x 6, x 0 - x 4⟫, ⟪x 6, x 6 - x 4⟫, ⟪x 6, x 3 - x 4⟫)
      (⟪x 0, x 0 - x 4⟫, ⟪x 0, x 6 - x 4⟫, ⟪x 0, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    linarith
  · show LexLt3 (⟪x 6, x 0 - x 4⟫, ⟪x 6, x 6 - x 4⟫, ⟪x 6, x 3 - x 4⟫)
      (⟪x 5, x 0 - x 4⟫, ⟪x 5, x 6 - x 4⟫, ⟪x 5, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    linarith

def v4063Rim : ZMod 4 → Fin 7 := ![0, 6, 3, 5]

theorem lexAny_of_v4063_ra (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (h4 : 1 < oblX0 x 4) (ht1 : 1 < t) (h7 : F.f 7 (x 4) < F.f 7 (x 0)) : Gen.LexAny F := by
  obtain ⟨l36, l60, l65⟩ := v4063_lex F hc hRA hdec hs ht hst
  exact lexAny_of_view F ![.pair 0 4, .pair 6 4, .pair 3 4] ![0, 0, 0]
    v4063Rim ({0, 1, 2, 5, 6, 7} : Finset (Fin 9)) ({3, 4, 8} : Finset (Fin 9))
    [(5, 0, .pos), (6, 0, .pos), (7, 0, .pos)]
    ⟨v4063_fA5 F h4, v4063_fA6 F hs ht1 hdec, v4063_fA7 F h7⟩
    [] trivial [] trivial [[(3, 6)], [(6, 0)], [(6, 5)]] ⟨l36, l60, l65⟩ (by decide)

end Minimality.T24.OSpec
