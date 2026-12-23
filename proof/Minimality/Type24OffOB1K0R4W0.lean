module

public import MathlibSubset
public import Minimality.Type24OffOB1K0W

/-!
# Type24OffOB1K0R4W0

K0 regime R4 on the stratum k0DK x = 0, 1 < t, s < 1: closed by the W view of lexAny_of_W_g in the facet-6-negative cell (k0gap_R4_W0; DK = 0 gives t be2 = 1, al2 = m be2, kappa_6 = 0; rims 0 6 3 5 / 0 6 2 3 5 by the sign of facet 7).  RISK-OFFOB1-1201 K0 R4 / G1 GAP LETTERS.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! K0 R4 / G1 GAP LETTERS (2026-12-02, scratch spec; nopert229/notes/RISK-OFFOB1-1201.md, last section). -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}



def wRimA : ZMod 4 → Fin 7 := ![0, 6, 3, 5]
def wRimB : ZMod 5 → Fin 7 := ![0, 6, 2, 3, 5]

private theorem wr4_f6 {A C m t α β γ P nA nC : ℝ} (hC : 0 < C) (hm : 0 < m) (hγ : 0 < γ)
    (hP : 0 < P) (ht1 : 1 < t) (hbe : t * β = 1) (hα : α = m * β) (e5 : t * P = P + m * nA)
    (e2 : P = α * nA + β * P + γ * nC) : -(C * nA) - A * nC < 0 := by
  have h1 : m * nA = (t - 1) * P := by linarith
  have h2 : γ * nC = P * (1 - t * β) := by linear_combination (-1) * e2 - β * h1 - nA * hα
  have h3 : γ * nC = 0 := by rw [h2, hbe]; ring
  have hnC : nC = 0 := (mul_eq_zero.1 h3).resolve_left hγ.ne'
  have hnA : 0 < nA := by
    have : 0 < m * nA := by rw [h1]; exact mul_pos (by linarith) hP
    exact (mul_pos_iff_of_pos_left hm).1 this
  rw [hnC]; linarith only [mul_pos hC hnA, hC, hnA]

private theorem wr4_f7m {A C α β γ P nA : ℝ} (hA : 0 < A) (hC : 0 < C) (hα0 : 0 < α) (hP : 0 < P)
    (hreg : C * (β + γ - 1) ≤ A * α) (e2 : P = α * nA + β * P + γ * P) :
    -(C * nA) - A * P < 0 ∨ (-(C * nA) - A * P = 0 ∧ nA < 0) := by
  have hkey : α * (-(C * nA) - A * P) = P * (C * (β + γ - 1) - A * α) := by
    linear_combination C * e2
  have hle : α * (-(C * nA) - A * P) ≤ 0 := by
    rw [hkey]; exact mul_nonpos_of_nonneg_of_nonpos hP.le (by linarith)
  have hV : -(C * nA) - A * P ≤ 0 := by
    by_contra hn
    nlinarith [mul_pos hα0 (not_le.1 hn)]
  rcases hV.lt_or_eq with h | h
  · exact Or.inl h
  · right
    refine ⟨h, ?_⟩
    rw [h, mul_zero] at hkey
    have h0 : C * (β + γ - 1) - A * α = 0 := (mul_eq_zero.1 hkey.symm).resolve_left hP.ne'
    have hpos : 0 < β + γ - 1 := by
      by_contra hn
      linarith only [mul_pos hA hα0,
        mul_nonneg hC.le (not_lt.1 hn |> fun h => by linarith : (0:ℝ) ≤ 1 - (β + γ)), hn, h0,
        hA, hα0, hC]
    have : α * nA = P * (1 - β - γ) := by linear_combination e2.symm
    nlinarith only [mul_pos hP hpos, h, hA, hP, hC]

private theorem k0gap_c6 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    k0c6 x = oblX0 x 5 + k0DK x := by
  have := k0_R2 x; have hk := k0_Kaff_zero F hkJ; unfold k0c2 k0DK at *; linarith

private theorem k0gap_lz (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    lexZ F wL (wFr x) v = (⟪x v, wV1 x⟫, ⟪x v, x 0 - x 4⟫, ⟪x v, x 4 - x 3⟫) := rfl

/-- DK = 0 identities. -/
private theorem k0gap_r4_id (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hDK0 : k0DK x = 0) :
    t * vmBe x = 1 ∧ vmAl x = (s + t - 1) * vmBe x := by
  obtain ⟨r1, r2, -⟩ := w_rel F hkJ hc hRA hdec ht0
  have ha4 := vm_a4_pos F
  have hc2d : k0c2 x = oblX0 x 4 + k0DK x := by unfold k0c2 k0DK; ring
  rw [hDK0, add_zero] at hc2d
  rw [hc2d] at r1 r2
  have hb : t * vmBe x = 1 := by
    apply mul_left_cancel₀ ha4.ne'
    linear_combination r2
  refine ⟨hb, ?_⟩
  have h1 : vmAl x * t = (s + t - 1) := by
    apply mul_left_cancel₀ ha4.ne'
    linear_combination r1
  apply mul_right_cancel₀ ht0.ne'
  linear_combination h1 - (s + t - 1) * hb

private theorem k0gap_r4_f6 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hga : 0 < vmGa x) (hal : vmAl x = (s + t - 1) * vmBe x) (hbe : t * vmBe x = 1) (ht1 : 1 < t) :
    ⟪F.N 6, wV1 x⟫ < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have e5 := w_e5 F hdec 6
  have e2 := w_e2 F hc hRA hdec 6
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
  apply w_neg_of F
  exact wr4_f6 (A := vmA x) (C := vmC x) (m := s + t - 1) (t := t) (α := vmAl x) (β := vmBe x)
    (γ := vmGa x) (P := -F.f 6 (x 4)) (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
    hC hm hga (neg_pos.2 f4) ht1 hbe hal (by linear_combination e5) (by linear_combination e2)

private theorem k0gap_r4_f7m (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hal : 0 < vmAl x)
    (hreg : vmC x * (vmBe x + vmGa x - 1) ≤ vmA x * vmAl x) :
    ⟪F.N 7, wV1 x⟫ < 0 ∨ (⟪F.N 7, wV1 x⟫ = 0 ∧ ⟪F.N 7, x 0 - x 4⟫ < 0) := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have e2 := w_e2 F hc hRA hdec 7
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e2
  have hp := w_pair F 7
  rw [F.zero 7 6 (by decide)] at hp
  have h := wr4_f7m (A := vmA x) (C := vmC x) (α := vmAl x) (β := vmBe x) (γ := vmGa x)
    (P := -F.f 7 (x 4)) (nA := F.f 7 (x 0) - F.f 7 (x 4)) hA hC hal (neg_pos.2 f4) hreg
    (by linear_combination e2)
  have hAC := mul_pos hA hC
  rcases h with h | ⟨h, h'⟩
  · left
    apply w_neg_of F
    rw [F.zero 7 6 (by decide)]; linarith
  · right
    refine ⟨?_, by rw [F.inner_sub]; linarith⟩
    have : ⟪F.N 7, wV1 x⟫ * (vmA x * vmC x) = 0 := by rw [hp]; linarith
    exact (mul_eq_zero.1 this).resolve_right hAC.ne'

private theorem k0gap_r4_chain (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hm : 0 < s + t - 1) (ht0 : 0 < t) (hs1 : s < 1) (hal : 0 < vmAl x) (hga : 0 < vmGa x) :
    LexLt3 (lexZ F wL (wFr x) 6) (lexZ F wL (wFr x) 0) ∧ LexLt3 (lexZ F wL (wFr x) 0) (lexZ F wL (wFr x) 5) ∧
    LexLt3 (lexZ F wL (wFr x) 5) (lexZ F wL (wFr x) 3) ∧ LexLt3 (lexZ F wL (wFr x) 2) (lexZ F wL (wFr x) 3) ∧
    (LexLt3 (lexZ F wL (wFr x) 6) (lexZ F wL (wFr x) 2) ∨ LexLt3 (lexZ F wL (wFr x) 2) (lexZ F wL (wFr x) 6)) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  obtain ⟨vA, vC, vB, v2, v5⟩ := w_vals F hc hRA hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hA' : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have l1 : ⟪x 0, x 0 - x 4⟫ - ⟪x 6, x 0 - x 4⟫ = vmA x := by
    rw [← inner_sub_left, show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel, inner_sub_left, hA']
    rw [hCA]; ring
  have l0 : ⟪x 0, wV1 x⟫ - ⟪x 6, wV1 x⟫ = 0 := by
    rw [← inner_sub_left, show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel, inner_sub_left, vA, vC]; ring
  have d05 : ⟪x 5, wV1 x⟫ - ⟪x 0, wV1 x⟫ > 0 := by
    rw [← inner_sub_left, show x 5 - x 0 = (x 5 - x 4) - (x 0 - x 4) by abel, inner_sub_left, vA]
    have h1 : 0 < t * (⟪x 5 - x 4, wV1 x⟫ - -1) := by
      have : t * (⟪x 5 - x 4, wV1 x⟫ - -1) = t - (s + t - 1) := by linear_combination v5
      rw [this]; linarith
    exact (mul_pos_iff_of_pos_left ht0).1 h1
  have d53 : ⟪x 3, wV1 x⟫ - ⟪x 5, wV1 x⟫ > 0 := by
    rw [← inner_sub_left, show x 3 - x 5 = (x 3 - x 4) - (x 5 - x 4) by abel, inner_sub_left, vB]
    have h1 : 0 < t * (0 - ⟪x 5 - x 4, wV1 x⟫) := by
      have : t * (0 - ⟪x 5 - x 4, wV1 x⟫) = s + t - 1 := by linear_combination (-1) * v5
      rw [this]; exact hm
    exact (mul_pos_iff_of_pos_left ht0).1 h1
  have d23 : ⟪x 3, wV1 x⟫ - ⟪x 2, wV1 x⟫ > 0 := by
    rw [← inner_sub_left, show x 3 - x 2 = (x 3 - x 4) - (x 2 - x 4) by abel, inner_sub_left, vB, v2]
    linarith
  have rα : vmAl x * vmA x = ⟪x 2 - x 4, x 0 - x 4⟫ := by unfold vmAl; field_simp
  have d62 : ⟪x 2, x 0 - x 4⟫ - ⟪x 6, x 0 - x 4⟫ = vmAl x * vmA x := by
    rw [rα, ← inner_sub_left, show x 2 - x 6 = (x 2 - x 4) - (x 6 - x 4) by abel, inner_sub_left, hCA]; ring
  have e62 : ⟪x 2, wV1 x⟫ - ⟪x 6, wV1 x⟫ = 1 - (vmAl x + vmGa x) := by
    rw [← inner_sub_left, show x 2 - x 6 = (x 2 - x 4) - (x 6 - x 4) by abel, inner_sub_left, v2, vC]; ring
  simp only [k0gap_lz, LexLt3, LexPos3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · right; exact ⟨by linarith, Or.inl (by linarith)⟩
  · left; linarith
  · left; linarith
  · left; linarith
  · rcases lt_trichotomy (1 - (vmAl x + vmGa x)) 0 with h | h | h
    · right; left; linarith
    · left; right; refine ⟨by linarith only [e62, h, d62, hal, hA], Or.inl ?_⟩; linarith only [mul_pos hal hA, e62, h, d62, hal, hA]
    · left; left; linarith

theorem k0gap_R4_W0 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (ht1 : 1 < t) (hs1 : s < 1) (hDK0 : k0DK x = 0) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hm : 0 < s + t - 1 := by linarith
  have hal := vm_alpha_pos F hc hRA hdec
  have hga := vm_gamma_pos F hc hRA hdec
  obtain ⟨hbe, hrel⟩ := k0gap_r4_id F hkJ hc hRA hdec ht0 hDK0
  have hc6 := k0gap_c6 F hkJ
  have ha5 := vm_a5_pos F
  have hk0 : vmA x * (-k0DK x) < vmC x * k0c6 x := by
    rw [hDK0, hc6, hDK0]; linarith only [mul_pos hC ha5, hC, ha5]
  have hc4 := w_c4 F hkJ hk0
  have hk6 : vmA x * (t * vmBe x - 1) < vmC x * vmGa x := by
    rw [hbe]; linarith only [mul_pos hC hga, hC, hga]
  obtain ⟨l60, l05, l53, l23, l62⟩ := k0gap_r4_chain F hc hRA hdec hm ht0 hs1 hal hga
  have f4 := w_f4 F
  have f4b : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith
  have f4a : ⟪F.N 4, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  have f6 := k0gap_r4_f6 F hc hRA hdec hm hga hrel hbe ht1
  by_cases hreg : vmA x * vmAl x < vmC x * (vmBe x + vmGa x - 1)
  · refine lexAny_of_view F wL (wFr x) wRimB ({3, 4, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 5, 6} : Finset (Fin 9))
      [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (6, 0, .neg), (7, 0, .pos),
        (2, 0, .neg), (0, 0, .neg)]
      ⟨w_f1 F, w_f3 F, f4, w_f8 F, w_f5 F h4, f6,
        w_f7 F hc hRA hdec hal hreg, w_f2 F hc hRA hdec hga hrel hk6, w_f0 F hc4⟩
      [] trivial [(4, true)] ?_ [[(6, 0)], [(0, 5)], [(5, 3)], [(2, 3)], [(6, 2), (2, 6)]]
      ⟨l60, l05, l53, l23, l62⟩ (by decide)
    show LexPos3 ⟪F.N 4, wV1 x⟫ ⟪F.N 4, x 0 - x 4⟫ ⟪F.N 4, x 4 - x 3⟫
    exact Or.inr ⟨f4, Or.inr ⟨f4a, f4b⟩⟩
  · have hreg' := not_lt.1 hreg
    rcases k0gap_r4_f7m F hc hRA hdec hal hreg' with h7 | ⟨h7, h7'⟩
    · refine lexAny_of_view F wL (wFr x) wRimA ({3, 4, 8} : Finset (Fin 9)) ({0, 1, 2, 5, 6, 7} : Finset (Fin 9))
        [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (6, 0, .neg), (7, 0, .neg),
          (2, 0, .neg), (0, 0, .neg)]
        ⟨w_f1 F, w_f3 F, f4, w_f8 F, w_f5 F h4, f6, h7, w_f2 F hc hRA hdec hga hrel hk6, w_f0 F hc4⟩
        [] trivial [(4, true)] ?_ [[(6, 0)], [(0, 5)], [(5, 3)]] ⟨l60, l05, l53⟩ (by decide)
      show LexPos3 ⟪F.N 4, wV1 x⟫ ⟪F.N 4, x 0 - x 4⟫ ⟪F.N 4, x 4 - x 3⟫
      exact Or.inr ⟨f4, Or.inr ⟨f4a, f4b⟩⟩
    · refine lexAny_of_view F wL (wFr x) wRimA ({3, 4, 8} : Finset (Fin 9)) ({0, 1, 2, 5, 6, 7} : Finset (Fin 9))
        [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (6, 0, .neg), (7, 0, .zero),
          (7, 1, .neg), (2, 0, .neg), (0, 0, .neg)]
        ⟨w_f1 F, w_f3 F, f4, w_f8 F, w_f5 F h4, f6, h7, h7', w_f2 F hc hRA hdec hga hrel hk6, w_f0 F hc4⟩
        [] trivial [(4, true)] ?_ [[(6, 0)], [(0, 5)], [(5, 3)]] ⟨l60, l05, l53⟩ (by decide)
      show LexPos3 ⟪F.N 4, wV1 x⟫ ⟪F.N 4, x 0 - x 4⟫ ⟪F.N 4, x 4 - x 3⟫
      exact Or.inr ⟨f4, Or.inr ⟨f4a, f4b⟩⟩

end Minimality.T24.OSpec
