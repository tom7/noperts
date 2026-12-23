module

public import MathlibSubset
public import Minimality.Type24OffOB1J0LetE

/-!
# Type24OffOB1J0II2Strata

J0 regime II chord-64 slab, the strata of j0close_gl: k = 0 closed by the lex view U = (x0 - x3, x0 - x4, N3) (j0close_D1: rim 2 5 3 4 6, facets 0..5 up; stronger than the slab), S3 empty (j0close_S3: k = A Delta / be > 0 on al A = be B), S1 with beta < 1 and b3 >= 1 contradicts J0AsmRestII2 (j0close_S1a, region RegD23a).  Open: S1 with beta > 1, beta = 1, or b3 < 1 (j0close_S1b).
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

/-- Levels of `U = (x0 - x3, x0 - x4, N3)` (`N3` is the negative `c`-direction: `jc_N3`). -/
def j0cU_L : Fin 3 → Lev := ![Lev.pair 0 3, Lev.pair 0 4, Lev.nrm 3 true]

/-- The 5-cycle `2, 5, 3, 4, 6` (the rim of D03p). -/
def j0cU_Rim : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]

/-- `a3 = 1 + s (a4 - 1) + t (a5 - 1) > 1` (`hd`, `h4`, `h5`, `hcor`): facet 5 is lex-up at level 1. -/
private theorem j0cU_a3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) :
    1 < oblX0 x 3 := by
  have hdet : det24 x ≠ 0 := (type24OfFac F).det_ne
  have h3 : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
    calc x 3 = x 0 + (x 3 - x 0) := by abel
      _ = _ := by rw [hd]; abel
  have a0 : oblX0 x 0 = 1 := by simp only [oblX0, det24]; exact div_self hdet
  have ha := oblX0_comb' (v := 3) (a := 4) (b := 5) h3
  rw [a0] at ha
  rcases hcor with h | h <;> linarith only [mul_pos hs (sub_pos.2 h), mul_nonneg ht0.le (sub_nonneg.2 h5), mul_pos ht0 (sub_pos.2 h), mul_nonneg hs.le (sub_nonneg.2 h4), ha, hs, h, ht0, h5, h4]

private theorem j0cU_lt (F : S0xFac 9 s0x_S24 x) (v w : Fin 7)
    (h : LexPos3 (⟪x w, x 0 - x 3⟫ - ⟪x v, x 0 - x 3⟫) (⟪x w, x 0 - x 4⟫ - ⟪x v, x 0 - x 4⟫)
      (⟪x w, F.N 3⟫ - ⟪x v, F.N 3⟫)) :
    LexLt3 (lexZ F j0cU_L (![0, 0, 0] : Fin 3 → ℝ³) v) (lexZ F j0cU_L (![0, 0, 0] : Fin 3 → ℝ³) w) := h

private theorem j0cU_d1 (v w : Fin 7) :
    ⟪x w, x 0 - x 4⟫ - ⟪x v, x 0 - x 4⟫ = ⟪x w - x 4, x 0 - x 4⟫ - ⟪x v - x 4, x 0 - x 4⟫ := by
  simp only [inner_sub_left]; ring

theorem j0close_D1 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hD : (s + t - 1) * vmBe x < vmAl x) (ht1 : 1 ≤ t) (htb : 1 < t * vmBe x)
    (hD1 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨i2A, i2B, i3A, i3B, i5A, i5B, i6A, i6B, i6C⟩ := a133_D03p_ip F hRA hd ht0
  have hm : 0 < s + t - 1 := by linarith
  have hbe : 0 < vmBe x := by
    by_contra hh; push Not at hh; linarith only [mul_nonpos_of_nonneg_of_nonpos ht0.le hh, htb, ht0, hh]
  -- the tie `k = 0`
  have hk : (t * vmAl x - (s + t - 1)) * vmA x = vmB x * (t * vmBe x - 1) := by
    have e := a133_D03p_d0 (x := x) 5 2
    rw [hD1, i2A, i2B, i5A, i5B] at e
    have e2 : (vmAl x * vmA x - vmBe x * vmB x) - ((s + t - 1) / t * vmA x - 1 / t * vmB x) = 0 := by
      linarith
    have e3 : ((t * vmAl x - (s + t - 1)) * vmA x - vmB x * (t * vmBe x - 1)) / t = 0 := by
      rw [← e2]; field_simp; ring
    have := (div_eq_zero_iff.1 e3).resolve_right ht0.ne'
    linarith only [this]
  have hlam : 0 < t * vmAl x - (s + t - 1) := by linarith only [mul_pos ht0 (sub_pos.2 hD), mul_pos hm (sub_pos.2 htb), ht0, hD, hm, htb]
  have hmA : (s + t - 1) * vmA x - vmB x < 0 := by
    have e : (t * vmAl x - (s + t - 1)) * ((s + t - 1) * vmA x - vmB x) =
        -(t * vmB x * (vmAl x - (s + t - 1) * vmBe x)) := by linear_combination (s + t - 1) * hk
    have hneg : (t * vmAl x - (s + t - 1)) * ((s + t - 1) * vmA x - vmB x) < 0 := by
      rw [e]; have := mul_pos (mul_pos ht0 hB) (sub_pos.2 hD); linarith
    exact neg_of_mul_neg_right hneg hlam.le
  have hq : vmAl x * vmA x < vmB x * vmBe x := by
    have : t * (vmAl x * vmA x - vmBe x * vmB x) = (s + t - 1) * vmA x - vmB x := by
      linear_combination hk
    nlinarith only [hk, hmA, ht0]
  have c35 : LexLt3 (lexZ F j0cU_L (![0, 0, 0] : Fin 3 → ℝ³) 3)
      (lexZ F j0cU_L (![0, 0, 0] : Fin 3 → ℝ³) 5) := by
    refine j0cU_lt F 3 5 ?_
    rw [a133_D03p_d0 3 5, i5A, i5B, i3A, i3B]
    unfold LexPos3
    left
    have e : (s + t - 1) / t * vmA x - 1 / t * vmB x - (0 - vmB x) =
        ((s + t - 1) * vmA x + (t - 1) * vmB x) / t := by field_simp; ring
    rw [e]
    refine div_pos ?_ ht0
    linarith only [mul_pos hm hA, mul_nonneg (sub_nonneg.2 ht1) hB.le, hm, hA, ht1, hB]
  have c52 : LexLt3 (lexZ F j0cU_L (![0, 0, 0] : Fin 3 → ℝ³) 5)
      (lexZ F j0cU_L (![0, 0, 0] : Fin 3 → ℝ³) 2) := by
    refine j0cU_lt F 5 2 ?_
    unfold LexPos3
    right
    refine ⟨by rw [hD1]; ring, Or.inl ?_⟩
    rw [j0cU_d1, i2A, i5A]
    have e : vmAl x * vmA x - (s + t - 1) / t * vmA x = (t * vmAl x - (s + t - 1)) * vmA x / t := by
      field_simp
    rw [e]
    exact div_pos (mul_pos hlam hA) ht0
  have c26 : LexLt3 (lexZ F j0cU_L (![0, 0, 0] : Fin 3 → ℝ³) 2)
      (lexZ F j0cU_L (![0, 0, 0] : Fin 3 → ℝ³) 6) := by
    refine j0cU_lt F 2 6 ?_
    rw [a133_D03p_d0 2 6, i6A, i6B, i2A, i2B]
    unfold LexPos3
    left
    linarith only [hq, mul_comm (vmBe x) (vmB x)]
  have c64 : LexLt3 (lexZ F j0cU_L (![0, 0, 0] : Fin 3 → ℝ³) 6)
      (lexZ F j0cU_L (![0, 0, 0] : Fin 3 → ℝ³) 4) := by
    refine j0cU_lt F 6 4 ?_
    rw [a133_D03p_d0 6 4, j0cU_d1, i6A, i6B]
    unfold LexPos3
    right
    refine ⟨by simp, Or.inr ⟨by simp, ?_⟩⟩
    have e : ⟪x 4, F.N 3⟫ - ⟪x 6, F.N 3⟫ = F.f 3 (x 4) - F.f 3 (x 6) := by
      rw [← inner_sub_left, real_inner_comm, F.inner_sub]
    rw [e, F.zero 3 4 (by decide)]
    linarith only [F.neg 3 6 (by decide)]
  exact lexAny_of_view F j0cU_L (![0, 0, 0] : Fin 3 → ℝ³) j0cU_Rim
    ({0, 1, 2, 3, 4, 5} : Finset (Fin 9)) ({6, 7, 8} : Finset (Fin 9)) [(5, 0, SignType.pos)]
    (a133_D03p_f5 F (j0cU_a3 F hd hs ht0 h4 h5 hcor)) [] trivial [] trivial
    [[(3, 5)], [(5, 2)], [(2, 6)], [(6, 4)]] ⟨c35, c52, c26, c64⟩ (by decide)

/-- **S3 is empty by the slab fact `Delta > 0` alone**: `k = A Delta / beta` on the line `al A = be B` (handproofs C7). -/
theorem j0close_S3 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hD : (s + t - 1) * vmBe x < vmAl x) (htb : 1 < t * vmBe x)
    (hV : (⟪x 2, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ ∧ ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫)) : Gen.LexAny F := by
  exfalso
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨i2A, i2B, i3A, i3B, i5A, i5B, i6A, i6B, i6C⟩ := a133_D03p_ip F hRA hd ht0
  have hbe : 0 < vmBe x := by
    by_contra hh; push Not at hh; linarith only [mul_nonpos_of_nonneg_of_nonpos ht0.le hh, htb, ht0, hh]
  have e26 := a133_D03p_d0 (x := x) 4 2
  have e56 := a133_D03p_d0 (x := x) 4 5
  have e46 := a133_D03p_d0 (x := x) 4 6
  rw [i2A, i2B] at e26
  rw [i5A, i5B] at e56
  rw [i6A, i6B] at e46
  simp only [sub_self, inner_zero_left, sub_zero] at e26 e56 e46
  have h1 : vmAl x * vmA x - vmBe x * vmB x = 0 := by linarith [hV.2]
  have h2 : 0 < (s + t - 1) / t * vmA x - 1 / t * vmB x := by linarith [hV.1]
  have h3 : 0 < (s + t - 1) * vmA x - vmB x := by
    have : (s + t - 1) / t * vmA x - 1 / t * vmB x = ((s + t - 1) * vmA x - vmB x) / t := by
      field_simp
    rw [this] at h2
    exact (div_pos_iff_of_pos_right ht0).1 h2
  nlinarith [mul_pos hA (sub_pos.2 hD), mul_pos hbe h3]

end Minimality.T24.OSpec
