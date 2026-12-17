module

public import Minimality.PinchS

@[expose] public section

/-!
# PinchS2: A603 -- `SpinNamed` shrunk to the row LP (`J > 0`, `Z < J` universal; `s < 1` from `r < c`;
`d < 1` from `V > 0`, `a <= 1`).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.PinchS2

open Minimality Minimality.Split Minimality.H21 Minimality.T24.SAT Minimality.SpinQ Minimality.PEFree
  Minimality.PinchS

/-- (A) `0 < J = c e - b f`, universal. -/
theorem j_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 := by
  have TT := Minimality.T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := TT.X6_pos (v := 5) (by decide)
  have hc : 0 < oblX6 x 4 := TT.X6_pos (v := 4) (by decide)
  have h025 := TT.lt025 (v := 4) (by decide)
  have q5 := TT.eq5
  have f0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have f4 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
  have f5 : F.f 3 (x 5) = 0 := F.zero 3 5 (by decide)
  have e4 := Minimality.T24.M4.fac_eval F 3 4
  have e5 := Minimality.T24.M4.fac_eval F 3 5
  rw [f4, f0] at e4
  rw [f5, f0] at e5
  have n2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have n1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  set a := oblX0 x 4
  set b := oblX2 x 4
  set c := oblX6 x 4
  set d := oblX0 x 5
  set e := oblX2 x 5
  set f := oblX6 x 5
  have k5 : 0 < c * (d + e - 1) - f * (a + b - 1) := by
    have m := mul_lt_mul_of_pos_left h025 hf
    have q5' := congrArg (fun z => z * c) q5
    nlinarith
  have key : (c * e - b * f) * F.f 3 (x 2) =
      (f * (a + b - 1) - c * (d + e - 1)) * (-F.f 3 (x 1)) := by
    linear_combination f * e4 - c * e5
  have hneg : (f * (a + b - 1) - c * (d + e - 1)) * (-F.f 3 (x 1)) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  by_contra hJ
  push Not at hJ
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hJ n2.le]

/-- (B) `Z < J`, universal. -/
theorem z_lt_j {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    (1 - oblX0 x 4) * oblX2 x 5 - (1 - oblX0 x 5) * oblX2 x 4 <
      oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 := by
  have TT := Minimality.T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := TT.X2_pos (v := 4) (by decide)
  have h := TT.lt046 (v := 5) (by decide)
  have q4 := TT.eq4
  have he : 0 < oblX2 x 5 := TT.X2_pos (v := 5) (by decide)
  set a := oblX0 x 4
  set b := oblX2 x 4
  set c := oblX6 x 4
  set d := oblX0 x 5
  set e := oblX2 x 5
  set f := oblX6 x 5
  set o := omega4 x
  have m := mul_lt_mul_of_pos_left h hb
  nlinarith

/-- (C) `s < 1` from `r < c`. -/
theorem s_lt_one_of_rc {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hrc : oblX6 x 3 < oblX6 x 4) : s < 1 := by
  have TT := Minimality.T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := TT.X6_pos (v := 5) (by decide)
  obtain ⟨-, -, c3c⟩ := Minimality.T24.OSpec.e26L_coords F hdec
  have : s * oblX6 x 4 < oblX6 x 4 := by nlinarith [mul_pos ht hf]
  have hc : 0 < oblX6 x 4 := TT.X6_pos (v := 4) (by decide)
  by_contra h
  push Not at h
  nlinarith

/-- (D) `d < 1` from `V > 0`, `a <= 1`. -/
theorem d_lt_one_of_V {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) : oblX0 x 5 < 1 := by
  have TT := Minimality.T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := TT.X6_pos (v := 5) (by decide)
  have hc : 0 < oblX6 x 4 := TT.X6_pos (v := 4) (by decide)
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (sub_nonneg.2 ha) hf.le, mul_nonneg (sub_nonneg.2 h) hc.le]

/-- Shrunk `pinch_spin_freeAny`: only `r < c`, `d < 1` and the rows. -/
theorem pinch_spin_freeAny' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hrc : oblX6 x 3 < oblX6 x 4) (hd1 : oblX0 x 5 < 1)
    (hR : ∃ μ T : ℝ, SpinRows0 x μ T) : False := by
  obtain ⟨_, _, _, hF, hs, ht, hx3, _⟩ := hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  obtain ⟨μ, T, hR⟩ := hR
  exact hF (spin_limit24_obl F hx3 hs (by linarith) (s_lt_one_of_rc F ht hx3 hrc) hd1
    (j_pos F) (z_lt_j F) hR)

/-- Hard core: `V > 0`, `a <= 1`, `r < c`. -/
theorem pinch_hard_core {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4)
    (hR : ∃ μ T : ℝ, SpinRows0 x μ T) : False :=
  pinch_spin_freeAny' hCR hrc (d_lt_one_of_V F hV ha) hR

/-- Mirror: hypotheses on `y = x ∘ pi24`. -/
theorem pinch_spin_freeAny'_mir {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (x ∘ Minimality.T24.Sym.pi24))
    (hrc : oblX6 (x ∘ Minimality.T24.Sym.pi24) 3 < oblX6 (x ∘ Minimality.T24.Sym.pi24) 4)
    (hd1 : oblX0 (x ∘ Minimality.T24.Sym.pi24) 5 < 1)
    (hR : ∃ μ T : ℝ, SpinRows0 (x ∘ Minimality.T24.Sym.pi24) μ T) : False := by
  obtain ⟨_, _, _, hF, hs, ht, hx3, _⟩ := hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hx3' : (x ∘ Minimality.T24.Sym.pi24) 3 - (x ∘ Minimality.T24.Sym.pi24) 0 =
      t • ((x ∘ Minimality.T24.Sym.pi24) 4 - (x ∘ Minimality.T24.Sym.pi24) 0) +
      s • ((x ∘ Minimality.T24.Sym.pi24) 5 - (x ∘ Minimality.T24.Sym.pi24) 0) := by
    simpa [Minimality.T24.Sym.pi24, add_comm] using hx3
  obtain ⟨μ, T, hR⟩ := hR
  exact hF (Minimality.PinchV.freeAny_of_comp_pi24
    (spin_limit24_obl G hx3' ht (by linarith) (s_lt_one_of_rc G hs hx3' hrc) hd1
      (j_pos G) (z_lt_j G) hR))

theorem pinch_hard_core_mir {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (x ∘ Minimality.T24.Sym.pi24))
    (hV : 0 < (1 - oblX0 (x ∘ Minimality.T24.Sym.pi24) 5) * oblX6 (x ∘ Minimality.T24.Sym.pi24) 4 -
      (1 - oblX0 (x ∘ Minimality.T24.Sym.pi24) 4) * oblX6 (x ∘ Minimality.T24.Sym.pi24) 5)
    (ha : oblX0 (x ∘ Minimality.T24.Sym.pi24) 4 ≤ 1)
    (hrc : oblX6 (x ∘ Minimality.T24.Sym.pi24) 3 < oblX6 (x ∘ Minimality.T24.Sym.pi24) 4)
    (hR : ∃ μ T : ℝ, SpinRows0 (x ∘ Minimality.T24.Sym.pi24) μ T) : False :=
  pinch_spin_freeAny'_mir hCR G hrc (d_lt_one_of_V G hV ha) hR

end Minimality.PinchS2
