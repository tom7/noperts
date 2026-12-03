module

public import Minimality.Type24ViewCell
public import Minimality.Type24OffOB1K0W

/-!
# Type24OffOB1K0Pencil

K0 corner-pencil letters (RISK-OFFOB1-1201 K0 G1 PENCIL FAMILY): k0g1_A16 (pencil A, u = eB/B + (mu/C) eC at the tie breakpoint z1 = z6, tails +eC, +eA) and k0g1_Cf7 (pencil C at the facet-7 breakpoint, tails +eB, +eC); both on the cell up {0,2,5,6,7} / down {1,3,4,8}, rim 0 1 6 3 5, via lexAny_of_cells with a free level-0 view; _gen forms drop unused hypotheses.  Helpers pl_expand, pl_cmp.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.ViewCell

namespace Minimality.T24.OSpec
open Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}


theorem pl_expand (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (u : ℝ³) (k : Fin 9) :
    ⟪F.N k, u⟫ = (⟪u, x 0 - x 4⟫ / vmA x) * (F.f k (x 0) - F.f k (x 4)) +
      (⟪u, x 3 - x 4⟫ / vmB x) * (F.f k (x 3) - F.f k (x 4)) +
      (⟪u, x 6 - x 4⟫ / vmC x) * (F.f k (x 6) - F.f k (x 4)) := by
  have e := congrArg (fun w => ⟪F.N k, w⟫) (vm_span F hc hRA hdec u)
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub, F.inner_sub, F.inner_sub] at e
  exact e

theorem pl_cmp (a b : Fin 7) (u : ℝ³) (h : ⟪u, x a - x b⟫ < 0) : ⟪x a, u⟫ < ⟪x b, u⟫ := by
  rw [inner_sub_right, real_inner_comm (x a) u, real_inner_comm (x b) u] at h; linarith

theorem pl_cmp' (a b : Fin 7) (u : ℝ³) (h : ⟪u, x a - x b⟫ = 0) : ⟪x a, u⟫ = ⟪x b, u⟫ := by
  rw [inner_sub_right, real_inner_comm (x a) u, real_inner_comm (x b) u] at h; linarith

def pa16L : Fin 3 → Lev := ![.free, .pair 6 4, .pair 0 4]

section A16
variable (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (u : ℝ³)
include hc hRA hdec

theorem pa16_f3 (hu0 : ⟪u, x 0 - x 4⟫ = 0) (hC : 0 < ⟪u, x 6 - x 4⟫) : ⟪F.N 3, u⟫ < 0 := by
  obtain ⟨hA, hB, hC'⟩ := vm_ABC_pos F
  rw [pl_expand F hc hRA hdec u 3, hu0, F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
  have := F.neg 3 6 (by decide)
  have := mul_neg_of_pos_of_neg (div_pos hC hC') (show F.f 3 (x 6) - 0 < 0 by linarith)
  simp only [sub_self, mul_zero, zero_div, zero_add]; linarith

theorem pa16_f8 (hu0 : ⟪u, x 0 - x 4⟫ = 0) : ⟪F.N 8, u⟫ = 0 := by
  rw [pl_expand F hc hRA hdec u 8, hu0, F.zero 8 3 (by decide), F.zero 8 6 (by decide), F.zero 8 4 (by decide)]
  simp


end A16

/-- A16, general form.  Unused (cellsMin): facet 4, facet 8 at levels 1, 2, rim fact x0 < x1. -/
theorem k0g1_A16_gen (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (u : ℝ³)
    (hu0 : ⟪u, x 0 - x 4⟫ = 0) (hu1 : ⟪u, x 1 - x 6⟫ = 0) (hC : ⟪x 1 - x 6, x 6 - x 4⟫ < 0)
    (z14 : 0 < ⟪u, x 1 - x 4⟫) (z63 : ⟪u, x 6 - x 3⟫ < 0) (z35 : ⟪u, x 3 - x 5⟫ < 0)
    (f0 : 0 < ⟪F.N 0, u⟫) (f1 : ⟪F.N 1, u⟫ < 0) (f2 : 0 < ⟪F.N 2, u⟫) (f5 : 0 < ⟪F.N 5, u⟫)
    (f6 : 0 < ⟪F.N 6, u⟫) (f7 : 0 < ⟪F.N 7, u⟫) : Gen.LexAny F := by
  have hC6 : 0 < ⟪u, x 6 - x 4⟫ := by
    have : ⟪u, x 1 - x 4⟫ = ⟪u, x 1 - x 6⟫ + ⟪u, x 6 - x 4⟫ := by rw [← inner_add_right]; congr 1; abel
    linarith
  have f3 := pa16_f3 F hc hRA hdec u hu0 hC6
  have f8 := pa16_f8 F hc hRA hdec u hu0
  have r16 : ⟪x 1, u⟫ = ⟪x 6, u⟫ := pl_cmp' 1 6 u hu1
  have r16' : ⟪x 1, x 6 - x 4⟫ < ⟪x 6, x 6 - x 4⟫ := by
    rw [← sub_neg, ← inner_sub_left]; exact hC
  exact lexAny_of_cells F pa16L (fun _ => u)
    [[[(0,0,.pos)]],[[(1,0,.neg)]],[[(2,0,.pos)]],[[(3,0,.neg)]],[[(5,0,.pos)]],[[(6,0,.pos)]],[[(7,0,.pos)]],[[(8,0,.zero)]]]
    ⟨f0, f1, f2, f3, f5, f6, f7, f8⟩
    [[(1, 6, 0, .zero)], [(1, 6, 1, .neg)], [(6, 3, 0, .neg)], [(3, 5, 0, .neg)]]
    ⟨r16, r16', pl_cmp 6 3 u z63, pl_cmp 3 5 u z35⟩ [] trivial [] trivial (by decide)

theorem k0g1_A16 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (u : ℝ³)
    (hu0 : ⟪u, x 0 - x 4⟫ = 0) (hu1 : ⟪u, x 1 - x 6⟫ = 0) (hC : ⟪x 1 - x 6, x 6 - x 4⟫ < 0)
    (z14 : 0 < ⟪u, x 1 - x 4⟫) (z63 : ⟪u, x 6 - x 3⟫ < 0) (z35 : ⟪u, x 3 - x 5⟫ < 0)
    (f0 : 0 < ⟪F.N 0, u⟫) (f1 : ⟪F.N 1, u⟫ < 0) (f2 : 0 < ⟪F.N 2, u⟫) (f5 : 0 < ⟪F.N 5, u⟫)
    (f6 : 0 < ⟪F.N 6, u⟫) (f7 : 0 < ⟪F.N 7, u⟫) : Gen.LexAny F :=
  k0g1_A16_gen F hc hRA hdec u hu0 hu1 hC z14 z63 z35 f0 f1 f2 f5 f6 f7

def pcf7L : Fin 3 → Lev := ![.free, .pair 3 4, .pair 6 4]

section Cf7
variable (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (u : ℝ³)
include hc hRA hdec

theorem pc7_f3 (hu6 : ⟪u, x 6 - x 4⟫ = 0) : ⟪F.N 3, u⟫ = 0 := by
  rw [pl_expand F hc hRA hdec u 3, hu6, F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
  simp

theorem pc7_f8 (hu6 : ⟪u, x 6 - x 4⟫ = 0) (dA : 0 < ⟪u, x 0 - x 4⟫) : ⟪F.N 8, u⟫ < 0 := by
  obtain ⟨hA, hB, hC'⟩ := vm_ABC_pos F
  rw [pl_expand F hc hRA hdec u 8, hu6, F.zero 8 3 (by decide), F.zero 8 6 (by decide), F.zero 8 4 (by decide)]
  have := F.neg 8 0 (by decide)
  have := mul_neg_of_pos_of_neg (div_pos dA hA) (show F.f 8 (x 0) - 0 < 0 by linarith)
  simp only [sub_self, mul_zero, zero_div, add_zero]; linarith
end Cf7


/-- Cf7, general form.  Unused (cellsMin): dB, facet 4, facet 3 at levels 1, 2, facet 7 at level 1, rim facts
x6 < x1 and x0 < x5 (z61, z05). -/
theorem k0g1_Cf7_gen (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (u : ℝ³)
    (hu6 : ⟪u, x 6 - x 4⟫ = 0) (h7 : ⟪F.N 7, u⟫ = 0) (dA : 0 < ⟪u, x 0 - x 4⟫)
    (f0 : 0 < ⟪F.N 0, u⟫) (f1 : ⟪F.N 1, u⟫ < 0) (f2 : 0 < ⟪F.N 2, u⟫) (f5 : 0 < ⟪F.N 5, u⟫)
    (f6 : 0 < ⟪F.N 6, u⟫)
    (z10 : ⟪u, x 1 - x 0⟫ < 0) (z63 : ⟪u, x 6 - x 3⟫ < 0) (z35 : ⟪u, x 3 - x 5⟫ < 0) : Gen.LexAny F := by
  have f3 := pc7_f3 F hc hRA hdec u hu6
  have f8 := pc7_f8 F hc hRA hdec u hu6 dA
  exact lexAny_of_cells F pcf7L (fun _ => u)
    [[[(0,0,.pos)]],[[(1,0,.neg)]],[[(2,0,.pos)]],[[(3,0,.zero)]],[[(5,0,.pos)]],[[(6,0,.pos)]],[[(7,0,.zero)]],[[(8,0,.neg)]]]
    ⟨f0, f1, f2, f3, f5, f6, h7, f8⟩
    [[(1,0,0,.neg)],[(6,3,0,.neg)],[(3,5,0,.neg)]]
    ⟨pl_cmp 1 0 u z10, pl_cmp 6 3 u z63, pl_cmp 3 5 u z35⟩ [] trivial [] trivial (by decide)

theorem k0g1_Cf7 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (u : ℝ³)
    (hu6 : ⟪u, x 6 - x 4⟫ = 0) (h7 : ⟪F.N 7, u⟫ = 0)
    (dA : 0 < ⟪u, x 0 - x 4⟫) (_dB : 0 < ⟪u, x 3 - x 4⟫)
    (f0 : 0 < ⟪F.N 0, u⟫) (f1 : ⟪F.N 1, u⟫ < 0) (f2 : 0 < ⟪F.N 2, u⟫) (f5 : 0 < ⟪F.N 5, u⟫)
    (f6 : 0 < ⟪F.N 6, u⟫)
    (_z61 : ⟪u, x 6 - x 1⟫ < 0) (z10 : ⟪u, x 1 - x 0⟫ < 0) (_z05 : ⟪u, x 0 - x 5⟫ < 0)
    (z63 : ⟪u, x 6 - x 3⟫ < 0) (z35 : ⟪u, x 3 - x 5⟫ < 0) : Gen.LexAny F :=
  k0g1_Cf7_gen F hc hRA hdec u hu6 h7 dA f0 f1 f2 f5 f6 z10 z63 z35

end Minimality.T24.OSpec
