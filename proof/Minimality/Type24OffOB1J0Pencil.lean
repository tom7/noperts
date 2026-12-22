module

public import Minimality.Type24OffOB1K0Pencil
public import Minimality.Type24OffOB1J0II2Slab
public import Minimality.Type24OffOB1J0II2GL
public import Minimality.Type24OffOB1J0II2Strata
public import Minimality.Type24OffOB1J0AsmIII
public import Minimality.Type24OffOB1J0VB

/-!
# Type24OffOB1J0Pencil

J0 pencil cell letter (RISK-OFFOB1-1201 J0 ONE-CELL PENCIL REGIONS): j0pc_C04625 -- free level-0 view u with <u, x6 - x4> = 0 (pencil C), cell up {0,1,2,4,5} / down {3,6,7,8}, rim 0 4 6 2 5, tails pair 6 4, pair 3 4; facets 3, 4, 8 derived (pj0_f3/f4/f8).  In J0 III / IV the explicit view u = a/A + (mu/B) b with mu = -(w_q + w_p)/2 realizes it where the facet pairs hold (w_q < w_p <=> Delta_2 < 0).  _gen drops f0, f1.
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

def pj0L : Fin 3 → Lev := ![.free, .pair 6 4, .pair 3 4]

section J0C
variable (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (u : ℝ³)
include hc hRA hdec

theorem pj0_f3 (hu6 : ⟪u, x 6 - x 4⟫ = 0) : ⟪F.N 3, u⟫ = 0 := by
  rw [pl_expand F hc hRA hdec u 3, hu6, F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
  simp

theorem pj0_f8 (hu6 : ⟪u, x 6 - x 4⟫ = 0) (dA : 0 < ⟪u, x 0 - x 4⟫) : ⟪F.N 8, u⟫ < 0 := by
  obtain ⟨hA, hB, hC'⟩ := vm_ABC_pos F
  rw [pl_expand F hc hRA hdec u 8, hu6, F.zero 8 3 (by decide), F.zero 8 6 (by decide), F.zero 8 4 (by decide)]
  have := F.neg 8 0 (by decide)
  have := mul_neg_of_pos_of_neg (div_pos dA hA) (show F.f 8 (x 0) - 0 < 0 by linarith)
  simp only [sub_self, mul_zero, zero_div, add_zero]; linarith

theorem pj0_f4 (hu6 : ⟪u, x 6 - x 4⟫ = 0) (dB : ⟪u, x 3 - x 4⟫ < 0) : 0 < ⟪F.N 4, u⟫ := by
  obtain ⟨hA, hB, hC'⟩ := vm_ABC_pos F
  rw [pl_expand F hc hRA hdec u 4, hu6, F.zero 4 0 (by decide), F.zero 4 6 (by decide), F.zero 4 4 (by decide)]
  have := F.neg 4 3 (by decide)
  have := mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos dB hB) (show F.f 4 (x 3) - 0 < 0 by linarith)
  simp only [sub_self, mul_zero, zero_div, add_zero, zero_add]; linarith

end J0C

/-- J0 pencil cell C (04625), general form.  Unused (cellsMin): facets 0, 1 at level 0, facet 3 at level 1,
rim facts x4 < x0 (level 0) and x4 < x6 (level 1). -/
theorem j0pc_C04625_gen (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (u : ℝ³)
    (hu6 : ⟪u, x 6 - x 4⟫ = 0) (dA : 0 < ⟪u, x 0 - x 4⟫) (dB : ⟪u, x 3 - x 4⟫ < 0)
    (f2 : 0 < ⟪F.N 2, u⟫) (f5 : 0 < ⟪F.N 5, u⟫)
    (f6 : ⟪F.N 6, u⟫ < 0) (f7 : ⟪F.N 7, u⟫ < 0)
    (z62 : ⟪u, x 6 - x 2⟫ < 0) (z25 : ⟪u, x 2 - x 5⟫ < 0) : Gen.LexAny F :=
  lexAny_of_cells F pj0L (fun _ => u)
    [[[(2,0,.pos)]],[[(3,0,.zero)]],[[(4,0,.pos)]],[[(5,0,.pos)]],[[(6,0,.neg)]],[[(7,0,.neg)]],[[(8,0,.neg)]]]
    ⟨f2, pj0_f3 F hc hRA hdec u hu6, pj0_f4 F hc hRA hdec u hu6 dB, f5, f6, f7, pj0_f8 F hc hRA hdec u hu6 dA⟩
    [[(6,2,0,.neg)],[(2,5,0,.neg)],[(6,4,0,.zero)]]
    ⟨pl_cmp 6 2 u z62, pl_cmp 2 5 u z25, pl_cmp' 6 4 u hu6⟩ [] trivial [] trivial (by decide)

theorem j0pc_C04625 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (u : ℝ³)
    (hu6 : ⟪u, x 6 - x 4⟫ = 0) (dA : 0 < ⟪u, x 0 - x 4⟫) (dB : ⟪u, x 3 - x 4⟫ < 0)
    (_f0 : 0 < ⟪F.N 0, u⟫) (_f1 : 0 < ⟪F.N 1, u⟫) (f2 : 0 < ⟪F.N 2, u⟫) (f5 : 0 < ⟪F.N 5, u⟫)
    (f6 : ⟪F.N 6, u⟫ < 0) (f7 : ⟪F.N 7, u⟫ < 0)
    (z62 : ⟪u, x 6 - x 2⟫ < 0) (z25 : ⟪u, x 2 - x 5⟫ < 0) : Gen.LexAny F :=
  j0pc_C04625_gen F hc hRA hdec u hu6 dA dB f2 f5 f6 f7 z62 z25

end Minimality.T24.OSpec
