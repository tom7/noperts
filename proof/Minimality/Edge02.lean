module

public import Minimality.AxisGen
public import Minimality.U36
public import Minimality.Cell2Up025
public import Minimality.Cell2Asm
public import Minimality.A585
public import Minimality.B17Bridge
public import Minimality.B17Asm
public import Minimality.WallU36

@[expose] public section

/-!
# edge02: closers at the edge-0-2 view `E = x2 - x0` (Carbon A629) and the `e23` gate on `B17Facts` (A628)

Rims (all with tilt `x6 - x0` (= "+C") or `x0 - x6` (= "-C"), both metric-free on the `025`, `012`, `346` facets):
* rim 1 `1-2-5-3-6`, rim 3 `1-2-5-3-4-6`: view `(E, x6 - x0, 0)`;
* rim 2 `0-1-6-3-5`, rim 4 `0-1-6-4-3-5`: view `(E, x0 - x6, 0)`;
* `f5_rim25346`: view `(x5 - x0, E, x6 - x0)`, rim `2-5-3-4-6`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.ChainAssembly Minimality.T24.Corner Minimality.B17 Minimality.CoverOB1 Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA

namespace Minimality.Edge02

variable {x : Fin 7 → ℝ³}

set_option hygiene false in
macro "memU" : tactic => `(tactic| (intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption))
set_option hygiene false in
macro "prsT" : tactic => `(tactic| (intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption))

/-! ## rims -/

def eR1 : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
def eR2 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def eR3 : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]
def eR4 : ZMod 6 → Fin 7 := ![0, 1, 6, 4, 3, 5]
def rf : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
theorem eR1_inj : Function.Injective eR1 := by decide
theorem eR2_inj : Function.Injective eR2 := by decide
theorem eR3_inj : Function.Injective eR3 := by decide
theorem eR4_inj : Function.Injective eR4 := by decide
theorem rf_inj : Function.Injective rf := by decide
theorem eR1_cyc : S0xCycUD s0x_S24 eR1 {5, 6, 7} {0, 1, 2, 3, 4, 8} := by decide +kernel
theorem eR2_cyc : S0xCycUD s0x_S24 eR2 {0, 2, 5, 6, 7} {1, 3, 4, 8} := by decide +kernel
theorem eR3_cyc : S0xCycUD s0x_S24 eR3 {5, 6, 7, 8} {0, 1, 2, 3, 4} := by decide +kernel
theorem eR4_cyc : S0xCycUD s0x_S24 eR4 {0, 2, 5, 6, 7, 8} {1, 3, 4} := by decide +kernel
theorem rf_cyc : S0xCycUD s0x_S24 rf {6, 7, 8} {0, 1, 2, 3, 4, 5} := by decide +kernel

/-! ## general-form closers (facet lex signs and strict lex depth pairs as hypotheses) -/

section core
variable (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)

theorem core_r1 (f5 : FU F b d e 5) (f6 : FU F b d e 6) (f7 : FU F b d e 7)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2) (g3 : FD F b d e 3) (g4 : FD F b d e 4)
    (g8 : FD F b d e 8) (h36 : LL x b d e 3 6) (h61 : LL x b d e 6 1) (h12 : LL x b d e 1 2) :
    Gen.LexAny F :=
  gen_closer F eR1 (by norm_num) eR1_inj _ _ eR1_cyc b d e (by memU) (by memU) [(3, 4), (4, 0), (0, 1)]
    (by prsT) (by decide)

theorem core_r2 (f0 : FU F b d e 0) (f2 : FU F b d e 2) (f5 : FU F b d e 5) (f6 : FU F b d e 6)
    (f7 : FU F b d e 7) (g1 : FD F b d e 1) (g3 : FD F b d e 3) (g4 : FD F b d e 4) (g8 : FD F b d e 8)
    (h01 : LL x b d e 0 1) (h36 : LL x b d e 3 6) (h16 : LL x b d e 1 6 ∨ LL x b d e 6 1)
    (h5 : LL x b d e 5 0 ∨ LL x b d e 5 3) : Gen.LexAny F := by
  rcases h16 with h16 | h16 <;> rcases h5 with h5 | h5
  · exact gen_closer F eR2 (by norm_num) eR2_inj _ _ eR2_cyc b d e (by memU) (by memU)
      [(0, 1), (3, 2), (1, 2), (4, 0)] (by prsT) (by decide)
  · exact gen_closer F eR2 (by norm_num) eR2_inj _ _ eR2_cyc b d e (by memU) (by memU)
      [(0, 1), (3, 2), (1, 2), (4, 3)] (by prsT) (by decide)
  · exact gen_closer F eR2 (by norm_num) eR2_inj _ _ eR2_cyc b d e (by memU) (by memU)
      [(0, 1), (3, 2), (2, 1), (4, 0)] (by prsT) (by decide)
  · exact gen_closer F eR2 (by norm_num) eR2_inj _ _ eR2_cyc b d e (by memU) (by memU)
      [(0, 1), (3, 2), (2, 1), (4, 3)] (by prsT) (by decide)

theorem core_r3 (f5 : FU F b d e 5) (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2) (g3 : FD F b d e 3) (g4 : FD F b d e 4)
    (h46 : LL x b d e 4 6) (h61 : LL x b d e 6 1) (h12 : LL x b d e 1 2)
    (h : LL x b d e 3 4 ∨ (LL x b d e 4 3 ∧ LL x b d e 3 5)) : Gen.LexAny F := by
  rcases h with h | ⟨h, h'⟩
  · exact gen_closer F eR3 (by norm_num) eR3_inj _ _ eR3_cyc b d e (by memU) (by memU)
      [(3, 4), (4, 5), (5, 0), (0, 1)] (by prsT) (by decide)
  · exact gen_closer F eR3 (by norm_num) eR3_inj _ _ eR3_cyc b d e (by memU) (by memU)
      [(4, 5), (5, 0), (0, 1), (4, 3), (3, 2)] (by prsT) (by decide)

theorem core_r4 (f0 : FU F b d e 0) (f2 : FU F b d e 2) (f5 : FU F b d e 5) (f6 : FU F b d e 6)
    (f7 : FU F b d e 7) (f8 : FU F b d e 8) (g1 : FD F b d e 1) (g3 : FD F b d e 3) (g4 : FD F b d e 4)
    (h01 : LL x b d e 0 1) (h46 : LL x b d e 4 6) (h34 : LL x b d e 3 4)
    (h5 : LL x b d e 5 0 ∨ LL x b d e 5 3) : Gen.LexAny F := by
  rcases h5 with h5 | h5
  · exact gen_closer F eR4 (by norm_num) eR4_inj _ _ eR4_cyc b d e (by memU) (by memU)
      [(0, 1), (3, 2), (4, 3), (5, 0)] (by prsT) (by decide)
  · exact gen_closer F eR4 (by norm_num) eR4_inj _ _ eR4_cyc b d e (by memU) (by memU)
      [(0, 1), (3, 2), (4, 3), (5, 4)] (by prsT) (by decide)

theorem core_f5 (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2) (g3 : FD F b d e 3) (g4 : FD F b d e 4)
    (g5 : FD F b d e 5) (h64 : LL x b d e 6 4) (h43 : LL x b d e 4 3) (h35 : LL x b d e 3 5)
    (h62 : LL x b d e 6 2) : Gen.LexAny F :=
  gen_closer F rf (by norm_num) rf_inj _ _ rf_cyc b d e (by memU) (by memU)
    [(4, 3), (3, 2), (2, 1), (4, 0)] (by prsT) (by decide)
end core

/-! ## facet signs at the views -/

section signs
variable (F : S0xFac 9 s0x_S24 x)

theorem n8_tp : 0 < ⟪F.N 8, x 6 - x 0⟫ := by
  rw [← F.hN, F.zero 8 6 (by decide)]; linarith [F.neg 8 0 (by decide)]
theorem n0_tm : 0 < ⟪F.N 0, x 0 - x 6⟫ := by
  have := C2Up025.t_n0 F; rw [← neg_sub, inner_neg_right]; linarith
theorem n2_tm : 0 < ⟪F.N 2, x 0 - x 6⟫ := by
  have := C2Up025.t_n2 F; rw [← neg_sub, inner_neg_right]; linarith
theorem n8_tm : ⟪F.N 8, x 0 - x 6⟫ < 0 := by
  have := n8_tp F; rw [← neg_sub, inner_neg_right]; linarith

/-- facets at `(E, x6 - x0, 0)` that need no shape hypothesis -/
theorem fdTp0 : FD F (x 2 - x 0) (x 6 - x 0) 0 0 :=
  Or.inr ⟨by rw [C2Up025.e_n0 F, neg_zero], Or.inl (neg_pos.2 (C2Up025.t_n0 F))⟩
theorem fdTp2 : FD F (x 2 - x 0) (x 6 - x 0) 0 2 :=
  Or.inr ⟨by rw [C2Up025.e_n2 F, neg_zero], Or.inl (neg_pos.2 (C2Up025.t_n2 F))⟩
theorem fuTm0 : FU F (x 2 - x 0) (x 0 - x 6) 0 0 := Or.inr ⟨C2Up025.e_n0 F, Or.inl (n0_tm F)⟩
theorem fuTm2 : FU F (x 2 - x 0) (x 0 - x 6) 0 2 := Or.inr ⟨C2Up025.e_n2 F, Or.inl (n2_tm F)⟩
theorem fdE1 (d e : ℝ³) : FD F (x 2 - x 0) d e 1 := Or.inl (neg_pos.2 (C2Up025.e_n1 F))
theorem fdE3 (d e : ℝ³) : FD F (x 2 - x 0) d e 3 := Or.inl (neg_pos.2 (C2Up025.e_n3 F))
theorem fdE4 (d e : ℝ³) : FD F (x 2 - x 0) d e 4 := Or.inl (neg_pos.2 (C2Up025.e_n4 F))
theorem fuE5 (d e : ℝ³) : FU F (x 2 - x 0) d e 5 := Or.inl (C2Up025.e_n5 F)
theorem fuE6 (d e : ℝ³) : FU F (x 2 - x 0) d e 6 := Or.inl (C2Up025.e_n6 F)
theorem fuE7 (d e : ℝ³) : FU F (x 2 - x 0) d e 7 := Or.inl (C2Up025.e_n7 F)
/-- `346` DOWN at `E` (strict), any tilts -/
theorem fdE8 (h : ⟪F.N 8, x 2 - x 0⟫ < 0) (d e : ℝ³) : FD F (x 2 - x 0) d e 8 := Or.inl (neg_pos.2 h)
theorem fuE8 (h : 0 < ⟪F.N 8, x 2 - x 0⟫) (d e : ℝ³) : FU F (x 2 - x 0) d e 8 := Or.inl h
/-- `346` UP at `(E, x6 - x0)` when `n8.E ≥ 0` -/
theorem fuE8p (h : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) (e : ℝ³) : FU F (x 2 - x 0) (x 6 - x 0) e 8 := by
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, Or.inl (n8_tp F)⟩
/-- `346` DOWN at `(E, x0 - x6)` when `n8.E ≤ 0` -/
theorem fdE8m (h : ⟪F.N 8, x 2 - x 0⟫ ≤ 0) (e : ℝ³) : FD F (x 2 - x 0) (x 0 - x 6) e 8 := by
  rcases h.lt_or_eq with h | h
  · exact Or.inl (neg_pos.2 h)
  · exact Or.inr ⟨by rw [h, neg_zero], Or.inl (neg_pos.2 (n8_tm F))⟩

/-! ## edge-02 rims as functions of strict real depth rows at `E` -/

theorem e02_rim1 (h8 : ⟪F.N 8, x 2 - x 0⟫ < 0)
    (h36 : ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫) (h61 : ⟪x 6, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫)
    (h12 : ⟪x 1, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫) : Gen.LexAny F :=
  core_r1 F _ (x 6 - x 0) 0 (fuE5 F _ _) (fuE6 F _ _) (fuE7 F _ _) (fdTp0 F) (fdE1 F _ _) (fdTp2 F)
    (fdE3 F _ _) (fdE4 F _ _) (fdE8 F h8 _ _) (ll_of_lt h36) (ll_of_lt h61) (ll_of_lt h12)

theorem e02_rim2 (h8 : ⟪F.N 8, x 2 - x 0⟫ ≤ 0)
    (h01 : ⟪x 0, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫) (h36 : ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫)
    (h16 : ⟪x 1, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫ ∨
      (⟪x 6, x 2 - x 0⟫ ≤ ⟪x 1, x 2 - x 0⟫ ∧ ⟪x 6, x 0 - x 6⟫ < ⟪x 1, x 0 - x 6⟫))
    (h5 : ⟪x 5, x 2 - x 0⟫ < ⟪x 0, x 2 - x 0⟫ ∨ ⟪x 5, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫) : Gen.LexAny F :=
  core_r2 F _ (x 0 - x 6) 0 (fuTm0 F) (fuTm2 F) (fuE5 F _ _) (fuE6 F _ _) (fuE7 F _ _) (fdE1 F _ _)
    (fdE3 F _ _) (fdE4 F _ _) (fdE8m F h8 _) (ll_of_lt h01) (ll_of_lt h36)
    (h16.imp ll_of_lt (fun h => ll_of_le_tie h.1 h.2)) (h5.imp ll_of_lt ll_of_lt)

theorem e02_rim3 (h8 : 0 ≤ ⟪F.N 8, x 2 - x 0⟫)
    (h46 : ⟪x 4, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫) (h61 : ⟪x 6, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫)
    (h12 : ⟪x 1, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫)
    (h : ⟪x 3, x 2 - x 0⟫ < ⟪x 4, x 2 - x 0⟫ ∨
      (⟪x 4, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫ ∧ ⟪x 3, x 2 - x 0⟫ < ⟪x 5, x 2 - x 0⟫)) : Gen.LexAny F :=
  core_r3 F _ (x 6 - x 0) 0 (fuE5 F _ _) (fuE6 F _ _) (fuE7 F _ _) (fuE8p F h8 _) (fdTp0 F) (fdE1 F _ _)
    (fdTp2 F) (fdE3 F _ _) (fdE4 F _ _) (ll_of_lt h46) (ll_of_lt h61) (ll_of_lt h12)
    (h.imp ll_of_lt (fun h => ⟨ll_of_lt h.1, ll_of_lt h.2⟩))

theorem e02_rim4 (h8 : 0 < ⟪F.N 8, x 2 - x 0⟫)
    (h01 : ⟪x 0, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫) (h46 : ⟪x 4, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫)
    (h34 : ⟪x 3, x 2 - x 0⟫ < ⟪x 4, x 2 - x 0⟫)
    (h5 : ⟪x 5, x 2 - x 0⟫ < ⟪x 0, x 2 - x 0⟫ ∨ ⟪x 5, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫) : Gen.LexAny F :=
  core_r4 F _ (x 0 - x 6) 0 (fuTm0 F) (fuTm2 F) (fuE5 F _ _) (fuE6 F _ _) (fuE7 F _ _) (fuE8 F h8 _ _)
    (fdE1 F _ _) (fdE3 F _ _) (fdE4 F _ _) (ll_of_lt h01) (ll_of_lt h46) (ll_of_lt h34)
    (h5.imp ll_of_lt ll_of_lt)

/-! ## the F5 view `(x5 - x0, E, x6 - x0)`, rim `2-5-3-4-6` -/

theorem f5_rim25346 (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (h8 : 0 < ⟪F.N 8, x 5 - x 0⟫)
    (h64 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫) (h43 : ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫)
    (h35 : ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) (h62 : ⟪x 6, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫) :
    Gen.LexAny F := by
  have nb : ∀ t : Fin 9, ⟪F.N t, x 5 - x 0⟫ = F.f t (x 5) - F.f t (x 0) := fun t => (F.hN t _ _).symm
  refine core_f5 F (x 5 - x 0) (x 2 - x 0) (x 6 - x 0) ?_ (Or.inl h7) (Or.inl h8) ?_ ?_ ?_ ?_ ?_ (Or.inl (neg_pos.2 h5))
    (ll_of_lt h64) (ll_of_lt h43) (ll_of_lt h35) (ll_of_lt h62)
  · exact Or.inl (by rw [nb, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)])
  · exact Or.inl (neg_pos.2 (by rw [nb, F.zero 0 0 (by decide)]; linarith [F.neg 0 5 (by decide)]))
  · exact Or.inl (neg_pos.2 (by rw [nb, F.zero 1 0 (by decide)]; linarith [F.neg 1 5 (by decide)]))
  · exact Or.inr ⟨by rw [nb, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring,
      Or.inr ⟨by rw [C2Up025.e_n2 F, neg_zero], neg_pos.2 (C2Up025.t_n2 F)⟩⟩
  · exact Or.inr ⟨by rw [nb, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring,
      Or.inl (neg_pos.2 (C2Up025.e_n3 F))⟩
  · exact Or.inl (neg_pos.2 (by rw [nb, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]))

end signs

/-! ## leaf-f depth facts at `E` (tie `z0 = z2` at `b'`, `r > 1`, `z6 ≤ z2`) -/

section depth

theorem e02_z6_le_z2 (h26 : ⟪x 2 - x 0, x 6 - x 2⟫ ≤ 0) : ⟪x 6, x 2 - x 0⟫ ≤ ⟪x 2, x 2 - x 0⟫ := by
  have e : ⟪x 6 - x 2, x 2 - x 0⟫ = ⟪x 6, x 2 - x 0⟫ - ⟪x 2, x 2 - x 0⟫ := inner_sub_left _ _ _
  linarith [real_inner_comm (x 2 - x 0) (x 6 - x 2)]

theorem e02_z3_le_z6 (F : S0xFac 9 s0x_S24 x) (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) (hr : 1 < oblX6 x 3)
    (h62 : ⟪x 6, x 2 - x 0⟫ ≤ ⟪x 2, x 2 - x 0⟫) : ⟪x 3, x 2 - x 0⟫ ≤ ⟪x 6, x 2 - x 0⟫ := by
  have e := C2Up025.z3_sub_z6 F htie
  nlinarith [mul_nonneg (sub_nonneg.2 hr.le) (sub_nonneg.2 h62)]

theorem e02_z3_lt_z6 (F : S0xFac 9 s0x_S24 x) (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) (hr : 1 < oblX6 x 3)
    (h62 : ⟪x 6, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫) : ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫ := by
  have e := C2Up025.z3_sub_z6 F htie
  nlinarith [mul_pos (sub_pos.2 hr) (sub_pos.2 h62)]

/-- `b - a ω3 < 0`, i.e. `X2(4) < ω3 X0(4)` (from `a q - b p > 0`, `r > 1`) -/
theorem e02_b_lt (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) : oblX2 x 4 < omega3 x * oblX0 x 4 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hw := Minimality.C2E36.omega3_mul_X0 F
  have hD := A585.aqbp_pos F
  have : oblX2 x 4 * oblX0 x 3 < (omega3 x * oblX0 x 4) * oblX0 x 3 := by
    nlinarith [mul_pos ha (sub_pos.2 hr)]
  exact lt_of_mul_lt_mul_right this hp.le

/-- `n8 . E ≥ 0` forces `c = X6(4) > 1` -/
theorem e02_c_gt_one (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (h8 : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) : 1 < oblX6 x 4 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hD := A585.aqbp_pos F
  have hs : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have e3 := T24.M4.fac_eval F 8 3
  have e4 := T24.M4.fac_eval F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  rw [C2Up025.ne_eq'] at h8
  set p := oblX0 x 3; set q := oblX2 x 3; set r := oblX6 x 3
  set a := oblX0 x 4; set b := oblX2 x 4; set c := oblX6 x 4
  set s := F.f 8 (x 1); set f0 := F.f 8 (x 0); set f2 := F.f 8 (x 2)
  have E1 : p * (f0 - s) + q * (f2 - s) = (1 - r) * (-s) := by linear_combination -e3
  have E2 : a * (f0 - s) + b * (f2 - s) = (1 - c) * (-s) := by linear_combination -e4
  have key : (a * q - b * p) * (f2 - f0) = (-s) * ((p + q) * (c - 1) - (a + b) * (r - 1)) := by
    linear_combination (a + b) * E1 - (p + q) * E2
  by_contra hc; push Not at hc
  have h1 : (p + q) * (c - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h2 : 0 < (a + b) * (r - 1) := mul_pos (by linarith) (by linarith)
  have h3 : 0 ≤ (a * q - b * p) * (f2 - f0) := mul_nonneg hD.le (by linarith)
  nlinarith [mul_pos (neg_pos.2 hs) h2]

/-- `z4 < z6` at `E` when `c ≥ 1` and `z6 < z1` -/
theorem e02_z4_lt_z6 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) (hr : 1 < oblX6 x 3)
    (hc : 1 ≤ oblX6 x 4) (h61 : ⟪x 6, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫) :
    ⟪x 4, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫ := by
  have h4 := C2Up025.zrep F (x 2 - x 0) 4
  have ht := C2Up025.tie_e htie
  have hZ := C2Up025.Z2e_pos F hO
  have hb := e02_b_lt F hr
  have T := Minimality.T24.M4.type24OfFac F
  simp only [inner_sub_left] at h4 ht hZ
  have key : ⟪x 4, x 2 - x 0⟫ - ⟪x 6, x 2 - x 0⟫ =
      (oblX2 x 4 - omega3 x * oblX0 x 4) * (⟪x 2, x 2 - x 0⟫ - ⟪x 1, x 2 - x 0⟫) +
        (oblX6 x 4 - 1) * (⟪x 6, x 2 - x 0⟫ - ⟪x 1, x 2 - x 0⟫) := by
    linear_combination h4 + oblX0 x 4 * ht
  nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hb) hZ,
    mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 h61.le)]

end depth



/-! ## leaf f (`C2ResTie`): the four rims from `OB1`, `Cell2TieRes`, `r > 1` and shape rows -/

section leaf
variable (F : S0xFac 9 s0x_S24 x)
include F

/-- tilt row of `x0 - x6` at the depth tie `z6 = z1`: `z6 < z1` in the second lex level (`OB1`). -/
theorem tm_61 (hO : OB1 x) : ⟪x 6, x 0 - x 6⟫ < ⟪x 1, x 0 - x 6⟫ := by
  have hne : x 6 - x 1 ≠ 0 := by
    intro h
    have h0 : x 6 = x 1 := sub_eq_zero.1 h
    have z := F.zero 0 1 (by decide)
    have n := F.neg 0 6 (by decide)
    rw [h0] at n; linarith
  have hp := real_inner_self_pos.2 hne
  have h06 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.1
  have e : ⟪x 1, x 0 - x 6⟫ - ⟪x 6, x 0 - x 6⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    have e1 : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
    rw [← inner_sub_left, e1, inner_sub_right, show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left,
      inner_neg_left, real_inner_comm (x 0 - x 1) (x 6 - x 1)]
    ring
  linarith

theorem leafF_rim1 (hO : OB1 x) (hres : Cell2TieRes x) (hr : 1 < oblX6 x 3)
    (h8 : ⟪F.N 8, x 2 - x 0⟫ < 0) (h61 : ⟪x 6, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫) : Gen.LexAny F := by
  have h12 := C2Up025.z1_lt_z2_e F hO
  exact e02_rim1 F h8 (e02_z3_lt_z6 F hres.1 hr (h61.trans h12)) h61 h12

theorem leafF_rim2 (hO : OB1 x) (hres : Cell2TieRes x) (hr : 1 < oblX6 x 3)
    (h8 : ⟪F.N 8, x 2 - x 0⟫ ≤ 0) (h62 : ⟪x 6, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫)
    (h5 : ⟪x 5, x 2 - x 0⟫ < ⟪x 0, x 2 - x 0⟫ ∨ ⟪x 5, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫) : Gen.LexAny F := by
  refine e02_rim2 F h8 (C2Up025.z0_lt_z1_e F hO) (e02_z3_lt_z6 F hres.1 hr h62) ?_ h5
  rcases lt_or_ge (⟪x 1, x 2 - x 0⟫) (⟪x 6, x 2 - x 0⟫) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, tm_61 F hO⟩

theorem leafF_rim3 (hO : OB1 x) (hres : Cell2TieRes x) (hr : 1 < oblX6 x 3)
    (h8 : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) (h61 : ⟪x 6, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫)
    (h : ⟪x 3, x 2 - x 0⟫ < ⟪x 4, x 2 - x 0⟫ ∨
      (⟪x 4, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫ ∧ ⟪x 3, x 2 - x 0⟫ < ⟪x 5, x 2 - x 0⟫)) : Gen.LexAny F :=
  e02_rim3 F h8 (e02_z4_lt_z6 F hO hres.1 hr (e02_c_gt_one F hr h8).le h61) h61
    (C2Up025.z1_lt_z2_e F hO) h

theorem leafF_rim4 (hO : OB1 x) (h8 : 0 < ⟪F.N 8, x 2 - x 0⟫)
    (h46 : ⟪x 4, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫) (h34 : ⟪x 3, x 2 - x 0⟫ < ⟪x 4, x 2 - x 0⟫)
    (h5 : ⟪x 5, x 2 - x 0⟫ < ⟪x 0, x 2 - x 0⟫ ∨ ⟪x 5, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫) : Gen.LexAny F :=
  e02_rim4 F h8 (C2Up025.z0_lt_z1_e F hO) h46 h34 h5

end leaf

/-! ## (4) `B17Facts ∧ b2 < b3 ∧ 0 < (x3 - x5).(x3 - x2)` closes by `U36.e23_lexAny` -/

section open38
variable (F : S0xFac 9 s0x_S24 x)
include F

/-- `z6(x3 - x2) > 0` (z relative to `x1`) from the mirror row (19) `g + j <= w (Y + j)`, `PD`, `q <= 1`
(A628 Lemma 1; `WallU36.z6u_pos` with the `HoleRows` row replaced by the mirror row). -/
theorem z6u_pos_of_row (hO : OB1 x) (hq : oblX2 x 3 ≤ 1)
    (hrow : ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ ≤
      omega3 x * (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫)) :
    0 < ⟪x 6 - x 1, x 3 - x 2⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hw : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have hrep := Minimality.Cell2LC.hrep x F 3
  have e : ⟪x 6 - x 1, x 3 - x 2⟫ = oblX0 x 3 * ⟪x 6 - x 1, x 0 - x 1⟫ +
      (oblX2 x 3 - 1) * ⟪x 6 - x 1, x 2 - x 1⟫ + oblX6 x 3 * ⟪x 6 - x 1, x 6 - x 1⟫ := by
    have : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    rw [this, hrep]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
    ring
  have ca : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have cb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have hY : 0 < Gm x 2 2 := by
    have := LC126Red.gm_quad F 0 0 1 (by simp)
    simpa using this
  have hg : 0 < Gm x 0 0 := by
    have := LC126Red.gm_quad F 1 0 0 (by simp)
    simpa using this
  have hcs : 0 < Gm x 2 2 * (Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2) := by
    have := LC126Red.gm_quad F (Gm x 2 2) 0 (-Gm x 0 2) (by
      intro h; exact hY.ne' h.1)
    nlinarith
  have hcs' : Gm x 0 2 ^ 2 < Gm x 0 0 * Gm x 2 2 := by
    have := (pos_iff_pos_of_mul_pos hcs).1 hY
    linarith
  rw [g00, g22, g02] at hcs'
  rw [g00] at hg
  rw [g22] at hY
  rw [e, ca, cb]
  have := WallU36.z6u_core (g := ⟪x 0 - x 1, x 0 - x 1⟫) (Y := ⟪x 6 - x 1, x 6 - x 1⟫)
    (j := -⟪x 0 - x 1, x 6 - x 1⟫) (k := -⟪x 2 - x 1, x 6 - x 1⟫) (p := oblX0 x 3) (q := oblX2 x 3)
    (r := oblX6 x 3) (w := omega3 x)
    hY (by linarith [hO.2.1]) (by linarith [hO.2.2]) hp hq hw (by nlinarith) (by linarith)
  nlinarith

/-- **A628 Corollary**: on `B17Facts`, `b2 < b3` and `0 < (x3 - x5).(x3 - x2)` give `LexAny`
(`U36.e23_lexAny` at `b = x3 - x2`, tilt `x0 - x2`; `h16` is automatic). -/
theorem open38_e23 {s t : ℝ} (hB : B17Asm.B17Facts x F s t)
    (hb : ⟪x 5 - x 0, x 2 - x 0⟫ < ⟪x 5 - x 0, x 3 - x 0⟫) (h53 : 0 < ⟪x 3 - x 5, x 3 - x 2⟫) :
    Gen.LexAny F := by
  have hCR := hB.1
  have hq0 : Yf x 3 1 ≤ 1 := hB.2.2.2.1
  have hq : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq0
  have hO : OB1 x := hCR.1
  have h6 := z6u_pos_of_row F hO hq (B17Bridge.mirror_rows hCR hq0).1
  have e05 : ⟪x 5 - x 0, x 3 - x 2⟫ = ⟪x 5 - x 0, x 3 - x 0⟫ - ⟪x 5 - x 0, x 2 - x 0⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  refine U36.e23_lexAny F hq ?_ ?_ ?_
  · have := inner_sub_left (x 5) (x 0) (x 3 - x 2) (𝕜 := ℝ)
    linarith
  · have := inner_sub_left (x 3) (x 5) (x 3 - x 2) (𝕜 := ℝ)
    linarith
  · have := inner_sub_left (x 6) (x 1) (x 3 - x 2) (𝕜 := ℝ)
    linarith

/-- **A628 Lemma 2** (identity): `b3 - b2 = p N.(A + w C) + (1 - q)(b6 - b2)` with `N = x5 - x0`, `A = x0 - x1`,
`C = x6 - x1`, `b_k = N.(x_k - x0)`. -/
theorem b3_sub_b2_eq :
    ⟪x 5 - x 0, x 3 - x 2⟫ = oblX0 x 3 * ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ +
      (1 - oblX2 x 3) * ⟪x 5 - x 0, x 6 - x 2⟫ := by
  have hp : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (by decide)
  have hw : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have hrep := Minimality.Cell2LC.hrep x F 3
  have hr : oblX6 x 3 = oblX0 x 3 * omega3 x + 1 - oblX2 x 3 := by linarith
  have v : x 3 - x 2 = oblX0 x 3 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) + (1 - oblX2 x 3) • (x 6 - x 2) := by
    have : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    rw [this, hrep, hr]; module
  rw [v, inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- hence `b2 ≤ b3` on `q = 1` (mirror row (28): `N.(A + w C) ≥ 0`). -/
theorem b2_le_b3_of_q1 {s t : ℝ} (hB : B17Asm.B17Facts x F s t) (hq1 : oblX2 x 3 = 1) :
    ⟪x 5 - x 0, x 2 - x 0⟫ ≤ ⟪x 5 - x 0, x 3 - x 0⟫ := by
  have hp : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (by decide)
  have hm := (B17Bridge.mirror_rows hB.1 hB.2.2.2.1).2
  have e := b3_sub_b2_eq F (x := x)
  have e05 : ⟪x 5 - x 0, x 3 - x 2⟫ = ⟪x 5 - x 0, x 3 - x 0⟫ - ⟪x 5 - x 0, x 2 - x 0⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [hq1] at e
  nlinarith [mul_nonneg hp.le hm]

end open38

end Minimality.Edge02
