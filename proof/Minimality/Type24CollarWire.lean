/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailCollarCover
public import Minimality.Type24Tail12Fac
public import Minimality.Type24TailCollarA0D
public import Minimality.Type24CollarC4
public import Minimality.Type24CollarA2T
public import Minimality.Type24TailFinal
public import Minimality.Type24TailTies

@[expose] public section

/-!
# Type 24 collar wiring (`Type24CollarWire`)

Wires the collar cover (`collar_cover`) to the class-wise closers:
class `i = 0`: `tailA0_core_collar`; `i = 1`: `collar_i1_empty_C` (pivot rows FA, FD);
`i = 2`, `a3 > 1`: `collar_i2_a3gt1_piv` (rows G, FD, K46, J); `i = 3`: the 418 pivot
(`tail3_noL2`, no L2 failure needed).  The five validity facts (`PivValid` of FA, FD, G, K46,
and J on `a3 > 1`) and the open cell `i = 2`, `a3 <= 1` are carried as named Props.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace Minimality.T24.CollarWire

open scoped RealInnerProductSpace
open Finset Matrix Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarI1
  Minimality.T24.CollarI1T Minimality.T24.CollarA2T Minimality.T24.TailFinal
  Minimality.T24.TailCollar

/-! ### Cycles -/

/-- FA and G cycle `0 5 3 6`. -/
def cycFA : ZMod 4 → Fin 7 := ![0, 5, 3, 6]
/-- FD cycle `0 2 3 4` (= `Cell0234.c0234`). -/
def cycFD : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
/-- J cycle `0 1 2 3 5`. -/
def cycJ : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 5]

theorem cycFA_inj : Function.Injective cycFA := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
theorem cycFD_inj : Function.Injective cycFD := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
theorem cycJ_inj : Function.Injective cycJ := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

/-! ### Collar premises and the named Props -/

/-! ### Helpers -/

private theorem level0_nonpos' {r : Fin 2 → ℝ} (h : ¬ LexPosL r) : r 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  exact h ⟨0, fun l' hl' => absurd hl' (by simp), hlt⟩

private theorem level0_nonneg' {r : Fin 2 → ℝ} (h : LexPosL r) : 0 ≤ r 0 := by
  obtain ⟨l, hl0, hlpos⟩ := h
  fin_cases l
  · exact hlpos.le
  · exact (hl0 0 (by decide)).ge

private theorem ff4 {P : Fin 4 → Prop} (h : ∃ i : Fin 4, ¬ P i) :
    ∃ i : Fin 4, (∀ o : Fin 4, o < i → P o) ∧ ¬ P i := by
  by_cases h0 : P 0
  · by_cases h1 : P 1
    · by_cases h2 : P 2
      · by_cases h3 : P 3
        · obtain ⟨i, hi⟩ := h
          fin_cases i <;> contradiction
        · refine ⟨3, fun o ho => ?_, h3⟩
          fin_cases o <;> first | exact h0 | exact h1 | exact h2 | exact absurd ho (by decide)
      · refine ⟨2, fun o ho => ?_, h2⟩
        fin_cases o <;> first | exact h0 | exact h1 | exact absurd ho (by decide)
    · refine ⟨1, fun o ho => ?_, h1⟩
      fin_cases o <;> first | exact h0 | exact absurd ho (by decide)
  · exact ⟨0, fun o ho => absurd ho (by simp), h0⟩

/-- A valid pivot either has `pairG <= 0` or gives a passage. -/
theorem rowOr {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (cyc : ZMod k → Fin 7) (hcyc : Function.Injective cyc) {ρ σ : Fin 3 → ℝ}
    (hPV : ∃ q s, PivValid (frameY x 1 0 2 6) cyc ρ σ q s) :
    pairG (frameGram x 1 0 2 6) (pivC ρ σ) ≤ 0 ∨ IsRupert (univ.image x) := by
  by_cases hp : 0 < pairG (frameGram x 1 0 2 6) (pivC ρ σ)
  · obtain ⟨q, s, h⟩ := hPV
    exact Or.inr (leaf_gen24 (frameE_det_ne_of_fac F) (EdgeViewLink.inj_of_fac24 F) hk cyc hcyc
      q s h hp)
  · exact Or.inl (not_lt.1 hp)

/-- Class `i = 3` without an L2 failure: the 418 pivot. -/
theorem tail3_noL2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hhold : ∀ o : Fin 4, o < 3 → LexPosL fun l : Fin 2 =>
      pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 o l))
    (h3 : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 3 0) ≤ 0) :
    IsRupert (univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have hA0 : 0 ≤ pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) :=
    level0_nonneg' (hhold 0 (by decide))
  rcases lt_or_eq_of_le h3 with hlt | heq
  · have hpiv := pivValid_418_of_T F hC ht hx3 hg1 (q0_TH (frameY x 1 0 2 6))
      (s0_TH (frameY x 1 0 2 6)) (s418Open_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB)
    obtain ⟨c, hc, hid⟩ := halign_418_of_T F
    have hval : pairG (frameGram x 1 0 2 6)
        (pivC (rho418 (frameY x 1 0 2 6)) (sig418 (frameY x 1 0 2 6))) =
        c * (pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) -
          pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 3 0)) := by
      have h' : ∀ a b, pivC (rho418 (frameY x 1 0 2 6)) (sig418 (frameY x 1 0 2 6)) a b =
          -c * (rowL1_note x 1 0 2 6 3 0 a b - rowL1_note x 1 0 2 6 0 0 a b) := by
        intro a b; linarith [hid a b]
      simp only [pairG, Fin.sum_univ_three, h']
      ring
    have hp : 0 < pairG (frameGram x 1 0 2 6)
        (pivC (rho418 (frameY x 1 0 2 6)) (sig418 (frameY x 1 0 2 6))) := by
      rw [hval]; exact mul_pos hc (by linarith)
    exact leaf_gen24 hE (EdgeViewLink.inj_of_fac24 F) (k := 5) (by norm_num) c04625 c04625_inj
      _ _ hpiv hp
  · by_cases hpos : 0 < pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0)
    · exact Minimality.T24.TailTies.tie_418 F hC hs ht hx3 hg1 hg5 hPhiA hPhiB (j := 0)
        ⟨hE, hGo, fun o ho => hhold o (by simpa using ho), fun o ho => absurd ho (by simp)⟩
        heq hpos
    · exact Minimality.T24.TailCollarA0.tailA0_core_collar F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB
        hE hGo (not_lt.1 hpos)

/-! ### The wiring theorem -/

end Minimality.T24.CollarWire
