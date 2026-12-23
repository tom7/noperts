module

public import Minimality.Type24SAT.K24.Wire24
public import Minimality.Type24SAT.K24.LinkONES
public import Minimality.Sym24Transport

@[expose] public section

/-!
# Type 24: what the SAT core leaves

`Resid24` is the type 24 residual: `OB1`, the class `mpppz` (`ZRes24`), or one of the classes `mpppp`, `mpppm`.
`rupert_or_resid24` takes the nine facet witnesses of the skeleton's type 24 branch (`RealizesFaces`) and gives Rupert or
`Resid24 x`.  The proof uses the single SAT core `H24K.SAT.core24One` (for `x`, its mirror image and its image under the
symmetry `pi24`), and `Par.isRupert_par` on the parallel stratum.
-/

open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24
open Minimality Minimality.H21 Minimality.T24.SAT
open Minimality.H29.SAT (mir mir_sub mir_det3 mir_inner mirFac isRupert_of_mir)

/-- The class `mpppz` (either orientation). -/
def ZRes24 (x : Fin 7 → ℝ³) : Prop :=
  clsz24 x (some false) (some true) (some true) (some true) none

/-- **The type 24 residual**: the obtuse corner `OB1`, the zero class `mpppz` (`ZRes24`), or one of the classes `mpppp`,
`mpppm`. -/
def Resid24 (x : Fin 7 → ℝ³) : Prop :=
  H24K.SAT.OB1 x ∨ ZRes24 x ∨ cls24 x false true true true true ∨ cls24 x false true true true false

/-- Off `OB1`, with a weakly wrong sign of `[1234]` in either orientation: Rupert. -/
private theorem isRupert_wrong1234 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x)
    (hs : chi24 x * b1234 x ≤ 0) : IsRupert (univ.image x) := by
  by_cases hS : H24K.SAT.ParStr x F
  · exact Par.isRupert_par F hS.1 hS.2
  rcases lt_or_gt_of_ne (chi24_ne F) with hc | hc
  · exact H24K.SAT.core24One F hc (nonneg_of_mul_nonpos_right hs hc) hO hS
  · refine isRupert_of_mir (H24K.SAT.core24One (mirFac F) ?_ ?_ (H24K.SAT.ob1_mir hO) ?_)
    · show det3 _ _ _ < 0; rw [mdet24]; exact neg_neg_of_pos hc
    · show 0 ≤ det3 _ _ _; rw [mdet24]; exact neg_nonneg.2 (nonpos_of_mul_nonpos_right hs hc)
    · intro h
      apply hS
      simpa only [H24K.SAT.ParStr, ParD, mirFac, ← mir_sub, mir_det3, mir_inner, neg_eq_zero] using h

private theorem neg_of_not {a b : ℝ} (h : ¬ a * b ≤ 0) (ha : a < 0) : b < 0 := by
  by_contra hb; exact h (mul_nonpos_of_nonpos_of_nonneg ha.le (not_lt.1 hb))

/-- **One core closes everything off `Resid24`**: off `OB1`, if `[1234]` or its `pi24` image `[1356]` has a weakly wrong sign
the core applies; otherwise `exclw_R1` and `exclw_RB` fix the signs of `[1245]` and `[1456]`, and the three cases of `[2456]`
are the three classes of `Resid24`. -/
private theorem resid24_of_fac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    IsRupert (univ.image x) ∨ Resid24 x := by
  by_cases hO : H24K.SAT.OB1 x
  · exact Or.inr (Or.inl hO)
  by_cases ha : chi24 x * b1234 x ≤ 0
  · exact Or.inl (isRupert_wrong1234 F hO ha)
  by_cases hb : chi24 (x ∘ Sym.pi24) * b1234 (x ∘ Sym.pi24) ≤ 0
  · refine Or.inl (Sym.isRupert_of_comp_pi24 (isRupert_wrong1234 (Sym.sym24 F) (fun h => hO ?_) hb))
    obtain ⟨z1, z2, z3⟩ := h
    exact ⟨z2, z1, by rw [real_inner_comm]; exact z3⟩
  have ec : chi24 (x ∘ Sym.pi24) = - chi24 x := by
    show det3 (x 1 - x 0) (x 6 - x 0) (x 2 - x 0) = - det3 (x 1 - x 0) (x 2 - x 0) (x 6 - x 0)
    simp only [det3_expand]; ring
  have eb : b1234 (x ∘ Sym.pi24) = b1356 x := by
    show det3 (x 6 - x 1) (x 3 - x 1) (x 5 - x 1) = det3 (x 3 - x 1) (x 5 - x 1) (x 6 - x 1)
    simp only [det3_expand]; ring
  rw [ec, eb] at hb
  right
  rcases lt_or_gt_of_ne (chi24_ne F) with hc | hc
  · have a0 : b1234 x < 0 := neg_of_not ha hc
    have a2 : 0 < b1356 x := by
      by_contra h; exact hb (mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 h))
    have a1 : 0 < b1245 x := by
      by_contra h; exact exclw_R1 F hc (not_lt.1 h) a0.le
    have a3 : 0 < b1456 x := by
      by_contra h; exact exclw_RB F hc (not_lt.1 h) a2.le
    rcases lt_trichotomy (b2456 x) 0 with a4 | a4 | a4
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, a0, a1, a2, a3, a4⟩)))
    · exact Or.inr (Or.inl (Or.inl ⟨hc, a0, a1, a2, a3, a4⟩))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hc, a0, a1, a2, a3, a4⟩)))
  · have a0 : 0 < b1234 x := by
      by_contra h; exact ha (mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 h))
    have a2 : b1356 x < 0 := neg_of_not hb (by linarith)
    have a1 : b1245 x < 0 := by
      by_contra h; exact exclw_R1' F hc (not_lt.1 h) a0.le
    have a3 : b1456 x < 0 := by
      by_contra h; exact exclw_RB' F hc (not_lt.1 h) a2.le
    rcases lt_trichotomy (b2456 x) 0 with a4 | a4 | a4
    · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hc, a0, a1, a2, a3, a4⟩)))
    · exact Or.inr (Or.inl (Or.inr ⟨hc, a0, a1, a2, a3, a4⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, a0, a1, a2, a3, a4⟩)))

/-- **The type 24 branch, closed off the residual**: from the nine facet witnesses (`012 016 126 236 046 025 0345 235
346`, the skeleton's `hR`), the points are Rupert or `Resid24 x` holds. -/
theorem rupert_or_resid24 {x : Fin 7 → ℝ³} (fA fB fC fD fE fF fG fH fI : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({0, 1, 2} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({0, 1, 2} : Finset (Fin 7)) → fA (x i) < 0))
    (hB : ∀ i, (i ∈ ({0, 1, 6} : Finset (Fin 7)) → fB (x i) = 0) ∧
      (i ∉ ({0, 1, 6} : Finset (Fin 7)) → fB (x i) < 0))
    (hC : ∀ i, (i ∈ ({1, 2, 6} : Finset (Fin 7)) → fC (x i) = 0) ∧
      (i ∉ ({1, 2, 6} : Finset (Fin 7)) → fC (x i) < 0))
    (hD : ∀ i, (i ∈ ({2, 3, 6} : Finset (Fin 7)) → fD (x i) = 0) ∧
      (i ∉ ({2, 3, 6} : Finset (Fin 7)) → fD (x i) < 0))
    (hE : ∀ i, (i ∈ ({0, 4, 6} : Finset (Fin 7)) → fE (x i) = 0) ∧
      (i ∉ ({0, 4, 6} : Finset (Fin 7)) → fE (x i) < 0))
    (hF : ∀ i, (i ∈ ({0, 2, 5} : Finset (Fin 7)) → fF (x i) = 0) ∧
      (i ∉ ({0, 2, 5} : Finset (Fin 7)) → fF (x i) < 0))
    (hG : ∀ i, (i ∈ ({0, 3, 4, 5} : Finset (Fin 7)) → fG (x i) = 0) ∧
      (i ∉ ({0, 3, 4, 5} : Finset (Fin 7)) → fG (x i) < 0))
    (hH : ∀ i, (i ∈ ({2, 3, 5} : Finset (Fin 7)) → fH (x i) = 0) ∧
      (i ∉ ({2, 3, 5} : Finset (Fin 7)) → fH (x i) < 0))
    (hI : ∀ i, (i ∈ ({3, 4, 6} : Finset (Fin 7)) → fI (x i) = 0) ∧
      (i ∉ ({3, 4, 6} : Finset (Fin 7)) → fI (x i) < 0)) :
    IsRupert (univ.image x) ∨ Resid24 x := by
  refine resid24_of_fac (mkFac24 ![fA, fB, fF, fG, fE, fC, fH, fD, fI] ?_)
  intro t i
  fin_cases t
  exacts [hA i, hB i, hF i, hG i, hE i, hC i, hH i, hD i, hI i]

end Minimality.T24
