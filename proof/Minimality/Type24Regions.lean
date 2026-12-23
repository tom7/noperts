module

public import Minimality.TentApex
public import Minimality.Type24OutsideCbar
public import Minimality.M4bType24
public import Minimality.M4Type24

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT

/-!
# Type 24: the region skeleton of `Hole24R`

Every region predicate is stated in the frame functions of the tree (`oblX0`, `oblX2`, `oblX6`, `nC`) and in the
facet functionals of `F` (`F.f 8` = facet 346 gives sigma, `F.f 6` = facet 235 gives tau), so no existential
decomposition is needed.  `hole24R_cases` is proved by trichotomies only.  No region is claimed closed.
-/

namespace Minimality.T24.Reg

open Minimality.T24 Minimality.T24.A7

/-! ### Region predicates -/

/-- Off-OB1 region: exactly the hypotheses of S7 `offOB1_closed` beyond `Hole24R` (`CbarIn`, `not LexAny`):
frame forms of `b1234 < 0 < b1356, b1456`, and `a4 < 1 or a5 < 1`, off `OB1`. -/
def ROff (x : Fin 7 → ℝ³) : Prop :=
  ¬ H24K.SAT.OB1 x ∧
    oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 ∧
    0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 ∧
    0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 ∧
    (oblX0 x 4 < 1 ∨ oblX0 x 5 < 1)

/-- Off `OB1` with `a4 >= 1` and `a5 >= 1` (the complement of S7's last hypothesis). -/
def OffWall (x : Fin 7 → ℝ³) : Prop :=
  ¬ H24K.SAT.OB1 x ∧ 1 ≤ oblX0 x 4 ∧ 1 ≤ oblX0 x 5

/-! ### sigma and tau in the `h`-forms -/

/-! ### Bracket bridge: Resid24 off OB1 gives the three frame signs -/

theorem chi24_eq (x : Fin 7 → ℝ³) : chi24 x = - det24 x := by
  unfold chi24 det24 det3 vol3
  simp [Minimality.cross, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

/-- Plucker-type identity behind the frame forms of the class brackets. -/
theorem plucker (A B C p q : ℝ³) :
    det3 B p q * vol3 A B C =
      vol3 q B C * vol3 A B p - vol3 p B C * vol3 A B q := by
  unfold det3 vol3
  simp [Minimality.cross, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

private theorem plucker2 (A B C p q : ℝ³) :
    det3 p q C * vol3 A B C =
      vol3 p B C * vol3 A q C - vol3 q B C * vol3 A p C := by
  unfold det3 vol3
  simp [Minimality.cross, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem frame1234 {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) :
    oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 = b1234 x / det24 x := by
  have := plucker (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (x 3 - x 1) (x 4 - x 1)
  unfold oblX0 oblX6 b1234
  unfold det24 at hD ⊢
  rw [eq_div_iff hD]; field_simp
  linear_combination (-1 : ℝ) * this

theorem frame1356 {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) :
    oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 = b1356 x / det24 x := by
  have := plucker2 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (x 3 - x 1) (x 5 - x 1)
  unfold oblX0 oblX2 b1356
  unfold det24 at hD ⊢
  rw [eq_div_iff hD]; field_simp
  linear_combination (-1 : ℝ) * this

private theorem frame1456 {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) :
    oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 = b1456 x / det24 x := by
  have := plucker2 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (x 4 - x 1) (x 5 - x 1)
  unfold oblX0 oblX2 b1456
  unfold det24 at hD ⊢
  rw [eq_div_iff hD]; field_simp
  linear_combination (-1 : ℝ) * this

/-- Every non-`OB1` disjunct of `Resid24` has the bracket signs `[1234] < 0 < [1356], [1456]` in the reference
orientation (`[0126] < 0`), or all reversed in the mirror. -/
private theorem resid24_signs {x : Fin 7 → ℝ³} (h : Resid24 x) (hO : ¬ H24K.SAT.OB1 x) :
    (chi24 x < 0 ∧ b1234 x < 0 ∧ 0 < b1356 x ∧ 0 < b1456 x) ∨
      (0 < chi24 x ∧ 0 < b1234 x ∧ b1356 x < 0 ∧ b1456 x < 0) := by
  rcases h with h | h | h | h
  · exact absurd h hO
  · unfold ZRes24 clsz24 at h
    simp only [sgz, flipz, sg, Bool.not_true, Bool.not_false] at h
    rcases h with ⟨a, b, -, c, d, -⟩ | ⟨a, b, -, c, d, -⟩
    · exact Or.inl ⟨a, b, c, d⟩
    · exact Or.inr ⟨a, b, c, d⟩
  · unfold cls24 at h
    simp only [sg, Bool.not_true, Bool.not_false] at h
    rcases h with ⟨a, b, -, c, d, -⟩ | ⟨a, b, -, c, d, -⟩
    · exact Or.inl ⟨a, b, c, d⟩
    · exact Or.inr ⟨a, b, c, d⟩
  · unfold cls24 at h
    simp only [sg, Bool.not_true, Bool.not_false] at h
    rcases h with ⟨a, b, -, c, d, -⟩ | ⟨a, b, -, c, d, -⟩
    · exact Or.inl ⟨a, b, c, d⟩
    · exact Or.inr ⟨a, b, c, d⟩

/-- The three S7 frame signs hold on `Resid24` off `OB1`. -/
theorem resid24_frame_signs {x : Fin 7 → ℝ³} (h : Resid24 x) (hO : ¬ H24K.SAT.OB1 x) :
    oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 ∧
    0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 ∧
    0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 := by
  have hc := chi24_eq x
  rcases resid24_signs h hO with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · have hD : 0 < det24 x := by linarith
    rw [frame1234 hD.ne', frame1356 hD.ne', frame1456 hD.ne']
    exact ⟨div_neg_of_neg_of_pos b hD, div_pos c hD, div_pos d hD⟩
  · have hD : det24 x < 0 := by linarith
    rw [frame1234 hD.ne, frame1356 hD.ne, frame1456 hD.ne]
    exact ⟨div_neg_of_pos_of_neg b hD, div_pos_of_neg_of_neg c hD, div_pos_of_neg_of_neg d hD⟩

/-! ### The covering theorem -/

/-! ### `a4 > 1` and `a5 > 1` contradict `not Q45HalfPred` -/

end Minimality.T24.Reg
