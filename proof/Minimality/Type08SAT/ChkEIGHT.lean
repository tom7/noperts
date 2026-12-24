module

public import Minimality.Type08SAT.ChkEIGHTA
public import Minimality.Type08SAT.ChkEIGHTB
public import Minimality.Type08SAT.ChkEIGHTC
public import Minimality.Type08SAT.ChkEIGHTD
public import Minimality.Type08SAT.ChkEIGHTE
public import Minimality.Type08SAT.ChkEIGHTF
public import Minimality.Type08SAT.Core08

@[expose] public section

/-!
# Type 08: from the row checks to `Core08`

The three class clauses `clausesEIGHT` hold for a solid that is not a right prism (`NotPrism`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H08.SAT.shape Minimality.H08.SAT.ruleData Minimality.H08.SAT.tieData
namespace Minimality.H08K.SAT
open Minimality.H08.SAT Minimality.H16T.SAT Minimality.H29.SAT

/-- Every row of the core passes the check. -/
private theorem allOKEIGHT : ∀ ch ∈ rowsEIGHT, ∀ n ∈ ch, rowSK [] clausesEIGHT chunksEIGHT n = true := by
  intro ch hch n hn
  simp only [rowsEIGHT, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp chkEIGHT0 n hn
  · exact List.all_eq_true.mp chkEIGHT1 n hn
  · exact List.all_eq_true.mp chkEIGHT2 n hn
  · exact List.all_eq_true.mp chkEIGHT3 n hn
  · exact List.all_eq_true.mp chkEIGHT4 n hn
  · exact List.all_eq_true.mp chkEIGHT5 n hn
  · exact List.all_eq_true.mp chkEIGHT6 n hn
  · exact List.all_eq_true.mp chkEIGHT7 n hn
  · exact List.all_eq_true.mp chkEIGHT8 n hn
  · exact List.all_eq_true.mp chkEIGHT9 n hn
  · exact List.all_eq_true.mp chkEIGHT10 n hn
  · exact List.all_eq_true.mp chkEIGHT11 n hn
  · exact List.all_eq_true.mp chkEIGHT12 n hn
  · exact List.all_eq_true.mp chkEIGHT13 n hn
  · exact List.all_eq_true.mp chkEIGHT14 n hn
  · exact List.all_eq_true.mp chkEIGHT15 n hn
  · exact List.all_eq_true.mp chkEIGHT16 n hn
  · exact List.all_eq_true.mp chkEIGHT17 n hn
  · exact List.all_eq_true.mp chkEIGHT18 n hn
  · exact List.all_eq_true.mp chkEIGHT19 n hn

variable {x : Fin 7 → ℝ³}

/-- The three class clauses hold for a solid that is not a right prism. -/
private theorem clausesEIGHT_true (F : S0xFac 7 f08 x) (h : NotPrism x) :
    ∀ C ∈ clausesEIGHT, HoldsW (rhoW (geoF F)) C := by
  obtain ⟨h1, h2, h3⟩ := h
  have v0 : (geoF F).vv 0 = x 0 - x 1 := vv_geoF F 0 (by decide) rfl rfl
  have v1 : (geoF F).vv 1 = x 0 - x 2 := vv_geoF F 1 (by decide) rfl rfl
  have v3 : (geoF F).vv 3 = x 0 - x 4 := vv_geoF F 3 (by decide) rfl rfl
  have v7 : (geoF F).vv 7 = x 1 - x 3 := vv_geoF F 7 (by decide) rfl rfl
  have v11 : (geoF F).vv 11 = x 2 - x 3 := vv_geoF F 11 (by decide) rfl rfl
  have v13 : (geoF F).vv 13 = x 2 - x 5 := vv_geoF F 13 (by decide) rfl rfl
  have v17 : (geoF F).vv 17 = x 3 - x 6 := vv_geoF F 17 (by decide) rfl rfl
  have v18 : (geoF F).vv 18 = x 4 - x 5 := vv_geoF F 18 (by decide) rfl rfl
  have v20 : (geoF F).vv 20 = x 5 - x 6 := vv_geoF F 20 (by decide) rfl rfl
  intro C hC
  simp only [clausesEIGHT, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · by_contra hc
    refine h1 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := inner_zero_of_not hc (e := 1) (f := 13) (by simp) (by simp)
      rw [v1, v13] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 11) (f := 13) (by simp) (by simp)
      rw [v11, v13] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 1) (f := 3) (by simp) (by simp)
      rw [v1, v3] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 3) (f := 11) (by simp) (by simp)
      rw [v3, v11] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 1) (f := 17) (by simp) (by simp)
      rw [v1, v17] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 11) (f := 17) (by simp) (by simp)
      rw [v11, v17] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
  · by_contra hc
    refine h2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := inner_zero_of_not hc (e := 1) (f := 11) (by simp) (by simp)
      rw [v1, v11] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 11) (f := 13) (by simp) (by simp)
      rw [v11, v13] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 0) (f := 1) (by simp) (by simp)
      rw [v0, v1] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 0) (f := 13) (by simp) (by simp)
      rw [v0, v13] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 1) (f := 20) (by simp) (by simp)
      rw [v1, v20] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 13) (f := 20) (by simp) (by simp)
      rw [v13, v20] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
  · by_contra hc
    refine h3 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := inner_zero_of_not hc (e := 1) (f := 11) (by simp) (by simp)
      rw [v1, v11] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 1) (f := 13) (by simp) (by simp)
      rw [v1, v13] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 7) (f := 11) (by simp) (by simp)
      rw [v7, v11] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 7) (f := 13) (by simp) (by simp)
      rw [v7, v13] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 11) (f := 18) (by simp) (by simp)
      rw [v11, v18] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h
    · have h := inner_zero_of_not hc (e := 13) (f := 18) (by simp) (by simp)
      rw [v13, v18] at h
      simp only [Minimality.SignSAT.inn3, PiLp.sub_apply] at h ⊢
      first | linear_combination h | linear_combination -h

/-- **The core gives `Core08`**, from the unsatisfiability of its numbered clauses. -/
theorem rupert_of_core_dataEIGHT (hU : CoreUnsat rowsEIGHT) : Core08 := by
  intro y F hC hP
  exact caseSK_of_unsat chunksEIGHT rowsEIGHT [] clausesEIGHT hU allOKEIGHT F (geoOK_of F hC) (fun _ h => absurd h List.not_mem_nil)
    (clausesEIGHT_true F hP)

end Minimality.H08K.SAT
