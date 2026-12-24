module

public import MathlibSubset
public import Minimality.Type16SAT.ChkONEHA
public import Minimality.Type16SAT.ChkONEHB
public import Minimality.Type16SAT.ChkONEHC
public import Minimality.Type16SAT.ChkONEHD
public import Minimality.Type16SAT.Cls16
public import Minimality.SignSAT.ClassDec
public import Minimality.Type16SAT.Top

@[expose] public section

/-!
# Type 16: core ONEH, from the row checks to `Core16One`

The unit `unitsONEH` (`[0126]` is not negative) and the two case clauses `clauseONEH` (off `OnPL16`) and `clause2ONEH` (off the
`sigma16` image of `OnPL16`) hold for the solids of `Core16One`; so the clauses of the core cannot be unsatisfiable unless these
solids are Rupert (`rupert_of_core_dataONEH`).
-/

-- PiLp.sub_apply is unused at a data-dependent single site of the clause2 lemma; per-site pruning is not derivable here
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H16.SAT.shape Minimality.H16.SAT.ruleData Minimality.H16.SAT.tieData
namespace Minimality.H16K.SAT
open Minimality.H16T.SAT Minimality.H16.SAT Minimality.H29.SAT

/-- Every row of core ONEH passes the check. -/
private theorem allOKONEH : ∀ ch ∈ rowsONEH, ∀ n ∈ ch, rowSK unitsONEH [clauseONEH, clause2ONEH] chunksONEH n = true := by
  intro ch hch n hn
  simp only [rowsONEH, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp chkONEH0 n hn
  · exact List.all_eq_true.mp chkONEH1 n hn
  · exact List.all_eq_true.mp chkONEH2 n hn
  · exact List.all_eq_true.mp chkONEH3 n hn
  · exact List.all_eq_true.mp chkONEH4 n hn
  · exact List.all_eq_true.mp chkONEH5 n hn
  · exact List.all_eq_true.mp chkONEH6 n hn
  · exact List.all_eq_true.mp chkONEH7 n hn
  · exact List.all_eq_true.mp chkONEH8 n hn
  · exact List.all_eq_true.mp chkONEH9 n hn
  · exact List.all_eq_true.mp chkONEH10 n hn
  · exact List.all_eq_true.mp chkONEH11 n hn
  · exact List.all_eq_true.mp chkONEH12 n hn
  · exact List.all_eq_true.mp chkONEH13 n hn
  · exact List.all_eq_true.mp chkONEH14 n hn
  · exact List.all_eq_true.mp chkONEH15 n hn

variable {x : Fin 7 → ℝ³}

/-- The unit of core ONEH holds when `0 ≤ [0126]`. -/
private theorem unitsONEH_true (F : S0xFac 8 V2.fIdx x) (h : 0 ≤ br16 x 0 1 2 6) :
    ∀ l ∈ unitsONEH, evalW (rhoW (geoF F)) l = true := by
  intro l hl
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e1 : (geoF F).x 1 = x 1 := geoF_x F 1
  have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
  have e6 : (geoF F).x 6 = x 6 := geoF_x F 6
  simp only [unitsONEH, List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  show evalL (Minimality.SignSAT.rho (geoF F)) (false, V.ng (V.br 0 1 2 6)) = true
  simpa [evalL, Minimality.SignSAT.rho, Minimality.SignSAT.Geo.atom, br16, e0, e1, e2, e6] using h

/-- The first case clause of core ONEH holds off `OnPL16`. -/
private theorem clauseONEH_true (F : S0xFac 8 V2.fIdx x) (hC : 0 < C16 x) (h : ¬ OnPL16 x F) :
    HoldsW (rhoW (geoF F)) clauseONEH := by
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e1 : (geoF F).x 1 = x 1 := geoF_x F 1
  have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e4 : (geoF F).x 4 = x 4 := geoF_x F 4
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  have e6 : (geoF F).x 6 = x 6 := geoF_x F 6
  have n0 : (geoF F).N 0 = F.N 0 := geoF_N F 0
  have n1 : (geoF F).N 1 = F.N 1 := geoF_N F 1
  have n2 : (geoF F).N 2 = F.N 2 := geoF_N F 2
  have n3 : (geoF F).N 3 = F.N 3 := geoF_N F 3
  have n5 : (geoF F).N 5 = F.N 5 := geoF_N F 5
  have n6 : (geoF F).N 6 = F.N 6 := geoF_N F 6
  have v2 : (geoF F).vv 2 = x 0 - x 3 := by simp [Minimality.SignSAT.Geo.vv, Minimality.SignSAT.Geo.dv, Minimality.SignSAT.EA, Minimality.SignSAT.EB, Minimality.SignSAT.edges, e0, e3]
  have v5 : (geoF F).vv 5 = x 0 - x 6 := by simp [Minimality.SignSAT.Geo.vv, Minimality.SignSAT.Geo.dv, Minimality.SignSAT.EA, Minimality.SignSAT.EB, Minimality.SignSAT.edges, e0, e6]
  have v10 : (geoF F).vv 10 = x 1 - x 6 := by simp [Minimality.SignSAT.Geo.vv, Minimality.SignSAT.Geo.dv, Minimality.SignSAT.EA, Minimality.SignSAT.EB, Minimality.SignSAT.edges, e1, e6]
  by_contra hc
  apply h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun hT => hc ?_, ?_⟩
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.lv 0 1 5 3 6) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e0, e1, e3, e5, e6] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.lv 0 1 6 3 5) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e0, e1, e3, e5, e6] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.kv 1 9 17) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, Minimality.SignSAT.Geo.dv, Minimality.SignSAT.EA, Minimality.SignSAT.EB, Minimality.SignSAT.edges, e1, e3, e5, e6, n1] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.kv 1 10 16) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, Minimality.SignSAT.Geo.dv, Minimality.SignSAT.EA, Minimality.SignSAT.EB, Minimality.SignSAT.edges, e1, e3, e5, e6, n1] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 0 1 6) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e1, e6, n0] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 3 1 4) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e1, e4, n3] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 3 1 5) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e1, e5, n3] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 3 4 5) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e4, e5, n3] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 5 0 3) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e0, e3, n5] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 5 0 6) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e0, e6, n5] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.lv 1 2 5 3 6) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e1, e2, e3, e5, e6] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.lv 1 2 6 3 5) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e1, e2, e3, e5, e6] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 5 3 6) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e3, e6, n5] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 6 3 5) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e3, e5, n6] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.lv 2 3 6 1 5) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e1, e2, e3, e5, e6] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.lv 3 4 6 1 5) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e1, e3, e4, e5, e6] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.lv 3 4 5 1 6) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, e1, e3, e4, e5, e6] using hne
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.nv 2 3 5) (by simp [Minimality.SignSAT.rho]) (by simp [clauseONEH]) (by simp [clauseONEH]) ?_)
    simpa [Minimality.SignSAT.Geo.atom, n2, n3, n5] using hne
  · rcases hT with h | h
    · rcases lt_or_gt_of_ne h with h | h
      · refine ⟨(true, W.base (V.tq 2 10)), by simp [clauseONEH], ?_⟩
        show evalL (Minimality.SignSAT.rho (geoF F)) (true, V.tq 2 10) = true
        simpa [evalL, Minimality.SignSAT.rho, v2, v10] using h
      · refine ⟨(true, W.base (V.tp 2 10)), by simp [clauseONEH], ?_⟩
        show evalL (Minimality.SignSAT.rho (geoF F)) (true, V.tp 2 10) = true
        simpa [evalL, Minimality.SignSAT.rho, v2, v10] using h
    · rcases lt_or_gt_of_ne h with h | h
      · refine ⟨(true, W.base (V.tq 5 10)), by simp [clauseONEH], ?_⟩
        show evalL (Minimality.SignSAT.rho (geoF F)) (true, V.tq 5 10) = true
        simpa [evalL, Minimality.SignSAT.rho, v5, v10] using h
      · refine ⟨(true, W.base (V.tp 5 10)), by simp [clauseONEH], ?_⟩
        show evalL (Minimality.SignSAT.rho (geoF F)) (true, V.tp 5 10) = true
        simpa [evalL, Minimality.SignSAT.rho, v5, v10] using h
  · by_contra hb
    have h : 0 < br16 x 0 1 3 4 := pos_of_mul_pos_right (not_le.1 hb) hC.le
    refine hc ⟨(true, W.base (V.br 0 1 3 4)), by simp [clauseONEH], ?_⟩
    show evalL (Minimality.SignSAT.rho (geoF F)) (true, V.br 0 1 3 4) = true
    simpa [evalL, Minimality.SignSAT.rho, Minimality.SignSAT.Geo.atom, br16, e0, e1, e3, e4] using h

/-- The second case clause of core ONEH holds off the `sigma16` image of `OnPL16`. -/
private theorem clause2ONEH_true (F : S0xFac 8 V2.fIdx x) (hC : 0 < C16 x) (h : ¬ OnPL16 (x ∘ sigma16) (sigFac F)) :
    HoldsW (rhoW (geoF F)) clause2ONEH := by
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e1 : (geoF F).x 1 = x 1 := geoF_x F 1
  have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e4 : (geoF F).x 4 = x 4 := geoF_x F 4
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  have e6 : (geoF F).x 6 = x 6 := geoF_x F 6
  have n0 : (geoF F).N 0 = F.N 0 := geoF_N F 0
  have n1 : (geoF F).N 1 = F.N 1 := geoF_N F 1
  have n2 : (geoF F).N 2 = F.N 2 := geoF_N F 2
  have n3 : (geoF F).N 3 = F.N 3 := geoF_N F 3
  have n4 : (geoF F).N 4 = F.N 4 := geoF_N F 4
  have n5 : (geoF F).N 5 = F.N 5 := geoF_N F 5
  have n6 : (geoF F).N 6 = F.N 6 := geoF_N F 6
  have n7 : (geoF F).N 7 = F.N 7 := geoF_N F 7
  have v1 : (geoF F).vv 1 = x 0 - x 2 := by simp [Minimality.SignSAT.Geo.vv, Minimality.SignSAT.Geo.dv, Minimality.SignSAT.EA, Minimality.SignSAT.EB, Minimality.SignSAT.edges, e0, e2]
  have v5 : (geoF F).vv 5 = x 0 - x 6 := by simp [Minimality.SignSAT.Geo.vv, Minimality.SignSAT.Geo.dv, Minimality.SignSAT.EA, Minimality.SignSAT.EB, Minimality.SignSAT.edges, e0, e6]
  have v17 : (geoF F).vv 17 = x 3 - x 6 := by simp [Minimality.SignSAT.Geo.vv, Minimality.SignSAT.Geo.dv, Minimality.SignSAT.EA, Minimality.SignSAT.EB, Minimality.SignSAT.edges, e3, e6]
  by_contra hc
  apply h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun hT => hc ?_, ?_⟩
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.lv 2 5 6 0 3) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.lv 2 5 6 0 3) = det3 (x 5 - x 2) (x 6 - x 2) (x 0 - x 3) := by
      simp [Minimality.SignSAT.Geo.atom, e0, e2, e3, e5, e6]
    rw [ha] at h0
    show det3 (x 2 - x 6) (x 5 - x 6) (x 3 - x 0) = 0
    simp only [det3_expand, PiLp.sub_apply] at h0 ⊢
    linear_combination (-1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.lv 0 2 6 3 5) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.lv 0 2 6 3 5) = det3 (x 2 - x 0) (x 6 - x 0) (x 3 - x 5) := by
      simp [Minimality.SignSAT.Geo.atom, e0, e2, e3, e5, e6]
    rw [ha] at h0
    show det3 (x 2 - x 6) (x 0 - x 6) (x 3 - x 5) = 0
    simp only [det3_expand, PiLp.sub_apply] at h0 ⊢
    linear_combination (-1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.kv 0 2 13) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.kv 0 2 13) = det3 (x 0 - x 3) (x 2 - x 5) (F.N 0) := by
      simp [Minimality.SignSAT.Geo.atom, Minimality.SignSAT.Geo.dv, Minimality.SignSAT.EA, Minimality.SignSAT.EB, Minimality.SignSAT.edges, e0, e2, e3, e5, n0]
    rw [ha] at h0
    show det3 (x 2 - x 5) (x 3 - x 0) (F.N 0) = 0
    simp only [det3_expand, PiLp.sub_apply] at h0 ⊢
    linear_combination (1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.kv 0 1 16) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.kv 0 1 16) = det3 (x 0 - x 2) (x 3 - x 5) (F.N 0) := by
      simp [Minimality.SignSAT.Geo.atom, Minimality.SignSAT.Geo.dv, Minimality.SignSAT.EA, Minimality.SignSAT.EB, Minimality.SignSAT.edges, e0, e2, e3, e5, n0]
    rw [ha] at h0
    show det3 (x 2 - x 0) (x 3 - x 5) (F.N 0) = 0
    simp only [det3_expand, PiLp.sub_apply] at h0 ⊢
    linear_combination (-1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 1 0 2) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.fv 1 0 2) = inner ℝ (F.N 1) (x 0 - x 2) := by
      simp [Minimality.SignSAT.Geo.atom, e0, e2, n1]
    rw [ha] at h0
    show inner ℝ (F.N 1) (x 2 - x 0) = 0
    simp only [inner_sub_right] at h0 ⊢
    linear_combination (-1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 3 2 4) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.fv 3 2 4) = inner ℝ (F.N 3) (x 2 - x 4) := by
      simp [Minimality.SignSAT.Geo.atom, e2, e4, n3]
    rw [ha] at h0
    show inner ℝ (F.N 3) (x 2 - x 4) = 0
    simp only [inner_sub_right] at h0 ⊢
    linear_combination (1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 3 2 5) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.fv 3 2 5) = inner ℝ (F.N 3) (x 2 - x 5) := by
      simp [Minimality.SignSAT.Geo.atom, e2, e5, n3]
    rw [ha] at h0
    show inner ℝ (F.N 3) (x 2 - x 5) = 0
    simp only [inner_sub_right] at h0 ⊢
    linear_combination (1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 3 4 5) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.fv 3 4 5) = inner ℝ (F.N 3) (x 4 - x 5) := by
      simp [Minimality.SignSAT.Geo.atom, e4, e5, n3]
    rw [ha] at h0
    show inner ℝ (F.N 3) (x 4 - x 5) = 0
    simp only [inner_sub_right] at h0 ⊢
    linear_combination (1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 7 3 6) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.fv 7 3 6) = inner ℝ (F.N 7) (x 3 - x 6) := by
      simp [Minimality.SignSAT.Geo.atom, e3, e6, n7]
    rw [ha] at h0
    show inner ℝ (F.N 7) (x 6 - x 3) = 0
    simp only [inner_sub_right] at h0 ⊢
    linear_combination (-1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 7 0 6) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.fv 7 0 6) = inner ℝ (F.N 7) (x 0 - x 6) := by
      simp [Minimality.SignSAT.Geo.atom, e0, e6, n7]
    rw [ha] at h0
    show inner ℝ (F.N 7) (x 6 - x 0) = 0
    simp only [inner_sub_right] at h0 ⊢
    linear_combination (-1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.lv 1 2 5 0 3) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.lv 1 2 5 0 3) = det3 (x 2 - x 1) (x 5 - x 1) (x 0 - x 3) := by
      simp [Minimality.SignSAT.Geo.atom, e0, e1, e2, e3, e5]
    rw [ha] at h0
    show det3 (x 1 - x 2) (x 5 - x 2) (x 3 - x 0) = 0
    simp only [det3_expand, PiLp.sub_apply] at h0 ⊢
    linear_combination (1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.lv 0 1 2 3 5) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.lv 0 1 2 3 5) = det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 5) := by
      simp [Minimality.SignSAT.Geo.atom, e0, e1, e2, e3, e5]
    rw [ha] at h0
    show det3 (x 1 - x 2) (x 0 - x 2) (x 3 - x 5) = 0
    simp only [det3_expand, PiLp.sub_apply] at h0 ⊢
    linear_combination (-1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 7 0 3) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.fv 7 0 3) = inner ℝ (F.N 7) (x 0 - x 3) := by
      simp [Minimality.SignSAT.Geo.atom, e0, e3, n7]
    rw [ha] at h0
    show inner ℝ (F.N 7) (x 3 - x 0) = 0
    simp only [inner_sub_right] at h0 ⊢
    linear_combination (-1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.fv 2 3 5) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.fv 2 3 5) = inner ℝ (F.N 2) (x 3 - x 5) := by
      simp [Minimality.SignSAT.Geo.atom, e3, e5, n2]
    rw [ha] at h0
    show inner ℝ (F.N 2) (x 3 - x 5) = 0
    simp only [inner_sub_right] at h0 ⊢
    linear_combination (1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.lv 0 1 3 2 5) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.lv 0 1 3 2 5) = det3 (x 1 - x 0) (x 3 - x 0) (x 2 - x 5) := by
      simp [Minimality.SignSAT.Geo.atom, e0, e1, e2, e3, e5]
    rw [ha] at h0
    show det3 (x 3 - x 1) (x 0 - x 1) (x 2 - x 5) = 0
    simp only [det3_expand, PiLp.sub_apply] at h0 ⊢
    linear_combination (1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.lv 0 3 4 2 5) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.lv 0 3 4 2 5) = det3 (x 3 - x 0) (x 4 - x 0) (x 2 - x 5) := by
      simp [Minimality.SignSAT.Geo.atom, e0, e2, e3, e4, e5]
    rw [ha] at h0
    show det3 (x 4 - x 3) (x 0 - x 3) (x 2 - x 5) = 0
    simp only [det3_expand, PiLp.sub_apply] at h0 ⊢
    linear_combination (1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.lv 3 4 5 0 2) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.lv 3 4 5 0 2) = det3 (x 4 - x 3) (x 5 - x 3) (x 0 - x 2) := by
      simp [Minimality.SignSAT.Geo.atom, e0, e2, e3, e4, e5]
    rw [ha] at h0
    show det3 (x 4 - x 3) (x 5 - x 3) (x 2 - x 0) = 0
    simp only [det3_expand, PiLp.sub_apply] at h0 ⊢
    linear_combination (-1) * h0
  · by_contra hne
    refine hc (holdsW_atom_ne (a := V.nv 3 6 7) (by simp [Minimality.SignSAT.rho]) (by simp [clause2ONEH]) (by simp [clause2ONEH]) ?_)
    intro h0
    apply hne
    have ha : (geoF F).atom (V.nv 3 6 7) = det3 (F.N 3) (F.N 6) (F.N 7) := by
      simp [Minimality.SignSAT.Geo.atom, n3, n6, n7]
    rw [ha] at h0
    show det3 (F.N 6) (F.N 3) (F.N 7) = 0
    simp only [det3_expand, PiLp.sub_apply] at h0 ⊢
    linear_combination (-1) * h0
  · have hT' : ⟪x 6 - x 3, x 2 - x 0⟫ ≠ 0 ∨ ⟪x 6 - x 0, x 2 - x 0⟫ ≠ 0 := hT
    rcases hT' with h | h
    · rw [show ⟪x 6 - x 3, x 2 - x 0⟫ = ⟪x 0 - x 2, x 3 - x 6⟫ by
        rw [real_inner_comm, ← inner_neg_neg, neg_sub, neg_sub]] at h
      rcases lt_or_gt_of_ne h with h | h
      · refine ⟨(true, W.base (V.tq 1 17)), by simp [clause2ONEH], ?_⟩
        show evalL (Minimality.SignSAT.rho (geoF F)) (true, V.tq 1 17) = true
        simpa [evalL, Minimality.SignSAT.rho, v1, v17] using h
      · refine ⟨(true, W.base (V.tp 1 17)), by simp [clause2ONEH], ?_⟩
        show evalL (Minimality.SignSAT.rho (geoF F)) (true, V.tp 1 17) = true
        simpa [evalL, Minimality.SignSAT.rho, v1, v17] using h
    · rw [show ⟪x 6 - x 0, x 2 - x 0⟫ = ⟪x 0 - x 2, x 0 - x 6⟫ by
        rw [real_inner_comm, ← inner_neg_neg, neg_sub, neg_sub]] at h
      rcases lt_or_gt_of_ne h with h | h
      · refine ⟨(true, W.base (V.tq 1 5)), by simp [clause2ONEH], ?_⟩
        show evalL (Minimality.SignSAT.rho (geoF F)) (true, V.tq 1 5) = true
        simpa [evalL, Minimality.SignSAT.rho, v1, v5] using h
      · refine ⟨(true, W.base (V.tp 1 5)), by simp [clause2ONEH], ?_⟩
        show evalL (Minimality.SignSAT.rho (geoF F)) (true, V.tp 1 5) = true
        simpa [evalL, Minimality.SignSAT.rho, v1, v5] using h
  · rw [C16_sigma, b2_sigma, neg_mul_neg]
    by_contra hb
    have h : 0 < br16 x 2 3 4 6 := pos_of_mul_pos_right (not_le.1 hb) hC.le
    refine hc ⟨(true, W.base (V.br 2 3 4 6)), by simp [clause2ONEH], ?_⟩
    show evalL (Minimality.SignSAT.rho (geoF F)) (true, V.br 2 3 4 6) = true
    simpa [evalL, Minimality.SignSAT.rho, Minimality.SignSAT.Geo.atom, br16, e2, e3, e4, e6] using h

/-- **Core ONEH gives `Core16One`**, from the unsatisfiability of its numbered clauses. -/
theorem rupert_of_core_dataONEH (hU : CoreUnsat rowsONEH) : Core16One := by
  intro y F hC h0 hA hB
  exact caseSK_of_unsat chunksONEH rowsONEH unitsONEH [clauseONEH, clause2ONEH] hU allOKONEH F (geoOK_of F hC)
    (unitsONEH_true F h0) (by simpa using ⟨clauseONEH_true F hC hA, clause2ONEH_true F hC hB⟩)

end Minimality.H16K.SAT
