-- Generated; do not edit by hand.
module

public import Minimality.Type24SAT.K24.ChkALLA
public import Minimality.Type24SAT.K24.ChkALLB
public import Minimality.Type24SAT.K24.ChkALLC
public import Minimality.Type24SAT.K24.ChkALLD
public import Minimality.Type24SAT.K24.ChkALLE
public import Minimality.Type24SAT.K24.ProofALL

@[expose] public section

/-!
# Type 24: the single SAT core for everything off the obtuse corner `OB1`
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Minimality.SignSAT
attribute [local instance] Minimality.H24.SAT.shape Minimality.H24.SAT.ruleData Minimality.H24.SAT.tieData
namespace Minimality.H24K.SAT
open Finset Minimality.H21
open Minimality.T24.SAT (s0x_S24)
open Minimality.H24T.SAT
open Minimality.H24.SAT.Lrat

/-- Every row of core ALL passes the check. -/
private theorem allOKALL : ∀ ch ∈ rowsALL, ∀ n ∈ ch, rowSK [] clausesAll chunksALL n = true := by
  intro ch hch n hn
  simp only [rowsALL, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp chkALL0 n hn
  · exact List.all_eq_true.mp chkALL1 n hn
  · exact List.all_eq_true.mp chkALL2 n hn
  · exact List.all_eq_true.mp chkALL3 n hn
  · exact List.all_eq_true.mp chkALL4 n hn
  · exact List.all_eq_true.mp chkALL5 n hn
  · exact List.all_eq_true.mp chkALL6 n hn
  · exact List.all_eq_true.mp chkALL7 n hn
  · exact List.all_eq_true.mp chkALL8 n hn
  · exact List.all_eq_true.mp chkALL9 n hn
  · exact List.all_eq_true.mp chkALL10 n hn
  · exact List.all_eq_true.mp chkALL11 n hn
  · exact List.all_eq_true.mp chkALL12 n hn
  · exact List.all_eq_true.mp chkALL13 n hn
  · exact List.all_eq_true.mp chkALL14 n hn
  · exact List.all_eq_true.mp chkALL15 n hn
  · exact List.all_eq_true.mp chkALL16 n hn
  · exact List.all_eq_true.mp chkALL17 n hn
  · exact List.all_eq_true.mp chkALL18 n hn
  · exact List.all_eq_true.mp chkALL19 n hn
  · exact List.all_eq_true.mp chkALL20 n hn
  · exact List.all_eq_true.mp chkALL21 n hn
  · exact List.all_eq_true.mp chkALL22 n hn
  · exact List.all_eq_true.mp chkALL23 n hn

/-- **The numbered clauses of core ALL are unsatisfiable**, from the kernel-checked LRAT certificate. -/
private theorem coreUnsatALL : CoreUnsat rowsALL := by
  intro ρ hρ
  apply ALLunsat ρ
  intro c hc
  simp only [Minimality.H24.SAT.Lrat.ALLCnf, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨ch, hch, n, hn, rfl⟩ := hc
  exact hρ ch hch n hn

/-- **The single core of type 24**: `[0126] < 0` and some face angle at `1` acute: Rupert. -/
theorem coreAll24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hchir : det3 (x 1 - x 0) (x 2 - x 0) (x 6 - x 0) < 0)
    (hO : ¬ OB1 x) : IsRupert (univ.image x) := by
  by_contra hR
  exact hR (IsLocallyRupert.isRupert <| caseSK_of_unsat chunksALL rowsALL [] clausesAll coreUnsatALL allOKALL F (H24.SAT.geoOK_of F hchir) (by simp) (clausesAll_true F hO hR))

end Minimality.H24K.SAT
