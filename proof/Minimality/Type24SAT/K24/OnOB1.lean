module

public import Minimality.Type24SAT.Obt.Proof
public import Minimality.Type24SAT.Obt.ChkA
public import Minimality.Type24SAT.Obt.ChkB
public import Minimality.Type24SAT.K24.Wire24

@[expose] public section

/-!
# Type 24 on the obtuse corner `OB1`: the part that one SAT core closes

`hasInwardMotion_of_region`: if no face angle at vertex `1` is acute, `3` is further than `6` from the facet `A = 012`, and one of three
signs holds (`clausesRegion` in `CasesObt`), the solid has an inward motion.  The core is checked for the orientation `[0126] < 0`; the
other one is its mirror image.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.SignSAT
attribute [local instance] Minimality.H24.SAT.shape Minimality.H24.SAT.ruleData Minimality.H24.SAT.tieData
namespace Minimality.H24.Obt
open Minimality.H29.SAT (mir mir_sub mir_inner mir_det3 mirFac hasInwardMotion_of_mir)
open Minimality.T24.SAT (s0x_S24)
open Minimality.H24K.SAT

variable {x : Fin 7 → ℝ³}

/-- Every row of the core passes the check. -/
private theorem allOK : ∀ ch ∈ rowsCore, ∀ n ∈ ch, rowSK [] (clausesObt ++ clausesRegion) chunksCore n = true := by
  intro ch hch n hn
  simp only [rowsCore, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp chk0 n hn
  · exact List.all_eq_true.mp chk1 n hn
  · exact List.all_eq_true.mp chk2 n hn
  · exact List.all_eq_true.mp chk3 n hn
  · exact List.all_eq_true.mp chk4 n hn
  · exact List.all_eq_true.mp chk5 n hn
  · exact List.all_eq_true.mp chk6 n hn
  · exact List.all_eq_true.mp chk7 n hn
  · exact List.all_eq_true.mp chk8 n hn
  · exact List.all_eq_true.mp chk9 n hn
  · exact List.all_eq_true.mp chk10 n hn
  · exact List.all_eq_true.mp chk11 n hn

/-- The numbered clauses of the core are unsatisfiable. -/
private theorem coreUnsat : CoreUnsat rowsCore := by
  intro ρ hρ
  apply Lrat.Coreunsat ρ
  intro c hc
  simp only [Lrat.CoreCnf, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨ch, hch, n, hn, rfl⟩ := hc
  exact hρ ch hch n hn

/-- The core, for the orientation `[0126] < 0`. -/
private theorem core (F : S0xFac 9 s0x_S24 x) (hc : det3 (x 1 - x 0) (x 2 - x 0) (x 6 - x 0) < 0) (hO : OB1 x)
    (hr : ⟪F.N 0, x 3 - x 6⟫ < 0)
    (h : 0 < ⟪F.N 1, x 2 - x 3⟫ ∨ 0 ≤ ⟪F.N 4, x 2 - x 3⟫ ∨ 0 ≤ ⟪F.N 2, x 3 - x 6⟫) : HasInwardMotion (univ.image x) := by
  by_contra hR
  refine hR (caseSK_of_unsat chunksCore rowsCore [] _ coreUnsat allOK F (H24.SAT.geoOK_of F hc) (by simp) fun C hC => ?_)
  rcases List.mem_append.1 hC with hC | hC
  · exact clausesObt_true F hO hR C hC
  · exact clausesRegion_true F hr h C hC

/-- **Type 24 on `OB1`**, `3` further than `6` from the facet `A`, and one of three signs: an inward motion. -/
theorem hasInwardMotion_of_region (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : ⟪F.N 0, x 3 - x 6⟫ < 0)
    (h : 0 < ⟪F.N 1, x 2 - x 3⟫ ∨ 0 ≤ ⟪F.N 4, x 2 - x 3⟫ ∨ 0 ≤ ⟪F.N 2, x 3 - x 6⟫) : HasInwardMotion (univ.image x) := by
  rcases lt_or_gt_of_ne (T24.chi24_ne F) with hc | hc
  · exact core F hc hO hr h
  · have e : ∀ t i j, ⟪(mirFac F).N t, mir (x i) - mir (x j)⟫ = ⟪F.N t, x i - x j⟫ := fun t i j => by
      rw [← mir_sub]; exact mir_inner _ _
    refine hasInwardMotion_of_mir (core (mirFac F) ?_ ?_ (by rw [e]; exact hr) (by rw [e, e, e]; exact h))
    · show det3 _ _ _ < 0
      rw [← mir_sub, ← mir_sub, ← mir_sub, mir_det3]; exact neg_neg_of_pos hc
    · unfold OB1
      simp only [← mir_sub, mir_inner]; exact hO

end Minimality.H24.Obt
