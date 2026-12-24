module
public import Minimality.SignSAT.Core
public import Minimality.SignSAT.ClassDec

@[expose] public section

/-!
# The shared SAT bridge (12): from a core with class clauses to the theorem about the type

A class clause leaves out a stratum of positions, where the leaves of the core give nothing.  `hasInwardMotion_of_coreK` takes the
core, the checks of its rows and of the chain of orientations, and a proof by hand for the solids at which a class clause is
false; it gives `IsRupert` for every realization of the faces.  As in `hasInwardMotion_of_core`, the two signs of the chirality bracket
are exchanged by the reflection `mir`.
-/

set_option autoImplicit false
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21
open Minimality.H29.SAT (V evalL mirFac hasInwardMotion_of_mir)
open Minimality.H16T.SAT
namespace Minimality.SignSAT

/-- A vector orthogonal to three pairwise orthogonal nonzero vectors is zero. -/
theorem eq_zero_of_orth3 {a b c z : ℝ³} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0)
    (hbc : ⟪b, c⟫ = 0) (h1 : ⟪z, a⟫ = 0) (h2 : ⟪z, b⟫ = 0) (h3 : ⟪z, c⟫ = 0) : z = 0 := by
  by_contra hz
  have key : LinearIndependent ℝ ![a, b, c, z] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_
    · intro i; fin_cases i <;> simpa using ‹_›
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        first | assumption | rwa [real_inner_comm]
  have := key.fintype_card_le_finrank
  simp at this

variable [Shape] [ShapeOK] [OriTabOK] [TabOK] [LinesOK] [RuleData] [RuleOK] [TieData] [TieOK]
variable {x : Fin 7 → ℝ³}

/-- **A checked core with the class clauses `Cs` proves its type**, if every solid at which one of them is false has an inward motion (`hS`). -/
theorem hasInwardMotion_of_coreK {chunks : List (List W)} {rows : List (List Nat)} {Cs : List (List LitW)} (hA : CoreUnsat rows)
    (hall : ∀ ch ∈ rows, ∀ n ∈ ch, rowSK [] Cs chunks n = true) {c : Nat × Nat × Nat × Nat}
    {st : List (Nat × Nat × Nat × Nat × Nat)} (hst : chainOK c st = true) {t : Nat × Nat × Nat}
    (ht : freeOK c t = true)
    (hS : ∀ {y : Fin 7 → ℝ³} (F : S0xFac Shape.nF fS y), ∀ C ∈ Cs, ¬ HoldsW (rhoW (geoF F)) C → HasInwardMotion (univ.image y))
    {fs : List (Finset (Fin 7))} (hfs : ∀ t, fS t ∈ fs) (hR : RealizesFaces x fs) :
    HasInwardMotion (univ.image x) := by
  have pos : ∀ {y : Fin 7 → ℝ³} (F : S0xFac Shape.nF fS y), 0 < Bq (geoF F) c.1 c.2.1 c.2.2.1 c.2.2.2 →
      HasInwardMotion (univ.image y) := by
    intro y F hc
    by_cases hC : ∀ C ∈ Cs, HoldsW (rhoW (geoF F)) C
    · exact caseSK_of_unsat chunks rows [] Cs hA hall F (geoOK_of_ori F fun hF => oriOK_of_chain hF hst hc)
        (fun _ h => absurd h List.not_mem_nil) hC
    · simp only [not_forall] at hC
      obtain ⟨C, hm, hC⟩ := hC
      exact hS F C hm hC
  have F := facOf hfs hR
  rcases lt_or_gt_of_ne (bq_ne_of_free (facOK_geoF F) ht) with h | h
  · exact hasInwardMotion_of_mir (pos (mirFac F) (by rw [bq_mir]; exact neg_pos.2 h))
  · exact pos F h

/-! ### What the literals of a class clause say -/

/-- Both signs of a `T` atom: the inner product is not zero. -/
theorem holds_ne_iff (g : Geo) (e f : Nat) (C : List LitW) :
    HoldsW (rhoW g) ((true, W.base (V.tp e f)) :: (true, W.base (V.tq e f)) :: C) ↔
      (⟪g.vv e, g.vv f⟫ ≠ 0 ∨ HoldsW (rhoW g) C) := by
  have h : ∀ l, HoldsW (rhoW g) (l :: C) ↔ evalW (rhoW g) l = true ∨ HoldsW (rhoW g) C := fun l => by simp [HoldsW]
  have h1 : evalW (rhoW g) (true, W.base (V.tp e f)) = true ↔ 0 < ⟪g.vv e, g.vv f⟫ := by
    show evalL (rho g) (true, V.tp e f) = true ↔ _
    simp [evalL, rho]
  have h2 : evalW (rhoW g) (true, W.base (V.tq e f)) = true ↔ ⟪g.vv e, g.vv f⟫ < 0 := by
    show evalL (rho g) (true, V.tq e f) = true ↔ _
    simp [evalL, rho]
  have h3 : HoldsW (rhoW g) ((true, W.base (V.tp e f)) :: (true, W.base (V.tq e f)) :: C) ↔
      evalW (rhoW g) (true, W.base (V.tp e f)) = true ∨ evalW (rhoW g) (true, W.base (V.tq e f)) = true ∨
        HoldsW (rhoW g) C := by simp [HoldsW]
  rw [h3, h1, h2, ← or_assoc, or_comm (a := 0 < _), ← lt_or_lt_iff_ne]

/-- No literal: false. -/
theorem holds_nil (g : Geo) : HoldsW (rhoW g) [] ↔ False := by simp [HoldsW]

/-- A negated `T` atom: the inner product is not positive. -/
theorem holds_npos_iff (g : Geo) (e f : Nat) (C : List LitW) :
    HoldsW (rhoW g) ((false, W.base (V.tp e f)) :: C) ↔ (⟪g.vv e, g.vv f⟫ ≤ 0 ∨ HoldsW (rhoW g) C) := by
  have h1 : evalW (rhoW g) (false, W.base (V.tp e f)) = true ↔ ⟪g.vv e, g.vv f⟫ ≤ 0 := by
    show evalL (rho g) (false, V.tp e f) = true ↔ _
    simp [evalL, rho]
  rw [← h1]; simp [HoldsW]

/-- A negated `T` atom: the inner product is not negative. -/
theorem holds_nneg_iff (g : Geo) (e f : Nat) (C : List LitW) :
    HoldsW (rhoW g) ((false, W.base (V.tq e f)) :: C) ↔ (0 ≤ ⟪g.vv e, g.vv f⟫ ∨ HoldsW (rhoW g) C) := by
  have h1 : evalW (rhoW g) (false, W.base (V.tq e f)) = true ↔ 0 ≤ ⟪g.vv e, g.vv f⟫ := by
    show evalL (rho g) (false, V.tq e f) = true ↔ _
    simp [evalL, rho]
  rw [← h1]; simp [HoldsW]

/-- An edge view of the real data. -/
theorem vv_geoF (F : S0xFac Shape.nF fS x) (e : Nat) (h : e < 21) {a b : Fin 7} (ha : EA e = a.val) (hb : EB e = b.val) :
    (geoF F).vv e = x a - x b := by
  rw [vv_lt _ h, Geo.dv, ha, hb, geoF_x, geoF_x]

/-- A line view of the real data. -/
theorem vv_line_geoF (F : S0xFac Shape.nF fS x) (e : Nat) (h : ¬ e < 21) {s t : Fin Shape.nF}
    (hl : Shape.lines.getD (e - 21) (0, 0) = (s.val, t.val)) : (geoF F).vv e = cross (F.N s) (F.N t) := by
  rw [Geo.vv, ite_eq_right h, hl]; dsimp only; rw [geoF_N, geoF_N]

end Minimality.SignSAT
