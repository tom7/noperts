module

public import Minimality.Type21SAT.TopT
public import Minimality.Type29SAT.Mir

@[expose] public section

/-!
# Bridge, part 19: the mirror image of a type 21 shape (for `mirror_step`)

The reflection `mir = diag(1, 1, -1)` takes a type 21 shape `x` to a type 21 shape `mir ∘ x` with the
opposite chirality, and keeps Rupertness.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H21.SAT.shape Minimality.H21.SAT.ruleData
namespace Minimality.H21.SAT
open Minimality.H29.SAT

/-- A facet of `x` gives a facet of the mirror image. -/
noncomputable def _root_.Minimality.Face16.mir' {x : Fin 7 → ℝ³} {S : Finset (Fin 7)}
    (F : Minimality.Face16 x S) : Minimality.Face16 (fun i => mir (x i)) S where
  f := fun y => F.f (mir y)
  N := mir F.N
  hN := fun y z => by
    show F.f (mir y) - F.f (mir z) = ⟪mir F.N, y - z⟫
    rw [F.hN, ← mir_sub]
    have := mir_inner F.N (mir (y - z))
    rw [mir_mir] at this
    exact this.symm
  zero := fun i hi => by simp only [mir_mir]; exact F.zero i hi
  neg := fun i hi => by simp only [mir_mir]; exact F.neg i hi

/-- The facets of the mirror image of a type 21 shape. -/
noncomputable def _root_.Minimality.Facets21.mir' {x : Fin 7 → ℝ³} (T : Minimality.Facets21 x) :
    Minimality.Facets21 (fun i => mir (x i)) where
  inj := fun i j h => T.inj (by simpa [mir_mir] using congrArg mir h)
  f014 := T.f014.mir'
  f015 := T.f015.mir'
  f0256 := T.f0256.mir'
  f046 := T.f046.mir'
  f134 := T.f134.mir'
  f135 := T.f135.mir'
  f2346 := T.f2346.mir'
  f235 := T.f235.mir'

/-- The chirality determinant flips sign. -/
theorem chir_mir (x : Fin 7 → ℝ³) :
    det3 (mir (x 0) - mir (x 2)) (mir (x 3) - mir (x 2)) (mir (x 6) - mir (x 2)) =
      - det3 (x 0 - x 2) (x 3 - x 2) (x 6 - x 2) := by
  rw [← mir_sub, ← mir_sub, ← mir_sub, mir_det3]

/-- **Case A, both chiralities.**  If the numbered clauses of core A are unsatisfiable, every shape with `Facets21 x`
and `D`, `H` not parallel has an inward motion (the other chirality by the reflection). -/
theorem caseA_all (hA : CoreUnsatA) {x : Fin 7 → ℝ³} (T : Facets21 x)
    (hDH : ¬ ∃ r : ℝ, T.f046.N = r • T.f235.N) : HasInwardMotion (univ.image x) := by
  by_cases hc : 0 < det3 (x 0 - x 2) (x 3 - x 2) (x 6 - x 2)
  · exact caseA_of_unsat_T hA T hc hDH
  · have hne := T.det_ne
    have hneg : det3 (x 0 - x 2) (x 3 - x 2) (x 6 - x 2) < 0 :=
      lt_of_le_of_ne (not_lt.mp hc) hne
    have hc' : 0 < det3 (mir (x 0) - mir (x 2)) (mir (x 3) - mir (x 2)) (mir (x 6) - mir (x 2)) := by
      rw [chir_mir]; linarith
    refine hasInwardMotion_of_mir (caseA_of_unsat_T hA T.mir' hc' ?_)
    rintro ⟨r, hr⟩
    apply hDH
    refine ⟨r, ?_⟩
    have h : mir (T.f046.N) = r • mir (T.f235.N) := hr
    have := congrArg mir h
    rw [mir_mir] at this
    rw [this]
    ext i; fin_cases i <;> simp [mir]

end Minimality.H21.SAT

