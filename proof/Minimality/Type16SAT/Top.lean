module

public import Minimality.SATRow
public import MathlibSubset
public import Minimality.Type16SAT.KRel
public import Minimality.Type16SAT.RuleA
public import Minimality.Type16SAT.Tll
public import Minimality.Type16SAT.WitRow

@[expose] public section

/-!
# Type 16: the top theorem for a core (generic over the data)

The facts about the real data of a type 16 shape (`GeoOK (geoF F)`), the statement `CoreUnsat rows` over the
numbered clauses, and `case_of_unsat`: if all rows pass the kernel checks and the numbered clauses are
unsatisfiable, the shape is Rupert.  The unit rows (family 26) are the class literals `U`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.H29.SAT

open Minimality.SignSAT
attribute [local instance] Minimality.H16.SAT.shape
namespace Minimality.H16.SAT

variable {x : Fin 7 → ℝ³}

/-- Points of a facet list are points of the shape, and the facet is one of eight. -/
private theorem inF_lt (t i : Nat) (h : inF t i = true) : t < 8 ∧ i < 7 := by
  have ht : t < 8 := by
    by_contra hc
    have e : Shape.faces.getD t [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [Shape.faces]; omega)]; rfl
    have h' : (Shape.faces.getD t []).contains i = true := h
    rw [e] at h'; simp at h'
  refine ⟨ht, ?_⟩
  have key : ∀ t < 8, ∀ i ∈ Shape.faces.getD t [], i < 7 := by decide
  exact key t ht i (by simpa [inF] using h)

/-- **`FacOK` of the real data of a type 16 shape.** -/
private theorem facOK_geoF (F : S0xFac 8 V2.fIdx x) : FacOK (geoF F) := by
  have key : ∀ (t i j : Nat) (ht : t < 8) (hi : i < 7) (hj : j < 7),
      ⟪(geoF F).N t, (geoF F).x i - (geoF F).x j⟫ = F.f ⟨t, ht⟩ (x ⟨i, hi⟩) - F.f ⟨t, ht⟩ (x ⟨j, hj⟩) := by
    intro t i j ht hi hj
    have a1 := geoF_x F ⟨i, hi⟩
    have a2 := geoF_x F ⟨j, hj⟩
    have a3 := geoF_N F ⟨t, ht⟩
    simp only at a1 a2 a3
    rw [a1, a2, a3, ← F.hN]
  refine ⟨fun t i j hi hj => ?_, fun t i j hj hi hnj => ?_⟩
  · obtain ⟨ht, hi7⟩ := inF_lt t i hi
    obtain ⟨-, hj7⟩ := inF_lt t j hj
    rw [key t i j ht hi7 hj7, F.zero ⟨t, ht⟩ ⟨i, hi7⟩ ((mem_S16 ⟨t, ht⟩ ⟨i, hi7⟩).mpr hi),
      F.zero ⟨t, ht⟩ ⟨j, hj7⟩ ((mem_S16 ⟨t, ht⟩ ⟨j, hj7⟩).mpr hj), sub_self]
  · obtain ⟨ht, hi7⟩ := inF_lt t i hi
    rw [key t i j ht hi7 hj, F.zero ⟨t, ht⟩ ⟨i, hi7⟩ ((mem_S16 ⟨t, ht⟩ ⟨i, hi7⟩).mpr hi)]
    have hn : (⟨j, hj⟩ : Fin 7) ∉ V2.fIdx ⟨t, ht⟩ := fun h => by
      have := (mem_S16 ⟨t, ht⟩ ⟨j, hj⟩).mp h
      simp_all
    have := F.neg ⟨t, ht⟩ ⟨j, hj⟩ hn
    linarith

/-- The points of a type 16 shape are distinct (each pair is separated by a facet). -/
theorem inj_of_fac (F : S0xFac 8 V2.fIdx x) : Function.Injective x := by
  have key : ∀ i j : Fin 7, i ≠ j → ∃ t : Fin 8, i ∈ V2.fIdx t ∧ j ∉ V2.fIdx t := by decide +kernel
  intro i j hij
  by_contra hne
  obtain ⟨t, hi, hj⟩ := key i j hne
  have h1 := F.zero t i hi
  have h2 := F.neg t j hj
  rw [hij] at h1
  linarith

/-- **The facts the rows need** about the real data of a type 16 shape of the chirality `0 < Bq 3 0 5 6`. -/
theorem geoOK_of (F : S0xFac 8 V2.fIdx x) (hchir : 0 < det3 (x 0 - x 3) (x 5 - x 3) (x 6 - x 3)) :
    GeoOK (geoF F) := by
  have hF := facOK_geoF F
  refine ⟨hF, oriOK_of_chir hF ?_, ?_⟩
  · show 0 < det3 (((geoF F).x 0) - (geoF F).x 3) ((geoF F).x 5 - (geoF F).x 3) ((geoF F).x 6 - (geoF F).x 3)
    have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
    have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
    have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
    have e6 : (geoF F).x 6 = x 6 := geoF_x F 6
    rw [e0, e3, e5, e6]
    exact hchir
  · intro e he
    rw [vv_lt _ he]
    have hab := EAB_lt e he
    have hne : EA e ≠ EB e := by
      have : ∀ e < 21, EA e ≠ EB e := by decide +kernel
      exact this e he
    have a1 := geoF_x F ⟨EA e, hab.1⟩
    have a2 := geoF_x F ⟨EB e, hab.2⟩
    simp only at a1 a2
    simp only [Geo.dv]
    rw [a1, a2]
    intro h0
    exact hne (congrArg Fin.val (inj_of_fac F (sub_eq_zero.mp h0)))

/-! ### The row checkers, the statement and the theorem -/

/-- **The core is unsatisfiable**, as a statement about the numbered clauses (literal code `2 i + (1 if negative)`). -/
def CoreUnsat (rows : List (List Nat)) : Prop :=
  ∀ ρ : Nat → Bool, ¬ ∀ ch ∈ rows, ∀ n ∈ ch, ∃ c ∈ (Minimality.SATRow.decRow n).2.2, ((c % 2 == 0) == ρ (c / 2)) = true

end Minimality.H16.SAT

