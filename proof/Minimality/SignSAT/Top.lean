module
public import Minimality.SATRow
public import Minimality.SignSAT.Rule

@[expose] public section

/-!
# The shared SAT bridge (9): the real data of a shape, and the statement of a core

`geoOK_of_ori`: the real data `geoF F` satisfy what the row checks need, once the orientations are known.
`CoreUnsat rows`: the numbered clauses `rows` are unsatisfiable.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.concreteInstances false -- `[Shape]` and `[TieData]` are parameters without a type
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H29.SAT
namespace Minimality.SignSAT
variable [Shape] [ShapeOK] [RuleData] [RuleOK]
variable {x : Fin 7 → ℝ³}

/-- Points of a facet list are points of the shape, and the facet is one of the `nF`. -/
private theorem inF_lt (t i : Nat) (h : inF t i = true) : t < Shape.nF ∧ i < 7 := by
  have ht : t < Shape.nF := by
    by_contra hc
    rw [inF, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [ShapeOK.len]; omega)] at h
    simp at h
  exact ⟨ht, RuleOK.pts t ht i (by simpa [inF] using h)⟩

/-- **`FacOK` of the real data of a shape.** -/
theorem facOK_geoF (F : S0xFac Shape.nF fS x) : FacOK (geoF F) := by
  have key : ∀ (t i j : Nat) (ht : t < Shape.nF) (hi : i < 7) (hj : j < 7),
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
    rw [key t i j ht hi7 hj7, F.zero ⟨t, ht⟩ ⟨i, hi7⟩ ((mem_fS ⟨t, ht⟩ ⟨i, hi7⟩).mpr hi),
      F.zero ⟨t, ht⟩ ⟨j, hj7⟩ ((mem_fS ⟨t, ht⟩ ⟨j, hj7⟩).mpr hj), sub_self]
  · obtain ⟨ht, hi7⟩ := inF_lt t i hi
    rw [key t i j ht hi7 hj, F.zero ⟨t, ht⟩ ⟨i, hi7⟩ ((mem_fS ⟨t, ht⟩ ⟨i, hi7⟩).mpr hi)]
    have hn : (⟨j, hj⟩ : Fin 7) ∉ fS ⟨t, ht⟩ := fun h => by
      have := (mem_fS ⟨t, ht⟩ ⟨j, hj⟩).mp h
      simp_all
    have := F.neg ⟨t, ht⟩ ⟨j, hj⟩ hn
    linarith

omit [ShapeOK] in
/-- The points of a shape are distinct (each pair is separated by a facet). -/
theorem inj_of_fac (F : S0xFac Shape.nF fS x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  obtain ⟨t, hi, hj⟩ := RuleOK.sep i j (Ne.symm hne)
  have h1 := F.zero t i hi
  have h2 := F.neg t j hj
  rw [hij] at h1
  linarith

/-- **The facts the rows need** about the real data of a shape; `hO` comes from the chirality of the type. -/
theorem geoOK_of_ori (F : S0xFac Shape.nF fS x) (hO : FacOK (geoF F) → OriOK (geoF F)) : GeoOK (geoF F) := by
  have hF := facOK_geoF F
  refine ⟨hF, hO hF, ?_⟩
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

/-! ### The statement of a core -/

/-- **The core is unsatisfiable**, as a statement about the numbered clauses (literal code `2 i + (1 if negative)`). -/
def CoreUnsat (rows : List (List Nat)) : Prop :=
  ∀ ρ : Nat → Bool, ¬ ∀ ch ∈ rows, ∀ n ∈ ch, ∃ c ∈ (SATRow.decRow n).2.2, ((c % 2 == 0) == ρ (c / 2)) = true

end Minimality.SignSAT
