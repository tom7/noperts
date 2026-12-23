module

public import Minimality.Type08SAT.Prism08
public import Minimality.Type08SAT.KDecK
public import Minimality.Type29SAT.Mir

@[expose] public section

/-!
# Type 08: the statement of the SAT core, and what its class clauses mean

`Core08`: a type 08 solid with `0 < [2053]` that is not a right prism over a quadrilateral is Rupert.  `clause_prism` reads a class
clause (six `T` atoms, both signs) as "one of the six products of `PrismAt` is not zero".
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21
-- `Type29SAT.Mir` brings in type 29's own semantics; the names meant here are those of the shared bridge.
open Minimality.H29.SAT hiding Geo Geo.dv EA EB rho inn3

open Minimality.SignSAT
attribute [local instance] Minimality.H08.SAT.shape Minimality.H08.SAT.ruleData Minimality.H08.SAT.tieData
namespace Minimality.H08.SAT
open Minimality.H16T.SAT Minimality.H08K.SAT

variable {x : Fin 7 → ℝ³}

/-- **The statement of the core.** -/
def Core08 : Prop :=
  ∀ {x : Fin 7 → ℝ³} (_ : S0xFac 7 f08 x), 0 < det3 (x 0 - x 2) (x 5 - x 2) (x 3 - x 2) → NotPrism x →
    IsRupert (univ.image x)

/-- Both signs of a `T` atom in a false clause: the product is zero. -/
theorem inner_zero_of_not {g : Geo} {C : List LitW} (hc : ¬ HoldsW (rhoW g) C) {e f : Nat}
    (h1 : ((true, W.base (V.tp e f)) : LitW) ∈ C) (h2 : ((true, W.base (V.tq e f)) : LitW) ∈ C) :
    ⟪g.vv e, g.vv f⟫ = 0 := by
  by_contra h
  apply hc
  rcases lt_or_gt_of_ne h with h | h
  · refine ⟨_, h2, ?_⟩
    show evalL (rho g) (true, V.tq e f) = true
    simp [evalL, rho, h]
  · refine ⟨_, h1, ?_⟩
    show evalL (rho g) (true, V.tp e f) = true
    simp [evalL, rho, h]

/-- An edge view of the real data. -/
theorem vv_geoF (F : S0xFac 7 f08 x) (e : Nat) (h : e < 21) {a b : Fin 7} (ha : EA e = a.val) (hb : EB e = b.val) :
    (geoF F).vv e = x a - x b := by
  rw [vv_lt _ h, Geo.dv, ha, hb, geoF_x, geoF_x]

/-- `NotPrism` passes to the mirror image. -/
private theorem notPrism_mir (h : NotPrism x) : NotPrism fun i => mir (x i) := by
  simpa only [NotPrism, PrismAt, ← mir_sub, mir_inner] using h

/-- The three edges at the vertex 2 are independent. -/
private theorem chir_ne (F : S0xFac 7 f08 x) : det3 (x 0 - x 2) (x 5 - x 2) (x 3 - x 2) ≠ 0 := by
  have z : ∀ (t i : Fin 7), i ∈ f08 t → 2 ∈ f08 t → ⟪F.N t, x i - x 2⟫ = 0 := fun t i hi hj => by
    rw [← F.hN, F.zero t i hi, F.zero t 2 hj, sub_self]
  have n : ∀ (t i : Fin 7), i ∉ f08 t → 2 ∈ f08 t → ⟪F.N t, x i - x 2⟫ ≠ 0 := fun t i hi hj => by
    rw [← F.hN, F.zero t 2 hj, sub_zero]; exact (F.neg t i hi).ne
  have gram : ∀ u v w a b c : ℝ³, det3 u v w * det3 a b c =
      ⟪a, u⟫ * (⟪b, v⟫ * ⟪c, w⟫ - ⟪b, w⟫ * ⟪c, v⟫) - ⟪a, v⟫ * (⟪b, u⟫ * ⟪c, w⟫ - ⟪b, w⟫ * ⟪c, u⟫) +
        ⟪a, w⟫ * (⟪b, u⟫ * ⟪c, v⟫ - ⟪b, v⟫ * ⟪c, u⟫) := by
    intro u v w a b c; simp only [det3_expand, inn3]; ring
  intro h0
  have g := gram (x 0 - x 2) (x 5 - x 2) (x 3 - x 2) (F.N 5) (F.N 0) (F.N 2)
  rw [h0, zero_mul, z 5 5 (by decide) (by decide), z 5 3 (by decide) (by decide), z 0 3 (by decide) (by decide)] at g
  have := mul_ne_zero (n 5 0 (by decide) (by decide)) (mul_ne_zero (n 0 5 (by decide) (by decide)) (n 2 3 (by decide) (by decide)))
  apply this
  linarith

/-- **Every type 08 solid is Rupert**, from the core. -/
theorem isRupert_of_core08 (hC : Core08) (F : S0xFac 7 f08 x) : IsRupert (univ.image x) := by
  have hD := chir_ne F
  by_cases hP : NotPrism x
  · rcases lt_or_gt_of_ne hD with hn | hp
    · refine isRupert_of_mir (hC (mirFac F) ?_ (notPrism_mir hP))
      rw [← mir_sub, ← mir_sub, ← mir_sub, mir_det3]; exact neg_pos.2 hn
    · exact hC F hp hP
  · exact isRupert_of_prism F hD hP

end Minimality.H08.SAT
