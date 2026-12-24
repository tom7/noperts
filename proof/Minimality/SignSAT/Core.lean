module
public import Minimality.SevenTypes
public import Minimality.Type16
public import Minimality.Type29SAT.Mir
public import Minimality.SignSAT.Chain
public import Minimality.SignSAT.TDec
public import Minimality.SignSAT.Top

@[expose] public section

/-!
# The shared SAT bridge (11): from a core to the theorem about the type

For a type whose core has no class clause and only rows of the dispatcher `rowWc`, nothing is left to prove by hand:
`hasInwardMotion_of_core` takes the unsatisfiable core, the checks of its rows and of the chain of orientations, and a
realization of the faces, and gives `IsRupert`.  The chirality bracket is never zero (`bq_ne_of_free`); its two signs are
exchanged by the reflection `mir`, so one core serves both.
-/

set_option autoImplicit false
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21
-- `Type29SAT.Mir` brings in type 29's own semantics; the names meant here are those of the shared bridge.
open Minimality.H29.SAT (mir mirFac mir_sub mir_det3 hasInwardMotion_of_mir)
open Minimality.H16T.SAT
namespace Minimality.SignSAT
variable [Shape] [ShapeOK] [OriTabOK] [TabOK] [LinesOK] [RuleData] [RuleOK] [TieData] [TieOK]
variable {x : Fin 7 → ℝ³}

/-- The check of a packed row of a core without class clauses. -/
def rowW (chunks : List (List W)) (n : Nat) : Bool :=
  rowWc [] (SATRow.decRow n).1 (SATRow.decRow n).2.1 ((SATRow.decRow n).2.2.map (litOfCW chunks))

/-- A core with the chirality `0 < [abcd]`: every such solid has an inward motion. -/
private theorem hasInwardMotion_of_core_pos {chunks : List (List W)} {rows : List (List Nat)} (hA : CoreUnsat rows)
    (hall : ∀ ch ∈ rows, ∀ n ∈ ch, rowW chunks n = true) {c : Nat × Nat × Nat × Nat}
    {st : List (Nat × Nat × Nat × Nat × Nat)} (hst : chainOK c st = true) (F : S0xFac Shape.nF fS x)
    (hc : 0 < Bq (geoF F) c.1 c.2.1 c.2.2.1 c.2.2.2) : HasInwardMotion (univ.image x) := by
  by_contra hNR
  have hG := geoOK_of_ori F fun hF => oriOK_of_chain hF hst hc
  refine hA (fun i => evalW (rhoW (geoF F)) (nmOfW chunks i)) fun ch hch n hn => ?_
  exact code_of_holdsW chunks _ n
    (rowWc_holds [] F (inj_of_fac F) hNR hG (fun _ h => absurd h List.not_mem_nil) (hall ch hch n hn))

/-- The bracket of the mirror image. -/
theorem bq_mir (F : S0xFac Shape.nF fS x) (a b c d : Nat) :
    Bq (geoF (mirFac F)) a b c d = -Bq (geoF F) a b c d := by
  simp only [Bq, geoF, geo0, ← mir_sub, mir_det3]

/-- The facets of a realization of the faces `fs`. -/
noncomputable def facOf {fs : List (Finset (Fin 7))} (hfs : ∀ t, fS t ∈ fs) (hR : RealizesFaces x fs) :
    S0xFac Shape.nF fS x where
  f t := (Face16.ofAffine (hR _ (hfs t)).choose (hR _ (hfs t)).choose_spec).f
  N t := (Face16.ofAffine (hR _ (hfs t)).choose (hR _ (hfs t)).choose_spec).N
  hN t := (Face16.ofAffine (hR _ (hfs t)).choose (hR _ (hfs t)).choose_spec).hN
  zero t := (Face16.ofAffine (hR _ (hfs t)).choose (hR _ (hfs t)).choose_spec).zero
  neg t := (Face16.ofAffine (hR _ (hfs t)).choose (hR _ (hfs t)).choose_spec).neg

/-- **A checked core without class clauses proves its type**: every solid with these faces has an inward motion, with no
hypothesis on its position. -/
theorem hasInwardMotion_of_core {chunks : List (List W)} {rows : List (List Nat)} (hA : CoreUnsat rows)
    (hall : ∀ ch ∈ rows, ∀ n ∈ ch, rowW chunks n = true) {c : Nat × Nat × Nat × Nat}
    {st : List (Nat × Nat × Nat × Nat × Nat)} (hst : chainOK c st = true) {t : Nat × Nat × Nat}
    (ht : freeOK c t = true) {fs : List (Finset (Fin 7))} (hfs : ∀ t, fS t ∈ fs) (hR : RealizesFaces x fs) :
    HasInwardMotion (univ.image x) := by
  have F := facOf hfs hR
  rcases lt_or_gt_of_ne (bq_ne_of_free (facOK_geoF F) ht) with h | h
  · exact hasInwardMotion_of_mir (hasInwardMotion_of_core_pos hA hall hst (mirFac F) (by rw [bq_mir]; exact neg_pos.2 h))
  · exact hasInwardMotion_of_core_pos hA hall hst F h

end Minimality.SignSAT
