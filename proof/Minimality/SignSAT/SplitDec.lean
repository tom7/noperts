module
public import Minimality.SignSAT.TDec
public import Minimality.SignSAT.QFac
public import Minimality.SignSAT.SSplit

@[expose] public section

/-!
# The shared SAT bridge: the row dispatcher `rowSc` with the split families

`rowSc U fam p cl` is the check of a decoded row (family, the parameters, the clause over `W`): the dispatcher `rowWc` of
`SignSAT.TDec`, or one of the split families of `SignSAT.SSplit` and `SignSAT.QFac`:

* 40 (split rule, `p = [kind, key, side, pp, 0, aux]`; `aux` belongs to the sibling rule row: the mask of `17 e pp mask ..`
  for kind 0, the zero facet of `23 t f side pp mask zs ..` for kind 1, stored `999` for none): kind 0
  `split0OK key pp aux`, kind 1 `split1OK (key / 32) (key % 32) side pp (zs1Of aux)`;
* 41 (certificate, `p = [0, kind, key, side, a, cc, sig]`, `sig` stored `+1000` if negative; the cycle is read off the
  clause's `sf` literal): `certOK kind view f side a cc sg cyc` with `view = key`, `f = 0` (kind 0) or `view = key / 32`,
  `f = key % 32` (kind 1) and `sg = 1` iff `sig = +1`;
* 42 and 43 (`Q` zero sums, `p = [key, e1, e2]`): `chk42`, `chk43`;
* 44 (`p = [kind, key, e1, e2]`): `chk44`;
* 45 (`p = [kind, key, e1, e2, A]`): `chk45` of `SignSAT.QFac`.

`rowSc_holds`: a checked row holds under `rhoW (geoF F)` of every non-Rupert shape of the type with `GeoOK`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.concreteInstances false -- `[Shape]` and `[TieData]` are parameters without a type
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H29.SAT Minimality.H16T.SAT
namespace Minimality.SignSAT
variable [Shape] [ShapeOK] [OriTabOK] [TabOK] [LinesOK] [RuleData] [RuleOK] [TieData] [TieOK]
variable {x : Fin 7 → ℝ³}

/-- The cycle of the flag `sf kind view f sd _` of a family 41 row (its literal there is negative: `-sf`). -/
def sfCycOf (cl : List LitW) (kind view f sd : Nat) : List Nat :=
  (cl.findSome? fun l => match l with
    | (_, .sf k' v' f' sd' c) => if k' == kind && v' == view && f' == f && sd' == sd then some c else none
    | _ => none).getD []

/-- The check of a split family row (40 to 45). -/
def rowSplit (fam : Nat) (p : List Nat) (cl : List LitW) : Bool :=
  (fam == 40 && (if p.getD 0 0 == 0 then split0OK (p.getD 1 0) (p.getD 3 0) (p.getD 5 0) cl
      else split1OK (p.getD 1 0 / 32) (p.getD 1 0 % 32) (p.getD 2 0) (p.getD 3 0) (zs1Of (p.getD 5 0)) cl)) ||
  (fam == 41 &&
    (let kind := p.getD 1 0
     let view := if kind == 0 then p.getD 2 0 else p.getD 2 0 / 32
     let f := if kind == 0 then 0 else p.getD 2 0 % 32
     certOK kind view f (p.getD 3 0) (p.getD 4 0) (p.getD 5 0) (if toI (p.getD 6 0) == 1 then 1 else 0)
       (sfCycOf cl kind view f (p.getD 3 0)) cl)) ||
  (fam == 42 && chk42 (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) cl) ||
  (fam == 43 && chk43 (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) cl) ||
  (fam == 44 && chk44 (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) (p.getD 3 0) cl) ||
  (fam == 45 && chk45 (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) (p.getD 3 0) (p.getD 4 0) cl)

/-- **The check of a decoded row**: the tree-shaped dispatcher `rowWc`, or a split family row. -/
def rowSc (U : List LitW) (fam : Nat) (p : List Nat) (cl : List LitW) : Bool :=
  rowWc U fam p cl || rowSplit fam p cl

/-- A checked split row holds under `rhoW` of every shape of the type that has no inward motion with `GeoOK`. -/
private theorem rowSplit_holds (F : S0xFac Shape.nF fS x) (hx : Function.Injective x)
    (hNR : ¬ HasInwardMotion (univ.image x)) (hG : GeoOK (geoF F))
    {fam : Nat} {p : List Nat} {cl : List LitW} (h : rowSplit fam p cl = true) : HoldsW (rhoW (geoF F)) cl := by
  unfold rowSplit at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((⟨-, h0⟩ | ⟨-, h1⟩) | ⟨-, h2⟩) | ⟨-, h3⟩) | ⟨-, h4⟩) | ⟨-, h5⟩
  · by_cases hk : p.getD 0 0 = 0
    · rw [ite_eq_left (by simpa using hk)] at h0
      exact split0OK_sound F hx hNR hG h0
    · rw [ite_eq_right (by simpa using hk)] at h0
      exact split1OK_sound F hx hNR hG h0
  · exact certOK_sound hG h1
  · exact chk42_sound hG h2
  · exact chk43_sound hG h3
  · exact chk44_sound _ h4
  · exact chk45_sound hG h5

/-- **A checked row holds** under `rhoW` of every shape of the type that has no inward motion, given the class literals `U`. -/
theorem rowSc_holds (U : List LitW) (F : S0xFac Shape.nF fS x) (hx : Function.Injective x)
    (hNR : ¬ HasInwardMotion (univ.image x)) (hG : GeoOK (geoF F)) (hU : ∀ l ∈ U, evalW (rhoW (geoF F)) l = true)
    {fam : Nat} {p : List Nat} {cl : List LitW} (h : rowSc U fam p cl = true) : HoldsW (rhoW (geoF F)) cl := by
  unfold rowSc at h
  rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
  · exact rowWc_holds U F hx hNR hG hU h1
  · exact rowSplit_holds F hx hNR hG h2

end Minimality.SignSAT
