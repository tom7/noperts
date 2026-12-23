module

public import Minimality.Type16SAT.KTreeY
public import Minimality.Type16SAT.TabX
public import Minimality.Type16SAT.TriSoundY

@[expose] public section

/-!
# The triple table with two lists of extra routes: `tab3Y`

`triRoutesY` (`TriDataY`) lists routes for triples that `triRoutes` and `triRoutesX` lack (the keys of the cores off `Z` and
off its `sigma16` image).  `tab3Y` looks a key up in `triRoutes`, then `triRoutesX`, then `triRoutesY`.  Nothing existing
changes.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Classical
open Minimality.SATTree
open Minimality.H29.SAT

namespace Minimality.H16.SAT

/-- The triple table with both lists of extra routes (zero off the keys). -/
def triOfY (a b c : Nat) : S3 :=
  match fastFind triTree a b c with
  | some r => r.ent
  | none =>
    match fastFind triTreeX a b c with
    | some r => r.ent
    | none => ((fastFind triTreeY a b c).map fun r => r.ent).getD zeroS

private theorem triOfY_eq (a b c : Nat) : triOfY a b c =
    match triRoutes.find? fun r => r.1 == (a, b, c) with
    | some r => r.2.ent
    | none =>
      match triRoutesX.find? fun r => r.1 == (a, b, c) with
      | some r => r.2.ent
      | none => ((triRoutesY.find? fun r => r.1 == (a, b, c)).map fun r => r.2.ent).getD zeroS := by
  unfold triOfY
  rw [triTree_find, triTreeX_find, triTreeY_find, Option.map_map]
  cases triRoutes.find? fun r => r.1 == (a, b, c) <;>
    cases triRoutesX.find? fun r => r.1 == (a, b, c) <;> rfl

/-- The tables of the encoder with both lists of extra routes. -/
def tab3Y : Tab := ⟨triOfY, nlOf, fup3⟩

/-- The key `(a, b, c)` is in `triRoutes`, `triRoutesX` or `triRoutesY`. -/
def hasKeyY (a b c : Nat) : Bool :=
  hasKeyX a b c || (fastFind triTreeY a b c).isSome

private theorem hasKeyY_eq (a b c : Nat) : hasKeyY a b c =
    (hasKey3 triRoutes a b c || hasKey3 triRoutesX a b c || hasKey3 triRoutesY a b c) := by
  unfold hasKeyY
  rw [hasKeyX_eq, hasKey3.eq_def triRoutesY, triTreeY_find, Option.isSome_map]

/-- **The tables with both extensions tell the truth** on the keys of the three lists. -/
theorem entOK_tab3Y {g : Geo} (hF : FacOK g) (hO : OriOK g) :
    EntOK tab3Y g (fun a b c => hasKeyY a b c = true) (fun a b c => hasKey3 nlRoutes a b c = true)
      (fun _t p q => p < 7 ∧ q < 7) where
  ent a b c h := by
    rw [hasKeyY_eq] at h
    unfold hasKey3 at h
    cases hf : triRoutes.find? fun r => r.1 == (a, b, c) with
    | some r =>
      have hk : r.1 = (a, b, c) := by simpa using List.find?_some hf
      have S := triRoutes_sound hF hO r (List.mem_of_find?_eq_some hf)
      rw [hk] at S
      show Sg3 _ (triOfY a b c) _
      simpa [triOfY_eq, hf] using S
    | none =>
      cases hf2 : triRoutesX.find? fun r => r.1 == (a, b, c) with
      | some r =>
        have hk : r.1 = (a, b, c) := by simpa using List.find?_some hf2
        have S := triRoutesX_sound hF hO r (List.mem_of_find?_eq_some hf2)
        rw [hk] at S
        show Sg3 _ (triOfY a b c) _
        simpa [triOfY_eq, hf, hf2] using S
      | none =>
        cases hf3 : triRoutesY.find? fun r => r.1 == (a, b, c) with
        | none => simp [hf, hf2, hf3] at h
        | some r =>
          have hk : r.1 = (a, b, c) := by simpa using List.find?_some hf3
          have S := triRoutesY_sound hF hO r (List.mem_of_find?_eq_some hf3)
          rw [hk] at S
          show Sg3 _ (triOfY a b c) _
          simpa [triOfY_eq, hf, hf2, hf3] using S
  nl a b c h := (entOK_tab3 hF hO).nl a b c h
  fup _t p q h := (entOK_tab3 hF hO).fup _t p q h

end Minimality.H16.SAT
