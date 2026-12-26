module

public import CompactSmall9.Cert
public import Compact.Robust
public import MinimalityExtra.Small9Far

@[expose] public section

/-!
# `small9` is a robust Nopert

The certificate (`Cert.lean`) shows that a shadow fits into a shadow only for small relative rotations, and `MinimalityExtra.small9_near` excludes those. The kernel checks
everything (`decide +kernel`, no `native_decide`), and there are no hypotheses.
-/

namespace CompactSmall9

open Compact MinimalityExtra IntegerSolid

theorem small9_eq : small9 = points 9 solid.pts := by
  funext i
  fin_cases i <;> simp [small9, points, IntegerSolid.vec, entry, solid]

/-- **A shadow of `small9` fits into a shadow, also with contact, only if the relative rotation has an angle `θ` with `tan (θ / 2) ≤ 1 / 176`.** -/
theorem fitsOnlyWithin : FitsOnlyWithin small9 176 := by
  rw [small9_eq]
  exact fitsOnlyWithin_of_covered solid (k := 305) (R := 176) rfl (by norm_num) (by norm_num) covered

/-- **The solid `small9`, with 9 vertices, is a robust Nopert.** -/
theorem small9IsRobustNopert : Small9IsRobustNopert :=
  small9IsRobustNopert_of_far fitsOnlyWithin

/-- **For every `N ≥ 9` there is a robust Nopert with `N` vertices.** -/
theorem robustNopertsFrom_nine : RobustNopertsFrom 9 :=
  robustNopertsFrom_of_far_near rigid_small9 fitsOnlyWithin
    (fun _ hRi _ hRo _ hn hf => small9_near hRi hRo (by norm_num at hn ⊢; exact hn) hf) Small9Far.small9_notMem_convexHull

end CompactSmall9

end

/-- info: 'CompactSmall9.fitsOnlyWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactSmall9.fitsOnlyWithin

/-- info: 'CompactSmall9.small9IsRobustNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactSmall9.small9IsRobustNopert

/-- info: 'CompactSmall9.robustNopertsFrom_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactSmall9.robustNopertsFrom_nine
