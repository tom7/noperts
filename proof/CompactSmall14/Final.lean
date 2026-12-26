module

public import CompactSmall14.Cert
public import Compact.Robust
public import MinimalityExtra.RobustNopertsFrom14

@[expose] public section

/-!
# `small14` is a robust Nopert

The certificate (`Cert.lean`) shows that a shadow fits into a shadow only for small relative rotations, and `MinimalityExtra.small14_near` excludes those. The kernel checks
everything (`decide +kernel`, no `native_decide`), and there are no hypotheses.
-/

namespace CompactSmall14

open Compact MinimalityExtra IntegerSolid

theorem small14_eq : small14 = points 14 solid.pts := by
  funext i
  fin_cases i <;> simp [small14, points, IntegerSolid.vec, entry, solid]

/-- **A shadow of `small14` fits into a shadow, also with contact, only if the relative rotation has an angle `θ` with `tan (θ / 2) ≤ 1 / 64`.** -/
theorem fitsOnlyWithin : FitsOnlyWithin small14 64 := by
  rw [small14_eq]
  exact fitsOnlyWithin_of_covered solid (k := 111) (R := 64) rfl (by norm_num) (by norm_num) covered

/-- **The solid `small14`, with 14 vertices, is a robust Nopert.** -/
theorem small14IsRobustNopert : Small14IsRobustNopert :=
  small14IsRobustNopert_of_far fitsOnlyWithin

/-- **For every `N ≥ 14` there is a robust Nopert with `N` vertices.** -/
theorem robustNopertsFrom14 : RobustNopertsFrom14 :=
  robustNopertsFrom14_of_far fitsOnlyWithin

end CompactSmall14

end

/-- info: 'CompactSmall14.fitsOnlyWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactSmall14.fitsOnlyWithin

/-- info: 'CompactSmall14.small14IsRobustNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactSmall14.small14IsRobustNopert

/-- info: 'CompactSmall14.robustNopertsFrom14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactSmall14.robustNopertsFrom14
