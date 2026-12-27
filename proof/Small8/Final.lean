module

public import Small8.Cert
public import Compact.Robust
public import MinimalityExtra.Small8Robust

@[expose] public section

/-!
# `small8` is a robust Nopert

The certificate (`Cert.lean`) shows that a shadow fits into a shadow only for small relative rotations, and `MinimalityExtra.small8_near` excludes those. The kernel checks
everything (`decide +kernel`, no `native_decide`), and there are no hypotheses.
-/

namespace Small8

open Compact MinimalityExtra IntegerSolid

theorem small8_eq : small8 = points 8 solid.pts := by
  funext i
  fin_cases i <;> simp [small8, points, IntegerSolid.vec, entry, solid]

/-- **A shadow of `small8` fits into a shadow, also with contact, only if the relative rotation has an angle `θ` with `tan (θ / 2) ≤ 1 / 448`.** -/
theorem fitsOnlyWithin : FitsOnlyWithin small8 448 := by
  rw [small8_eq]
  exact fitsOnlyWithin_of_covered solid (k := 776) (R := 448) rfl (by norm_num) (by norm_num) covered

/-- **The solid `small8`, with 8 vertices, is a robust Nopert.** -/
theorem small8IsRobustNopert : Small8IsRobustNopert :=
  robust_of_far_near rigid_small8 fitsOnlyWithin small8_near

/-- **For every `N ≥ 8` there is a robust Nopert with `N` vertices.** -/
theorem robustNopertsFrom_eight : RobustNopertsFrom 8 :=
  robustNopertsFrom_of_far_near rigid_small8 fitsOnlyWithin small8_near small8_notMem_convexHull

end Small8

end

/-- info: 'Small8.fitsOnlyWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Small8.fitsOnlyWithin

/-- info: 'Small8.small8IsRobustNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Small8.small8IsRobustNopert

/-- info: 'Small8.robustNopertsFrom_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Small8.robustNopertsFrom_eight
