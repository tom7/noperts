module

public import MinimalityExtra.ChippedCoverViews
public import MinimalityExtra.ChippedNopertsOfFits
public import MinimalityExtra.M18Near
public import ChippedM18.ArcFit
public import ChippedM18.CapFit
public import ChippedM18.FarTree
public import SeptopertM18.CapFit

/-!
# The fits of the Chipped M18 into itself, given its checked tables

The Chipped M18 fits into itself only in the trivial poses, also if contact is allowed (`nearTrivial_zero`, `fitsOnlyTrivially`). This depends on three
tables, each checked by a compiled program:

* `FarTablesValid`: `checkChippedM18Far`. Every fit is equivalent to one with the view in the chamber `InC3vViewDomain` and with a Cayley vector `w` in one
  of the balls `farBalls`: `|w| ≤ 1 / 400`, or `|w| ≤ 1 / 46` with the view in `InArc`, or `|w| ≤ 1 / 91` with the view in `InCapView`;
* `ArcFitHolds`: `checkChippedM18ArcFit`;
* `CapFitHolds`: `checkChippedM18CapFit`.

`near_or_cap` is proved here in full: a fit with `|w| ≤ 1 / 400` whose view lies in neither of the two regions has `w = 0`.
With the tables, `chippedM18FamilyOfNoperts_of_tables` says which solids of the family around the Chipped M18 are Noperts.
-/

@[expose] public section

namespace MinimalityExtra

open Noperts ChippedM18 ChippedM18.SolutionTree Noperts.Pipeline NearCover ThreefoldFits

namespace ChippedCover

theorem scaled : Scaled poly.v 4224 pts := by
  refine ⟨by norm_num, rfl, fun i => ?_⟩
  fin_cases i <;> simp [poly, vertexQ, toR3, pts] <;> norm_num

/-- The three cones lie in the regions of the two tables. -/
theorem region_of_caps {v : Fin 3 → ℝ} (h : Caps (v 0, v 1, v 2)) : InArc v ∨ InCapView v := by
  rcases h with h | h | h
  · exact .inl (M18Near.inArc_of_half h)
  · exact .inl (M18Near.inArc_of_wedge h)
  · exact .inr (M18Near.inCapView_of_mirror h)

/-- **No fit near the trivial poses**, for the views of the chamber outside the two regions. -/
theorem near_or_cap {q : MatrixPose} (hfit : FitsWithin 0 q solid) (hdom : InC3vViewDomain q.view) {w : Fin 3 → ℝ}
    (hR : q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2)) (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 400) ^ 2) :
    w = 0 ∨ InArc q.view ∨ InCapView q.view := by
  obtain ⟨d1, d2, d3⟩ := hdom
  have hc := chamber _ (view_ne q) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NearCover.rdot]
    push_cast
    exact ⟨by linarith, by linarith, by linarith⟩)
  rcases hc with h | h
  · exact .inl (eq_zero_of_noFit_row scaled rows_ok hfit h hR (by show ((400 : ℕ) : ℝ) ^ 2 * _ ≤ 1; push_cast; linarith))
  · exact .inr (region_of_caps h)

/-- The axis `(2, 2, -1)` has a positive product with each view of the chamber. -/
theorem apex_pos {q : MatrixPose} (hdom : InC3vViewDomain q.view) : 0 < 2 * q.view 0 + 2 * q.view 1 - q.view 2 := by
  obtain ⟨d1, d2, d3⟩ := hdom
  by_contra h
  exact view_ne q (by
    have e0 : q.view 0 = 0 := by linarith
    have e1 : q.view 1 = 0 := by linarith
    have e2 : q.view 2 = 0 := by linarith
    rw [e0, e1, e2]; rfl)

/-- The poses that the far trees leave open: a small ball, or a region of one of the two other tables. -/
theorem ball_cases {q : MatrixPose} (hdom : InC3vViewDomain q.view) {r : ℝ} (h : ∃ b ∈ farBalls, b.View q.view ∧ r ≤ b.ρ2) :
    r ≤ (1 / 400) ^ 2 ∨ (InArc q.view ∧ r ≤ (1 / 46) ^ 2) ∨ (InCapView q.view ∧ r ≤ (1 / 91) ^ 2) := by
  have hX := apex_pos hdom
  obtain ⟨d1, d2, d3⟩ := hdom
  obtain ⟨b, hb, hv, hr⟩ := h
  simp only [farBalls, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · left; push_cast at hr; exact hr
  · right; left
    simp [SymmetricFar.Ball.View, Fin.sum_univ_three] at hv
    push_cast at hr
    refine ⟨M18Near.inArc_of_half ⟨?_, ?_⟩, hr⟩
    · simp only [NearCover.rdot]; push_cast; linarith
    · simp only [M18Near.halfG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NearCover.rdot]
      push_cast
      obtain ⟨h1, h2, h3, h4, h5⟩ := hv
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · right; left
    simp [SymmetricFar.Ball.View, Fin.sum_univ_three] at hv
    push_cast at hr
    refine ⟨M18Near.inArc_of_wedge ⟨?_, ?_⟩, hr⟩
    · simp only [NearCover.rdot]; push_cast; linarith
    · simp only [M18Near.wedgeG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NearCover.rdot]
      push_cast
      obtain ⟨h1, h2, h3⟩ := hv
      exact ⟨by linarith, by linarith, by linarith⟩
  · right; right
    simp [SymmetricFar.Ball.View, Fin.sum_univ_three] at hv
    push_cast at hr
    obtain ⟨h1, h2, h3, h4⟩ := hv
    refine ⟨M18Near.inCapView_of_mirror ⟨?_, ?_⟩, hr⟩
    · simp only [NearCover.rdot]; push_cast
      by_contra h
      linarith
    · simp only [mirrorG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NearCover.rdot]
      push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Cayley vectors of length at most 1/91 lie in the box of the cap. -/
theorem inCapCayley_of_norm {w : Fin 3 → ℝ} (h : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 91) ^ 2) : InCapCayley w :=
  SeptopertM18.inCapCayley_of_norm h

/-- **Every fit of the Chipped M18 is a trivial pose**, up to a symmetry of the solid. -/
theorem nearTrivial_zero (hF : FarTablesValid) (hA : ArcFitHolds) (hC : CapFitHolds) (p : MatrixPose) (hfit : FitsWithin 0 p solid) :
    NearTrivial (Set.range poly.v) 0 p.innerRot.val p.outerRot.val := by
  obtain ⟨q, w, hq, hdom, hcell, hR, hb, hback⟩ := exists_reduced_fit hF 0 p hfit
  have arc : InArc q.view → w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 46) ^ 2 → w = 0 := fun h hw =>
    hA q h w hR (by simp only [KCap.rdot]; linarith) hq
  have cap : InCapView q.view → w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 91) ^ 2 → w = 0 := fun h hw =>
    hC q h w hR (inCapCayley_of_norm hw) (hcell.2 1) hq
  refine hback (nearTrivial_of_eq_zero hR ?_)
  rcases ball_cases hdom hb with hw | ⟨h, hw⟩ | ⟨h, hw⟩
  · rcases near_or_cap hq hdom hR hw with h | h | h
    · exact h
    · exact arc h (hw.trans (by norm_num))
    · exact cap h (hw.trans (by norm_num))
  · exact arc h hw
  · exact cap h hw

end ChippedCover

namespace ChippedNear

/-- **The Chipped M18 fits into itself only in the trivial poses**, given the three tables. -/
theorem fitsOnlyTrivially (hF : FarTablesValid) (hA : ArcFitHolds) (hC : CapFitHolds) : FitsOnlyTrivially :=
  fitsOnlyTrivially_of_nearTrivial (ChippedCover.nearTrivial_zero hF hA hC)

/-- **The Noperts near the Chipped M18**, given the three checked tables. -/
theorem chippedM18FamilyOfNoperts_of_tables (hF : FarTablesValid) (hA : ArcFitHolds) (hC : CapFitHolds) : ChippedM18FamilyOfNoperts :=
  chippedM18FamilyOfNoperts_of_fits (fitsOnlyTrivially hF hA hC)

end ChippedNear

end MinimalityExtra
