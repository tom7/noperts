module

public import Duopyramid.DuopyramidHopf

/-!
# Reflecting one triangle and localizing all remaining outer views
-/

@[expose] public section

namespace TriangularDuopyramid

open scoped RealInnerProductSpace Matrix Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Rot" => Matrix (Fin 4) (Fin 4) ℝ

noncomputable def mirror (u : E4) : E4 :=
  WithLp.toLp 2 ![u 0,u 1,u 2,-u 3]

def flipB : Fin 6 → Fin 6 := ![0,1,2,3,5,4]

private theorem tilt_mirror (u : E4) :
    tiltA (mirror u) = tiltA u ∧ tiltB (mirror u) = tiltB u := by
  simp [tiltA,tiltB,mirror]

private theorem adj (a b : E4) : ⟪mirror a,b⟫ = ⟪a,mirror b⟫ := by
  simp [mirror, PiLp.inner_apply, Fin.sum_univ_four]

private theorem iso (a b : E4) : ⟪mirror a, mirror b⟫ = ⟪a,b⟫ := by
  simp [mirror, PiLp.inner_apply, Fin.sum_univ_four]

private theorem flip (i : Fin 6) : mirror (vertex i) = vertex (flipB i) := by
  fin_cases i <;> simp [vertex, flipB, mirror]

private theorem flip_side (i : Fin 6) : (flipB i).val < 3 ↔ i.val < 3 := by
  fin_cases i <;> decide

private theorem rad_four (u : E4) (i : Fin 6) :
    ⟪first u,vertex i⟫^2 + ⟪second u,vertex i⟫^2 =
      if i.val < 3 then 4*tiltB u else 4*tiltA u := by
  fin_cases i <;>
    simp [vertex, first, second, tiltA, tiltB, PiLp.inner_apply, Fin.sum_univ_four] <;>
    ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] <;> ring

theorem bound_of_mirror {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hg : Belt (mirror (axis R))) {s : ℝ} {t : E3} {p : Fin 6 → E3}
    (hc : Configuration R s t p) : s ≤ 1 := by
  let u := axis R
  let w := mirror u
  let x := mirror (first w)
  let y := mirror (second w)
  have ox : ⟪u,x⟫ = 0 := by rw [← (perpendicular w).1]; exact (adj u _).symm
  have oy : ⟪u,y⟫ = 0 := by rw [← (perpendicular w).2.1]; exact (adj u _).symm
  have hw : tiltA w + tiltB w = 1 := by
    unfold w
    rw [(tilt_mirror u).1, (tilt_mirror u).2]
    exact tilt_sum hr
  have hx : ⟪view R x, view R x⟫ = 1 := by
    rw [screen_inner hr ox, iso, PiLp.inner_apply]
    simp [first, Fin.sum_univ_four]
    unfold tiltA tiltB at hw
    linarith
  have hy : ⟪view R y, view R y⟫ = 1 := by
    rw [screen_inner hr oy, iso, PiLp.inner_apply]
    simp [second, Fin.sum_univ_four]
    unfold tiltA tiltB at hw
    linarith
  refine bound_of_screen hr hx hy ?_ ?_ ?_ hc
  · simpa only [(tilt_mirror _).1, (tilt_mirror _).2] using hg.1
  · intro i j hi hj
    have h := hg.2 (flipB i) (flipB j) ((flip_side i).mpr hi)
      (le_of_not_gt (fun e => (not_lt.mpr hj) ((flip_side j).mp e)))
    unfold radius v
    rw [← map_sub, screen_inner hr ox, screen_inner hr oy]
    simp only [x,y,w,u,inner_sub_right,adj,flip]
    simpa only [chord, inner_sub_right, (tilt_mirror _).1, (tilt_mirror _).2] using h
  · intro i
    unfold radius v
    rw [screen_inner hr ox, screen_inner hr oy]
    simp only [x,y,w,u,adj,flip,rad_four,flip_side,(tilt_mirror _).1,(tilt_mirror _).2]

/-- The pair of phases labels a unique cross edge modulo 3. We need
only the existence of an edge for every pair. -/
private theorem matching (k l : Fin 3) :
    ∃ i j : Fin 6, i.val < 3 ∧ 3 ≤ j.val ∧
      phaseIndex i j = k ∧ phaseIndex i (flipB j) = l := by
  fin_cases k <;> fin_cases l <;> decide

theorem paired_chords (u : E4) (i j : Fin 6) (hi : i.val < 3) (hj : 3 ≤ j.val) :
    chord u i j + chord (mirror u) i (flipB j) =
      8*(tiltA u + tiltB u) + 4*⟪u,vertex i⟫*⟪u,vertex j⟫ := by
  fin_cases i <;> norm_num at hi <;> fin_cases j <;> norm_num at hj <;>
    norm_num [chord, first, second, vertex, mirror, flipB, tiltA, tiltB,
      PiLp.inner_apply, Fin.sum_univ_four] <;>
    ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] <;> ring

/-- Squared Euclidean distance to the line through the origin in the
direction of a cross edge. The edge vector has squared length eight. -/
noncomputable def lineGap (u : E4) (i j : Fin 6) :=
  1 - ⟪u,vertex i - vertex j⟫^2 / 8

/-- A necessary condition on any enlarged fit, without any assumption on
the inclination. Near balance only nine shrinking cones remain. -/
theorem near_cross_edge {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) (hs : 1 < s) :
    ∃ i j : Fin 6, i.val < 3 ∧ 3 ≤ j.val ∧
      lineGap (axis R) i j < 3*|tiltA (axis R) - tiltB (axis R)| := by
  let u := axis R
  have hu : tiltA u + tiltB u = 1 := tilt_sum hr
  have hw : tiltA (mirror u) + tiltB (mirror u) = 1 := by
    rw [(tilt_mirror u).1, (tilt_mirror u).2, hu]
  have fail : ¬∀ k, 0 ≤ quarterMargin (hopf u) k :=
    fun h => hs.not_ge (bound_of_belt hr (belt_of_margins hu h) hc)
  have fail' : ¬∀ k, 0 ≤ quarterMargin (hopf (mirror u)) k :=
    fun h => hs.not_ge (bound_of_mirror hr (belt_of_margins hw h) hc)
  push Not at fail fail'
  obtain ⟨k,hk⟩ := fail
  obtain ⟨l,hl⟩ := fail'
  obtain ⟨i,j,hi,hj,h₁,h₂⟩ := matching k l
  have hj' : 3 ≤ (flipB j).val :=
    le_of_not_gt (fun e => (not_lt.mpr hj) ((flip_side j).mp e))
  have e := paired_chords u i j hi hj
  rw [chord_eq u i j hi hj, chord_eq (mirror u) i (flipB j) hi hj', h₁, h₂, hu, hw] at e
  change 1 + ⟪pole k, hopf u⟫ - 3*|tiltA u - tiltB u| < 0 at hk
  change 1 + ⟪pole l, hopf (mirror u)⟫ - 3*|tiltA (mirror u) - tiltB (mirror u)| < 0 at hl
  rw [(tilt_mirror u).1,(tilt_mirror u).2] at hl
  refine ⟨i,j,hi,hj,?_⟩
  change lineGap u i j < 3*|tiltA u - tiltB u|
  rw [lineGap, inner_sub_right]
  linarith only [e,hk,hl,sq_nonneg (⟪u,vertex i⟫+⟪u,vertex j⟫)]

theorem lineGap_eq {u : E4} (hu : tiltA u + tiltB u = 1)
    (i j : Fin 6) (hi : i.val < 3) (hj : 3 ≤ j.val) :
    lineGap u i j = ‖u - (⟪u,vertex i - vertex j⟫/8) • (vertex i - vertex j)‖^2 := by
  have hn : ⟪u,u⟫ = 1 := by
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_four]
    unfold tiltA tiltB at hu
    linarith
  have he : ⟪vertex i - vertex j,vertex i - vertex j⟫ = 8 := by
    rw [PiLp.inner_apply]
    fin_cases i <;> norm_num at hi <;> fin_cases j <;> norm_num at hj <;>
      norm_num [vertex, Fin.sum_univ_four, ← sq, Real.sq_sqrt]
  have identity (w : E4) (hw : ⟪w,w⟫ = 8) :
      1 - ⟪u,w⟫^2/8 = ‖u - (⟪u,w⟫/8) • w‖^2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm w u, hn, hw]
    ring
  exact identity _ he

/-- A single radius works for every inner view. In particular, at a
balanced center u one may take min(lineGap u)/(2√10). -/
theorem bound_of_cross_ball {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {u : E4} (hu : tiltA u + tiltB u = 1) {r : ℝ}
    (hm : ∀ i j : Fin 6, i.val < 3 → 3 ≤ j.val →
      3*|tiltA u - tiltB u| + 2 * Real.sqrt 10 * r ≤ lineGap u i j)
    (hd : dist u (axis R) ≤ r)
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) : s ≤ 1 := by
  by_cases both : ∀ k, 2 * Real.sqrt 10 * r ≤ quarterMargin (hopf u) k
  · exact bound_of_axis_ball hr hu both hd hc
  push Not at both
  obtain ⟨k,hk⟩ := both
  have hw : tiltA (mirror u) + tiltB (mirror u) = 1 := by
    rw [(tilt_mirror u).1, (tilt_mirror u).2, hu]
  have hv : tiltA (mirror (axis R)) + tiltB (mirror (axis R)) = 1 := by
    rw [(tilt_mirror _).1, (tilt_mirror _).2, tilt_sum hr]
  have dist' : dist (mirror u) (mirror (axis R)) ≤ r := by
    rw [dist_eq_norm, norm_eq_sqrt_real_inner, inner_sub_left,
      inner_sub_right, inner_sub_right, iso, iso, iso, iso]
    rw [dist_eq_norm, norm_eq_sqrt_real_inner, inner_sub_left,
      inner_sub_right, inner_sub_right] at hd
    exact hd
  refine bound_of_mirror hr (belt_of_margins hv (fun l => ?_)) hc
  obtain ⟨i,j,hi,hj,h₁,h₂⟩ := matching k l
  have hj' : 3 ≤ (flipB j).val :=
    le_of_not_gt (fun e => (not_lt.mpr hj) ((flip_side j).mp e))
  have e := paired_chords u i j hi hj
  rw [chord_eq u i j hi hj, chord_eq (mirror u) i (flipB j) hi hj', h₁, h₂, hu, hw] at e
  specialize hm i j hi hj
  rw [lineGap, inner_sub_right] at hm
  have margins : 2 * Real.sqrt 10 * r ≤ quarterMargin (hopf (mirror u)) l := by
    change 1 + ⟪pole k, hopf u⟫ - 3*|tiltA u - tiltB u| < _ at hk
    change _ ≤ 1 + ⟪pole l, hopf (mirror u)⟫ - 3*|tiltA (mirror u) - tiltB (mirror u)|
    rw [(tilt_mirror u).1,(tilt_mirror u).2]
    linarith only [e,hm,hk,sq_nonneg (⟪u,vertex i⟫+⟪u,vertex j⟫)]
  have le := (hopf_distance _ _ hw hv).trans (show _ ≤ 2*r by linarith only [dist'])
  linarith only [margins, slope l (hopf (mirror (axis R))) (hopf (mirror u)),
    mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg 10)]

/-- Any unresolved fit must survive both margin tests and approach a
cross-edge line as the inclinations approach equality. -/
theorem isNypert_of_cones
    (remaining : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      ¬ ParallelFacet R → ¬ EqualTilt R →
      ¬ Belt (axis R) → ¬ Belt (mirror (axis R)) →
      ∀ i j : Fin 6, i.val < 3 → 3 ≤ j.val →
        lineGap (axis R) i j < 3*|tiltA (axis R) - tiltB (axis R)| →
        ∀ s t p, Configuration R s t p → s ≤ 1) : IsNypert := by
  apply isNypert_of_transverse
  intro R hr hf s t p hc
  by_contra! hs
  have ne : ¬ EqualTilt R := fun h => hs.not_ge (bound_of_equal_tilt hr h hc)
  have a : ¬ Belt (axis R) := fun h => hs.not_ge (bound_of_belt hr h hc)
  have b : ¬ Belt (mirror (axis R)) := fun h => hs.not_ge (bound_of_mirror hr h hc)
  obtain ⟨i,j,hi,hj,e⟩ := near_cross_edge hr hc hs
  exact hs.not_ge (remaining R hr hf ne a b i j hi hj e s t p hc)

end TriangularDuopyramid
