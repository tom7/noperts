module

public import CompactTriakis.Solid
public import CompactTriakis.NearCertificate
public import MinimalityExtra.TriakisNearViews

@[expose] public section

/-!
# Small rotations of the triakis tetrahedron

`MinimalityExtra/TriakisNearViews.lean` has certificates for the rotations in the ball `|w| ≤ 1/200` and all views outside a cone around `(1, 1, 0)`. The views in the cone are
views of the region M.
-/

namespace CompactTriakis

open Compact MinimalityExtra NearCover
open scoped Matrix

theorem rows_ok : rowsMidOk TriakisNear.dat.R TriakisNear.dat.tab triakis.pts [] = true := by decide +kernel

/-- Exchange the last two coordinates. This is a reflection, so the quaternion changes its sign too. -/
theorem good_swap {p q : ℝ} {w : Fin 3 → ℝ} (h : Good triakis.vert ![1, q, p] 1 ![-w 0, -w 2, -w 1]) : Good triakis.vert ![1, p, q] 1 w := by
  have hv : ∀ i, ∃ j, triakis.vert j = ![triakis.vert i 0, triakis.vert i 2, triakis.vert i 1] := by
    have k : ∀ v ∈ triakis.pts, (v.1, v.2.2, v.2.1) ∈ triakis.pts := by decide
    exact fun i => triakis.mem_vert (k _ (List.getElem_mem i.2))
  rintro ⟨τ, hτ⟩
  suffices e : ![-w 0, -w 2, -w 1] = 0 by
    funext k; fin_cases k
    exacts [neg_eq_zero.mp (congrFun e 0), neg_eq_zero.mp (congrFun e 2), neg_eq_zero.mp (congrFun e 1)]
  refine h ⟨![τ 0, τ 2, τ 1], fun d hd hd0 i => ?_⟩
  obtain ⟨i', hi⟩ := hv i
  have hd' : ![d 0, d 2, d 1] ≠ 0 := fun e => hd0 (by funext k; fin_cases k; exacts [congrFun e 0, congrFun e 2, congrFun e 1])
  obtain ⟨j, hj⟩ := hτ ![d 0, d 2, d 1] (by simp [dotProduct, Fin.sum_univ_three] at hd ⊢; linarith) hd' i'
  obtain ⟨j', hj'⟩ := hv j
  refine ⟨j', ?_⟩
  rw [hi] at hj
  rw [hj']
  simp [turn, qsq, dotProduct, Fin.sum_univ_three, crossProduct, Matrix.vecHead, Matrix.vecTail] at hj ⊢
  linarith

/-- The identity is the only fit in the region `near`, if this is so in the region M. -/
theorem near_regionOK (hM : RegionOK triakis.vert regionM .td) : RegionOK triakis.vert near .td := by
  intro p q w hd hc hN
  have hq0 : 0 ≤ q := by simpa [Symmetry.td] using hd.low_q
  have hqp := hd.sorted rfl
  have hp := hd.p_le
  simp only [InRegion, near, Region.cube, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, abs_le] at hN
  push_cast at hN
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := hN
  rcases TriakisNear.chamber (1, q, p) (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, rdot]
    push_cast
    exact ⟨by linarith, by linarith, by linarith⟩) with h | ⟨-, h⟩
  · refine good_swap (good_of_noFit rows_ok h ?_)
    have s : ∀ {x : ℝ}, -1 ≤ 347 * x → 347 * x ≤ 1 → x ^ 2 ≤ (1 / 347) ^ 2 := fun h h' => sq_le_sq' (by linarith) (by linarith)
    have s0 := s (x := w 0) (by linarith) (by linarith)
    have s1 := s (x := w 1) (by linarith) (by linarith)
    have s2 := s (x := w 2) (by linarith) (by linarith)
    show ((200 : ℕ) : ℝ) ^ 2 * ((-w 0) ^ 2 + (-w 2) ^ 2 + (-w 1) ^ 2) ≤ 1
    push_cast
    linarith
  · simp only [TriakisNear.capG, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, rdot] at h
    push_cast at h
    refine hM p q w hd hc ?_
    simp only [InRegion, regionM, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, abs_le]
    push_cast
    casesm* _ ∧ _
    constructorm* _ ∧ _ <;> linarith

end CompactTriakis

end
