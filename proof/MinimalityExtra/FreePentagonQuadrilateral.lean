module

public import MinimalityExtra.FreePentagonViews
public import MinimalityExtra.TricappedNoperts

/-!
# The free pentagon view or a quadrilateral shadow at the tip

If the angle of the solid at the tip between the edges to `B i` and `B k` is acute, then `degreeThreeTipQuadrilateralLocally` can take the place
of the pentagon view. An example shows that the hypotheses of `CappedOctahedronFreePentagonLocally` can hold.
-/

@[expose] public section

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

theorem freePentagonOrTipQuadrilateralLocally : FreePentagonOrTipQuadrilateralLocally := by
  intro x u i j k d p l hij hjk hik hdp b a hf hg y1 y2 z0 z1 z2 z3 hV
  by_cases hang : ⟪x (b k) - x 6, x (b i) - x 6⟫ ≤ 0
  · exact cappedOctahedronFreePentagonLocally x u i j k hij hjk hik hf hg y1 y2 z0 z1 z2 z3 hang
  have hang' : 0 < ⟪x (b p) - x 6, x (b d) - x 6⟫ := by
    rcases hdp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_le.1 hang
    · rw [real_inner_comm]; exact not_le.1 hang
  have face : ∀ t : Finset (Fin 7), (∃ m, IsOuterNormal x t m) → ∀ c ∈ t, ∃ L : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ,
      (∀ n ∈ t, L (x n) = 0) ∧ ∀ n ∉ t, L (x n) < 0 := by
    rintro t ⟨m, h⟩ c hc
    refine ⟨(innerSL ℝ m).toLinearMap.toAffineMap - AffineMap.const ℝ _ ⟪m, x c⟫, fun n hn => ?_, fun n hn => ?_⟩
    · show ⟪m, x n⟫ - ⟪m, x c⟫ = 0
      rw [(h c hc n).1 hn, sub_self]
    · show ⟪m, x n⟫ - ⟪m, x c⟫ < 0
      exact sub_neg.2 ((h c hc n).2 hn)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hf hg
  obtain ⟨⟨m1, f1, -⟩, -, -⟩ := hf
  obtain ⟨⟨p1, g1, -⟩, -, -, -, ⟨p5, g5, -⟩⟩ := hg
  have key : ∀ i j k d p l : Fin 3, i ≠ j → j ≠ k → i ≠ k → d = i ∧ p = k ∨ d = k ∧ p = i →
      let B : Fin 3 → Fin 7 := ![0, 1, 2]
      let A : Fin 3 → Fin 7 := ![3, 4, 5]
      B d ∈ ({6, B i, B k} : Finset (Fin 7)) ∧ B p ∈ ({6, B i, B k} : Finset (Fin 7)) ∧ A l ∉ ({6, B i, B k} : Finset (Fin 7)) ∧
      B j ∉ ({6, B i, B k} : Finset (Fin 7)) ∧
      (({6, B d, B j} : Finset (Fin 7)) = {6, B j, B k} ∨ ({6, B d, B j} : Finset (Fin 7)) = {6, B i, B j}) ∧
      (({6, B p, B j} : Finset (Fin 7)) = {6, B j, B k} ∨ ({6, B p, B j} : Finset (Fin 7)) = {6, B i, B j}) ∧
      B p ∉ ({6, B d, B j} : Finset (Fin 7)) ∧ A l ∉ ({6, B d, B j} : Finset (Fin 7)) ∧
      B d ∉ ({6, B p, B j} : Finset (Fin 7)) ∧ A l ∉ ({6, B p, B j} : Finset (Fin 7)) := by decide
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := key i j k d p l hij hjk hik hdp
  have back : ∀ t : Finset (Fin 7), t = {6, b j, b k} ∨ t = {6, b i, b j} → ∃ m, IsOuterNormal x t m := by
    rintro t (rfl | rfl)
    exacts [⟨p1, g1⟩, ⟨p5, g5⟩]
  obtain ⟨L, l0, ln⟩ := face _ ⟨m1, f1⟩ 6 (by simp)
  obtain ⟨M, m0, mn⟩ := face _ (back _ k5) 6 (by simp)
  obtain ⟨N, n0, nn⟩ := face _ (back _ k6) 6 (by simp)
  have mx : ∀ n, x n ∈ univ.image x := fun n => mem_image_of_mem _ (mem_univ _)
  exact degreeThreeTipQuadrilateralLocally (univ.image x) (x 6) (x (b d)) (x (b p)) (x (a l)) (x (b j)) L M N (mx _) (mx _) (mx _) (mx _) (mx _)
    ⟨l0 _ (by simp [b]), l0 _ k1, l0 _ k2, ln _ k3, ln _ k4⟩ ⟨m0 _ (by simp), m0 _ (by simp [b]), m0 _ (by simp [b]), mn _ k7, mn _ k8⟩
    ⟨n0 _ (by simp), n0 _ (by simp [b]), n0 _ (by simp [b]), nn _ k9, nn _ k10⟩ hV (.inl hang')

namespace CappedPentagonExample

/-- A shape and metric at which, by an exact computation (not in Lean), no view of a nearby metric has a single peak. The numbers are rounded. -/
noncomputable def solid : Fin 7 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[7/8, 0, 0],
    !₂[-1/1000, 39/125, 0],
    !₂[-1/1000, -1/250, 371/1000],
    !₂[43517/1000000, 1959/6250, 179193/500000],
    !₂[771211/1000000, 10477/50000, 271943/1000000],
    !₂[525731/1000000, 30103/125000, 22631/250000],
    !₂[0, 0, 0]]

noncomputable def view : EuclideanSpace ℝ (Fin 3) := !₂[13/125, -153/250, 1]

theorem face0 : IsOuterNormal solid {6, 0, 2} !₂[0, -371, -4] ∧ 0 < ⟪(!₂[0, -371, -4] : EuclideanSpace ℝ (Fin 3)), view⟫ := by
  refine ⟨fun i hi j => ?_, by norm_num [view, PiLp.inner_apply, Fin.sum_univ_three]⟩
  fin_cases hi <;> fin_cases j <;> norm_num [solid, PiLp.inner_apply, Fin.sum_univ_three]

theorem face1 : IsOuterNormal solid {0, 2, 4} !₂[78827112, -199716349, 183972196] ∧ 0 < ⟪(!₂[78827112, -199716349, 183972196] : EuclideanSpace ℝ (Fin 3)), view⟫ := by
  refine ⟨fun i hi j => ?_, by norm_num [view, PiLp.inner_apply, Fin.sum_univ_three]⟩
  fin_cases hi <;> fin_cases j <;> norm_num [solid, PiLp.inner_apply, Fin.sum_univ_three]

theorem face2 : IsOuterNormal solid {2, 3, 4} !₂[5750212104, 1066189817, 47124899932] ∧ 0 < ⟪(!₂[5750212104, 1066189817, 47124899932] : EuclideanSpace ℝ (Fin 3)), view⟫ := by
  refine ⟨fun i hi j => ?_, by norm_num [view, PiLp.inner_apply, Fin.sum_univ_three]⟩
  fin_cases hi <;> fin_cases j <;> norm_num [solid, PiLp.inner_apply, Fin.sum_univ_three]

theorem face3 : IsOuterNormal solid {6, 1, 2} !₂[-115752, -371, -316] ∧ ⟪(!₂[-115752, -371, -316] : EuclideanSpace ℝ (Fin 3)), view⟫ < 0 := by
  refine ⟨fun i hi j => ?_, by norm_num [view, PiLp.inner_apply, Fin.sum_univ_three]⟩
  fin_cases hi <;> fin_cases j <;> norm_num [solid, PiLp.inner_apply, Fin.sum_univ_three]

theorem face4 : IsOuterNormal solid {1, 2, 3} !₂[-37928072, 5505269, 4689124] ∧ ⟪(!₂[-37928072, 5505269, 4689124] : EuclideanSpace ℝ (Fin 3)), view⟫ < 0 := by
  refine ⟨fun i hi j => ?_, by norm_num [view, PiLp.inner_apply, Fin.sum_univ_three]⟩
  fin_cases hi <;> fin_cases j <;> norm_num [solid, PiLp.inner_apply, Fin.sum_univ_three]

theorem face5 : IsOuterNormal solid {3, 4, 5} !₂[10776858456, 76618772713, -1370096452] ∧ ⟪(!₂[10776858456, 76618772713, -1370096452] : EuclideanSpace ℝ (Fin 3)), view⟫ < 0 := by
  refine ⟨fun i hi j => ?_, by norm_num [view, PiLp.inner_apply, Fin.sum_univ_three]⟩
  fin_cases hi <;> fin_cases j <;> norm_num [solid, PiLp.inner_apply, Fin.sum_univ_three]

theorem face6 : IsOuterNormal solid {0, 4, 5} !₂[46522002072, 85585864231, -48190944124] ∧ ⟪(!₂[46522002072, 85585864231, -48190944124] : EuclideanSpace ℝ (Fin 3)), view⟫ < 0 := by
  refine ⟨fun i hi j => ?_, by norm_num [view, PiLp.inner_apply, Fin.sum_univ_three]⟩
  fin_cases hi <;> fin_cases j <;> norm_num [solid, PiLp.inner_apply, Fin.sum_univ_three]

theorem face7 : IsOuterNormal solid {6, 0, 1} !₂[0, 0, -1] ∧ ⟪(!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)), view⟫ < 0 := by
  refine ⟨fun i hi j => ?_, by norm_num [view, PiLp.inner_apply, Fin.sum_univ_three]⟩
  fin_cases hi <;> fin_cases j <;> norm_num [solid, PiLp.inner_apply, Fin.sum_univ_three]

theorem isLocallyRupert : IsLocallyRupert (univ.image solid) := by
  refine cappedOctahedronFreePentagonLocally solid view 0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨⟨_, face0⟩, ⟨_, face1⟩, ⟨_, face2⟩⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨⟨_, face3⟩, ⟨_, face4⟩, ⟨_, face5⟩, ⟨_, face6⟩, ⟨_, face7⟩⟩
  all_goals norm_num [solid, view, det3, PiLp.inner_apply, Fin.sum_univ_three, abs_of_pos]

end CappedPentagonExample

end MinimalityExtra

end
