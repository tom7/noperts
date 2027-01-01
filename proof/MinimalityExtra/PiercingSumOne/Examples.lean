module

public import MinimalityExtra.PiercingSumOne.WrongSign

/-!
# Examples for the numbers of a capped octahedron

- The conditions `Numbers` hold for a solid with the symmetry of a prism.
- A solid with a wrong sign to which `locallyForPiercingSumOneAndWrongSign` and `locally_of_caps` apply.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra

namespace MinimalityExtra.CappedNumbers

/-- The conditions `Numbers` can be satisfied, with all caps. -/
example : Numbers (fun _ => 1 / 3) (fun _ => 6 / 7) (fun _ => 3) (fun _ _ => 7 / 12) ∧ Caps (fun _ => 1 / 3) (fun _ => 3) (fun _ _ => 7 / 12) := by
  refine ⟨?_, fun _ _ _ _ _ _ => by norm_num⟩
  constructor
  case segment => exact fun _ _ _ _ _ _ => .inl (by norm_num)
  case edge => exact fun _ _ _ _ _ _ => .inr (.inr le_rfl)
  case cap => exact fun _ _ _ _ _ _ => .inl (by norm_num)
  case angle => exact fun _ _ _ _ _ _ => .inr (by norm_num)
  all_goals intros; norm_num

/-- A solid with right angles at the tip and with wrong signs. -/
noncomputable def turned : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[5 / 16, 11 / 16, 15 / 16], !₂[15 / 16, 5 / 16, 11 / 16], !₂[11 / 16, 15 / 16, 5 / 16], !₂[0, 0, 0]]

noncomputable def turnedCoordinates : Fin 3 → Fin 3 → ℝ :=
  ![![5 / 16, 11 / 16, 15 / 16], ![15 / 16, 5 / 16, 11 / 16], ![11 / 16, 15 / 16, 5 / 16]]

theorem turned_normal {s : Finset (Fin 7)} {a b c : ℝ} (w : Fin 7 → ℝ)
    (hw : ![a, b, c, (5 * a + 11 * b + 15 * c) / 16, (15 * a + 5 * b + 11 * c) / 16, (11 * a + 15 * b + 5 * c) / 16, 0] = w)
    (h : ∀ i ∈ s, ∀ j, (j ∈ s → w j = w i) ∧ (j ∉ s → w j < w i)) : IsOuterNormal turned s !₂[a, b, c] := by
  have e : ∀ i, ⟪(!₂[a, b, c] : ℝ³), turned i⟫ = w i := fun i => by
    rw [← hw]
    fin_cases i <;> simp [turned, PiLp.inner_apply, Fin.sum_univ_three] <;> ring
  intro i hi j
  rw [e, e]
  exact h i hi j

theorem turned_sign : IsOuterNormal turned {0, 4, 5} !₂[14, 5, -1] := by
  refine turned_normal _ rfl ?_
  simp [Fin.forall_fin_succ]; norm_num

theorem turned_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))),
    ∃ m, IsOuterNormal turned t m := by
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨_, turned_normal (a := -1) (b := 0) (c := 0) _ rfl ?_⟩
    simp [Fin.forall_fin_succ]; norm_num
  · refine ⟨_, turned_normal (a := 0) (b := -1) (c := 0) _ rfl ?_⟩
    simp [Fin.forall_fin_succ]; norm_num
  · refine ⟨_, turned_normal (a := 0) (b := 0) (c := -1) _ rfl ?_⟩
    simp [Fin.forall_fin_succ]; norm_num
  · refine ⟨_, turned_normal (a := -2) (b := 1) (c := 1) _ rfl ?_⟩
    simp [Fin.forall_fin_succ]; norm_num
  · refine ⟨_, turned_normal (a := 1) (b := -2) (c := 1) _ rfl ?_⟩
    simp [Fin.forall_fin_succ]; norm_num
  · refine ⟨_, turned_normal (a := 1) (b := 1) (c := -2) _ rfl ?_⟩
    simp [Fin.forall_fin_succ]; norm_num
  · exact ⟨_, turned_sign⟩
  · refine ⟨_, turned_normal (a := -1) (b := 14) (c := 5) _ rfl ?_⟩
    simp [Fin.forall_fin_succ]; norm_num
  · refine ⟨_, turned_normal (a := 5) (b := -1) (c := 14) _ rfl ?_⟩
    simp [Fin.forall_fin_succ]; norm_num
  · refine ⟨_, turned_normal (a := 1) (b := 1) (c := 1) _ rfl ?_⟩
    simp [Fin.forall_fin_succ]; norm_num

theorem turned_coordinates (i : Fin 3) : ![turned 3, turned 4, turned 5] i - turned 6 =
    ∑ j, turnedCoordinates i j • (![turned 0, turned 1, turned 2] j - turned 6) := by
  rw [Fin.sum_univ_three]
  ext n
  fin_cases i <;> fin_cases n <;> simp [turned, turnedCoordinates]

theorem turned_lt_one (i l : Fin 3) (h : i ≠ l) : turnedCoordinates i l < 1 := by
  fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [turnedCoordinates]; norm_num)

theorem turned_wrong : ⟪(!₂[14, 5, -1] : ℝ³), ![turned 0, turned 1, turned 2] 2 - turned 6⟫ ≤ 0 := by
  simp [turned, PiLp.inner_apply, Fin.sum_univ_three]

/-- The conditions of `locallyForPiercingSumOneAndWrongSign` can be satisfied. -/
example : IsLocallyRupert (univ.image turned) := by
  refine locallyForPiercingSumOneAndWrongSign _ _ turned_faces turned_coordinates turned_lt_one ?_ 0 2 (by decide) _ turned_sign turned_wrong
  simp [turnedCoordinates, Fin.sum_univ_three]; norm_num

/-- The conditions of `locally_of_caps` can be satisfied. -/
example : IsLocallyRupert (univ.image turned) := by
  refine locally_of_caps (c := fun _ => 1 / 3) (R := fun _ => 15 / 16) (D := fun _ => 1) (F := !₂[1 / 3, 1 / 3, 1 / 3]) turned_faces turned_coordinates turned_lt_one
    ?_ ?_ ?_ ?_ ?_ ?_ (i := 0) (j := 2) (by decide) turned_sign turned_wrong
  · intro i; fin_cases i <;> simp [turnedCoordinates, Fin.sum_univ_three] <;> norm_num
  · intro i; fin_cases i <;> simp [turnedCoordinates] <;> norm_num
  · rw [Fin.sum_univ_three]; norm_num
  · rw [Fin.sum_univ_three]
    ext n
    fin_cases n <;> simp [turned]
  · intro i j k a b d
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl a | exact absurd rfl b | exact absurd rfl d | simp [turned, PiLp.inner_apply, Fin.sum_univ_three]
  · intro i j k a b d
    have e : ‖(!₂[1 / 3, 1 / 3, 1 / 3] : ℝ³)‖ ^ 2 = 1 / 3 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp; norm_num
    rw [e]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl a | (simp [turnedCoordinates]; norm_num)

end MinimalityExtra.CappedNumbers
