module

public import MinimalityExtra.TwoShears
public import MinimalityExtra.RightAngledTipBounds
public import MinimalityExtra.CappedOctahedron.Statements1

/-!
# A hidden vertex can be replaced

- `hiddenVertexCanBeReplaced`: the proof of `HiddenVertexCanBeReplaced`. The points of the shadow that move strictly inward are a convex set (`convex_inward`).
- `example`: a solid with three obtuse angles at the tip `T`, and no right angle there, for which `SixTestsWithAnotherTip` says that it is locally Rupert.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.HiddenVertex

open TwoShears

/-! ## The motion -/

/-- The points over the shadow of `S` that a velocity moves strictly inward. -/
def Inward (S : Finset ℝ³) (u : ℝ³) (f : ℝ³ → ℝ³) : Set ℝ³ := {y | y ∈ Tube S u ∧ ∃ ε : ℝ, 0 < ε ∧ y + ε • f y ∈ interior (Tube S u)}

/-- If a step moves a point inward, then the shorter steps do, too. -/
theorem shorter {S : Finset ℝ³} {u y v : ℝ³} (hy : y ∈ Tube S u) {ε δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ ε) (h : y + ε • v ∈ interior (Tube S u)) : y + δ • v ∈ interior (Tube S u) := by
  have e0 : 0 < ε := h0.trans_le h1
  have := convex_tube.combo_self_interior_mem_interior hy h (sub_nonneg.2 ((div_le_one e0).2 h1)) (div_pos h0 e0) (sub_add_cancel 1 (δ / ε))
  convert this using 1
  have e : δ / ε * ε = δ := div_mul_cancel₀ _ e0.ne'
  linear_combination (norm := module) (-e) • v

/-- The velocity of a rigid motion is affine. So the points that move inward are a convex set. -/
theorem convex_inward (S : Finset ℝ³) (u ω τ : ℝ³) : Convex ℝ (Inward S u fun x => cross ω x + τ) := by
  rintro y ⟨hy, ε, e0, he⟩ z ⟨hz, δ, d0, hd⟩ a b a0 b0 hab
  have m0 := lt_min e0 d0
  refine ⟨convex_tube hy hz a0 b0 hab, min ε δ, m0, ?_⟩
  have := convex_tube.interior (shorter hy m0 (min_le_left _ _) he) (shorter hz m0 (min_le_right _ _) hd) a0 b0 hab
  convert this using 1
  have c : cross ω (a • y + b • z) = a • cross ω y + b • cross ω z := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  beta_reduce
  rw [c]
  linear_combination (norm := module) (-(min ε δ)) • hab • τ

/-- The hull of a set of points over the shadow of `S` is over the shadow of `S`. -/
theorem tube_subset {S V : Finset ℝ³} {u : ℝ³} (h : (V : Set ℝ³) ⊆ Tube S u) : Tube V u ⊆ Tube S u := by
  rintro y ⟨r, hr⟩
  obtain ⟨r', hr'⟩ := convexHull_min h convex_tube hr
  exact ⟨r + r', by rwa [add_smul, ← add_assoc]⟩

theorem subset_tube (S : Finset ℝ³) (u : ℝ³) : (S : Set ℝ³) ⊆ Tube S u := fun y hy => ⟨0, by rw [zero_smul, add_zero]; exact subset_convexHull ℝ _ hy⟩

theorem _root_.MinimalityExtra.hiddenVertexCanBeReplaced : HiddenVertexCanBeReplaced := by
  intro S V O u ω τ hu hO hM hS hV
  have h1 : ((insert O S : Finset ℝ³) : Set ℝ³) ⊆ Tube S u := by
    rw [Finset.coe_insert]; exact Set.insert_subset hO (subset_tube S u)
  have e1 : Tube (insert O S) u = Tube S u := (tube_subset h1).antisymm (tube_subset fun y hy => subset_tube _ _ (Finset.mem_coe.2 (Finset.mem_insert_of_mem hy)))
  have e2 : Tube V u = Tube S u :=
    (tube_subset (hV.trans (by rw [← Finset.coe_insert]; exact convexHull_min h1 convex_tube))).antisymm (tube_subset fun y hy => subset_tube _ _ (Finset.mem_coe.2 (hS hy)))
  have h2 : ((insert O S : Finset ℝ³) : Set ℝ³) ⊆ Inward S u fun x => cross ω x + τ := fun y hy => by
    obtain ⟨ε, e0, he⟩ := hM y hy
    change _ ∈ interior (Tube _ u) at he
    exact ⟨h1 hy, ε, e0, by rwa [e1] at he⟩
  have key : MovesInward V u fun x => cross ω x + τ := fun y hy => by
    obtain ⟨-, ε, e0, he⟩ := convexHull_min h2 (convex_inward S u ω τ) (by rw [Finset.coe_insert]; exact hV hy)
    refine ⟨ε, e0, ?_⟩
    change _ ∈ interior (Tube V u)
    rwa [e2]
  exact ⟨key, SidePlanes.isLocallyRupert_of_freeAt hu (freeAt_of_movesInward hu key)⟩

/-- The same with one new vertex, and with a free view as the condition. -/
theorem replace_one {S : Finset ℝ³} {O T u : ℝ³} (hu : u ≠ 0) (hO : ∃ r : ℝ, O + r • u ∈ convexHull ℝ (S : Set ℝ³)) (h : FreeAt (insert O S) u) (hT : T ∈ convexHull ℝ (insert O (S : Set ℝ³))) :
    FreeAt (insert T S) u ∧ IsLocallyRupert (insert T S) := by
  obtain ⟨ω, τ, h⟩ := h
  obtain ⟨h1, h2⟩ := hiddenVertexCanBeReplaced S (insert T S) O u ω τ hu hO (movesInward_of_freeAt h) (Finset.subset_insert _ _) (by
    rw [Finset.coe_insert]
    exact Set.insert_subset hT ((Set.subset_insert _ _).trans (subset_convexHull ℝ _)))
  exact ⟨freeAt_of_movesInward hu h1, h2⟩

/-! ## A solid without right angles at the tip -/

/-- Seven points with right angles at the tip `x 6`. All lengths are multiplied by 100. -/
noncomputable def ex : Fin 7 → ℝ³ := ![!₂[100, 0, 0], !₂[0, 100, 0], !₂[0, 0, 100], !₂[26, 76, 76], !₂[76, 26, 76], !₂[76, 76, 26], !₂[0, 0, 0]]

/-- The new tip. -/
noncomputable def tip : ℝ³ := !₂[20, 10, 5]

/-- The solid with the new tip. -/
noncomputable def newSolid : Finset ℝ³ := {ex 0, ex 1, ex 2, ex 3, ex 4, ex 5, tip}

/-- The three angles at the new tip are obtuse. -/
theorem obtuse : ⟪ex 0 - tip, ex 1 - tip⟫ < 0 ∧ ⟪ex 0 - tip, ex 2 - tip⟫ < 0 ∧ ⟪ex 1 - tip, ex 2 - tip⟫ < 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ex, tip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem ex_normal (a b c h : ℝ) (s : Finset (Fin 7)) (hs : ∀ j, (j ∈ s → ⟪!₂[a, b, c], ex j⟫ = h) ∧ (j ∉ s → ⟪!₂[a, b, c], ex j⟫ < h)) : ∃ m, IsOuterNormal ex s m :=
  ⟨!₂[a, b, c], fun i hi j => ⟨fun hj => ((hs j).1 hj).trans ((hs i).1 hi).symm, fun hj => ((hs j).2 hj).trans_eq ((hs i).1 hi).symm⟩⟩

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

theorem ex_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal ex t m := by
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  refine ⟨ex_normal (-1) 0 0 0 _ ?_, ex_normal 0 (-1) 0 0 _ ?_, ex_normal 0 0 (-1) 0 _ ?_, ex_normal (-52) 26 26 2600 _ ?_, ex_normal 26 (-52) 26 2600 _ ?_, ex_normal 26 26 (-52) 2600 _ ?_,
    ex_normal 17 4 4 1700 _ ?_, ex_normal 4 17 4 1700 _ ?_, ex_normal 4 4 17 1700 _ ?_⟩
  all_goals face

theorem ex_positive : ∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal ex t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, ex i - ex 6⟫ := by
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  refine ⟨fun m h => ?_, fun m h => ?_, fun m h => ?_⟩
  · have h1 := (h 0 (by decide) 4).1 (by decide)
    have h2 := (h 0 (by decide) 5).1 (by decide)
    have h3 := (h 0 (by decide) 6).2 (by decide)
    simp [ex, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have h1 := (h 1 (by decide) 3).1 (by decide)
    have h2 := (h 1 (by decide) 5).1 (by decide)
    have h3 := (h 1 (by decide) 6).2 (by decide)
    simp [ex, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have h1 := (h 2 (by decide) 3).1 (by decide)
    have h2 := (h 2 (by decide) 4).1 (by decide)
    have h3 := (h 2 (by decide) 6).2 (by decide)
    simp [ex, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The first test succeeds for `r = 4 / 5`. -/
theorem ex_all {V : Finset ℝ³} (h1 : ∀ i, i ≠ 6 → ex i ∈ V) (h2 : (V : Set ℝ³) ⊆ convexHull ℝ (Set.range ex)) : IsLocallyRupert V := by
  refine sixTestsWithAnotherTip ex (RightAngledTip.sym (13 / 50) (19 / 25)) ex_faces ?_ ex_positive ?_ 0 1 2 (by decide) (by decide) (by decide) (fun _ => 10000) (4 / 5) (4 / 5) _ _ ?_ (by norm_num) (by norm_num) (by norm_num) rfl rfl ?_ ?_ ?_ ?_ V h1 h2
  · intro i
    ext l
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases l <;> simp [ex, RightAngledTip.sym] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | simp [ex, PiLp.inner_apply, Fin.sum_univ_three]
  · intro l
    fin_cases l <;> simp [ex, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] <;> norm_num
  all_goals norm_num [RightAngledTip.sym]

theorem tip_mem : tip ∈ convexHull ℝ (Set.range ex) := by
  have h : ∀ i, ex i ∈ convexHull ℝ (Set.range ex) := fun i => subset_convexHull ℝ _ (Set.mem_range_self i)
  have := (convex_convexHull ℝ (Set.range ex)).sum_mem (t := Finset.univ) (w := ![1 / 5, 1 / 10, 1 / 20, 0, 0, 0, 13 / 20]) (z := ex) (fun i _ => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_seven]; norm_num) fun i _ => h i
  convert this using 1
  rw [Fin.sum_univ_seven]
  ext l; fin_cases l <;> simp [ex, tip] <;> norm_num

/-- **The example.** -/
theorem newSolid_isLocallyRupert : IsLocallyRupert newSolid := by
  refine ex_all (fun i hi => ?_) fun w hw => ?_
  · fin_cases i <;> first
    | exact absurd rfl hi
    | simp [newSolid]
  · have h : ∀ i, ex i ∈ convexHull ℝ (Set.range ex) := fun i => subset_convexHull ℝ _ (Set.mem_range_self i)
    simp only [newSolid, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h 0, h 1, h 2, h 3, h 4, h 5, tip_mem]

end MinimalityExtra.HiddenVertex
