module

public import MinimalityExtra.ThreefoldNear
public import MinimalityExtra.Hinge

/-!
# A passage in every direction is a passage

`Robust.Pass` says that in each direction some outer point is farther out than each inner point. For a finite solid this gives `IsRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Robust

/-- A point that is not in the interior of a convex set of the plane lies on or beyond a line that bounds the set. -/
theorem exists_line_of_notMem_interior {S : Set ℝ²} (hS : Convex ℝ S) (hne : S.Nonempty) {x : ℝ²} (hx : x ∉ interior S) :
    ∃ m : ℝ², m ≠ 0 ∧ ∀ y ∈ S, ⟪m, y⟫ ≤ ⟪m, x⟫ := by
  by_cases hi : (interior S).Nonempty
  · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hS.interior isOpen_interior hx
    refine ⟨(InnerProductSpace.toDual ℝ ℝ²).symm f, ?_, fun y hy => ?_⟩
    · intro h
      obtain ⟨y, hy⟩ := hi
      have h1 := hf y hy
      have h2 : f = 0 := by simpa using h
      simp [h2] at h1
    · rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
      have h1 : y ∈ closure (interior S) := by
        rw [hS.closure_interior_eq_closure_of_nonempty_interior hi]; exact subset_closure hy
      exact closure_minimal (fun z hz => (hf z hz).le) (isClosed_le f.continuous continuous_const) h1
  · obtain ⟨y₁, h₁⟩ := hne
    obtain ⟨n, hn, h⟩ := Minimality.Hinge.exists_normal_of_interior_empty hS ⟨y₁, h₁⟩ hi
    obtain ⟨y₀, h₀⟩ : S.Nonempty := ⟨y₁, h₁⟩
    have e : ∀ y ∈ S, ⟪n, y⟫ = ⟪n, y₀⟫ := fun y hy => by
      have := h y hy y₀ h₀
      rwa [inner_sub_right, sub_eq_zero] at this
    rcases le_total ⟪n, y₀⟫ ⟪n, x⟫ with h1 | h1
    · exact ⟨n, hn, fun y hy => (e y hy).le.trans h1⟩
    · exact ⟨-n, neg_ne_zero.2 hn, fun y hy => by rw [inner_neg_left, inner_neg_left, e y hy]; exact neg_le_neg h1⟩

theorem Pass.isRupert {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ℝ³] {w : ι → ℝ³} {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ} {o : ℝ²}
    (hRi : Ri ∈ SO3) (hRo : Ro ∈ SO3) (h : Pass w Ri o Ro) : IsRupert (Finset.univ.image w) := by
  refine ⟨Ri, hRi, o, Ro, hRo, ?_⟩
  have hc : Convex ℝ {y | ∃ p ∈ convexHull ℝ (Finset.univ.image w : Set ℝ³), sh Ro p = y} :=
    (convex_convexHull ℝ _).is_linear_image (f := sh Ro) ⟨ArcCap.sh_add_right Ro, ArcCap.sh_smul_right Ro⟩
  have hmem : ∀ j, w j ∈ convexHull ℝ (Finset.univ.image w : Set ℝ³) := fun j => subset_convexHull ℝ _ (by simp)
  have key : ∀ i, o + sh Ri (w i) ∈ interior {y | ∃ p ∈ convexHull ℝ (Finset.univ.image w : Set ℝ³), sh Ro p = y} := by
    intro i
    by_contra hi
    obtain ⟨m, hm, H⟩ := exists_line_of_notMem_interior hc ⟨_, w i, hmem i, rfl⟩ hi
    obtain ⟨j, hj⟩ := h m hm i
    exact absurd (H _ ⟨w j, hmem j, rfl⟩) (not_le.2 hj)
  have hsub : convexHull ℝ (Finset.univ.image w : Set ℝ³) ⊆
      {p | o + sh Ri p ∈ interior {y | ∃ p ∈ convexHull ℝ (Finset.univ.image w : Set ℝ³), sh Ro p = y}} := by
    refine convexHull_min ?_ ?_
    · intro p hp
      obtain ⟨i, -, rfl⟩ := by simpa using hp
      exact key i
    · intro p hp q hq a b ha hb hab
      have e : o + sh Ri (a • p + b • q) = a • (o + sh Ri p) + b • (o + sh Ri q) := by
        rw [ArcCap.sh_add_right, ArcCap.sh_smul_right, ArcCap.sh_smul_right]
        nth_rewrite 1 [← one_smul ℝ o, ← hab]
        module
      change _ ∈ interior _
      rw [e]
      exact hc.interior hp hq ha hb hab
  intro _ _ _ x hx
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ convexHull ℝ (Finset.univ.image w : Set ℝ³), o + sh Ri p = x := hx
  exact hsub hp

end Robust
