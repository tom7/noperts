module

public import MinimalityExtra.NearCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cones of views that are left out of a near cover

A near cover divides a chamber of views into triangles. Some triangles have no certificate, but lie in a cone of views that is treated in another way.
`cone_of_capOk` is the test for such a triangle, and `mirrorG` is the cone around the mirror normal `(1, 0, -1)`.
`NoFitOr` is the statement for a set of views, with the steps that divide the set.
-/

@[expose] public section

namespace MinimalityExtra.NearCover

/-- The cone of the `u` with `x · u > 0` and `g · u ≥ 0` for the `g` in `gs`. -/
def Cone (x : V3) (gs : List V3) (u : ℝ × ℝ × ℝ) : Prop := 0 < rdot x u ∧ ∀ g ∈ gs, 0 ≤ rdot g u

/-- `|2 u₂|, |u₁ + u₃| ≤ (u₁ - u₃) / 16` -/
def mirrorG : List V3 := [(1, -32, -1), (1, 32, -1), (-15, 0, -17), (17, 0, 15)]

/-- The half-spaces `i`, `j`, `k` of the list bound the triangle `a b c`, and its corners lie in the cone. -/
def capOk (hs : List V3) (x : V3) (gs : List V3) (i j k : ℕ) (a b c : V3) : Bool :=
  decide (0 < dot (hs.getD i (0, 0, 0)) a) && decide (dot (hs.getD i (0, 0, 0)) b = 0) && decide (dot (hs.getD i (0, 0, 0)) c = 0) &&
  decide (dot (hs.getD j (0, 0, 0)) a = 0) && decide (0 < dot (hs.getD j (0, 0, 0)) b) && decide (dot (hs.getD j (0, 0, 0)) c = 0) &&
  decide (dot (hs.getD k (0, 0, 0)) a = 0) && decide (dot (hs.getD k (0, 0, 0)) b = 0) && decide (0 < dot (hs.getD k (0, 0, 0)) c) &&
  decide (0 < dot x a) && decide (0 < dot x b) && decide (0 < dot x c) &&
  gs.all fun g => decide (0 ≤ dot g a) && decide (0 ≤ dot g b) && decide (0 ≤ dot g c)

theorem cone_of_capOk {hs gs : List V3} {x a b c : V3} {i j k : ℕ} (h : capOk hs x gs i j k a b c = true) {u : ℝ × ℝ × ℝ} (hu : u ≠ 0)
    (hg : ∀ g ∈ hs, 0 ≤ rdot g u) : Cone x gs u := by
  simp only [capOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁₁, h₁₂⟩, h₁₃⟩, h₂₁⟩, h₂₂⟩, h₂₃⟩, h₃₁⟩, h₃₂⟩, h₃₃⟩, xa⟩, xb⟩, xc⟩, hG⟩ := h
  have e := eq_pt h₁₁ h₁₂ h₁₃ h₂₁ h₂₂ h₂₃ h₃₁ h₃₂ h₃₃ u
  have p₁ : (0 : ℝ) < (dot (hs.getD i (0, 0, 0)) a : ℤ) := by exact_mod_cast h₁₁
  have p₂ : (0 : ℝ) < (dot (hs.getD j (0, 0, 0)) b : ℤ) := by exact_mod_cast h₂₂
  have p₃ : (0 : ℝ) < (dot (hs.getD k (0, 0, 0)) c : ℤ) := by exact_mod_cast h₃₃
  have q₁ := div_nonneg (rdot_getD hg i) p₁.le
  have q₂ := div_nonneg (rdot_getD hg j) p₂.le
  have q₃ := div_nonneg (rdot_getD hg k) p₃.le
  generalize rdot (hs.getD i (0, 0, 0)) u / (dot (hs.getD i (0, 0, 0)) a : ℤ) = p at e q₁
  generalize rdot (hs.getD j (0, 0, 0)) u / (dot (hs.getD j (0, 0, 0)) b : ℤ) = q at e q₂
  generalize rdot (hs.getD k (0, 0, 0)) u / (dot (hs.getD k (0, 0, 0)) c : ℤ) = r at e q₃
  subst e
  have xa : (0 : ℝ) < (dot x a : ℤ) := by exact_mod_cast xa
  have xb : (0 : ℝ) < (dot x b : ℤ) := by exact_mod_cast xb
  have xc : (0 : ℝ) < (dot x c : ℤ) := by exact_mod_cast xc
  refine ⟨?_, fun g hg => ?_⟩
  · rw [rdot_pt]
    rcases q₁.eq_or_lt with rfl | q₁
    · rcases q₂.eq_or_lt with rfl | q₂
      · rcases q₃.eq_or_lt with rfl | q₃
        · exact absurd (by simp [NearCover.pt]) hu
        · positivity
      · positivity
    · positivity
  · obtain ⟨⟨ga, gb⟩, gc⟩ := hG g hg
    have ga : (0 : ℝ) ≤ (dot g a : ℤ) := by exact_mod_cast ga
    have gb : (0 : ℝ) ≤ (dot g b : ℤ) := by exact_mod_cast gb
    have gc : (0 : ℝ) ≤ (dot g c : ℤ) := by exact_mod_cast gc
    rw [rdot_pt]
    positivity

/-! ### Dividing a set of views -/

/-- Every view in the half-spaces `hs` has no fit or satisfies `P`. -/
def NoFitOr (D : Dat) (P : ℝ × ℝ × ℝ → Prop) (hs : List V3) : Prop :=
  ∀ u : ℝ × ℝ × ℝ, u ≠ 0 → (∀ g ∈ hs, 0 ≤ rdot g u) → NoFit D u ∨ P u

namespace NoFitOr

variable {D : Dat} {P : ℝ × ℝ × ℝ → Prop} {hs : List V3}

theorem of_good (h : Good D hs) : NoFitOr D P hs := fun u hu hg => .inl (h u hu hg)

/-- A plane through the origin divides the views into two parts. -/
theorem split (z : V3) (h₁ : NoFitOr D P (z :: hs)) (h₂ : NoFitOr D P (neg z :: hs)) : NoFitOr D P hs := by
  intro u hu h
  rcases le_total 0 (rdot z u) with hz | hz
  · exact h₁ u hu (List.forall_mem_cons.mpr ⟨hz, h⟩)
  · refine h₂ u hu (List.forall_mem_cons.mpr ⟨?_, h⟩)
    have : rdot (neg z) u = -rdot z u := by simp only [rdot, neg]; push_cast; ring
    rw [this]; linarith

/-- A triangle in a cone, if `P` is the cone. -/
theorem of_cone {x : V3} {gs : List V3} (i j k : ℕ) (a b c : V3) (h : capOk hs x gs i j k a b c = true) : NoFitOr D (Cone x gs) hs :=
  fun _ hu hg => .inr (cone_of_capOk h hu hg)

end NoFitOr

end MinimalityExtra.NearCover
