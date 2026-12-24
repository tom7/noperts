module

public import MinimalityExtra.M7NearCerts

/-!
# The views of the Septopert near which small rotations never fit

The coordinate permutations and `u ↦ -u` bring every view into the chamber `u₁ ≥ u₂ ≥ 0`, `u₂ ≥ u₃`. Near the arc from `(2, 2, -1)` in the
direction `(1, -2, -2)` and near the mirror normal `(1, 0, -1)` there are fits that are arbitrarily close to passages, and no radius works. We cut
out a cone of views around each of them (`half` and `wedge` for the arc, `mirror`). `chamber`: at every other view of the chamber no motion with
`0 < |x| ≤ 1 / 200` satisfies the rows. The proof is a division of the chamber into triangles. Each of them lies in one of the cones or has
certificates.
-/

@[expose] public section

namespace MinimalityExtra.M7Near
open NearCover

/-- The cone of the `u` with `x · u > 0` and `g · u ≥ 0` for the `g` in `gs`. -/
def Cone (x : V3) (gs : List V3) (u : ℝ × ℝ × ℝ) : Prop := 0 < rdot x u ∧ ∀ g ∈ gs, 0 ≤ rdot g u

/-- `|u · e₁|, |u · e₂| ≤ u · x / 8` and `u · e₁ ≤ u · e₂`, for `x = (2, 2, -1)`, `e₁ = (-1, 2, 2)` and `e₂ = (2, -1, 2)`. -/
def halfG : List V3 := [(10, -14, -17), (-6, 18, 15), (-14, 10, -17), (18, -6, 15), (3, -3, 0)]
/-- `|u · e₂| ≤ -(u · e₁) / 8` and `-(u · e₁) ≤ 13 / 32 u · x`. -/
def wedgeG : List V3 := [(-15, 6, -18), (17, -10, 14), (-6, 90, 51)]
/-- `|2 u₂|, |u₁ + u₃| ≤ (u₁ - u₃) / 16` -/
def mirrorG : List V3 := [(1, -32, -1), (1, 32, -1), (-15, 0, -17), (17, 0, 15)]

/-- All views in the half-spaces `hs` have no fit or lie in one of the three cones. -/
def Vw (hs : List V3) : Prop := ∀ u : ℝ × ℝ × ℝ, u ≠ 0 → (∀ g ∈ hs, 0 ≤ rdot g u) →
  NoFit dat u ∨ Cone (2, 2, -1) halfG u ∨ Cone (2, 2, -1) wedgeG u ∨ Cone (1, 0, -1) mirrorG u

theorem of_good {hs : List V3} (h : Good dat hs) : Vw hs := fun u hu hg => .inl (h u hu hg)

theorem split (z : V3) {hs : List V3} (h₁ : Vw (z :: hs)) (h₂ : Vw (neg z :: hs)) : Vw hs := by
  intro u hu h
  rcases le_total 0 (rdot z u) with hz | hz
  · exact h₁ u hu (List.forall_mem_cons.mpr ⟨hz, h⟩)
  · refine h₂ u hu (List.forall_mem_cons.mpr ⟨?_, h⟩)
    have : rdot (neg z) u = -rdot z u := by simp only [rdot, neg]; push_cast; ring
    rw [this]; linarith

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

theorem cap_half (i j k : ℕ) (a b c : V3) {hs : List V3} (h : capOk hs (2, 2, -1) halfG i j k a b c = true) : Vw hs :=
  fun _ hu hg => .inr (.inl (cone_of_capOk h hu hg))
theorem cap_wedge (i j k : ℕ) (a b c : V3) {hs : List V3} (h : capOk hs (2, 2, -1) wedgeG i j k a b c = true) : Vw hs :=
  fun _ hu hg => .inr (.inr (.inl (cone_of_capOk h hu hg)))
theorem cap_mirror (i j k : ℕ) (a b c : V3) {hs : List V3} (h : capOk hs (1, 0, -1) mirrorG i j k a b c = true) : Vw hs :=
  fun _ hu hg => .inr (.inr (.inr (cone_of_capOk h hu hg)))

/-- **The views of the chamber.** -/
theorem chamber : Vw [(1, -1, 0), (0, 1, 0), (0, 1, -1)] :=
  (split (-1, 11, 11)
  (split (-1, 2, -1)
  (split (-2, 1, -2)
  (split (11, 5, 23)
  (split (4, -20, -23)
  (split (-8, 10, 1)
  (split (9, -5, 7)
  (split (-23, -5, -44)
  (of_good c0)
  (cap_half 3 0 2 (29, 25, -18) (7, 6, -4) (51, 47, -32) (by decide)))
  (of_good c1))
  (split (1, -5, -5)
  (split (-5, 7, 1)
  (split (13, -8, 10)
  (split (-7, -3, -15)
  (of_good c2)
  (split (17, -11, 13)
  (cap_wedge 4 0 3 (51, 41, -32) (5, 4, -3) (60, 49, -37) (by decide))
  (of_good c3)))
  (of_good c4))
  (split (-1, -19, -25)
  (split (-5, 9, 3)
  (split (37, -17, 37)
  (cap_wedge 2 0 1 (48, 37, -31) (21, 16, -13) (47, 37, -30) (by decide))
  (of_good c5))
  (cap_wedge 7 0 6 (48, 37, -31) (11, 8, -7) (21, 16, -13) (by decide)))
  (split (7, 3, 15)
  (cap_wedge 2 0 7 (21, 16, -13) (5, 4, -3) (51, 41, -32) (by decide))
  (split (-23, 13, -20)
  (of_good c6)
  (cap_wedge 1 0 2 (47, 37, -30) (21, 16, -13) (51, 41, -32) (by decide))))))
  (split (1, 1, 3)
  (split (5, -13, -10)
  (split (-17, 19, -2)
  (split (26, -10, 29)
  (cap_wedge 0 1 2 (12, 10, -7) (53, 45, -32) (59, 49, -36) (by decide))
  (of_good c7))
  (cap_wedge 0 2 7 (5, 4, -3) (12, 10, -7) (59, 49, -36) (by decide)))
  (cap_half 3 0 6 (12, 10, -7) (7, 6, -4) (29, 25, -18) (by decide)))
  (split (-25, 11, -25)
  (of_good c8)
  (split (31, -41, -5)
  (split (-49, 23, -49)
  (of_good c9)
  (cap_wedge 3 0 4 (60, 49, -37) (5, 4, -3) (59, 49, -36) (by decide)))
  (of_good c10))))))
  (cap_half 0 2 5 (2, 2, -1) (23, 23, -16) (7, 6, -4) (by decide)))
  (split (-29, 13, -23)
  (of_good c11)
  (split (31, -35, 1)
  (split (-53, 25, -47)
  (of_good c12)
  (split (28, -29, 7)
  (split (-50, 19, -53)
  (of_good c13)
  (split (53, -52, 20)
  (cap_wedge 6 0 9 (88, 67, -59) (11, 8, -7) (48, 37, -31) (by decide))
  (of_good c14)))
  (of_good c15)))
  (of_good c16))))
  (split (1, -2, -2)
  (split (-2, -5, -14)
  (split (7, -14, -5)
  (of_good c17)
  (split (19, -20, 7)
  (of_good c18)
  (split (-22, 35, 14)
  (cap_half 0 3 5 (2, 2, -1) (7, 6, -4) (35, 28, -15) (by decide))
  (of_good c19))))
  (of_good c20))
  (of_good c21)))
  (split (1, -2, -2)
  (of_good c22)
  (of_good c23)))
  (split (11, -1, 11)
  (split (-1, 2, -1)
  (split (-2, 1, -2)
  (split (-107, 85, -71)
  (split (-113, 151, -5)
  (split (-32, -38, -77)
  (of_good c24)
  (split (241, 1, 313)
  (split (467, -301, 323)
  (split (-437, -29, -653)
  (of_good c25)
  (split (889, -575, 673)
  (split (-829, -85, -1333)
  (of_good c26)
  (cap_wedge 0 6 11 (11, 8, -7) (88, 67, -59) (431, 313, -288) (by decide)))
  (of_good c27)))
  (of_good c28))
  (of_good c29)))
  (split (-5, -23, -23)
  (of_good c30)
  (split (595, -149, 631)
  (split (-11, -35, -47)
  (of_good c31)
  (split (1213, -395, 1321)
  (split (-103, -271, -427)
  (of_good c32)
  (split (2449, -887, 2701)
  (cap_wedge 0 7 6 (11, 8, -7) (431, 313, -288) (178, 123, -121) (by decide))
  (of_good c33)))
  (of_good c34)))
  (of_good c35))))
  (split (-7, -37, -25)
  (split (-31, 29, -25)
  (of_good c36)
  (split (-17, -77, -35)
  (split (-179, 175, -161)
  (of_good c37)
  (split (-41, -155, -59)
  (split (-39, 39, -37)
  (of_good c38)
  (split (-89, -311, -107)
  (cap_mirror 0 10 8 (1, 0, -1) (81, 4, -79) (196, 11, -195) (by decide))
  (of_good c39)))
  (of_good c40)))
  (of_good c41)))
  (split (50, -61, 23)
  (split (17, 5, 23)
  (split (-1, -76, -46)
  (of_good c42)
  (split (89, 32, 134)
  (split (1, -14, -8)
  (of_good c43)
  (cap_wedge 4 0 7 (4, 2, -3) (11, 6, -8) (90, 47, -71) (by decide)))
  (of_good c44)))
  (of_good c45))
  (split (-2, 13, 7)
  (split (82, -5, 109)
  (cap_wedge 4 0 5 (11, 6, -8) (11, 8, -7) (90, 59, -65) (by decide))
  (split (70, 73, 151)
  (cap_wedge 5 0 1 (11, 6, -8) (90, 59, -65) (182, 113, -139) (by decide))
  (split (530, -1003, -73)
  (split (-90, 79, -59)
  (of_good c46)
  (cap_wedge 0 4 2 (11, 6, -8) (369, 215, -275) (30, 17, -23) (by decide)))
  (of_good c47))))
  (split (-101, 46, -92)
  (of_good c48)
  (split (-89, -32, -134)
  (of_good c49)
  (split (21, -10, 20)
  (cap_wedge 0 4 3 (11, 6, -8) (30, 17, -23) (90, 47, -71) (by decide))
  (of_good c50))))))))
  (split (-17, -2, -29)
  (split (1, 4, 3)
  (of_good c51)
  (split (-19, -4, -25)
  (split (3, 8, 5)
  (of_good c52)
  (split (-41, -8, -47)
  (split (7, 16, 9)
  (of_good c53)
  (split (-85, -16, -91)
  (split (15, 32, 17)
  (of_good c54)
  (cap_mirror 0 8 9 (1, 0, -1) (33, 1, -31) (81, 4, -79) (by decide)))
  (of_good c55)))
  (of_good c56)))
  (of_good c57)))
  (of_good c58)))
  (split (0, 3, 4)
  (split (-7, 89, 65)
  (split (7, -17, 31)
  (of_good c59)
  (split (-7, 57, 41)
  (split (7, -9, 23)
  (of_good c60)
  (split (-7, 43, 27)
  (split (7, 5, 37)
  (of_good c61)
  (split (-7, 36, 20)
  (split (7, 12, 44)
  (split (21, -60, 4)
  (of_good c62)
  (split (35, -36, 92)
  (of_good c63)
  (split (-1239, 3508, -204)
  (split (2051, -2116, 5308)
  (of_good c64)
  (split (-2499, 7044, -380)
  (split (4123, -4260, 10588)
  (of_good c65)
  (split (-5019, 14116, -732)
  (of_good c66)
  (of_good c67)))
  (of_good c68)))
  (of_good c69))))
  (split (-14, 65, 33)
  (split (14, 31, 95)
  (of_good c70)
  (of_good c71))
  (of_good c72)))
  (of_good c73)))
  (of_good c74)))
  (of_good c75)))
  (of_good c76))
  (split (-4, 5, -8)
  (split (1, 1, 2)
  (split (4, -23, -1)
  (of_good c77)
  (split (4, 7, 14)
  (split (8, -31, -2)
  (of_good c78)
  (split (4, 37, 44)
  (split (44, -133, 4)
  (of_good c79)
  (split (-4, 83, 76)
  (split (76, -17, 236)
  (split (4, -35, -28)
  (of_good c80)
  (split (28, -5, 92)
  (split (8, -67, -56)
  (of_good c81)
  (split (56, -13, 184)
  (of_good c82)
  (of_good c83)))
  (of_good c84)))
  (of_good c85))
  (of_good c86)))
  (of_good c87)))
  (of_good c88)))
  (split (-3, 3, -4)
  (split (3, 1, 4)
  (of_good c89)
  (split (3, 9, 4)
  (of_good c90)
  (split (-7, -1, -8)
  (split (7, 17, 8)
  (of_good c91)
  (split (-15, -1, -16)
  (cap_mirror 0 9 13 (1, 0, -1) (16, 0, -15) (33, 1, -31) (by decide))
  (of_good c92)))
  (of_good c93))))
  (of_good c94)))
  (split (-4, -1, -16)
  (split (4, 11, 16)
  (split (4, -29, -4)
  (of_good c95)
  (split (2, 8, 13)
  (split (4, -19, -4)
  (of_good c96)
  (split (4, 21, 36)
  (split (12, -67, -32)
  (of_good c97)
  (split (52, -117, 48)
  (of_good c98)
  (split (-4, 25, 16)
  (split (20, -45, 16)
  (of_good c99)
  (split (-1, 6, 4)
  (split (5, -11, 4)
  (of_good c100)
  (of_good c101))
  (of_good c102)))
  (of_good c103))))
  (of_good c104)))
  (of_good c105)))
  (of_good c106))
  (split (4, -11, 16)
  (of_good c107)
  (split (-4, 23, 0)
  (split (12, -21, 32)
  (of_good c108)
  (split (-4, 15, 0)
  (split (4, -7, 8)
  (of_good c109)
  (split (-4, 13, 0)
  (split (2, -3, 4)
  (of_good c110)
  (split (-1, 3, 0)
  (split (8, -11, 16)
  (of_good c111)
  (split (-8, 23, 0)
  (split (16, -21, 32)
  (of_good c112)
  (of_good c113))
  (of_good c114)))
  (of_good c115)))
  (of_good c116)))
  (of_good c117)))
  (of_good c118)))))))
  (split (1, 1, 1)
  (split (-1, -25, -13)
  (split (-7, 9, -3)
  (of_good c119)
  (split (-1, -13, -4)
  (split (-10, 14, -7)
  (of_good c120)
  (split (-3, -35, -7)
  (split (-79, 113, -67)
  (of_good c121)
  (split (-19, -211, -31)
  (split (-157, 227, -145)
  (of_good c122)
  (cap_mirror 0 8 9 (1, 0, -1) (196, 11, -195) (31, 1, -32) (by decide)))
  (of_good c123)))
  (of_good c124)))
  (of_good c125)))
  (of_good c126))
  (split (-2, 0, -1)
  (of_good c127)
  (split (2, -2, 1)
  (split (-4, 0, -3)
  (of_good c128)
  (split (4, -4, 3)
  (split (-8, 0, -7)
  (of_good c129)
  (split (8, -8, 7)
  (split (-16, 0, -15)
  (of_good c130)
  (split (16, -16, 15)
  (cap_mirror 8 0 12 (15, 0, -16) (1, 0, -1) (31, 1, -32) (by decide))
  (of_good c131)))
  (of_good c132)))
  (of_good c133)))
  (of_good c134))))))

end MinimalityExtra.M7Near
