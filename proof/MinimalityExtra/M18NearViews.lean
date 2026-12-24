module

public import MinimalityExtra.M18NearCerts

/-!
# The views of the SeptopertM18 near which small rotations never fit

The coordinate permutations and `u ↦ -u` bring every view into the chamber `u₁ ≥ u₂ ≥ 0`, `u₂ ≥ u₃`. Near the arc from `(2, 2, -1)` in the
direction `(1, -2, -2)` and near the mirror normal `(1, 0, -1)` there are fits that are arbitrarily close to passages, and no radius works. We cut
out a cone of views around each of them (`half` and `wedge` for the arc, `mirror`). `chamber`: at every other view of the chamber no motion with
`0 < |x| ≤ 1 / 200` satisfies the rows. The proof is a division of the chamber into triangles. Each of them lies in one of the cones or has
certificates.
-/

@[expose] public section

namespace MinimalityExtra.M18Near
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
  (split (-8, 15, -8)
  (split (-2, 1, -2)
  (split (-2, 21, 21)
  (split (22, 9, 45)
  (split (7, -38, -45)
  (split (-65, 67, -13)
  (split (109, -49, 103)
  (split (-95, -27, -193)
  (of_good c0)
  (cap_half 0 2 3 (121, 104, -69) (211, 194, -131) (229, 195, -140) (by decide)))
  (of_good c1))
  (split (21, -85, -77)
  (split (-137, 143, -39)
  (split (225, -107, 219)
  (cap_wedge 0 1 2 (247, 196, -149) (463, 378, -291) (234, 183, -151) (by decide))
  (of_good c2))
  (cap_wedge 0 4 6 (63, 46, -40) (247, 196, -149) (234, 183, -151) (by decide)))
  (split (95, 27, 193)
  (split (35, -161, -167)
  (split (-267, 277, -65)
  (split (457, -223, 451)
  (cap_wedge 0 1 2 (489, 404, -287) (947, 794, -567) (28, 23, -17) (by decide))
  (of_good c3))
  (cap_wedge 0 2 8 (247, 196, -149) (489, 404, -287) (28, 23, -17) (by decide)))
  (cap_half 3 0 7 (489, 404, -287) (121, 104, -69) (229, 195, -140) (by decide)))
  (split (-225, 107, -219)
  (of_good c4)
  (split (267, -277, 65)
  (cap_wedge 0 3 2 (247, 196, -149) (28, 23, -17) (463, 378, -291) (by decide))
  (of_good c5))))))
  (cap_half 5 0 3 (121, 104, -69) (2, 2, -1) (45, 45, -31) (by decide)))
  (split (-46, 15, -45)
  (of_good c6)
  (split (50, -57, 3)
  (split (-94, 39, -93)
  (of_good c7)
  (split (34, -41, 3)
  (split (-190, 87, -189)
  (of_good c8)
  (cap_wedge 0 6 5 (63, 46, -40) (234, 183, -151) (483, 364, -318) (by decide)))
  (of_good c9)))
  (of_good c10))))
  (split (1, 1, 1)
  (split (21, -2, 21)
  (split (-1184, 932, -793)
  (split (-1252, 1646, -79)
  (split (-457, -664, -1239)
  (of_good c11)
  (split (2166, -318, 2557)
  (split (-1894, -2538, -5413)
  (of_good c12)
  (split (4398, -754, 5571)
  (split (-3854, -4958, -11283)
  (of_good c13)
  (split (8862, -1626, 11599)
  (cap_wedge 0 6 10 (63, 46, -40) (483, 364, -318) (970, 707, -642) (by decide))
  (of_good c14)))
  (of_good c15)))
  (of_good c16)))
  (split (202, -1546, -971)
  (of_good c17)
  (split (2166, -318, 2557)
  (split (338, -2974, -2399)
  (of_good c18)
  (split (4398, -754, 5571)
  (cap_wedge 0 5 4 (63, 46, -40) (466, 339, -322) (235, 159, -164) (by decide))
  (of_good c19)))
  (of_good c20))))
  (split (-118, -808, -509)
  (split (-2044, 1889, -1653)
  (of_good c21)
  (split (-455, -1651, -846)
  (split (-3823, 3790, -3432)
  (of_good c22)
  (split (-1112, -3320, -1503)
  (split (-7444, 7598, -7053)
  (of_good c23)
  (split (-2405, -6660, -2796)
  (cap_mirror 0 8 11 (1, 0, -1) (948, 46, -925) (372, 21, -370) (by decide))
  (of_good c24)))
  (of_good c25)))
  (of_good c26)))
  (split (2250, -2672, 1077)
  (split (6294, 1188, 8249)
  (split (-1338, -15736, -11113)
  (of_good c27)
  (split (24154, 4328, 33929)
  (split (-1654, -31048, -23159)
  (of_good c28)
  (cap_wedge 4 0 10 (1003, 506, -750) (251, 138, -182) (983, 519, -766) (by decide)))
  (of_good c29)))
  (of_good c30))
  (split (602, 1246, 1775)
  (cap_wedge 3 0 7 (251, 138, -182) (63, 46, -40) (109, 67, -84) (by decide))
  (split (-3898, 6590, -379)
  (split (-2970, 618, -3361)
  (of_good c31)
  (cap_wedge 0 1 2 (251, 138, -182) (109, 67, -84) (452, 247, -354) (by decide)))
  (split (-1011, -965, -1793)
  (of_good c32)
  (split (2887, -7555, -1414)
  (of_good c33)
  (split (5476, 1750, 8213)
  (cap_wedge 0 5 3 (251, 138, -182) (452, 247, -354) (983, 519, -766) (by decide))
  (of_good c34)))))))))
  (split (-2, -48, -25)
  (split (-40, 52, -17)
  (of_good c35)
  (split (-7, -99, -30)
  (split (-77, 107, -54)
  (of_good c36)
  (split (-16, -200, -39)
  (split (-152, 216, -129)
  (of_good c37)
  (split (-34, -402, -57)
  (split (-302, 434, -279)
  (of_good c38)
  (cap_mirror 0 9 8 (1, 0, -1) (372, 21, -370) (31, 1, -32) (by decide)))
  (of_good c39)))
  (of_good c40)))
  (of_good c41)))
  (of_good c42)))
  (split (-2, 0, -1)
  (of_good c43)
  (split (2, -2, 1)
  (split (-4, 0, -3)
  (of_good c44)
  (split (4, -4, 3)
  (split (-8, 0, -7)
  (of_good c45)
  (split (8, -8, 7)
  (split (-16, 0, -15)
  (of_good c46)
  (split (16, -16, 15)
  (cap_mirror 8 0 13 (15, 0, -16) (1, 0, -1) (31, 1, -32) (by decide))
  (of_good c47)))
  (of_good c48)))
  (of_good c49)))
  (of_good c50)))))
  (split (-2, 21, 21)
  (split (1, -2, -2)
  (split (4, 9, 26)
  (of_good c51)
  (split (158, -299, -95)
  (of_good c52)
  (split (826, -853, 320)
  (of_good c53)
  (split (-355, 557, 217)
  (cap_half 6 0 3 (67, 54, -29) (2, 2, -1) (121, 104, -69) (by decide))
  (of_good c54)))))
  (of_good c55))
  (split (-346, -47, -599)
  (split (98, 512, 351)
  (of_good c56)
  (split (-1622, -311, -2128)
  (split (335, 1048, 588)
  (of_good c57)
  (split (-316, -63, -362)
  (split (798, 2109, 1051)
  (of_good c58)
  (split (-3604, -706, -3857)
  (split (3456, 8447, 3962)
  (of_good c59)
  (cap_mirror 0 9 10 (1, 0, -1) (251, 8, -236) (948, 46, -925) (by decide)))
  (of_good c60)))
  (of_good c61)))
  (of_good c62)))
  (of_good c63))))
  (split (-2, 21, 21)
  (split (1, -2, -2)
  (of_good c64)
  (split (15, -8, -8)
  (split (-1, -20, 24)
  (of_good c65)
  (split (-29, -30, 146)
  (of_good c66)
  (split (163, -315, -62)
  (split (-239, 720, -314)
  (split (-61, -120, 914)
  (of_good c67)
  (of_good c68))
  (split (2131, -5230, -1094)
  (of_good c69)
  (of_good c70)))
  (of_good c71))))
  (of_good c72)))
  (split (0, 3, 4)
  (of_good c73)
  (split (-8, 9, -16)
  (split (8, 7, 16)
  (of_good c74)
  (split (-24, 23, -32)
  (split (3, 1, 4)
  (of_good c75)
  (split (24, 69, 32)
  (of_good c76)
  (split (-56, -9, -64)
  (split (56, 131, 64)
  (of_good c77)
  (split (-120, -11, -128)
  (cap_mirror 0 10 12 (1, 0, -1) (16, 0, -15) (251, 8, -236) (by decide))
  (of_good c78)))
  (of_good c79))))
  (of_good c80)))
  (of_good c81)))))

end MinimalityExtra.M18Near
