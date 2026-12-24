module

public import MinimalityExtra.ClassicNearCerts
public import MinimalityExtra.NearViewCones

/-!
# The views of Septopert Classic near which small rotations never fit

The coordinate permutations and `u ↦ -u` bring every view into the chamber `u₁ ≥ u₂ ≥ 0`, `u₂ ≥ u₃`. We cut out a cone of views around the mirror normal
`(1, 0, -1)`. `chamber`: at every other view of the chamber no motion with `0 < |x| ≤ 1 / 700` satisfies the rows. The proof is a division of the chamber
into triangles. Each of them lies in the cone or has certificates. The Septopert needs a second cone, around an arc of views; Septopert Classic does not.
-/

@[expose] public section

namespace MinimalityExtra.ClassicNear
open NearCover

/-- All views in the half-spaces `hs` have no fit or lie in the cone around the mirror normal. -/
def Vw (hs : List V3) : Prop := ∀ u : ℝ × ℝ × ℝ, u ≠ 0 → (∀ g ∈ hs, 0 ≤ rdot g u) → NoFit dat u ∨ Cone (1, 0, -1) mirrorG u

theorem of_good {hs : List V3} (h : Good dat hs) : Vw hs := fun u hu hg => .inl (h u hu hg)

theorem split (z : V3) {hs : List V3} (h₁ : Vw (z :: hs)) (h₂ : Vw (neg z :: hs)) : Vw hs := by
  intro u hu h
  rcases le_total 0 (rdot z u) with hz | hz
  · exact h₁ u hu (List.forall_mem_cons.mpr ⟨hz, h⟩)
  · refine h₂ u hu (List.forall_mem_cons.mpr ⟨?_, h⟩)
    have : rdot (neg z) u = -rdot z u := by simp only [rdot, neg]; push_cast; ring
    rw [this]; linarith

theorem cap_mirror (i j k : ℕ) (a b c : V3) {hs : List V3} (h : capOk hs (1, 0, -1) mirrorG i j k a b c = true) : Vw hs :=
  fun _ hu hg => .inr (cone_of_capOk h hu hg)

/-- **The views of the chamber.** -/
theorem chamber : Vw [(1, -1, 0), (0, 1, 0), (0, 1, -1)] :=
  (split (-841858, 415427, -841858)
  (split (-48227, 494213, 494213)
  (of_good c0)
  (split (1, 1, 1)
  (split (494213, -48227, 494213)
  (split (-55132502598595231, 42702250028149689, -37263537615180951)
  (of_good c1)
  (split (-1091023267972287, -7357980463734055, -4664816264655143)
  (split (-96189708957415653, 86948010739296947, -78320743974001373)
  (of_good c2)
  (split (-19717551871990267, -75637382593093267, -37586516855404547)
  (split (-180972439171165253, 174670759848028147, -163103474187750973)
  (of_good c3)
  (split (-6038595217184408, -19037089210662338, -8272215840111193)
  (split (-43973239035019798, 43716151793533127, -41739618412093013)
  (of_good c4)
  (split (-2638048885797848, -7627588594115745, -3084773010383205)
  (cap_mirror 0 8 11 (1, 0, -1) (233831727885, 11416436338, -228198122338) (8771460, 494213, -8723233) (by decide))
  (of_good c5)))
  (of_good c6)))
  (of_good c7)))
  (of_good c8)))
  (split (-21909, -564349, -293129)
  (split (-118076, 153144, -50271)
  (of_good c9)
  (split (-84157, -1169037, -355377)
  (split (-904269, 1265491, -633049)
  (of_good c10)
  (split (-194421, -2364181, -465641)
  (split (-1782431, 2557089, -1511211)
  (of_good c11)
  (split (-163165, -1898973, -271653)
  (split (-7091583, 10266497, -6549143)
  (of_good c12)
  (cap_mirror 0 9 8 (1, 0, -1) (8771460, 494213, -8723233) (31, 1, -32) (by decide)))
  (of_good c13)))
  (of_good c14)))
  (of_good c15)))
  (of_good c16)))
  (split (-2, 0, -1)
  (of_good c17)
  (split (2, -2, 1)
  (split (-4, 0, -3)
  (of_good c18)
  (split (4, -4, 3)
  (split (-8, 0, -7)
  (of_good c19)
  (split (8, -8, 7)
  (split (-16, 0, -15)
  (of_good c20)
  (split (16, -16, 15)
  (cap_mirror 8 0 12 (15, 0, -16) (1, 0, -1) (31, 1, -32) (by decide))
  (of_good c21)))
  (of_good c22)))
  (of_good c23)))
  (of_good c24)))))
  (split (-376317, 708563, -376317)
  (split (-48227, 494213, 494213)
  (split (415427, -841858, -841858)
  (of_good c25)
  (of_good c26))
  (split (-66408630156893159, -8642864476655079, -114162572895548319)
  (split (4054874048098873, 19101707571225689, 13605662595829905)
  (of_good c27)
  (split (-31012824833235737, -5798917052139273, -40563613380966769)
  (split (13361377917213881, 39034625726361257, 22912166464944913)
  (of_good c28)
  (split (-66651841439146617, -12737676134475273, -76202629986877649)
  (split (19834215936116604, 49051674388539504, 25803458778448499)
  (of_good c29)
  (split (-86253832408348776, -16275954478281486, -92223075250680671)
  (split (42726870133529034, 98232376777388624, 48696112975860929)
  (of_good c30)
  (cap_mirror 0 10 9 (1, 0, -1) (11973173, 376317, -11264610) (233831727885, 11416436338, -228198122338) (by decide)))
  (of_good c31)))
  (of_good c32)))
  (of_good c33)))
  (of_good c34)))
  (split (-48227, 494213, 494213)
  (split (415427, -841858, -841858)
  (of_good c35)
  (split (708563, -376317, -376317)
  (split (-18308283317, -403075663777, 477278711613)
  (of_good c36)
  (split (-6740100418492871, -6965137935957941, 34282608673832809)
  (of_good c37)
  (split (946297279966884130077, -1843360849972629944083, -351732338571636982083)
  (split (-2061165132811596991283, 6333775886072204728357, -2900604633941309218643)
  (split (-20963035527326122399, -101308560621618503779, 514316807379282426021)
  (of_good c38)
  (of_good c39))
  (of_good c40))
  (of_good c41))))
  (of_good c42)))
  (split (0, 279863, 376317)
  (of_good c43)
  (split (-125439, 142900, -250878)
  (split (376317, 344903, 752634)
  (of_good c44)
  (split (-1128951, 1072223, -1505268)
  (split (1128951, 403607, 1505268)
  (of_good c45)
  (split (125439, 369003, 167252)
  (of_good c46)
  (split (-2634219, -486775, -3010536)
  (split (2634219, 6304669, 3010536)
  (of_good c47)
  (split (-627195, -70685, -669008)
  (cap_mirror 0 10 13 (1, 0, -1) (16, 0, -15) (11973173, 376317, -11264610) (by decide))
  (of_good c48)))
  (of_good c49))))
  (of_good c50)))
  (of_good c51))))))

end MinimalityExtra.ClassicNear
