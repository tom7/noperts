module
public import MathlibSubset
public import Minimality.Type24OffOB1
public import Minimality.Type24OffOB1All26
/-!
# Type 24 off-`OB1`: the reduced dispatcher after the A117 / A118 cuts (job RES26)
The branch-tagged dispatcher `Q45ResSTF` (`Type24OffOB1Res`) has twelve pieces.  Under `Q45ResWAll26 F`:
* `ResBs1` is empty (`resBs1_false` off the tie, the tie by `sp_bs1_tie_empty`), `ResCt1` likewise (mirror);
* `ResWallZ` is empty: its single-wall disjuncts by `resWallZ_false_of_cut`, the double wall by `NoWall45`.
`Q45ResSTG26` is `Q45ResSTF` without these three pieces; `Q45ResWG26` the branch-tagged residue,
`resW_dispatch_all26` the reduced dispatcher on the hole.
-/
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

theorem all26_q45_to_all12 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll26 F) : Q45ResWAll12 F :=
  all17_q45_to_all12 (all18_q45_to_all17 (all19_q45_to_all18 (all20_q45_to_all19 (all21_q45_to_all20
    (all22_q45_to_all21 (all23_q45_to_all22 (all24_q45_to_all23 (all25_q45_to_all24
      (all26_q45_to_all25 h)))))))))

/-- The dispatcher without `ResWallZ`, `ResBs1`, `ResCt1`. -/
def Q45ResSTG26 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResB1T x s ∨ ResJ0aF F s ∨ ResB2V F s ∨ ResJ0bF F s ∨ ResK0K F s t ∨
    ResC1T x t ∨ ResJ0cF F t ∨ ResC2V F t ∨ ResJ0dF F t

/-- [PROVED] **Reduced dispatcher, local form.** -/
theorem q45_resG26_local {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hR : Q45ResWAll26 F) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : Q45ResSTF F s t) : Q45ResSTG26 F s t := by
  have hR12 := all26_q45_to_all12 hR
  have hSp := spineEmptyCut F s t hs ht hd h4 h5 b1 b2 hR12
  have hC25 := (all26_q45_to_all25 hR)
  have hBs := hC25.2.1
  have hBs' := hC25.2.2
  have hW := hR.2.1
  have hW' := hR.2.2
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso
    refine resWallZ_false_of_cut hW hW' hO h4 h5 ?_ hs ht hst hd b1 b2 b3 b4 h
    intro hh; exact hR12.1 hh.1 hh.2
  · exact Or.inl h
  · exfalso
    refine resBs1_false hBs h (fun hT => hSp.2.2.1 ⟨h.2.1, hT⟩) ht hd b1
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exfalso
    exact resCt1_false hBs' h (fun hT => hSp.2.2.2 ⟨h.2.1, hT⟩) hs hd b2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

/-- The branch-tagged reduced residue. -/
def Q45ResWG26 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG26 F s t

/-- [PROVED] **Reduced dispatcher on the hole**: under `Q45ResWAll26 F`, a point off `OB1` of `Hole24` is Rupert or
lies in `Q45ResWG26` (no `ResWallZ`, `ResBs1`, `ResCt1`). -/
theorem resW_dispatch_all26 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll26 F) : IsRupert (univ.image x) ∨ Q45ResWG26 F := by
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.1 hO
  have b4 := resid24_b1245 h.2.1 hO
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  have hF := holeFull_of_hole24 h
  rcases q45_resF F h4 h5 with hL | hA | hRu | ⟨s, t, hs, ht, hst, hd, hr⟩
  · exact (hF.1.2.2.2.1 hL).elim
  · exact (hF.1.2.2.1 hA).elim
  · exact Or.inl hRu
  · exact Or.inr ⟨s, t, hs, ht, hst, hd, q45_resG26_local hO h4 h5 b1 b2 b3 b4 hR hs ht hst hd hr⟩

end Minimality.T24.OSpec
