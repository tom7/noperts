module

public import Minimality.Type24OffOB1Res28
public import Minimality.Type24OffOB1K0Close3

/-!
# Type 24 off-`OB1`: the dispatcher over `Q45ResWAll28` with the smaller K0 piece (job RES29 (12-02))

Re-bases `resW_dispatch_all28` on the K0 closer `resK0K_close_v3` (Type24OffOB1K0Close3): the piece `ResK0K F s t`
of `Q45ResWG28` is replaced by `K0OpenRAr F s t` (the same `s`, `t`, `x 3 - x 0 = s (x 4 - x 0) + t (x 5 - x 0)`,
`0 < s`, `0 < t`, `1 < s + t` of the branch tag).

* `Q45ResWG29`, `resW_dispatch_all29` (needs `Hole24`: the closers use `Resid24`, mirrored through `pi24`).
* `all28_or_rupert_of_hole`: on a `Hole24` point off `OB1`, `IsRupert` or `Q45ResWAll28 F` (composition of the
  `_of_` steps of the chain `O -> P -> Q -> QT -> R2 -> R2U -> All11 -> ... -> All28`).
* `OpenSpecialAll29` (the open statement; `Hole24` instead of `HoleFull`, since the K0 closers need `Resid24`)
  and `open24Rupert_of_split_All29`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- The reduced dispatcher with the smaller K0 piece `K0OpenRAr`. -/
def Q45ResSTG29 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResB1T x s ∨ ResJ0aF F s ∨ ResJ0bF F s ∨ K0OpenRAr F s t ∨
    ResC1T x t ∨ ResJ0cF F t ∨ ResJ0dF F t

/-- The branch-tagged reduced residue (7 pieces, K0 piece shrunk). -/
def Q45ResWG29 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG29 F s t

/-- [PROVED] **Dispatcher over `Q45ResWAll28`, K0 piece shrunk**. -/
theorem resW_dispatch_all29 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG29 F := by
  have hF := holeFull_of_hole24 h
  rcases resW_dispatch_all28 h hO hR with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact Or.inl hr
  · refine Or.inr ⟨s, t, hs, ht, hst, hd, ?_⟩
    rcases hp with p | p | p | p | p | p | p
    · exact Or.inl p
    · exact Or.inr (Or.inl p)
    · exact Or.inr (Or.inr (Or.inl p))
    · rcases resK0K_close_v3 h hO hR hs ht hst hd p with hL | hK
      · exact (hF.1.2.2.2.1 hL).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inl hK)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr p)))))

/-- [PROVED] On a `Hole24` point off `OB1`: Rupert, or the residue `Q45ResWAll28 F` (the iff chain of
`openSpecialAll28_iff_R2U` run pointwise from `q45_resO`). -/
theorem all28_or_rupert_of_hole {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) :
    IsRupert (univ.image x) ∨ Q45ResWAll28 F := by
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  have hF := holeFull_of_hole24 h
  rcases q45_resO F h4 h5 with hL | hA | hR | hrO
  · exact (hF.1.2.2.2.1 hL).elim
  · exact (hF.1.2.2.1 hA).elim
  · exact Or.inl hR
  obtain ⟨s, t, hs, ht, hst, hd, hr⟩ := hrO
  rcases q45_resP_local F hs ht hst hd hr with hL | hr
  · exact (hF.1.2.2.2.1 hL).elim
  have hP : Q45ResWP F := ⟨s, t, hs, ht, hst, hd, hr⟩
  have hQ := q45ResWQ_of_P b1 b2 b3 b4 hP
  have hQT : Q45ResWQT F := by
    refine ⟨hQ, fun hw4 hw5 => ?_⟩
    by_contra hτ
    obtain ⟨⟨s', t', hs', ht', -, hd', -⟩, hQ'⟩ := hQ
    obtain ⟨hS, hH⟩ := hQ' hw4 hw5
    exact hF.1.2.2.2.1 (lexAny_of_dwSpec F hw4 hw5 b1 b2 b3 b4 hs' ht' hd' hS hH hτ)
  have hR2U : Q45ResWR2U F :=
    ⟨q45ResWR2_of_QT hQT, (q45ResWQU_of_QT hO b1 b2 b3 b4 hQT hF).2⟩
  have a11 := q45ResWAll11_of_R2U hO h4 h5 b1 b2 b3 b4 hR2U hF
  have a12 := all12_q45_of_all11 a11 hF
  have a13 := all13_q45_of_all12 a12 hF
  have a14 := all14_q45_of_all13 a13 hF
  have a15 := all15_q45_of_all14 a14 hF
  by_cases hq : R25bbQ0Cut F
  swap
  · left
    unfold R25bbQ0Cut at hq
    push Not at hq
    obtain ⟨a, b, c, d, e, f, g⟩ := hq
    exact r25bb_q0_box F a b c d e f g
  have a16 := all16_q45_of_all15 a15 hF hq
  have a17 := all17_q45_of_all16 a16 hF
  have a18 := all18_q45_of_all17 a17
  have a19 := all19_q45_of_all18 a18 hF
  have a20 := all20_q45_of_all19 a19 hF
  have a21 := all21_q45_of_all20 a20
  have a22 := all22_q45_of_all21 a21 hF
  have a23 := all23_q45_of_all22 a22 hF
  have a24 := all24_q45_of_all23 a23 hF
  have a25 := all25_q45_of_all24 a24 hF
  have a26 := all26_q45_of_all25 a25 hF
  have a27 := all27_q45_of_all26 a26 hF
  exact Or.inr (all28_q45_of_all27 a27 hF)

/-- [OPEN] **The off-`OB1` Prop after the K0 closer (OFFOB1 RES29)**: a `Hole24` point off `OB1` with
`Q45ResWAll28 F` in the smaller residue `Q45ResWG29 F` (K0 piece `K0OpenRAr`) is Rupert.  `Hole24` replaces
`HoleFull` (plus frame signs) of `OpenSpecialAll28` because the K0 closers use `Resid24` and its mirror. -/
def OpenSpecialAll29 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG29 F → IsRupert (univ.image x)

/-- [PROVED] Generic (`OpenOB1`) + `OpenSpecialAll29` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_All29 (h1 : OpenOB1) (h2 : OpenSpecialAll29) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all29 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g

end Minimality.T24.OSpec
