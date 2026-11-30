module

public import Minimality.Type24OffOB1All14
public import Minimality.Type24OffOB1RA84
public import Minimality.Type24OffOB1B1TX2d

/-!
# Type 24 off-`OB1`: RA84 and the B1T `S3` corner wired into the residue (job ALL15)

nopert229 notes/OFFOB1-STATE-1130.md.  `Q45ResWAll15` is `Q45ResWAll14` with
* `J0RACut'`: `J0RACut` plus the K0 views of RA84 (`ra84_k0sym`, `ra84_k0_52`; `¬ LexAny` on the hole): a J0 piece point
  on `J64RA64w` has not (`c = 0`, `t < 1`, `1 < a5`), on `J64RA52` not (`c = 0`, `s < 1`, `1 < a4`);
* `B1TS3Cut`: on the B1T `S3` corner the named letters of `b1tx2dg_dispatch` fail (`¬ AnyFaceChord` on the hole).
`OpenSpecialAll15 ↔ OpenSpecialAll14`.
-/

@[expose] public section


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- `J0RACut` refined by RA84: on `J64RA64w` not (`c = 0`, `t < 1`, `1 < a5`) (its K0 view of `π24 x`), on
`J64RA52` not (`c = 0`, `s < 1`, `1 < a4`) (the K0 view of `x`). -/
def J0RACut' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ s t : ℝ, 0 < s → 0 < t → 1 < s + t → x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) →
    1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
    oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
    0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
    0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
    0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
    (ResJ0aF F s ∨ ResJ0bF F s ∨ ResJ0cF F t ∨ ResJ0dF F t) →
    (J64RA64w x ∨ J64RA52 x) ∧
    (J64RA64w x → ¬ (⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ t < 1 ∧ 1 < oblX0 x 5)) ∧
    (J64RA52 x → ¬ (⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ s < 1 ∧ 1 < oblX0 x 4))

theorem j0RACut'_of_hole {F : S0xFac 9 s0x_S24 x} (hF : HoleFull x F) : J0RACut' F := by
  intro s t hs ht hst hd a4 a5 b1 b2 b3 b4 h
  have hL : ¬ Gen.LexAny F := hF.1.2.2.2.1
  refine ⟨j0RACut_of_hole hF s t hs ht hst hd a4 a5 b1 b2 b3 b4 h, ?_, ?_⟩
  · rintro hRA ⟨hc, ht1, h5⟩
    exact hL (lexAny_of_k0View_sym F (ra84_k0sym F hRA hc ht ht1 hd h5))
  · rintro hRA ⟨hc, hs1, h4⟩
    obtain ⟨h4', h5', hra⟩ := hRA
    exact hL (lexAny_of_k0View F (ra84_k0_52 F h4' h5' hra hc hs hs1 hd h4))

/-- B1T `S3` corner: the named letters of the dispatch `b1tx2dg_dispatch` fail. -/
def B1TS3Cut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ s t : ℝ, ResB1T x s → x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) →
    F.f 3 (x 2) = F.f 3 (x 6) →
    ¬ ((F.f 3 (x 1) < F.f 3 (x 6) ∧ B1TX2DGLet F ∧ B1TX2DGDepth F) ∨
      (F.f 3 (x 6) < F.f 3 (x 1) ∧ B1TX2CLet F ∧ B1TX2CSep F))

theorem b1tS3Cut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : HoleFull x F) : B1TS3Cut F := by
  intro s t hR hd hS3 h
  exact hF.1.2.2.1 (b1tx2dg_dispatch F hd hR.2.1 hR.2.2.2.1 hR.2.2.2.2 hS3 h)

def Q45ResWAll15 (F : S0xFac 9 s0x_S24 x) : Prop :=
  (NoWall45 x ∧ NoK0S3 F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧
    (Q45ResWR31 F ∧ J64RightG10 F ∧ J64JL4 F ∧ J64JL4 (Sym.sym24 F)) ∧
    (Q45ResWR9 F ∧ K0S3TieRes F ∧ K0V61Res F ∧ K0E12GRes F)) ∧
  Off03Cut F ∧ Off03Cut (Sym.sym24 F) ∧ GLcCut F ∧ GLcCut (Sym.sym24 F) ∧ J0RACut' F ∧ B1TS3Cut F

theorem all15_q45_of_all14 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll14 F) (hF : HoleFull x F) :
    Q45ResWAll15 F := by
  obtain ⟨hA, o1, o2, g1, g2, -⟩ := h
  exact ⟨hA, o1, o2, g1, g2, j0RACut'_of_hole hF, b1tS3Cut_of_hole hF⟩

theorem all15_q45_to_all14 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll15 F) : Q45ResWAll14 F := by
  obtain ⟨hA, o1, o2, g1, g2, hj, -⟩ := h
  refine ⟨hA, o1, o2, g1, g2, ?_⟩
  intro s t hs ht hst hd a4 a5 b1 b2 b3 b4 hh
  exact (hj s t hs ht hst hd a4 a5 b1 b2 b3 b4 hh).1

def OpenSpecialAll15 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll15 F → HoleFull x F → IsRupert (univ.image x)

theorem openSpecialAll15_iff_All14 : OpenSpecialAll15 ↔ OpenSpecialAll14 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (all15_q45_of_all14 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (all15_q45_to_all14 hr) hF⟩

theorem openSpecialAll15_iff_R2U : OpenSpecialAll15 ↔ OpenSpecialR2U :=
  openSpecialAll15_iff_All14.trans openSpecialAll14_iff_R2U

theorem openSpecialQU_of_All15 (h : OpenSpecialAll15) : OpenSpecialQU :=
  openSpecialQU_of_All14 (openSpecialAll15_iff_All14.1 h)

theorem open24Rupert_of_split_All15 (h1 : OpenOB1) (h2 : OpenSpecialAll15) : Open24Rupert :=
  open24Rupert_of_split_All14 h1 (openSpecialAll15_iff_All14.1 h2)

end Minimality.T24.OSpec
