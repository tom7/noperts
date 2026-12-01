module

public import Minimality.Type24OffOB1All24
public import Minimality.Type24OffOB1SpineBS1S2

/-!
# Type 24 off-`OB1`: the A117 closer of the spine loci `BS1_S2` / `CT1_S2` as a residue cut (job BS1S2-LEAN, Carbon A117 (2026-12-01))

nopert229 notes/RISK-OFFOB1-1201.md (A117 CHECK; grade LEAN).  `bs1_306` (Type24OffOB1SpineBS1S2): on `s = 1`,
`kOm < 0`, `h6hi`, `B1` and `z2 < z6` (`z_v = <x v, x5 - x0>`), the view `4:306:++- = (x3 - x4, x0 - x4, x4 - x6)`
with the rim `0 4 3 6 2` is a lex cell (`LexAny`), so on the hole this is empty:

* `Bs1S2Cut x`: no `t` with the above hypotheses (`bs1S2Cut_of_hole`); the mirror (`t = 1`, `kOm > 0`, `h2hi`,
  `B2`) is `Bs1S2Cut (x ∘ pi24)` (via `lexAny_sym`);
* `resBs1_false`: `ResBs1 F s` (any of its loci: `S2`, `S3`, `S4`, `f3 x2 = f3 x6`) off the tie `Q45TieLocusBs1`
  is empty; `resCt1_false` the mirror.  The tie itself is `sp_bs1_tie_empty` / `sp_ct1_tie_empty` (`SpineEmptyCut`),
  so `ResBs1`, `ResCt1` are empty on the residue (`resBs1_empty`, `resCt1_empty`);
* `Q45ResWAll25 F := Q45ResWAll24 F ∧ Bs1S2Cut x ∧ Bs1S2Cut (x ∘ pi24)`; `OpenSpecialAll25 ↔ OpenSpecialAll24`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **A117 cut**: on `s = 1`, `kOm < 0`, `B1`, `h6hi` and `z2 < z6`, the decomposition `x3 = x4 + t e5` cannot occur. -/
def Bs1S2Cut (x : Fin 7 → ℝ³) : Prop :=
  ∀ t : ℝ, 0 < t → x 3 - x 0 = (1:ℝ) • (x 4 - x 0) + t • (x 5 - x 0) → kOm x < 0 →
    oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
    max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫ →
    ⟪x 2, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫ → False

theorem bs1S2Cut_of_lexAny {F : S0xFac 9 s0x_S24 x} (hA : ¬ Gen.LexAny F) : Bs1S2Cut x :=
  fun _ ht hd hk b1 h6 hlt => hA (bs1_306 F ht hd hk b1 h6 hlt)

/-- [PROVED] **On the hole, `Bs1S2Cut` holds on both sides.** -/
theorem bs1S2Cut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : HoleFull x F) :
    Bs1S2Cut x ∧ Bs1S2Cut (x ∘ pi24) :=
  ⟨bs1S2Cut_of_lexAny hF.1.2.2.2.1, bs1S2Cut_of_lexAny (F := sym24 F) fun h => hF.1.2.2.2.1 (lexAny_sym F h)⟩

/-- `ResBs1` (every locus) off the tie is empty under the cut. -/
theorem resBs1_false (hC : Bs1S2Cut x) {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hR : ResBs1 F s)
    (hT : ¬ Q45TieLocusBs1 x) (ht : 0 < t) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) : False := by
  obtain ⟨hk, hs, h6, -⟩ := hR
  subst hs
  refine hC t ht hd hk b1 h6 (lt_of_le_of_ne (le_trans (le_max_right _ _) h6) ?_)
  intro h
  exact hT h

/-- Mirror: `ResCt1` (every locus) off the tie is empty under the cut for `x ∘ pi24`. -/
theorem resCt1_false (hC : Bs1S2Cut (x ∘ pi24)) {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hR : ResCt1 F t)
    (hT : ¬ Q45TieLocusCt1 x) (hs : 0 < s) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) : False := by
  obtain ⟨hk, ht, h6, -⟩ := hR
  subst ht
  have hd' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      (1:ℝ) • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hd, add_comm]
  refine hC s hs hd' (by rw [sp2_kOm_pi24]; linarith) ?_ ?_ ?_
  · simp only [Sym.oblX0_comp_pi24, Sym.oblX6_comp_pi24, Sym.pi24_3, Sym.pi24_4]
    linarith
  · simpa only [Function.comp_apply, Sym.pi24_0, Sym.pi24_2, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6, max_comm]
      using h6
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_2, Sym.pi24_5, Sym.pi24_6]
    refine lt_of_le_of_ne (le_trans (le_max_left _ _) h6) ?_
    intro h
    exact hT h.symm

/-- The residue with the A117 cut on both sides. -/
def Q45ResWAll25 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWAll24 F ∧ Bs1S2Cut x ∧ Bs1S2Cut (x ∘ pi24)

theorem all25_q45_of_all24 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll24 F) (hF : HoleFull x F) :
    Q45ResWAll25 F :=
  ⟨h, (bs1S2Cut_of_hole hF).1, (bs1S2Cut_of_hole hF).2⟩

theorem all25_q45_to_all24 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll25 F) : Q45ResWAll24 F := h.1

def OpenSpecialAll25 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll25 F → HoleFull x F → IsRupert (univ.image x)

theorem openSpecialAll25_iff_All24 : OpenSpecialAll25 ↔ OpenSpecialAll24 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all25_q45_of_all24 hr hF) hF
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all25_q45_to_all24 hr) hF

theorem openSpecialAll25_iff_R2U : OpenSpecialAll25 ↔ OpenSpecialR2U :=
  openSpecialAll25_iff_All24.trans openSpecialAll24_iff_R2U

theorem openSpecialQU_of_All25 (h : OpenSpecialAll25) : OpenSpecialQU :=
  openSpecialQU_of_All24 (openSpecialAll25_iff_All24.1 h)

theorem open24Rupert_of_split_All25 (h1 : OpenOB1) (h2 : OpenSpecialAll25) : Open24Rupert :=
  open24Rupert_of_split_All24 h1 (openSpecialAll25_iff_All24.1 h2)

end Minimality.T24.OSpec
