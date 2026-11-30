module

public import Minimality.Type24OffOB1All17
public import Minimality.Type24OffOB1Spine2
public import Minimality.Type24OffOB1SpineA1

/-!
# Type 24 off-`OB1`: the spine cut (corner ties `B2T` / `C2T`, wall ties `Bs1` / `Ct1`)

nopert229 notes/SPINEA5-SPEC.md, SPINE-COVER sections 1 and 2.  Wires the compiled but unused lemmas
`sp2_b2t_empty`, `sp2_c2t_empty`, `sp2_bs1_wall`, `sp2_ct1_wall`, `wall_s1_empty` into the statement chain.

* `wall_t1_empty`: the mirror of `wall_s1_empty` (transport along `pi24`).
* `sp_bs1_tie_empty`, `sp_ct1_tie_empty`: the `s = 1` (`t = 1`) tie of `Bs1` (`Ct1`) is empty.  The sign `0 < oblX6 x 5`
  (`0 < oblX2 x 4` for the mirror) is DERIVED from the facet signs (`Type24.X6_pos`, `X2_pos` of `M4.type24OfFac F`).
* `SpineEmptyCut F`: on a decomposition `x 3 - x 0 = s e4 + t e5` with the `OpenSpecial` premises and `Q45ResWAll12 F`,
  the pieces `ResB2T`, `ResC2T`, `(s = 1, TieBs1)`, `(t = 1, TieCt1)` do not occur.  It is a theorem for every `F`
  (no hole needed), so `Q45ResWAll18 ↔ Q45ResWAll17` is under the `OpenSpecial` premises.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- Mirror of `wall_s1_empty`: `a4 = 1`, `t = 1`, `s > 0`, `a5 ≥ 1`, `0 < b4`, and the letter `b2` contradict. -/
theorem wall_t1_empty {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h4 : oblX0 x 4 = 1) (ht : t = 1) (hs : 0 < s) (h5 : 1 ≤ oblX0 x 5) (hb4 : 0 < oblX2 x 4)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) : False := by
  have hdec' : (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 0 =
      t • ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) + s • ((x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0) := by
    simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hdec, add_comm]
  refine wall_s1_empty hdec' ?_ ht hs ?_ ?_ ?_
  · rw [Sym.oblX0_comp_pi24, Sym.pi24_5]; exact h4
  · rw [Sym.oblX0_comp_pi24, Sym.pi24_4]; exact h5
  · rw [Sym.oblX6_comp_pi24, Sym.pi24_5]; exact hb4
  · simp only [Sym.oblX0_comp_pi24, Sym.oblX6_comp_pi24, Sym.pi24_3, Sym.pi24_4]
    linarith

/-- **The `s = 1` tie of `Bs1` is empty** (`sp2_bs1_wall` then `wall_s1_empty`); `0 < c5` is derived. -/
theorem sp_bs1_tie_empty {F : S0xFac 9 s0x_S24 x} (hR : Q45ResWAll12 F) {s t : ℝ} (ht : 0 < t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : s = 1) (hT : Q45TieLocusBs1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) : False := by
  have hc5 : 0 < oblX6 x 5 := (M4.type24OfFac F).X6_pos (by decide)
  obtain ⟨e5, -⟩ := sp2_bs1_wall hR hd hs hT h5
  exact wall_s1_empty hd e5 hs ht h4 hc5 b1

/-- **The `t = 1` tie of `Ct1` is empty.** -/
theorem sp_ct1_tie_empty {F : S0xFac 9 s0x_S24 x} (hR : Q45ResWAll12 F) {s t : ℝ} (hs : 0 < s)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : t = 1) (hT : Q45TieLocusCt1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) : False := by
  have hb4 : 0 < oblX2 x 4 := (M4.type24OfFac F).X2_pos (by decide)
  obtain ⟨e4, -⟩ := sp2_ct1_wall hR hd ht hT h4
  exact wall_t1_empty hd e4 ht hs h5 hb4 b2

/-- **The spine cut**: on a decomposition with the `OpenSpecial` letters `b1`, `b2` and `a4, a5 ≥ 1`, under
`Q45ResWAll12 F`, the corner ties `B2T`, `C2T` and the wall ties `(s = 1, TieBs1)`, `(t = 1, TieCt1)` do not occur. -/
def SpineEmptyCut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ s t : ℝ, 0 < s → 0 < t → x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) →
    1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
    oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
    0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
    Q45ResWAll12 F →
    ¬ ResB2T x s ∧ ¬ ResC2T x t ∧ ¬ (s = 1 ∧ Q45TieLocusBs1 x) ∧ ¬ (t = 1 ∧ Q45TieLocusCt1 x)

/-- [PROVED] `SpineEmptyCut` holds for every `F` (in particular on the hole). -/
theorem spineEmptyCut (F : S0xFac 9 s0x_S24 x) : SpineEmptyCut F := by
  intro s t hs ht hd h4 h5 b1 b2 hR
  refine ⟨fun h => sp2_b2t_empty hR h ht hd b1, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact sp2_c2t_empty hR h hs hd b2
  · exact sp_bs1_tie_empty hR ht hd h.1 h.2 h4 h5 b1
  · exact sp_ct1_tie_empty hR hs hd h.1 h.2 h4 h5 b2

/-- The residue with the spine cut. -/
def Q45ResWAll18 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWAll17 F ∧ SpineEmptyCut F

theorem all18_q45_of_all17 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll17 F) : Q45ResWAll18 F :=
  ⟨h, spineEmptyCut F⟩

theorem all18_q45_to_all17 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll18 F) : Q45ResWAll17 F := h.1

/-- Projection of the residue down to `Q45ResWAll12`. -/
theorem all17_q45_to_all12 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll17 F) : Q45ResWAll12 F :=
  all13_q45_to_all12 (all14_q45_to_all13 (all15_q45_to_all14 (all16_q45_to_all15 (all17_q45_to_all16 h))))

def OpenSpecialAll18 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll18 F → HoleFull x F → IsRupert (univ.image x)

theorem openSpecialAll18_iff_All17 : OpenSpecialAll18 ↔ OpenSpecialAll17 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all18_q45_of_all17 hr) hF
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all18_q45_to_all17 hr) hF

theorem openSpecialAll18_iff_R2U : OpenSpecialAll18 ↔ OpenSpecialR2U :=
  openSpecialAll18_iff_All17.trans openSpecialAll17_iff_R2U

theorem openSpecialQU_of_All18 (h : OpenSpecialAll18) : OpenSpecialQU :=
  openSpecialQU_of_All17 (openSpecialAll18_iff_All17.1 h)

theorem open24Rupert_of_split_All18 (h1 : OpenOB1) (h2 : OpenSpecialAll18) : Open24Rupert :=
  open24Rupert_of_split_All17 h1 (openSpecialAll18_iff_All17.1 h2)

end Minimality.T24.OSpec
