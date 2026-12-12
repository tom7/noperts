module

public import Minimality.TailTauPos
public import Minimality.TailFacetTieRes

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace Minimality.TailFacetTieTau

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
open Minimality.TailFacetTieRes Minimality.Frame Minimality.TailFacetTieZ

/-- `TailFacetTieW63Open6` with the disjunct `0 ≤ ⟪N6, d⟫ ∧ f8 x5 < f8 x2` deleted. -/
def TailFacetTieW63Open7 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    Minimality.T24.Corner.CoreRestDomain x F s t → Minimality.TailSplit.Tail x →
    ⟪F.N 0, x 3 - x 6⟫ = 0 →
    ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ → ⟪x 1, x 3 - x 6⟫ ≤ ⟪x 0, x 3 - x 6⟫ →
    ⟪x 0, x 3 - x 6⟫ ≤ ⟪x 2, x 3 - x 6⟫ →
    (¬ ∃ d1 : ℝ³, ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 8, d1⟫ ∧ ⟪x 4 - x 0, d1⟫ < 0 ∧
        (0 < ⟪F.N 7, d1⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)) →
    ((⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫ ∧ 0 ≤ ⟪x 2 - x 0, l7 F⟫ ∧
        ((⟪F.N 1, l7 F⟫ = 0 ∧ ⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0 ∧
            ⟪x 2 - x 0, l7 F⟫ = 0) ∨
          (t < 1 ∧ frameY x 1 0 2 6 5 2 = 1 ∧ ⟪x 2 - x 0, l7 F⟫ = 0 ∧
            s * ⟪x 4 - x 0, l7 F⟫ ≤ (1 - t) * ⟪x 6 - x 0, l7 F⟫))) ∨
      F.f 0 (x 6) ≤ F.f 0 (x 4)) →
      IsRupert (univ.image x)

theorem W63Open6_of7 (h : TailFacetTieW63Open7) : TailFacetTieW63Open6 := by
  intro x F s t hdom hT h0 h04 h10 h02 hns hX
  rcases hX with hz | hf | ⟨h6, h8⟩
  · exact h x F s t hdom hT h0 h04 h10 h02 hns (Or.inl hz)
  · exact h x F s t hdom hT h0 h04 h10 h02 hns (Or.inr hf)
  · by_contra hR
    have hres := Minimality.ChamberRes.chamberRes24_of_dom hdom hR
    obtain ⟨_, _, _, _, hs, ht, hq, _⟩ := hdom
    have ht1 : t ≤ 1 := by
      rcases h6.lt_or_eq with h6' | h6'
      · exact ((Minimality.TailFacetTieIds.id_I2_pos_iff F hs hq).1 h6').le
      · exact ((Minimality.TailFacetTieIds.id_I2_eq_zero_iff F hs hq).1 h6'.symm).le
    have := Minimality.TailTauPos.sigma_nonpos_of_tail hres hs ht hq hT ht1
    unfold Minimality.OffBandWlog.sigma542 at this
    linarith

end Minimality.TailFacetTieTau
