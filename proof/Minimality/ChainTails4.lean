module

public import Minimality.ChainTails3

/-!
# ChainTails4 — Narrowing `ChainTailG12_12a`, `ChainTailG12_12b`, and `ChainTailG11b_rem` (`HT236`)

Applies `G12a` (`g9_016_up`), `G4` (`G4_ob1_016_or_012_up`), `G6 / MO1` (`G6_mo1_geom`),
`G9a` (`g9a_126_up_at_V5`, `g9a_126_up_at_V4`), and `G0c` (`G0c_lc025_or_fail`, `G0c_lc046_or_fail`)
to strictly narrow `ChainTailG12_12a`, `ChainTailG12_12b`, and `ChainTailG11b_rem` into
`ChainTailG12_12a_rem`, `ChainTailG12_12b_rem`, and `ChainTailG11b_rem2`.
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Sym Minimality.T24.Kenobi Minimality.T24.Z0
open Minimality.T24.ChamberAssembly
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.FootView012b
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.MuReciprocal
open Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2 Minimality.ChainTails3

namespace Minimality.ChainTails4

private theorem yf_p41 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 4 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  have h0 : Yf x 4 0 = oblX0 x 4 := by simp [Yf, hob]
  have h1 : Yf x 4 1 = oblX2 x 4 := by simp [Yf, hob]
  have h2 : Yf x 4 2 = oblX6 x 4 := by simp [Yf, hob]
  have ho4 : 0 < (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by
    rw [h0, h1, h2]; exact hC.2.1
  rcases div_pos_iff.mp ho4 with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exfalso
    have hpos := (Minimality.T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
    linarith

private theorem yf_p52 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 5 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  have h0 : Yf x 5 0 = oblX0 x 5 := by simp [Yf, hob]
  have h1 : Yf x 5 1 = oblX2 x 5 := by simp [Yf, hob]
  have h2 : Yf x 5 2 = oblX6 x 5 := by simp [Yf, hob]
  have ho5 : 0 < (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by
    rw [h0, h1, h2]; exact hC.2.2.1
  rcases div_pos_iff.mp ho5 with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exfalso
    have hpos := (Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)
    linarith

private theorem O4_pos_of_cbar {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) (hb : 0 < Yf x 4 1) : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  have ho4 : 0 < (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by
    simp only [Yf, hob]; exact hC.2.1
  exact (div_pos_iff.mp ho4).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1

private theorem O5_pos_of_cbar {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) (hf : 0 < Yf x 5 2) : 0 < Yf x 5 0 + Yf x 5 1 - 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  have ho5 : 0 < (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by
    simp only [Yf, hob]; exact hC.2.2.1
  exact (div_pos_iff.mp ho5).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1

private theorem hx3_pi24 {x : Fin 7 → ℝ³} {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
  change x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
  rw [hx3]; abel

/-! ### 0. `G6 / MO1` (`c1_025`, `c2_025`) and `0-2-6` triangle closer -/

/-- `H_5(x6) ≤ 1` indicator `c1 = w0 + w1 - o5 * w2` in `G6_mo1_geom`. -/
@[expose] public noncomputable def c1_025 (x : Fin 7 → ℝ³) : ℝ :=
  w0G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) +
  w1G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) -
  o5_of x * w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2)

/-- `H_4(x2) ≤ 1` indicator `c2 = w0 + w2 - o4 * w1` in `G6_mo1_geom`. -/
@[expose] public noncomputable def c2_025 (x : Fin 7 → ℝ³) : ℝ :=
  w0G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) +
  w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) -
  ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) *
    w1G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2)

/-- Triangle `0-2-6` closer at `V025 x`: if `016, 126` are strictly UP and `046, 236` are strictly
DOWN at `V025 x` with `¬ LC025Tie x F`, `CoreRestDomain` yields `False`. -/
public theorem v025_026_contra {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t)
    (hf1 : 0 < ⟪F.N 1, V025 x⟫) (hf5 : 0 < ⟪F.N 5, V025 x⟫)
    (hf4 : ⟪F.N 4, V025 x⟫ < 0) (hf7 : ⟪F.N 7, V025 x⟫ < 0)
    (hntie : ¬ LC025Tie x F) : False := by
  rcases G0c_lc025_or_fail hCR.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
      hCR.2.1.1.2.1 hf1 hf5 with hL | hLex | hFail | hTie
  · exact hCR.2.2.1 hL
  · exact hCR.2.1.1.2.2.2.1 hLex
  · rcases hFail with h | h | h | h | h | h | h | h | h
    · linarith [h.2.2.2.1]
    · linarith [h.2.1]
    · linarith [h.2.2.2.1]
    · linarith [h.2.1]
    · linarith [h.2.1]
    · linarith [h.2.2.2.1]
    · linarith [h.2.1]
    · linarith [h.2.1]
    · linarith [h.2.1]
  · exact hntie hTie

/-- `pi24` mirror of `v025_026_contra` (`LC046_06` triangle `0-6-2`). -/
public theorem v025_026_contra_pi24 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hFC' : ¬ FacetCellF (sym24 F))
    (hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫)
    (hf5' : 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫)
    (hf4' : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ < 0)
    (hf7' : ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0)
    (hntie' : ¬ LC025Tie (x ∘ pi24) (sym24 F)) : False := by
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hCR.1
  rcases G0c_lc025_or_fail hO' hCR.2.2.2.2.2.1 hCR.2.2.2.2.1 (hx3_pi24 hCR.2.2.2.2.2.2.1)
      hFC' hf1' hf5' with hL | hLex | hFail | hTie
  · exact hCR.2.2.1 (lcTriAny_sym F hL)
  · exact hCR.2.1.1.2.2.2.1 (lexAny_sym F hLex)
  · rcases hFail with h | h | h | h | h | h | h | h | h
    · linarith [h.2.2.2.1]
    · linarith [h.2.1]
    · linarith [h.2.2.2.1]
    · linarith [h.2.1]
    · linarith [h.2.1]
    · linarith [h.2.2.2.1]
    · linarith [h.2.1]
    · linarith [h.2.1]
    · linarith [h.2.1]
  · exact hntie' hTie

/-- Geometric `G6 / MO1` at `V025 x`: `0 ≤ c1_025 x`, `0 ≤ c2_025 x`, and `⟪F.N 4, V012 x⟫ < 0`
yield `⟪F.N 4, V025 x⟫ ≤ 0`. -/
public theorem g6_mo1_V025 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x)
    (hc1 : 0 ≤ c1_025 x) (hc2 : 0 ≤ c2_025 x)
    (hn4V : ⟪F.N 4, V012 x⟫ < 0) : ⟪F.N 4, V025 x⟫ ≤ 0 := by
  obtain ⟨hA, hB, hM22, _⟩ := v012_pos_of_ob1 F hO
  have hb := yf_p41 F hC
  have hf := yf_p52 F hC
  have hD01 : 0 < (Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1)) := by linarith
  have hw2 : 0 < w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) := by
    dsimp only [w2G]
    have hM : 0 < Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2 := by linarith
    have hu02 : 0 ≤ -Gm x 0 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.1
    have hu12 : 0 ≤ -Gm x 1 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.2
    have hA' : 0 < Gm x 1 1 + (-Gm x 0 1) := by linarith
    have hB' : 0 < Gm x 0 0 + (-Gm x 0 1) := by linarith
    linarith [mul_nonneg hA'.le hu02, mul_nonneg hB'.le hu12]
  simpa only [V025, A025, B025, delta012, o5_of, sub_eq_add_neg] using
    G6_mo1_geom F hb hf hD01 hw2 rfl rfl rfl hc1 hc2 hn4V

/-! ### 1. Narrowing `ChainTailG12_12a` (`HT236` (1)) -/

/-- Narrowed `ChainTailG12_12a_rem`: adds the remaining `(11b)` / tie / `G9a` non-closure
conditions from `G12a`, `G6`, `G9a`, and `G0c`. -/
@[expose] public def ChainTailG12_12a_rem : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((BoxL1 x F ∧ BoxR2 x F ∧ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      (FacetCellF (sym24 F) ∨ c1_025 (x ∘ pi24) < 0 ∨ c2_025 (x ∘ pi24) < 0 ∨
       ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0 ∨ ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ = 0 ∨
       LC025Tie (x ∘ pi24) (sym24 F) ∨
       (⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0 ∧ 0 < ⟪F.N 4, V126 x⟫))) ∨
     (BoxL2 x F ∧ BoxR1 x F ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      (c1_025 x < 0 ∨ c2_025 x < 0 ∨ ⟪F.N 4, V012 x⟫ = 0 ∨ ⟪F.N 4, V025 x⟫ = 0 ∨
       LC025Tie x F ∨ (⟪F.N 5, V025 x⟫ ≤ 0 ∧ 0 < ⟪F.N 2, V126 x⟫)))) → False

public theorem chainTailG12_12a_of_rem (h12a : ChainTailG12_12a_rem) : ChainTailG12_12a := by
  intro x F s t hCR hFail126 hdisj
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  rcases hdisj with ⟨hL1, hR2, hDown⟩ | ⟨hL2, hR1, hDown⟩
  · by_cases hFC' : FacetCellF (sym24 F)
    · exact h12a x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inl hFC'⟩)
    · by_cases hc1 : c1_025 (x ∘ pi24) < 0
      · exact h12a x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inl hc1)⟩)
      · by_cases hc2 : c2_025 (x ∘ pi24) < 0
        · exact h12a x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inl hc2))⟩)
        · by_cases hn4 : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0
          · exact h12a x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inr (Or.inl hn4)))⟩)
          · have hn4lt : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ < 0 :=
              lt_of_le_of_ne hR2.1 hn4
            have hle := g6_mo1_V025 (sym24 F) hO' hC' (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
            by_cases hn4v : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ = 0
            · exact h12a x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn4v))))⟩)
            · have hn4vlt : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hle hn4v
              by_cases htie : LC025Tie (x ∘ pi24) (sym24 F)
              · exact h12a x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htie)))))⟩)
              · by_cases hf5' : 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫
                · have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
                  have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
                  have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                    g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
                      (by rw [hsym4, hpi]; exact hL1.1)
                  exact v025_026_contra_pi24 hCR hFC' hf1' hf5' hn4vlt hDown htie
                · have hf5le : ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0 := not_lt.mp hf5'
                  have hf4_126 : 0 < ⟪F.N 4, V126 x⟫ := by
                    by_contra hle4; push Not at hle4
                    exact hf5' (g9a_126_up_at_V4 F hO hC (yf_p41 F hC) hle4)
                  exact h12a x F s t hCR hFail126
                    (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf5le, hf4_126⟩)))))⟩)
  · by_cases hc1 : c1_025 x < 0
    · exact h12a x F s t hCR hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inl hc1⟩)
    · by_cases hc2 : c2_025 x < 0
      · exact h12a x F s t hCR hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inl hc2)⟩)
      · by_cases hn4 : ⟪F.N 4, V012 x⟫ = 0
        · exact h12a x F s t hCR hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inl hn4))⟩)
        · have hn4lt : ⟪F.N 4, V012 x⟫ < 0 := lt_of_le_of_ne hL2.1 hn4
          have hle := g6_mo1_V025 F hO hC (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
          by_cases hn4v : ⟪F.N 4, V025 x⟫ = 0
          · exact h12a x F s t hCR hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inr (Or.inl hn4v)))⟩)
          · have hn4vlt : ⟪F.N 4, V025 x⟫ < 0 := lt_of_le_of_ne hle hn4v
            by_cases htie : LC025Tie x F
            · exact h12a x F s t hCR hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htie))))⟩)
            · by_cases hf5 : 0 < ⟪F.N 5, V025 x⟫
              · have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52 F hC) hR1.1
                exact v025_026_contra hCR hf1 hf5 hn4vlt hDown htie
              · have hf5le : ⟪F.N 5, V025 x⟫ ≤ 0 := not_lt.mp hf5
                have hf2_126 : 0 < ⟪F.N 2, V126 x⟫ := by
                  by_contra hle2; push Not at hle2
                  exact hf5 (g9a_126_up_at_V5 F hO hC (yf_p52 F hC) hle2)
                exact h12a x F s t hCR hFail126
                  (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf5le, hf2_126⟩))))⟩)

/-! ### 2. Narrowing `ChainTailG12_12b` (`HT236` (2)) -/

/-- Narrowed `ChainTailG12_12b_rem`: splits on `236` at `V_4` (resp. `V_5`), closing the
strictly-down `G6` + `¬ LC025Tie` region via `G0c` (`0-2-6` / `0-6-2`) and leaving `0 ≤ ⟪N7, V⟫`
(the `LC126_26` branch) or the `(11b)` / tie boundary. -/
@[expose] public def ChainTailG12_12b_rem : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((BoxL1 x F ∧ BoxR2 x F ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      (0 ≤ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ ∨
       (⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
        (FacetCellF (sym24 F) ∨ c1_025 (x ∘ pi24) < 0 ∨ c2_025 (x ∘ pi24) < 0 ∨
         ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0 ∨ ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ = 0 ∨
         LC025Tie (x ∘ pi24) (sym24 F))))) ∨
     (BoxL2 x F ∧ BoxR1 x F ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
      (0 ≤ ⟪F.N 7, V025 x⟫ ∨
       (⟪F.N 7, V025 x⟫ < 0 ∧
        (c1_025 x < 0 ∨ c2_025 x < 0 ∨ ⟪F.N 4, V012 x⟫ = 0 ∨ ⟪F.N 4, V025 x⟫ = 0 ∨
         LC025Tie x F))))) → False

public theorem chainTailG12_12b_of_rem (h12b : ChainTailG12_12b_rem) : ChainTailG12_12b := by
  intro x F s t hCR hFail126 hdisj
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  rcases hdisj with ⟨hL1, hR2, hf5'⟩ | ⟨hL2, hR1, hf5⟩
  · rcases le_or_gt 0 ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ with hnonneg | hDown
    · exact h12b x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, hf5', Or.inl hnonneg⟩)
    · by_cases hFC' : FacetCellF (sym24 F)
      · exact h12b x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hDown, Or.inl hFC'⟩⟩)
      · by_cases hc1 : c1_025 (x ∘ pi24) < 0
        · exact h12b x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hDown, Or.inr (Or.inl hc1)⟩⟩)
        · by_cases hc2 : c2_025 (x ∘ pi24) < 0
          · exact h12b x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hDown, Or.inr (Or.inr (Or.inl hc2))⟩⟩)
          · by_cases hn4 : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0
            · exact h12b x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hDown, Or.inr (Or.inr (Or.inr (Or.inl hn4)))⟩⟩)
            · have hn4lt : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hR2.1 hn4
              have hle := g6_mo1_V025 (sym24 F) hO' hC' (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
              by_cases hn4v : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ = 0
              · exact h12b x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hDown, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn4v))))⟩⟩)
              · have hn4vlt : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hle hn4v
                by_cases htie : LC025Tie (x ∘ pi24) (sym24 F)
                · exact h12b x F s t hCR hFail126 (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hDown, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htie))))⟩⟩)
                · have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
                  have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
                  have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                    g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
                      (by rw [hsym4, hpi]; exact hL1.1)
                  exact v025_026_contra_pi24 hCR hFC' hf1' hf5' hn4vlt hDown htie
  · rcases le_or_gt 0 ⟪F.N 7, V025 x⟫ with hnonneg | hDown
    · exact h12b x F s t hCR hFail126 (Or.inr ⟨hL2, hR1, hf5, Or.inl hnonneg⟩)
    · by_cases hc1 : c1_025 x < 0
      · exact h12b x F s t hCR hFail126 (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hDown, Or.inl hc1⟩⟩)
      · by_cases hc2 : c2_025 x < 0
        · exact h12b x F s t hCR hFail126 (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hDown, Or.inr (Or.inl hc2)⟩⟩)
        · by_cases hn4 : ⟪F.N 4, V012 x⟫ = 0
          · exact h12b x F s t hCR hFail126 (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hDown, Or.inr (Or.inr (Or.inl hn4))⟩⟩)
          · have hn4lt : ⟪F.N 4, V012 x⟫ < 0 := lt_of_le_of_ne hL2.1 hn4
            have hle := g6_mo1_V025 F hO hC (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
            by_cases hn4v : ⟪F.N 4, V025 x⟫ = 0
            · exact h12b x F s t hCR hFail126 (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hDown, Or.inr (Or.inr (Or.inr (Or.inl hn4v)))⟩⟩)
            · have hn4vlt : ⟪F.N 4, V025 x⟫ < 0 := lt_of_le_of_ne hle hn4v
              by_cases htie : LC025Tie x F
              · exact h12b x F s t hCR hFail126 (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hDown, Or.inr (Or.inr (Or.inr (Or.inr htie)))⟩⟩)
              · have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52 F hC) hR1.1
                exact v025_026_contra hCR hf1 hf5 hn4vlt hDown htie

/-! ### 3. Narrowing `ChainTailG11b_rem` (`HT236` (3)) -/

/-- Narrowed `ChainTailG11b_rem2`: uses `G4` (`G4_ob1_016_or_012_up` + `O4 * O5 > b * f`) +
`G12a` + `G6` + `G0c`, leaving only Case `(11b)` (`c1 < 0 ∨ c2 < 0` / mirror), boundary ties,
or opposite-view (`G4` and `G5` on opposite views). -/
@[expose] public def ChainTailG11b_rem2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    BoxL2 x F → BoxR2 x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    (⟪F.N 7, V025 x⟫ < 0 ∨ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    (0 < ⟪F.N 5, V025 x⟫ ∨ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) →
    ((0 < ⟪F.N 5, V025 x⟫ ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      (c1_025 x < 0 ∨ c2_025 x < 0 ∨ ⟪F.N 4, V012 x⟫ = 0 ∨ ⟪F.N 4, V025 x⟫ = 0 ∨ LC025Tie x F)) ∨
     (0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      (FacetCellF (sym24 F) ∨ c1_025 (x ∘ pi24) < 0 ∨ c2_025 (x ∘ pi24) < 0 ∨
       ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0 ∨ ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ = 0 ∨
       LC025Tie (x ∘ pi24) (sym24 F))) ∨
     (0 < ⟪F.N 5, V025 x⟫ ∧ 0 ≤ ⟪F.N 7, V025 x⟫ ∧
      ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧ ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0) ∨
     (0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧ 0 ≤ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ ∧
      ⟪F.N 7, V025 x⟫ < 0 ∧ ⟪F.N 5, V025 x⟫ ≤ 0)) →
    False

public theorem chainTailG11b_rem_of_rem2 (h11b : ChainTailG11b_rem2) : ChainTailG11b_rem := by
  intro x F s t hCR hL2 hR2 hFail126 hDown hprod
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  have hb := yf_p41 F hC
  have hf := yf_p52 F hC
  have hO4 := O4_pos_of_cbar F hC hb
  have hO5 := O5_pos_of_cbar F hC hf
  obtain ⟨hA, hB, hM22, _⟩ := v012_pos_of_ob1 F hO
  obtain ⟨hA', hB', hM22', _⟩ := v012_pos_of_ob1 (sym24 F) hO'
  have hg00 : 0 < Gm x 0 0 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hg11 : 0 < Gm x 1 1 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hg22 : 0 < Gm x 2 2 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hu01 : 0 ≤ -Gm x 0 1 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.1
  have hu02 : 0 ≤ -Gm x 0 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.1
  have hu12 : 0 ≤ -Gm x 1 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.2
  have hM22g : 0 < Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2 := by linarith
  have hM11g : 0 < Gm x 0 0 * Gm x 2 2 - (-Gm x 0 2) ^ 2 := by
    have hs00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := rfl
    have hs11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
    have hs01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
    rw [hs00, hs11, hs01] at hM22'
    linarith
  have hM00g : 0 < Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2 := by
    have h := (v126_pos_of_ob1 F hO).2.2.1
    dsimp only [M00_126] at h
    linarith
  have hG4 := G4_ob1_016_or_012_up hg00 hg11 hg22 hM00g hM11g hM22g hu01 hu02 hu12
    hb hf hO4 hO5 hprod.le
  have hup126 : 0 < ⟪F.N 5, V025 x⟫ ∨ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ := by
    rcases hG4 with ⟨_, h5⟩ | ⟨_, h4⟩
    · left
      have hN5 : ⟪F.N 5, V025 x⟫ = (-F.f 5 (x 0)) * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) := by
        rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          F.inner_sub 5 0 1, F.zero 5 1 (by decide), sub_zero,
          F.inner_sub 5 2 1, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self,
          F.inner_sub 5 6 1, F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_self]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      have ho5 : o5_of x = (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by rw [o5_of]
      have hpos : 0 < Yf x 5 2 * (A025 x * o5_of x + delta012 x) := by
        rw [ho5]; dsimp only [A025, delta012]
        have hfnz : Yf x 5 2 ≠ 0 := hf.ne'
        have hmul : Yf x 5 2 * ((Gm x 1 1 + -Gm x 0 1) * ((Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2) +
            ((-Gm x 0 2) - (-Gm x 1 2))) =
            (Gm x 1 1 + (-Gm x 0 1)) * (Yf x 5 0 + Yf x 5 1 - 1) -
              Yf x 5 2 * ((-Gm x 1 2) - (-Gm x 0 2)) := by
          field_simp [hfnz]; ring
        linarith
      rw [hN5]
      exact mul_pos (neg_pos.mpr (F.neg 5 0 (by decide))) hpos
    · right
      have hN5' : ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ =
          (-(sym24 F).f 5 ((x ∘ pi24) 0)) *
            (Yf (x ∘ pi24) 5 2 * (A025 (x ∘ pi24) * o5_of (x ∘ pi24) + delta012 (x ∘ pi24))) := by
        rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          (sym24 F).inner_sub 5 0 1, (sym24 F).zero 5 1 (by decide), sub_zero,
          (sym24 F).inner_sub 5 2 1, (sym24 F).zero 5 2 (by decide), (sym24 F).zero 5 1 (by decide), sub_self,
          (sym24 F).inner_sub 5 6 1, (sym24 F).zero 5 6 (by decide), (sym24 F).zero 5 1 (by decide), sub_self]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      have hy := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
      have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
      have hpi_y : Yf (x ∘ pi24) 5 0 = Yf x 4 0 ∧ Yf (x ∘ pi24) 5 1 = Yf x 4 2 ∧
          Yf (x ∘ pi24) 5 2 = Yf x 4 1 := by
        have h4 := Minimality.Frame.frame_eq x 1 0 2 6 hy 4
        have h5' := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' 5
        have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
            Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 4) := by
          have h1x : (x ∘ pi24) 1 = x 1 := rfl
          have h5x : (x ∘ pi24) 5 = x 4 := rfl
          rw [h5x, h1x] at h5'
          exact add_left_cancel (h5'.symm.trans h4)
        have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
            Matrix.mulVec (frameE x 1 0 2 6) (Yf x 4) := congrArg WithLp.ofLp hemb
        let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) 5 0, Yf (x ∘ pi24) 5 2, Yf (x ∘ pi24) 5 1]
        have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
            Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
            Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
        have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hy
        have hzu : z = Yf x 4 := by
          have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
          simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
        exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩
      have hg01' : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
      have hg02' : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := rfl
      have hg11' : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
      have hg12' : Gm (x ∘ pi24) 1 2 = Gm x 2 1 := rfl
      have hs21 : Gm x 2 1 = Gm x 1 2 := by
        simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
      have ho5' : o5_of (x ∘ pi24) = (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by
        rw [o5_of, hpi_y.1, hpi_y.2.1, hpi_y.2.2]
      have hpos : 0 < Yf (x ∘ pi24) 5 2 * (A025 (x ∘ pi24) * o5_of (x ∘ pi24) + delta012 (x ∘ pi24)) := by
        rw [hpi_y.2.2, ho5']; dsimp only [A025, delta012]
        rw [hg11', hg01', hg02', hg12', hs21]
        have hbnz : Yf x 4 1 ≠ 0 := hb.ne'
        have hmul : Yf x 4 1 * ((Gm x 2 2 + -Gm x 0 2) * ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) +
            ((-Gm x 0 1) - (-Gm x 1 2))) =
            (Gm x 2 2 + (-Gm x 0 2)) * (Yf x 4 0 + Yf x 4 2 - 1) -
              Yf x 4 1 * ((-Gm x 1 2) - (-Gm x 0 1)) := by
          field_simp [hbnz]; ring
        linarith
      rw [hN5']
      exact mul_pos (neg_pos.mpr ((sym24 F).neg 5 0 (by decide))) hpos
  rcases hup126 with hf5 | hf5'
  · rcases lt_or_ge ⟪F.N 7, V025 x⟫ 0 with hd5 | hnd5
    · by_cases hc1 : c1_025 x < 0
      · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inl ⟨hf5, hd5, Or.inl hc1⟩)
      · by_cases hc2 : c2_025 x < 0
        · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inl ⟨hf5, hd5, Or.inr (Or.inl hc2)⟩)
        · by_cases hn4 : ⟪F.N 4, V012 x⟫ = 0
          · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inl ⟨hf5, hd5, Or.inr (Or.inr (Or.inl hn4))⟩)
          · have hn4lt : ⟪F.N 4, V012 x⟫ < 0 := lt_of_le_of_ne hL2.1 hn4
            have hle := g6_mo1_V025 F hO hC (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
            by_cases hn4v : ⟪F.N 4, V025 x⟫ = 0
            · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inl ⟨hf5, hd5, Or.inr (Or.inr (Or.inr (Or.inl hn4v)))⟩)
            · have hn4vlt : ⟪F.N 4, V025 x⟫ < 0 := lt_of_le_of_ne hle hn4v
              by_cases htie : LC025Tie x F
              · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inl ⟨hf5, hd5, Or.inr (Or.inr (Or.inr (Or.inr htie)))⟩)
              · have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' hf hR2.1
                exact v025_026_contra hCR hf1 hf5 hn4vlt hd5 htie
    · have hd4 : ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 := hDown.resolve_left (not_lt.mpr hnd5)
      rcases lt_or_ge 0 ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ with hf5' | hnf5'
      · by_cases hFC' : FacetCellF (sym24 F)
        · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inr (Or.inl ⟨hf5', hd4, Or.inl hFC'⟩))
        · by_cases hc1 : c1_025 (x ∘ pi24) < 0
          · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inl hc1)⟩))
          · by_cases hc2 : c2_025 (x ∘ pi24) < 0
            · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inr (Or.inl hc2))⟩))
            · by_cases hn4 : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0
              · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inr (Or.inr (Or.inl hn4)))⟩))
              · have hn4lt : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hR2.1 hn4
                have hle := g6_mo1_V025 (sym24 F) hO' hC' (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
                by_cases hn4v : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ = 0
                · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn4v))))⟩))
                · have hn4vlt : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hle hn4v
                  by_cases htie : LC025Tie (x ∘ pi24) (sym24 F)
                  · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htie))))⟩))
                  · have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
                    have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
                    have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                      g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
                        (by rw [hsym4, hpi]; exact hL2.1)
                    exact v025_026_contra_pi24 hCR hFC' hf1' hf5' hn4vlt hd4 htie
      · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inl hf5)
          (Or.inr (Or.inr (Or.inl ⟨hf5, hnd5, hd4, hnf5'⟩)))
  · rcases lt_or_ge ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ 0 with hd4 | hnd4
    · by_cases hFC' : FacetCellF (sym24 F)
      · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inr (Or.inl ⟨hf5', hd4, Or.inl hFC'⟩))
      · by_cases hc1 : c1_025 (x ∘ pi24) < 0
        · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inl hc1)⟩))
        · by_cases hc2 : c2_025 (x ∘ pi24) < 0
          · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inr (Or.inl hc2))⟩))
          · by_cases hn4 : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0
            · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inr (Or.inr (Or.inl hn4)))⟩))
            · have hn4lt : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hR2.1 hn4
              have hle := g6_mo1_V025 (sym24 F) hO' hC' (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
              by_cases hn4v : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ = 0
              · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn4v))))⟩))
              · have hn4vlt : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hle hn4v
                by_cases htie : LC025Tie (x ∘ pi24) (sym24 F)
                · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htie))))⟩))
                · have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
                  have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
                  have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                    g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
                      (by rw [hsym4, hpi]; exact hL2.1)
                  exact v025_026_contra_pi24 hCR hFC' hf1' hf5' hn4vlt hd4 htie
    · have hd5 : ⟪F.N 7, V025 x⟫ < 0 := hDown.resolve_right (not_lt.mpr hnd4)
      rcases lt_or_ge 0 ⟪F.N 5, V025 x⟫ with hf5 | hnf5
      · by_cases hc1 : c1_025 x < 0
        · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inl ⟨hf5, hd5, Or.inl hc1⟩)
        · by_cases hc2 : c2_025 x < 0
          · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inl ⟨hf5, hd5, Or.inr (Or.inl hc2)⟩)
          · by_cases hn4 : ⟪F.N 4, V012 x⟫ = 0
            · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inl ⟨hf5, hd5, Or.inr (Or.inr (Or.inl hn4))⟩)
            · have hn4lt : ⟪F.N 4, V012 x⟫ < 0 := lt_of_le_of_ne hL2.1 hn4
              have hle := g6_mo1_V025 F hO hC (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
              by_cases hn4v : ⟪F.N 4, V025 x⟫ = 0
              · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inl ⟨hf5, hd5, Or.inr (Or.inr (Or.inr (Or.inl hn4v)))⟩)
              · have hn4vlt : ⟪F.N 4, V025 x⟫ < 0 := lt_of_le_of_ne hle hn4v
                by_cases htie : LC025Tie x F
                · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inl ⟨hf5, hd5, Or.inr (Or.inr (Or.inr (Or.inr htie)))⟩)
                · have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' hf hR2.1
                  exact v025_026_contra hCR hf1 hf5 hn4vlt hd5 htie
      · exact h11b x F s t hCR hL2 hR2 hFail126 hDown hprod (Or.inr hf5')
          (Or.inr (Or.inr (Or.inr ⟨hf5', hnd4, hd5, hnf5⟩)))

/-- Assembles `CoreRest` from the HT236-narrowed tail remainders (`ChainTailG10DU_rem`,
`ChainTailG11b_rem2`, `ChainTailG12_12a_rem`, `ChainTailG12_12b_rem`, `ChainTailG13_rem`). -/
public theorem coreRest_of_tails'''
    (hG10DU : ChainTailG10DU_rem) (hG11b : ChainTailG11b_rem2)
    (hG12a : ChainTailG12_12a_rem) (hG12b : ChainTailG12_12b_rem)
    (hG13 : ChainTails3.ChainTailG13_rem) :
    CoreRest :=
  coreRest_of_tails'' hG10DU (chainTailG11b_rem_of_rem2 hG11b)
    (chainTailG12_of_split (chainTailG12_12a_of_rem hG12a) (chainTailG12_12b_of_rem hG12b))
    hG13

/-! ### 4. `A325` `G13_DUAL`, `BoxL3_F7_neg`, and `HT237` leaf reductions (`ChainTailG10DU_leaf`, `ChainTailG13_leaf`) -/

private theorem yf_p32' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 3
  rw [show Yf x 3 2 = oblX6 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 3) (by decide)

private theorem yf_p42' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 4 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  rw [show Yf x 4 2 = oblX6 x 4 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 4) (by decide)

private theorem yf_p30' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 3 0 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 3
  have h0 : Yf x 3 0 = oblX0 x 3 := by simp [Yf, hob]
  have h1 : Yf x 3 1 = oblX2 x 3 := by simp [Yf, hob]
  have h2 : Yf x 3 2 = oblX6 x 3 := by simp [Yf, hob]
  have ho3 : 0 < (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by rw [h0, h1, h2]; exact hC.1
  rcases div_pos_iff.mp ho3 with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exfalso
    have hpos := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
    linarith

private theorem hid_c1_alg (g00 g11 g22 u01 u02 u12 d e f : ℝ) :
    (g00 * g11 - u01 ^ 2) * (f * (w0G g00 g11 g22 u01 u02 u12 + w1G g00 g11 g22 u01 u02 u12) -
      (d + e - 1) * w2G g00 g11 g22 u01 u02 u12) =
    f * ((g11 + u01) + (g00 + u01)) * detG3 g00 g11 g22 u01 u02 u12 -
    ((g00 * g11 - u01 ^ 2) * (d + e - 1) - f * ((g11 + u01) * u02 + (g00 + u01) * u12)) *
      w2G g00 g11 g22 u01 u02 u12 := by
  dsimp only [w0G, w1G, w2G, detG3]; ring

/-- **`[A325 G13_DUAL]`:** On `OB1 x` and `CbarIn x`, `S5_num x ≤ 0` (`mu ≥ o5`) unconditionally
forces `H3_num x < 0`, `H4_num x < 0`, and `0 < c1_025 x` (`H_5(x6) < 1`). -/
public theorem g13_dual {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x) (hs5 : S5_num x ≤ 0) :
    H3_num x < 0 ∧ H4_num x < 0 ∧ 0 < c1_025 x := by
  obtain ⟨hA, hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hf := yf_p52 F hC
  have hr := yf_p32' F
  have hc := yf_p42' F
  have hk1 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have hk3 : F.f 2 (x 3) < 0 := F.neg 2 3 (by decide)
  have hk4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have h2_eq : ∀ v : Fin 7, F.f 2 (x v) - F.f 2 (x 1) =
      Yf x 5 2 * ⟪F.N 2, x v - x 1⟫ / Yf x 5 2 := fun v => by
    rw [F.inner_sub]; field_simp [hf.ne']
  have ev25 : F.f 2 (x 5) - F.f 2 (x 1) =
      Yf x 5 0 * (F.f 2 (x 0) - F.f 2 (x 1)) + Yf x 5 1 * (F.f 2 (x 2) - F.f 2 (x 1)) +
        Yf x 5 2 * (F.f 2 (x 6) - F.f 2 (x 1)) := by
    have h5 := Minimality.Frame.frame_eq x 1 0 2 6 hE 5
    have hsub : x 5 - x 1 =
        Yf x 5 0 • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h5
    have hdot := congrArg (fun v => ⟪F.N 2, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev25
  have h26 : Yf x 5 2 * (F.f 2 (x 6) - F.f 2 (x 1)) =
      (1 - Yf x 5 0 - Yf x 5 1) * (-F.f 2 (x 1)) := by linear_combination -ev25
  have ev23 : F.f 2 (x 3) - F.f 2 (x 1) =
      Yf x 3 0 * (F.f 2 (x 0) - F.f 2 (x 1)) + Yf x 3 1 * (F.f 2 (x 2) - F.f 2 (x 1)) +
        Yf x 3 2 * (F.f 2 (x 6) - F.f 2 (x 1)) := by
    have h3 := Minimality.Frame.frame_eq x 1 0 2 6 hE 3
    have hsub : x 3 - x 1 =
        Yf x 3 0 • (x 0 - x 1) + Yf x 3 1 • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h3
    have hdot := congrArg (fun v => ⟪F.N 2, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev23
  have hn2_3 : (-F.f 2 (x 1)) * (Yf x 5 2 * (Yf x 3 0 + Yf x 3 1 - 1) -
      Yf x 3 2 * (Yf x 5 0 + Yf x 5 1 - 1)) = Yf x 5 2 * F.f 2 (x 3) := by
    linear_combination -(Yf x 5 2 * ev23 + Yf x 3 2 * h26)
  have h3_neg : Yf x 5 2 * (Yf x 3 0 + Yf x 3 1 - 1) -
      Yf x 3 2 * (Yf x 5 0 + Yf x 5 1 - 1) < 0 := by
    nlinarith [mul_neg_of_pos_of_neg hf hk3]
  have ev24 : F.f 2 (x 4) - F.f 2 (x 1) =
      Yf x 4 0 * (F.f 2 (x 0) - F.f 2 (x 1)) + Yf x 4 1 * (F.f 2 (x 2) - F.f 2 (x 1)) +
        Yf x 4 2 * (F.f 2 (x 6) - F.f 2 (x 1)) := by
    have h4 := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
    have hsub : x 4 - x 1 =
        Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h4
    have hdot := congrArg (fun v => ⟪F.N 2, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev24
  have hn2_4 : (-F.f 2 (x 1)) * (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) -
      Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) = Yf x 5 2 * F.f 2 (x 4) := by
    linear_combination -(Yf x 5 2 * ev24 + Yf x 4 2 * h26)
  have h4_neg : Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) -
      Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1) < 0 := by
    nlinarith [mul_neg_of_pos_of_neg hf hk4]
  have hM22_eq : M22_012 x = Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2 := by
    rw [M22_012_eq]; ring
  have hid3 : Yf x 5 2 * H3_num x =
      M22_012 x * (Yf x 5 2 * (Yf x 3 0 + Yf x 3 1 - 1) -
        Yf x 3 2 * (Yf x 5 0 + Yf x 5 1 - 1)) + Yf x 3 2 * S5_num x := by
    dsimp only [H3_num, S5_num]; rw [hM22_eq]; ring
  have hid4 : Yf x 5 2 * H4_num x =
      M22_012 x * (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) -
        Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) + Yf x 4 2 * S5_num x := by
    dsimp only [H4_num, S5_num]; rw [hM22_eq]; ring
  have hM22' : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  have hH3 : H3_num x < 0 := by nlinarith [mul_neg_of_pos_of_neg hM22' h3_neg, mul_nonpos_of_nonneg_of_nonpos hr.le hs5]
  have hH4 : H4_num x < 0 := by nlinarith [mul_neg_of_pos_of_neg hM22' h4_neg, mul_nonpos_of_nonneg_of_nonpos hc.le hs5]
  -- 0 < c1_025 x via n1_iff_alg identity
  have hg00 : 0 < Gm x 0 0 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hg11 : 0 < Gm x 1 1 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hg22 : 0 < Gm x 2 2 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hu01 : 0 ≤ -Gm x 0 1 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.1
  have hu02 : 0 ≤ -Gm x 0 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.1
  have hu12 : 0 ≤ -Gm x 1 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.2
  have hdet : 0 < detG3 (Gm x 0 0) (Gm x 1 1) (Gm x 2 2)
      (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) := by
    have hG : Matrix.transpose (frameE x 1 0 2 6) * frameE x 1 0 2 6 = Gm x := by
      ext a b'; simp [Gm, frameGram, Matrix.mul_apply, Fin.sum_univ_three, frameE, PiLp.inner_apply]; ring
    have hdet_pos : 0 < (Gm x).det := by
      rw [← hG, Matrix.det_mul, Matrix.det_transpose]; exact mul_self_pos.mpr hE
    have hs10 : Gm x 1 0 = Gm x 0 1 := by
      simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 1) 0).symm
    have hs20 : Gm x 2 0 = Gm x 0 2 := by
      simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 0).symm
    have hs21 : Gm x 2 1 = Gm x 1 2 := by
      simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
    have hdet_eq : detG3 (Gm x 0 0) (Gm x 1 1) (Gm x 2 2)
        (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) = (Gm x).det := by
      rw [Matrix.det_fin_three, hs10, hs20, hs21]; dsimp only [detG3]; ring
    rw [hdet_eq]; exact hdet_pos
  have hD01 : 0 < (Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1)) := by linarith
  have hw2 : 0 < w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) := by
    dsimp only [w2G]
    have hM : 0 < Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2 := by linarith
    have hA' : 0 < Gm x 1 1 + (-Gm x 0 1) := by linarith
    have hB' : 0 < Gm x 0 0 + (-Gm x 0 1) := by linarith
    linarith [mul_nonneg hA'.le hu02, mul_nonneg hB'.le hu12]
  have ho5_mul : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := by
    rw [o5_of]; field_simp [hf.ne']
  have hid_c1 : (Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2) * (Yf x 5 2 * c1_025 x) =
      Yf x 5 2 * ((Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1))) *
        detG3 (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) -
      S5_num x * w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) := by
    dsimp only [c1_025, S5_num]
    rw [mul_sub (Yf x 5 2), ← mul_assoc (Yf x 5 2), ho5_mul]
    exact hid_c1_alg (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2)
      (Yf x 5 0) (Yf x 5 1) (Yf x 5 2)
  have hc1_pos : 0 < c1_025 x := by
    have h1 : 0 < Yf x 5 2 * ((Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1))) *
        detG3 (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) :=
      mul_pos (mul_pos hf hD01) hdet
    have h2 : S5_num x * w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hs5 hw2.le
    have hM : 0 < Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2 := by linarith
    have hprod : 0 < (Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2) * (Yf x 5 2 * c1_025 x) := by linarith
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hprod hM.le) hf.le
  exact ⟨hH3, hH4, hc1_pos⟩

/-- **`[A325 BoxL3_F7_neg]`:** Under `OB1 x`, `CbarIn x`, and `0 < ⟪F.N 4, V012 x⟫`,
`⟪F.N 7, V012 x⟫ < 0` strictly (no `236` zero-facing tie in `BoxL3`). -/
public theorem boxL3_F7_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x) (hF4 : 0 < ⟪F.N 4, V012 x⟫) :
    ⟪F.N 7, V012 x⟫ < 0 := by
  obtain ⟨hA, hB, _, _⟩ := v012_pos_of_ob1 F hO
  have hp := yf_p30' F hC
  have hb := yf_p41 F hC
  have hO4 := O4_pos_of_cbar F hC hb
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob3 := Minimality.T24.TailCerts.frameY_eq_obl hE 3
  have hob4 := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  have hO3 : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by
    have ho3 : 0 < (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by simp only [Yf, hob3]; exact hC.1
    exact (div_pos_iff.mp ho3).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1
  have h34 := omega34_gt_one hC
  have ho3_eq : omega3 x = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by simp [omega3, Yf, hob3]
  have ho4_eq : omega4 x = (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by simp [omega4, Yf, hob4]
  have hO3O4 : Yf x 3 0 * Yf x 4 1 < (Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) := by
    rw [ho3_eq, ho4_eq] at h34
    have hmul := mul_lt_mul_of_pos_left h34 (mul_pos hp hb)
    have hpb : Yf x 3 0 * Yf x 4 1 *
        (((Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0) * ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1)) =
        (Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) := by
      field_simp [hp.ne', hb.ne']
    linarith
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have ev44 : F.f 4 (x 4) - F.f 4 (x 1) =
      Yf x 4 0 * (F.f 4 (x 0) - F.f 4 (x 1)) + Yf x 4 1 * (F.f 4 (x 2) - F.f 4 (x 1)) +
        Yf x 4 2 * (F.f 4 (x 6) - F.f 4 (x 1)) := by
    have h4 := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
    have hsub : x 4 - x 1 =
        Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h4
    have hdot := congrArg (fun v => ⟪F.N 4, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev44
  have h42 : Yf x 4 1 * ⟪F.N 4, x 2 - x 1⟫ =
      -(Yf x 4 0 + Yf x 4 2 - 1) * (-F.f 4 (x 1)) := by
    rw [F.inner_sub]; linear_combination -ev44
  have hV4 : Yf x 4 1 * ⟪F.N 4, V012 x⟫ =
      (-F.f 4 (x 1)) * (Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
        (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1)) := by
    have h40 : ⟪F.N 4, x 0 - x 1⟫ = -F.f 4 (x 1) := by
      rw [F.inner_sub, F.zero 4 0 (by decide), zero_sub]
    have hdot : ⟪F.N 4, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * ⟪F.N 4, x 0 - x 1⟫ +
        (Gm x 0 0 - Gm x 0 1) * ⟪F.N 4, x 2 - x 1⟫ := by
      rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [hdot, h40]; linear_combination (Gm x 0 0 - Gm x 0 1) * h42
  have hF4_sc : 0 < Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
      (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1) := by
    nlinarith [mul_pos hb hF4]
  have ev73 : F.f 7 (x 3) - F.f 7 (x 1) =
      Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1)) + Yf x 3 1 * (F.f 7 (x 2) - F.f 7 (x 1)) +
        Yf x 3 2 * (F.f 7 (x 6) - F.f 7 (x 1)) := by
    have h3 := Minimality.Frame.frame_eq x 1 0 2 6 hE 3
    have hsub : x 3 - x 1 =
        Yf x 3 0 • (x 0 - x 1) + Yf x 3 1 • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h3
    have hdot := congrArg (fun v => ⟪F.N 7, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev73
  have h70 : Yf x 3 0 * ⟪F.N 7, x 0 - x 1⟫ =
      -(Yf x 3 1 + Yf x 3 2 - 1) * (-F.f 7 (x 1)) := by
    rw [F.inner_sub]; linear_combination -ev73
  have hV7 : Yf x 3 0 * ⟪F.N 7, V012 x⟫ =
      (-F.f 7 (x 1)) * (Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) -
        (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1)) := by
    have h72 : ⟪F.N 7, x 2 - x 1⟫ = -F.f 7 (x 1) := by
      rw [F.inner_sub, F.zero 7 2 (by decide), zero_sub]
    have hdot : ⟪F.N 7, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * ⟪F.N 7, x 0 - x 1⟫ +
        (Gm x 0 0 - Gm x 0 1) * ⟪F.N 7, x 2 - x 1⟫ := by
      rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [hdot, h72]; linear_combination (Gm x 1 1 - Gm x 0 1) * h70
  have hid : (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) -
        (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1)) =
      -Yf x 3 0 * (Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
        (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1)) -
      (Gm x 1 1 - Gm x 0 1) *
        ((Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 3 0 * Yf x 4 1) := by
    ring
  have hF7_sc : Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) -
      (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1) < 0 := by
    by_contra hcon; push Not at hcon
    nlinarith [mul_nonneg hO4.le hcon, mul_pos hp hF4_sc,
      mul_pos hA (show 0 < (Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 3 0 * Yf x 4 1 by linarith)]
  nlinarith [mul_pos hk7 (neg_pos.mpr hF7_sc)]

/-- `HT237 note`: `ChainTailG11b_rem2'` with `¬ FacetCellF (sym24 F)` as a hypothesis (and
no `FacetCellF (sym24 F)` disjunct). -/
@[expose] public def ChainTailG11b_rem2' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    BoxL2 x F → BoxR2 x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    (⟪F.N 7, V025 x⟫ < 0 ∨ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    (0 < ⟪F.N 5, V025 x⟫ ∨ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) →
    ((0 < ⟪F.N 5, V025 x⟫ ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      (c1_025 x < 0 ∨ c2_025 x < 0 ∨ ⟪F.N 4, V012 x⟫ = 0 ∨ ⟪F.N 4, V025 x⟫ = 0 ∨ LC025Tie x F)) ∨
     (0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      (c1_025 (x ∘ pi24) < 0 ∨ c2_025 (x ∘ pi24) < 0 ∨
       ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0 ∨ ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ = 0 ∨
       LC025Tie (x ∘ pi24) (sym24 F))) ∨
     (0 < ⟪F.N 5, V025 x⟫ ∧ 0 ≤ ⟪F.N 7, V025 x⟫ ∧
      ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧ ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0) ∨
     (0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧ 0 ≤ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ ∧
      ⟪F.N 7, V025 x⟫ < 0 ∧ ⟪F.N 5, V025 x⟫ ≤ 0)) →
    False

private theorem s5_pi24_eq' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    S5_num (x ∘ pi24) = S4'_num x := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
  have hu' := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' 5
  have hv := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
  have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
      Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 4) := by
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    have h5x : (x ∘ pi24) 5 = x 4 := rfl
    rw [h5x, h1x] at hu'
    exact add_left_cancel (hu'.symm.trans hv)
  have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
      Matrix.mulVec (frameE x 1 0 2 6) (Yf x 4) := congrArg WithLp.ofLp hemb
  let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) 5 0, Yf (x ∘ pi24) 5 2, Yf (x ∘ pi24) 5 1]
  have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
      Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
  have hzu : z = Yf x 4 := by
    have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  have hg00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := rfl
  have hg11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
  have hg01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
  have hg02 : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := rfl
  have hg12 : Gm (x ∘ pi24) 1 2 = Gm x 2 1 := rfl
  have hs21 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  have h50 : Yf (x ∘ pi24) 5 0 = Yf x 4 0 := congrFun hzu 0
  have h51 : Yf (x ∘ pi24) 5 1 = Yf x 4 2 := congrFun hzu 2
  have h52 : Yf (x ∘ pi24) 5 2 = Yf x 4 1 := congrFun hzu 1
  dsimp only [S5_num, S4'_num]
  rw [h50, h51, h52, hg00, hg11, hg01, hg02, hg12, hs21]

/-- `HT237 note`: `ChainTailG12_12a_rem'` with `¬ FacetCellF (sym24 F)` as a hypothesis (and
no `FacetCellF (sym24 F)` disjunct). -/
@[expose] public def ChainTailG12_12a_rem' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((BoxL1 x F ∧ BoxR2 x F ∧ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      (c1_025 (x ∘ pi24) < 0 ∨ c2_025 (x ∘ pi24) < 0 ∨
       ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0 ∨ ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ = 0 ∨
       LC025Tie (x ∘ pi24) (sym24 F) ∨
       (⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0 ∧ 0 < ⟪F.N 4, V126 x⟫))) ∨
     (BoxL2 x F ∧ BoxR1 x F ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      (c1_025 x < 0 ∨ c2_025 x < 0 ∨ ⟪F.N 4, V012 x⟫ = 0 ∨ ⟪F.N 4, V025 x⟫ = 0 ∨
       LC025Tie x F ∨ (⟪F.N 5, V025 x⟫ ≤ 0 ∧ 0 < ⟪F.N 2, V126 x⟫)))) → False

/-- `HT237 note`: `ChainTailG12_12b_rem'` with `¬ FacetCellF (sym24 F)` as a hypothesis (and
no `FacetCellF (sym24 F)` disjunct). -/
@[expose] public def ChainTailG12_12b_rem' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((BoxL1 x F ∧ BoxR2 x F ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      (0 ≤ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ ∨
       (⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
        (c1_025 (x ∘ pi24) < 0 ∨ c2_025 (x ∘ pi24) < 0 ∨
         ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0 ∨ ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ = 0 ∨
         LC025Tie (x ∘ pi24) (sym24 F))))) ∨
     (BoxL2 x F ∧ BoxR1 x F ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
      (0 ≤ ⟪F.N 7, V025 x⟫ ∨
       (⟪F.N 7, V025 x⟫ < 0 ∧
        (c1_025 x < 0 ∨ c2_025 x < 0 ∨ ⟪F.N 4, V012 x⟫ = 0 ∨ ⟪F.N 4, V025 x⟫ = 0 ∨
         LC025Tie x F))))) → False

/-- **`[A325 ChainTailG10DU_leaf]`:** Narrowed `ChainTailG10DU_rem` with `¬ FacetCellF (sym24 F)`,
`0 < ⟪F.N 1, V025 x⟫`, `0 < ⟪F.N 5, V025 x⟫` (`G12a` + `G9a`), and the `A325` Sec. 1 split
(off-diagonal `H3_num ≤ 0 ∨ H4_num ≤ 0` via `g13_dual` vs true `L1a` with `0 ≤ ⟪N7, V⟫ ∨
(⟪N7, V⟫ < 0 ∧ (0 ≤ ⟪N4, V⟫ ∨ LC025Tie))` via `v025_026_contra`, and `pi24` mirror). -/
@[expose] public def ChainTailG10DU_leaf : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((⟪F.N 2, V126 x⟫ ≤ 0 ∧ (LC025Fail x F ∨ LC025Tie x F) ∧
      0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
      ((H3_num x ≤ 0 ∨ H4_num x ≤ 0) ∨
       (0 < S5_num x ∧ 0 < H3_num x ∧ 0 < H4_num x ∧
        (0 ≤ ⟪F.N 7, V025 x⟫ ∨ (⟪F.N 7, V025 x⟫ < 0 ∧ (0 ≤ ⟪F.N 4, V025 x⟫ ∨ LC025Tie x F)))))) ∨
     (⟪F.N 4, V126 x⟫ ≤ 0 ∧ (LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F)) ∧
      0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      ((H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) ∨
       (0 < S4'_num x ∧ 0 < H3_num (x ∘ pi24) ∧ 0 < H4_num (x ∘ pi24) ∧
        (0 ≤ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ ∨
         (⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
          (0 ≤ ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ ∨ LC025Tie (x ∘ pi24) (sym24 F)))))))) → False

/-- **`[A325 ChainTailG13_leaf]`:** Narrowed `ChainTailG13_rem` with `¬ FacetCellF (sym24 F)`,
`boxL3_F7_neg` (`⟪F.N 7, V012 x⟫ < 0` on `BoxL3`, mirror on `BoxR3`), and `g13_dual`
(`S5_num ≤ 0 → H3_num < 0 ∧ H4_num < 0 ∧ 0 < c1_025`, and `S4'_num ≤ 0` mirror). -/
@[expose] public def ChainTailG13_leaf : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    (0 ≤ S5_num x ∨ 0 ≤ S4'_num x ∨ 0 ≤ S3''_num x) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    (S5_num x ≤ 0 → H3_num x < 0 ∧ H4_num x < 0 ∧ 0 < c1_025 x) →
    (S4'_num x ≤ 0 → H3_num (x ∘ pi24) < 0 ∧ H4_num (x ∘ pi24) < 0 ∧ 0 < c1_025 (x ∘ pi24)) →
    ((BoxL3 x F ∧ ⟪F.N 7, V012 x⟫ < 0 ∧ ((0 ≤ S5_num x ∧ H3_num x < H4_num x ∧ H4_num x < 0) → 1 < s)) ∨
     (BoxR3 x F ∧ ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ < 0 ∧
      ((0 ≤ S4'_num x ∧ H3_num (x ∘ pi24) < H4_num (x ∘ pi24) ∧ H4_num (x ∘ pi24) < 0) → 1 < t)) ∨
     (BoxL1b x F ∧ (H3_num x ≤ 0 ∨ H4_num x ≤ 0)) ∨
     (BoxR1b x F ∧ (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0))) →
    (LC012Fail x F ∨ LC012Tie x F) →
    (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) → False

private theorem g10DU_reduce {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hG10DU : ChainTailG10DU_leaf) (hCR : CoreRestDomain x F s t) (hFC' : ¬ FacetCellF (sym24 F))
    (hL1a : BoxL1a x F) (hR1a : BoxR1a x F) (hFail126 : LC126Fail x F ∨ LC126Tie x F)
    (hdisj : (⟪F.N 2, V126 x⟫ ≤ 0 ∧ (LC025Fail x F ∨ LC025Tie x F)) ∨
             (⟪F.N 4, V126 x⟫ ≤ 0 ∧ (LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F)))) :
    False := by
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  rcases hdisj with ⟨h2le, hF025⟩ | ⟨h4le, hF046⟩
  · have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52 F hC) hR1a.1.1
    have hf5 : 0 < ⟪F.N 5, V025 x⟫ := g9a_126_up_at_V5 F hO hC (yf_p52 F hC) h2le
    by_cases hL1 : 0 < S5_num x ∧ 0 < H3_num x ∧ 0 < H4_num x
    · rcases lt_or_ge ⟪F.N 7, V025 x⟫ 0 with hd | hnd
      · by_cases htie : LC025Tie x F
        · exact hG10DU x F s t hCR hFC' hL1a hR1a hFail126
            (Or.inl ⟨h2le, hF025, hf1, hf5, Or.inr ⟨hL1.1, hL1.2.1, hL1.2.2, Or.inr ⟨hd, Or.inr htie⟩⟩⟩)
        · rcases le_or_gt 0 ⟪F.N 4, V025 x⟫ with hn4 | hn4
          · exact hG10DU x F s t hCR hFC' hL1a hR1a hFail126
              (Or.inl ⟨h2le, hF025, hf1, hf5, Or.inr ⟨hL1.1, hL1.2.1, hL1.2.2, Or.inr ⟨hd, Or.inl hn4⟩⟩⟩)
          · exact v025_026_contra hCR hf1 hf5 hn4 hd htie
      · exact hG10DU x F s t hCR hFC' hL1a hR1a hFail126
          (Or.inl ⟨h2le, hF025, hf1, hf5, Or.inr ⟨hL1.1, hL1.2.1, hL1.2.2, Or.inl hnd⟩⟩)
    · have h1b : H3_num x ≤ 0 ∨ H4_num x ≤ 0 := by
        rcases le_or_gt (S5_num x) 0 with hs5 | hs5
        · exact Or.inl (g13_dual F hO hC hs5).1.le
        · by_contra hcon; push Not at hcon; exact hL1 ⟨hs5, hcon.1, hcon.2⟩
      exact hG10DU x F s t hCR hFC' hL1a hR1a hFail126 (Or.inl ⟨h2le, hF025, hf1, hf5, Or.inl h1b⟩)
  · have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
    have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
    have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
      g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
        (by rw [hsym4, hpi]; exact hL1a.1.1)
    have hf5' : 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ := g9a_126_up_at_V4 F hO hC (yf_p41 F hC) h4le
    by_cases hR1 : 0 < S4'_num x ∧ 0 < H3_num (x ∘ pi24) ∧ 0 < H4_num (x ∘ pi24)
    · rcases lt_or_ge ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ 0 with hd | hnd
      · by_cases htie : LC025Tie (x ∘ pi24) (sym24 F)
        · exact hG10DU x F s t hCR hFC' hL1a hR1a hFail126
            (Or.inr ⟨h4le, hF046, hf1', hf5', Or.inr ⟨hR1.1, hR1.2.1, hR1.2.2, Or.inr ⟨hd, Or.inr htie⟩⟩⟩)
        · rcases le_or_gt 0 ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ with hn4 | hn4
          · exact hG10DU x F s t hCR hFC' hL1a hR1a hFail126
              (Or.inr ⟨h4le, hF046, hf1', hf5', Or.inr ⟨hR1.1, hR1.2.1, hR1.2.2, Or.inr ⟨hd, Or.inl hn4⟩⟩⟩)
          · exact v025_026_contra_pi24 hCR hFC' hf1' hf5' hn4 hd htie
      · exact hG10DU x F s t hCR hFC' hL1a hR1a hFail126
          (Or.inr ⟨h4le, hF046, hf1', hf5', Or.inr ⟨hR1.1, hR1.2.1, hR1.2.2, Or.inl hnd⟩⟩)
    · have h1b' : H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0 := by
        rcases le_or_gt (S4'_num x) 0 with hs4 | hs4
        · have hs5' : S5_num (x ∘ pi24) ≤ 0 := by rw [s5_pi24_eq' F]; exact hs4
          exact Or.inl (g13_dual (sym24 F) hO' hC' hs5').1.le
        · by_contra hcon; push Not at hcon; exact hR1 ⟨hs4, hcon.1, hcon.2⟩
      exact hG10DU x F s t hCR hFC' hL1a hR1a hFail126 (Or.inr ⟨h4le, hF046, hf1', hf5', Or.inl h1b'⟩)

private theorem h3_sub_h4_eq' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    H3_num x - H4_num x = (s - 1) * H4_num x + t * S5_num x := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
  have h3 := Minimality.Frame.frame_eq x 1 0 2 6 hE 3
  have h4 := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
  have h5 := Minimality.Frame.frame_eq x 1 0 2 6 hE 5
  have e0 : Matrix.mulVec (frameE x 1 0 2 6) ![1, 0, 0] = (x 0 - x 1).ofLp := by
    ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply]
  have e3 : Matrix.mulVec (frameE x 1 0 2 6) (Yf x 3) = (x 3 - x 1).ofLp := by
    simpa [Yf, Minimality.RimCell.emb] using congrArg WithLp.ofLp (sub_eq_iff_eq_add'.mpr h3).symm
  have e4 : Matrix.mulVec (frameE x 1 0 2 6) (Yf x 4) = (x 4 - x 1).ofLp := by
    simpa [Yf, Minimality.RimCell.emb] using congrArg WithLp.ofLp (sub_eq_iff_eq_add'.mpr h4).symm
  have e5 : Matrix.mulVec (frameE x 1 0 2 6) (Yf x 5) = (x 5 - x 1).ofLp := by
    simpa [Yf, Minimality.RimCell.emb] using congrArg WithLp.ofLp (sub_eq_iff_eq_add'.mpr h5).symm
  have hcomb : x 3 - x 1 = (1 - s - t) • (x 0 - x 1) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
    have h1 : x 3 - x 1 = (x 0 - x 1) + (x 3 - x 0) := by abel
    rw [h1, hx3]; module
  have hmul : Matrix.mulVec (frameE x 1 0 2 6) (Yf x 3) =
      Matrix.mulVec (frameE x 1 0 2 6) ((1 - s - t) • ![1, 0, 0] + s • Yf x 4 + t • Yf x 5) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, e0, e3, e4, e5]
    exact congrArg WithLp.ofLp hcomb
  have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) hmul
  have hvec : Yf x 3 = (1 - s - t) • ![1, 0, 0] + s • Yf x 4 + t • Yf x 5 := by
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  have hp : Yf x 3 0 = (1 - s - t) + s * Yf x 4 0 + t * Yf x 5 0 := by
    have h := congrFun hvec 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    change Yf x 3 0 = (1 - s - t) * 1 + s * Yf x 4 0 + t * Yf x 5 0 at h; linarith
  have hq : Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := by
    have h := congrFun hvec 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    change Yf x 3 1 = (1 - s - t) * 0 + s * Yf x 4 1 + t * Yf x 5 1 at h; linarith
  have hr : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
    have h := congrFun hvec 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    change Yf x 3 2 = (1 - s - t) * 0 + s * Yf x 4 2 + t * Yf x 5 2 at h; linarith
  have hM22 : M22_012 x = Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2 := by rw [M22_012_eq]; ring
  dsimp only [H3_num, H4_num, S5_num]
  rw [hp, hq, hr, hM22]; ring

private theorem g13_reduce {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hG13 : ChainTailG13_leaf) (hCR : CoreRestDomain x F s t) (hFC' : ¬ FacetCellF (sym24 F))
    (hBox : BoxL3 x F ∨ BoxR3 x F ∨ BoxL1b x F ∨ BoxR1b x F)
    (hFail012 : LC012Fail x F ∨ LC012Tie x F)
    (hFail012' : LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F))
    (hFail126 : LC126Fail x F ∨ LC126Tie x F) : False := by
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  have hr3 := r3_empty F hO hC
  have ho45 := O4O5_gt_bf F hC
  have hd5 : S5_num x ≤ 0 → H3_num x < 0 ∧ H4_num x < 0 ∧ 0 < c1_025 x := g13_dual F hO hC
  have hd4 : S4'_num x ≤ 0 → H3_num (x ∘ pi24) < 0 ∧ H4_num (x ∘ pi24) < 0 ∧ 0 < c1_025 (x ∘ pi24) :=
    fun hs4 => g13_dual (sym24 F) hO' hC' (by rw [s5_pi24_eq' F]; exact hs4)
  have hBox' :
      (BoxL3 x F ∧ ⟪F.N 7, V012 x⟫ < 0 ∧ ((0 ≤ S5_num x ∧ H3_num x < H4_num x ∧ H4_num x < 0) → 1 < s)) ∨
      (BoxR3 x F ∧ ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ < 0 ∧
       ((0 ≤ S4'_num x ∧ H3_num (x ∘ pi24) < H4_num (x ∘ pi24) ∧ H4_num (x ∘ pi24) < 0) → 1 < t)) ∨
      (BoxL1b x F ∧ (H3_num x ≤ 0 ∨ H4_num x ≤ 0)) ∨
      (BoxR1b x F ∧ (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0)) := by
    rcases hBox with hL3 | hR3 | hL1b | hR1b
    · refine Or.inl ⟨hL3, boxL3_F7_neg F hO hC hL3.1, fun ⟨hS5, h34, h4neg⟩ => ?_⟩
      exact g13_2_boxL3 hCR.2.2.2.2.2.1 (h3_sub_h4_eq' F hCR.2.2.2.2.2.2.1) h34 h4neg hS5
    · refine Or.inr (Or.inl ⟨hR3, boxL3_F7_neg (sym24 F) hO' hC' hR3.1, fun ⟨hS4, h34, h4neg⟩ => ?_⟩)
      have hS5' : 0 ≤ S5_num (x ∘ pi24) := by rw [s5_pi24_eq' F]; exact hS4
      exact g13_2_boxL3 hCR.2.2.2.2.1 (h3_sub_h4_eq' (sym24 F) (hx3_pi24 hCR.2.2.2.2.2.2.1)) h34 h4neg hS5'
    · refine Or.inr (Or.inr (Or.inl ⟨hL1b, ?_⟩))
      have h1b : Yf x 4 0 + Yf x 4 1 ≤ 1 ∨ Yf x 3 0 + Yf x 3 1 ≤ 1 := by
        by_contra hcon; push Not at hcon; exact hL1b.2 hcon
      have hnot := g13_1_boxL1b F hO (yf_p42' F) (yf_p32' F) h1b
      by_contra hcon; push Not at hcon; exact hnot hcon
    · refine Or.inr (Or.inr (Or.inr ⟨hR1b, ?_⟩))
      have h1b' : Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 1 ≤ 1 ∨
          Yf (x ∘ pi24) 3 0 + Yf (x ∘ pi24) 3 1 ≤ 1 := by
        by_contra hcon; push Not at hcon; exact hR1b.2 hcon
      have hnot := g13_1_boxL1b (sym24 F) hO' (yf_p42' (sym24 F)) (yf_p32' (sym24 F)) h1b'
      by_contra hcon; push Not at hcon; exact hnot hcon
  exact hG13 x F s t hCR hFC' hr3 ho45 hd5 hd4 hBox' hFail012 hFail012' hFail126

private theorem g12a_reduce {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (h12a : ChainTailG12_12a_rem') (hCR : CoreRestDomain x F s t) (hFC' : ¬ FacetCellF (sym24 F))
    (hFail126 : LC126Fail x F ∨ LC126Tie x F)
    (hdisj : (BoxL1 x F ∧ BoxR2 x F ∧ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) ∨
             (BoxL2 x F ∧ BoxR1 x F ∧ ⟪F.N 7, V025 x⟫ < 0)) : False := by
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  rcases hdisj with ⟨hL1, hR2, hDown⟩ | ⟨hL2, hR1, hDown⟩
  · by_cases hc1 : c1_025 (x ∘ pi24) < 0
    · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inl hc1⟩)
    · by_cases hc2 : c2_025 (x ∘ pi24) < 0
      · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inl hc2)⟩)
      · by_cases hn4 : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0
        · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inl hn4))⟩)
        · have hn4lt : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hR2.1 hn4
          have hle := g6_mo1_V025 (sym24 F) hO' hC' (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
          by_cases hn4v : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ = 0
          · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inr (Or.inl hn4v)))⟩)
          · have hn4vlt : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hle hn4v
            by_cases htie : LC025Tie (x ∘ pi24) (sym24 F)
            · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htie))))⟩)
            · by_cases hf5' : 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫
              · have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
                have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
                have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                  g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
                    (by rw [hsym4, hpi]; exact hL1.1)
                exact v025_026_contra_pi24 hCR hFC' hf1' hf5' hn4vlt hDown htie
              · have hf5le : ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0 := not_lt.mp hf5'
                have hf4_126 : 0 < ⟪F.N 4, V126 x⟫ := by
                  by_contra hle4; push Not at hle4
                  exact hf5' (g9a_126_up_at_V4 F hO hC (yf_p41 F hC) hle4)
                exact h12a x F s t hCR hFC' hFail126
                  (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf5le, hf4_126⟩))))⟩)
  · by_cases hc1 : c1_025 x < 0
    · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inl hc1⟩)
    · by_cases hc2 : c2_025 x < 0
      · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inl hc2)⟩)
      · by_cases hn4 : ⟪F.N 4, V012 x⟫ = 0
        · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inl hn4))⟩)
        · have hn4lt : ⟪F.N 4, V012 x⟫ < 0 := lt_of_le_of_ne hL2.1 hn4
          have hle := g6_mo1_V025 F hO hC (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
          by_cases hn4v : ⟪F.N 4, V025 x⟫ = 0
          · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inr (Or.inl hn4v)))⟩)
          · have hn4vlt : ⟪F.N 4, V025 x⟫ < 0 := lt_of_le_of_ne hle hn4v
            by_cases htie : LC025Tie x F
            · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htie))))⟩)
            · by_cases hf5 : 0 < ⟪F.N 5, V025 x⟫
              · have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52 F hC) hR1.1
                exact v025_026_contra hCR hf1 hf5 hn4vlt hDown htie
              · have hf5le : ⟪F.N 5, V025 x⟫ ≤ 0 := not_lt.mp hf5
                have hf2_126 : 0 < ⟪F.N 2, V126 x⟫ := by
                  by_contra hle2; push Not at hle2
                  exact hf5 (g9a_126_up_at_V5 F hO hC (yf_p52 F hC) hle2)
                exact h12a x F s t hCR hFC' hFail126
                  (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf5le, hf2_126⟩))))⟩)

private theorem g12b_reduce {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (h12b : ChainTailG12_12b_rem') (hCR : CoreRestDomain x F s t) (hFC' : ¬ FacetCellF (sym24 F))
    (hFail126 : LC126Fail x F ∨ LC126Tie x F)
    (hdisj : (BoxL1 x F ∧ BoxR2 x F ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) ∨
             (BoxL2 x F ∧ BoxR1 x F ∧ 0 < ⟪F.N 5, V025 x⟫)) : False := by
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  rcases hdisj with ⟨hL1, hR2, hf5'⟩ | ⟨hL2, hR1, hf5⟩
  · rcases le_or_gt 0 ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ with hnonneg | hDown
    · exact h12b x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hf5', Or.inl hnonneg⟩)
    · by_cases hc1 : c1_025 (x ∘ pi24) < 0
      · exact h12b x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hDown, Or.inl hc1⟩⟩)
      · by_cases hc2 : c2_025 (x ∘ pi24) < 0
        · exact h12b x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hDown, Or.inr (Or.inl hc2)⟩⟩)
        · by_cases hn4 : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0
          · exact h12b x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hDown, Or.inr (Or.inr (Or.inl hn4))⟩⟩)
          · have hn4lt : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hR2.1 hn4
            have hle := g6_mo1_V025 (sym24 F) hO' hC' (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
            by_cases hn4v : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ = 0
            · exact h12b x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hDown, Or.inr (Or.inr (Or.inr (Or.inl hn4v)))⟩⟩)
            · have hn4vlt : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hle hn4v
              by_cases htie : LC025Tie (x ∘ pi24) (sym24 F)
              · exact h12b x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hDown, Or.inr (Or.inr (Or.inr (Or.inr htie)))⟩⟩)
              · have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
                have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
                have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                  g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
                    (by rw [hsym4, hpi]; exact hL1.1)
                exact v025_026_contra_pi24 hCR hFC' hf1' hf5' hn4vlt hDown htie
  · rcases le_or_gt 0 ⟪F.N 7, V025 x⟫ with hnonneg | hDown
    · exact h12b x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hf5, Or.inl hnonneg⟩)
    · by_cases hc1 : c1_025 x < 0
      · exact h12b x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hDown, Or.inl hc1⟩⟩)
      · by_cases hc2 : c2_025 x < 0
        · exact h12b x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hDown, Or.inr (Or.inl hc2)⟩⟩)
        · by_cases hn4 : ⟪F.N 4, V012 x⟫ = 0
          · exact h12b x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hDown, Or.inr (Or.inr (Or.inl hn4))⟩⟩)
          · have hn4lt : ⟪F.N 4, V012 x⟫ < 0 := lt_of_le_of_ne hL2.1 hn4
            have hle := g6_mo1_V025 F hO hC (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
            by_cases hn4v : ⟪F.N 4, V025 x⟫ = 0
            · exact h12b x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hDown, Or.inr (Or.inr (Or.inr (Or.inl hn4v)))⟩⟩)
            · have hn4vlt : ⟪F.N 4, V025 x⟫ < 0 := lt_of_le_of_ne hle hn4v
              by_cases htie : LC025Tie x F
              · exact h12b x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hDown, Or.inr (Or.inr (Or.inr (Or.inr htie)))⟩⟩)
              · have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52 F hC) hR1.1
                exact v025_026_contra hCR hf1 hf5 hn4vlt hDown htie

private theorem g12_reduce {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (h12a : ChainTailG12_12a_rem') (h12b : ChainTailG12_12b_rem')
    (hCR : CoreRestDomain x F s t) (hFC' : ¬ FacetCellF (sym24 F))
    (hBox : (BoxL1 x F ∧ BoxR2 x F) ∨ (BoxL2 x F ∧ BoxR1 x F))
    (hFail126 : LC126Fail x F ∨ LC126Tie x F) : False := by
  rcases hBox with ⟨hL1, hR2⟩ | ⟨hL2, hR1⟩
  · rcases lt_or_ge ((-Gm x 0 1) - (-Gm x 1 2)) (Gm x 2 2 + (-Gm x 0 2)) with hlt | hle
    · exact g12a_reduce h12a hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, g12a_236_down_at_V4 hCR hR2 hlt⟩)
    · exact g12b_reduce h12b hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, g12b_126_up_at_V4 hCR hle⟩)
  · rcases lt_or_ge ((-Gm x 0 2) - (-Gm x 1 2)) (Gm x 1 1 + (-Gm x 0 1)) with hlt | hle
    · exact g12a_reduce h12a hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, g12a_236_down_at_V5 hCR hL2 hlt⟩)
    · have hO := hCR.1
      obtain ⟨hA, _, _, _⟩ := v012_pos_of_ob1 F hO
      have hdel_nonneg : 0 ≤ delta012 x := by dsimp only [delta012]; linarith
      have H := Minimality.T24.ResidueRows.facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
      have hN5 := n5_V025_pos_of_delta_nonneg F hO (O5_pos_of_cbar F (cbarIn_of_coreRestDomain hCR) H.p52)
        H.p52 hdel_nonneg
      exact g12b_reduce h12b hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hN5⟩)

private theorem g11b_reduce {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (h11b : ChainTailG11b_rem2') (hCR : CoreRestDomain x F s t) (hFC' : ¬ FacetCellF (sym24 F))
    (hL2 : BoxL2 x F) (hR2 : BoxR2 x F) (hFail126 : LC126Fail x F ∨ LC126Tie x F) : False := by
  have hDown := g11_236_down hCR hL2 hR2
  have hprod := O4O5_gt_bf F (cbarIn_of_coreRestDomain hCR)
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  have hb := yf_p41 F hC
  have hf := yf_p52 F hC
  have hO4 := O4_pos_of_cbar F hC hb
  have hO5 := O5_pos_of_cbar F hC hf
  obtain ⟨hA, hB, hM22, _⟩ := v012_pos_of_ob1 F hO
  obtain ⟨hA', hB', hM22', _⟩ := v012_pos_of_ob1 (sym24 F) hO'
  have hg00 : 0 < Gm x 0 0 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hg11 : 0 < Gm x 1 1 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hg22 : 0 < Gm x 2 2 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hu01 : 0 ≤ -Gm x 0 1 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.1
  have hu02 : 0 ≤ -Gm x 0 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.1
  have hu12 : 0 ≤ -Gm x 1 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.2
  have hM22g : 0 < Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2 := by linarith
  have hM11g : 0 < Gm x 0 0 * Gm x 2 2 - (-Gm x 0 2) ^ 2 := by
    have hs00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := rfl
    have hs11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
    have hs01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
    rw [hs00, hs11, hs01] at hM22'; linarith
  have hM00g : 0 < Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2 := by
    have h := (v126_pos_of_ob1 F hO).2.2.1; dsimp only [M00_126] at h; linarith
  have hG4 := G4_ob1_016_or_012_up hg00 hg11 hg22 hM00g hM11g hM22g hu01 hu02 hu12
    hb hf hO4 hO5 hprod.le
  have hup126 : 0 < ⟪F.N 5, V025 x⟫ ∨ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ := by
    rcases hG4 with ⟨_, h5⟩ | ⟨_, h4⟩
    · left
      have hN5 : ⟪F.N 5, V025 x⟫ = (-F.f 5 (x 0)) * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) := by
        rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          F.inner_sub 5 0 1, F.zero 5 1 (by decide), sub_zero,
          F.inner_sub 5 2 1, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self,
          F.inner_sub 5 6 1, F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_self]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      have ho5 : o5_of x = (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by rw [o5_of]
      have hpos : 0 < Yf x 5 2 * (A025 x * o5_of x + delta012 x) := by
        rw [ho5]; dsimp only [A025, delta012]
        have hmul : Yf x 5 2 * ((Gm x 1 1 + -Gm x 0 1) * ((Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2) +
            ((-Gm x 0 2) - (-Gm x 1 2))) =
            (Gm x 1 1 + (-Gm x 0 1)) * (Yf x 5 0 + Yf x 5 1 - 1) -
              Yf x 5 2 * ((-Gm x 1 2) - (-Gm x 0 2)) := by field_simp [hf.ne']; ring
        linarith
      rw [hN5]; exact mul_pos (neg_pos.mpr (F.neg 5 0 (by decide))) hpos
    · right
      have hN5' : ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ =
          (-(sym24 F).f 5 ((x ∘ pi24) 0)) *
            (Yf (x ∘ pi24) 5 2 * (A025 (x ∘ pi24) * o5_of (x ∘ pi24) + delta012 (x ∘ pi24))) := by
        rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          (sym24 F).inner_sub 5 0 1, (sym24 F).zero 5 1 (by decide), sub_zero,
          (sym24 F).inner_sub 5 2 1, (sym24 F).zero 5 2 (by decide), (sym24 F).zero 5 1 (by decide), sub_self,
          (sym24 F).inner_sub 5 6 1, (sym24 F).zero 5 6 (by decide), (sym24 F).zero 5 1 (by decide), sub_self]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      have hy := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
      have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
      have hpi_y : Yf (x ∘ pi24) 5 0 = Yf x 4 0 ∧ Yf (x ∘ pi24) 5 1 = Yf x 4 2 ∧
          Yf (x ∘ pi24) 5 2 = Yf x 4 1 := by
        have h4 := Minimality.Frame.frame_eq x 1 0 2 6 hy 4
        have h5' := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' 5
        have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
            Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 4) := by
          have h1x : (x ∘ pi24) 1 = x 1 := rfl
          have h5x : (x ∘ pi24) 5 = x 4 := rfl
          rw [h5x, h1x] at h5'; exact add_left_cancel (h5'.symm.trans h4)
        have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
            Matrix.mulVec (frameE x 1 0 2 6) (Yf x 4) := congrArg WithLp.ofLp hemb
        let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) 5 0, Yf (x ∘ pi24) 5 2, Yf (x ∘ pi24) 5 1]
        have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
            Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) := by
          ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
            Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
        have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hy
        have hzu : z = Yf x 4 := by
          have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
          simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
        exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩
      have hg01' : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
      have hg02' : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := rfl
      have hg11' : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
      have hg12' : Gm (x ∘ pi24) 1 2 = Gm x 2 1 := rfl
      have hs21 : Gm x 2 1 = Gm x 1 2 := by
        simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
      have ho5' : o5_of (x ∘ pi24) = (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by
        rw [o5_of, hpi_y.1, hpi_y.2.1, hpi_y.2.2]
      have hpos : 0 < Yf (x ∘ pi24) 5 2 * (A025 (x ∘ pi24) * o5_of (x ∘ pi24) + delta012 (x ∘ pi24)) := by
        rw [hpi_y.2.2, ho5']; dsimp only [A025, delta012]; rw [hg11', hg01', hg02', hg12', hs21]
        have hmul : Yf x 4 1 * ((Gm x 2 2 + -Gm x 0 2) * ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) +
            ((-Gm x 0 1) - (-Gm x 1 2))) =
            (Gm x 2 2 + (-Gm x 0 2)) * (Yf x 4 0 + Yf x 4 2 - 1) -
              Yf x 4 1 * ((-Gm x 1 2) - (-Gm x 0 1)) := by field_simp [hb.ne']; ring
        linarith
      rw [hN5']; exact mul_pos (neg_pos.mpr ((sym24 F).neg 5 0 (by decide))) hpos
  rcases hup126 with hf5 | hf5'
  · rcases lt_or_ge ⟪F.N 7, V025 x⟫ 0 with hd5 | hnd5
    · by_cases hc1 : c1_025 x < 0
      · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inl ⟨hf5, hd5, Or.inl hc1⟩)
      · by_cases hc2 : c2_025 x < 0
        · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inl ⟨hf5, hd5, Or.inr (Or.inl hc2)⟩)
        · by_cases hn4 : ⟪F.N 4, V012 x⟫ = 0
          · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inl ⟨hf5, hd5, Or.inr (Or.inr (Or.inl hn4))⟩)
          · have hn4lt : ⟪F.N 4, V012 x⟫ < 0 := lt_of_le_of_ne hL2.1 hn4
            have hle := g6_mo1_V025 F hO hC (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
            by_cases hn4v : ⟪F.N 4, V025 x⟫ = 0
            · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inl ⟨hf5, hd5, Or.inr (Or.inr (Or.inr (Or.inl hn4v)))⟩)
            · have hn4vlt : ⟪F.N 4, V025 x⟫ < 0 := lt_of_le_of_ne hle hn4v
              by_cases htie : LC025Tie x F
              · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inl ⟨hf5, hd5, Or.inr (Or.inr (Or.inr (Or.inr htie)))⟩)
              · have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' hf hR2.1
                exact v025_026_contra hCR hf1 hf5 hn4vlt hd5 htie
    · have hd4 : ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 := hDown.resolve_left (not_lt.mpr hnd5)
      rcases lt_or_ge 0 ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ with hf5' | hnf5'
      · by_cases hc1 : c1_025 (x ∘ pi24) < 0
        · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inr (Or.inl ⟨hf5', hd4, Or.inl hc1⟩))
        · by_cases hc2 : c2_025 (x ∘ pi24) < 0
          · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inl hc2)⟩))
          · by_cases hn4 : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0
            · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inr (Or.inl hn4))⟩))
            · have hn4lt : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hR2.1 hn4
              have hle := g6_mo1_V025 (sym24 F) hO' hC' (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
              by_cases hn4v : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ = 0
              · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inr (Or.inr (Or.inl hn4v)))⟩))
              · have hn4vlt : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hle hn4v
                by_cases htie : LC025Tie (x ∘ pi24) (sym24 F)
                · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inl hf5) (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inr (Or.inr (Or.inr htie)))⟩))
                · have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
                  have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
                  have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                    g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
                      (by rw [hsym4, hpi]; exact hL2.1)
                  exact v025_026_contra_pi24 hCR hFC' hf1' hf5' hn4vlt hd4 htie
      · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inl hf5)
          (Or.inr (Or.inr (Or.inl ⟨hf5, hnd5, hd4, hnf5'⟩)))
  · rcases lt_or_ge ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ 0 with hd4 | hnd4
    · by_cases hc1 : c1_025 (x ∘ pi24) < 0
      · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inr (Or.inl ⟨hf5', hd4, Or.inl hc1⟩))
      · by_cases hc2 : c2_025 (x ∘ pi24) < 0
        · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inl hc2)⟩))
        · by_cases hn4 : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0
          · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inr (Or.inl hn4))⟩))
          · have hn4lt : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hR2.1 hn4
            have hle := g6_mo1_V025 (sym24 F) hO' hC' (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
            by_cases hn4v : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ = 0
            · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inr (Or.inr (Or.inl hn4v)))⟩))
            · have hn4vlt : ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ < 0 := lt_of_le_of_ne hle hn4v
              by_cases htie : LC025Tie (x ∘ pi24) (sym24 F)
              · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inr (Or.inl ⟨hf5', hd4, Or.inr (Or.inr (Or.inr (Or.inr htie)))⟩))
              · have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
                have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
                have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                  g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
                    (by rw [hsym4, hpi]; exact hL2.1)
                exact v025_026_contra_pi24 hCR hFC' hf1' hf5' hn4vlt hd4 htie
    · have hd5 : ⟪F.N 7, V025 x⟫ < 0 := hDown.resolve_right (not_lt.mpr hnd4)
      rcases lt_or_ge 0 ⟪F.N 5, V025 x⟫ with hf5 | hnf5
      · by_cases hc1 : c1_025 x < 0
        · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inl ⟨hf5, hd5, Or.inl hc1⟩)
        · by_cases hc2 : c2_025 x < 0
          · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inl ⟨hf5, hd5, Or.inr (Or.inl hc2)⟩)
          · by_cases hn4 : ⟪F.N 4, V012 x⟫ = 0
            · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inl ⟨hf5, hd5, Or.inr (Or.inr (Or.inl hn4))⟩)
            · have hn4lt : ⟪F.N 4, V012 x⟫ < 0 := lt_of_le_of_ne hL2.1 hn4
              have hle := g6_mo1_V025 F hO hC (not_lt.mp hc1) (not_lt.mp hc2) hn4lt
              by_cases hn4v : ⟪F.N 4, V025 x⟫ = 0
              · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inl ⟨hf5, hd5, Or.inr (Or.inr (Or.inr (Or.inl hn4v)))⟩)
              · have hn4vlt : ⟪F.N 4, V025 x⟫ < 0 := lt_of_le_of_ne hle hn4v
                by_cases htie : LC025Tie x F
                · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inr hf5') (Or.inl ⟨hf5, hd5, Or.inr (Or.inr (Or.inr (Or.inr htie)))⟩)
                · have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' hf hR2.1
                  exact v025_026_contra hCR hf1 hf5 hn4vlt hd5 htie
      · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hprod (Or.inr hf5')
          (Or.inr (Or.inr (Or.inr ⟨hf5', hnd4, hd5, hnf5⟩)))

/-- Assembles `CoreRest` from the `HT237` leaves (`ChainTailG10DU_leaf`, `ChainTailG11b_rem2'`,
`ChainTailG12_12a_rem'`, `ChainTailG12_12b_rem'`, `ChainTailG13_leaf`), passing `¬ FacetCellF (sym24 F)`
to every leaf (`HT237 note`). -/
public theorem coreRest_of_tails''''
    (hG10DU : ChainTailG10DU_leaf) (hG11b : ChainTailG11b_rem2')
    (hG12a : ChainTailG12_12a_rem') (hG12b : ChainTailG12_12b_rem')
    (hG13 : ChainTailG13_leaf) :
    CoreRest := by
  intro x F hO hH hL hF s t hs ht hx3 hCarved
  have hCR : CoreRestDomain x F s t := ⟨hO, hH, hL, hF, hs, ht, hx3, hCarved⟩
  by_cases hLex : Gen.LexAny F
  · exact Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F) hLex
  · by_cases hLex' : Gen.LexAny (sym24 F)
    · exact Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F) (lexAny_sym F hLex')
    · by_cases hFC' : FacetCellF (sym24 F)
      · refine isRupert_of_comp_pi24 ?_
        obtain ⟨tf, uf, htf, hnb⟩ := hFC'
        let fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ := fun i =>
          { toFun := fun v => (sym24 F).f i v
            linear := (innerSL ℝ ((sym24 F).N i)).toLinearMap
            map_vadd' := fun p v => by
              have h1 := (sym24 F).hN i (v +ᵥ p) p
              simp only [vadd_eq_add, add_sub_cancel_right] at h1
              change (sym24 F).f i (v + p) = ⟪(sym24 F).N i, v⟫ + (sym24 F).f i p
              linarith }
        exact isRupert_of_facetCell24 fs
          (fun i j => ⟨(sym24 F).zero i j, (sym24 F).neg i j⟩) ⟨tf, uf, htf, hnb⟩
      · exfalso
        have hC := hH.1.1
        have hFC : ¬ FacetCellF F := hH.1.2.1
        have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
        have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
        have hx3' := hx3_pi24 hx3
        have hFail012 : LC012Fail x F ∨ LC012Tie x F := by
          rcases lc012_or_fail_core hO hs ht hx3 hFC with h1 | h1 | h1 | h1
          · exact absurd h1 hL
          · exact absurd h1 hLex
          · exact Or.inl h1
          · exact Or.inr h1
        have hFail012' : LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F) := by
          rcases lc012_or_fail_core hO' ht hs hx3' hFC' with h1 | h1 | h1 | h1
          · exact absurd (lcTriAny_sym F h1) hL
          · exact absurd h1 hLex'
          · exact Or.inl h1
          · exact Or.inr h1
        have hFail126 : LC126Fail x F ∨ LC126Tie x F := by
          rcases lc126_or_fail_core hO hs ht hx3 with h1 | h1 | h1
          · exact absurd h1 hL
          · exact Or.inl h1
          · exact Or.inr h1
        obtain ⟨hUU, hUU'⟩ := chainGlueG0a_of_not_fc' hCR hFC'
        obtain ⟨hBoxL, hBoxR⟩ := G1_joint_box_split hUU hUU'
        rcases hBoxL with hL1 | hL2 | hL3
        · rcases hBoxR with hR1 | hR2 | hR3
          · by_cases ha : 1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1
            · by_cases ha' : 1 < Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 1 ∧
                  1 < Yf (x ∘ pi24) 3 0 + Yf (x ∘ pi24) 3 1
              · have hL1a : BoxL1a x F := ⟨hL1, ha⟩
                have hR1a : BoxR1a x F := ⟨hR1, ha'⟩
                have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
                have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
                rcases le_or_gt ⟪F.N 2, V126 x⟫ 0 with h2le | h2gt
                · have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52 F hC) hR1a.1.1
                  have hf5 : 0 < ⟪F.N 5, V025 x⟫ := g9a_126_up_at_V5 F hO hC (yf_p52 F hC) h2le
                  have hFail025 : LC025Fail x F ∨ LC025Tie x F := by
                    rcases G0c_lc025_or_fail hO hs ht hx3 hFC hf1 hf5 with h1 | h1 | h1 | h1
                    · exact absurd h1 hL
                    · exact absurd h1 hLex
                    · exact Or.inl h1
                    · exact Or.inr h1
                  exact g10DU_reduce hG10DU hCR hFC' hL1a hR1a hFail126 (Or.inl ⟨h2le, hFail025⟩)
                · rcases le_or_gt ⟪F.N 4, V126 x⟫ 0 with h4le | h4gt
                  · have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                      g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
                        (by rw [hsym4, hpi]; exact hL1a.1.1)
                    have hf5' : 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ := g9a_126_up_at_V4 F hO hC (yf_p41 F hC) h4le
                    have hFail046 : LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F) := by
                      rcases G0c_lc046_or_fail hO' hs ht hx3 hFC' hf1' hf5' with h1 | h1 | h1 | h1
                      · exact absurd (lcTriAny_sym F h1) hL
                      · exact absurd h1 hLex'
                      · exact Or.inl h1
                      · exact Or.inr h1
                    exact g10DU_reduce hG10DU hCR hFC' hL1a hR1a hFail126 (Or.inr ⟨h4le, hFail046⟩)
                  · exact lc126_uu_empty F hO hC ⟨h2gt, h4gt⟩
              · exact g13_reduce hG13 hCR hFC' (Or.inr (Or.inr (Or.inr ⟨hR1, ha'⟩))) hFail012 hFail012' hFail126
            · exact g13_reduce hG13 hCR hFC' (Or.inr (Or.inr (Or.inl ⟨hL1, ha⟩))) hFail012 hFail012' hFail126
          · exact g12_reduce hG12a hG12b hCR hFC' (Or.inl ⟨hL1, hR2⟩) hFail126
          · exact g13_reduce hG13 hCR hFC' (Or.inr (Or.inl hR3)) hFail012 hFail012' hFail126
        · rcases hBoxR with hR1 | hR2 | hR3
          · exact g12_reduce hG12a hG12b hCR hFC' (Or.inr ⟨hL2, hR1⟩) hFail126
          · exact g11b_reduce hG11b hCR hFC' hL2 hR2 hFail126
          · exact g13_reduce hG13 hCR hFC' (Or.inr (Or.inl hR3)) hFail012 hFail012' hFail126
        · exact g13_reduce hG13 hCR hFC' (Or.inl hL3) hFail012 hFail012' hFail126

end Minimality.ChainTails4
