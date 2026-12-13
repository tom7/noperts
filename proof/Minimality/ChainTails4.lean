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

end Minimality.ChainTails4
