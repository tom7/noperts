module

public import Minimality.HB
public import Minimality.A48b

@[expose] public section

set_option autoImplicit false

/-!
# A51: Astra A51 secs. 2-3, a new split of the root leaf `Res236W` by the two K3 signs
Proved here: (1) `N5.Z < 0` at a K3 view forces `N2.Z < 0 ∧ N4.Z < 0`; (4) the wrapper `res236W_of_K3`.
NOT proved here (taken as the named hypotheses `BothGoodRed`, `OneGoodRed`): secs. 2b-2d and 3.
-/

namespace Minimality.A51

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym

variable {x : Fin 7 → ℝ³}

/-! ## (1) the pencil decomposition -/

/-- A view with `N5.Y = N7.Y = 0` tying `2` and `6` (equal depths on `x2-x1`, `x6-x1`) vanishes. -/
theorem Y_zero (F : S0xFac 9 s0x_S24 x) (Y : ℝ³) (n5 : ⟪F.N 5, Y⟫ = 0) (n7 : ⟪F.N 7, Y⟫ = 0)
    (tie : ⟪x 6 - x 1, Y⟫ = ⟪x 2 - x 1, Y⟫) : Y = 0 := by
  obtain ⟨α, β, γ, rfl⟩ := Res236K.exists_cap F Y
  have hx := Minimality.H24.SAT.inj_of_fac F
  rw [Res236K.inner_cap5] at n5
  rw [Res236K.inner_cap7] at n7
  have hf5 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have hκ : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  have hα : α = 0 := by
    rcases mul_eq_zero.1 n5 with h | h
    · exact h
    · exact absurd h hf5.ne
  have hβγ : γ = -β := by
    have := (mul_eq_zero.1 n7).resolve_left hκ.ne'
    rw [hα] at this; linarith
  have hne : x 2 - x 6 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  have hpos : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 hne
  have e : β * ⟪x 2 - x 6, x 2 - x 6⟫ = 0 := by
    simp only [capView, inner_add_right, real_inner_smul_right] at tie
    rw [hα, hβγ] at tie
    have h26 : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    have key : ∀ u v : ℝ³, ⟪u - v, u - v⟫ = ⟪u, u⟫ - ⟪u, v⟫ - ⟪v, u⟫ + ⟪v, v⟫ := by
      intro u v; simp only [inner_sub_left, inner_sub_right]; ring
    rw [h26, key]
    linear_combination (-1 : ℝ) * tie
  have hβ : β = 0 := (mul_eq_zero.1 e).resolve_right hpos.ne'
  simp [capView, hα, hβ, hβγ]

theorem n5_V126 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, V126 x⟫ = 0 := by
  rw [V126_cap, Res236K.inner_cap5]; ring

theorem n7_V126_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : 0 < ⟪F.N 7, V126 x⟫ := by
  obtain ⟨hA, hB, -, -⟩ := v126_pos_of_ob1 F hO
  have hκ : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  rw [V126_cap, Res236K.inner_cap7]
  have : 0 < A126 x + B126 x := by linarith
  nlinarith [mul_pos hκ this]

theorem tie_V126 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : ⟪x 6 - x 1, V126 x⟫ = ⟪x 2 - x 1, V126 x⟫ := by
  obtain ⟨-, -, hM, -⟩ := v126_pos_of_ob1 F hO
  obtain ⟨h2, h6, -⟩ := h126_260 F hM.ne'
  unfold h126 at h2 h6
  rw [div_eq_one_iff_eq hM.ne'] at h2 h6
  rw [h2, h6]

/-- **(1)** `N5.Z < 0` at a K3 view (`z2 = z6 = 1`, `z0 = H5`) gives `N2.Z < 0` and `N4.Z < 0`:
`Z = a W + c V126` with `W = -V236`, `a, c > 0`.  (No `N3`, `N8` hypothesis; the N8 tie is irrelevant.) -/
theorem n2n4_neg_at_K3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) (hZ2 : ⟪x 2 - x 1, Z⟫ = 1)
    (hZ6 : ⟪x 6 - x 1, Z⟫ = 1) (n5 : ⟪F.N 5, Z⟫ < 0) :
    ⟪F.N 2, Z⟫ < 0 ∧ ⟪F.N 4, Z⟫ < 0 := by
  have hO : OB1 x := hCR.1
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have HR := Wire60.holeRows_of_qr hCR hq hr
  have hS := Wire60.sig6_V236_le F hO HR (by rw [← Wire60.yq F]; exact hq) (by rw [← Wire60.yr F]; exact hr)
  have n7Z := K3Common.n7_cell1 F hC.2.2.1 hs ht hx3 hR.2.2 Z hZ0 hZ2 hZ6
  have hperp7 : ⟪F.N 7, footVec (x 2) (x 6) (x 3)⟫ = 0 :=
    footVec_perp (kfacet_perp F (by decide) (by decide)) (kfacet_perp F (by decide) (by decide))
  obtain ⟨hCt, -⟩ := Res236K.foot_facts F
  set W : ℝ³ := -footVec (x 2) (x 6) (x 3) with hW
  have n5W : ⟪F.N 5, W⟫ < 0 := by rw [hW, inner_neg_right]; linarith [hS.2.2.1]
  have n2W : ⟪F.N 2, W⟫ < 0 := by rw [hW, inner_neg_right]; linarith [hR.1]
  have n4W : ⟪F.N 4, W⟫ < 0 := by rw [hW, inner_neg_right]; linarith [hR.2.1]
  have n7W : ⟪F.N 7, W⟫ = 0 := by rw [hW, inner_neg_right, hperp7, neg_zero]
  have tW : ⟪x 6 - x 1, W⟫ = ⟪x 2 - x 1, W⟫ := by rw [hW, inner_neg_right, inner_neg_right, hCt]
  have n7V := n7_V126_pos F hO
  obtain ⟨n2V, n4V⟩ := A46.n2n4_neg F hCR hq hr hR
  set a : ℝ := ⟪F.N 5, Z⟫ / ⟪F.N 5, W⟫ with ha
  set c : ℝ := ⟪F.N 7, Z⟫ / ⟪F.N 7, V126 x⟫ with hc
  have ha0 : 0 < a := div_pos_of_neg_of_neg n5 n5W
  have hc0 : 0 < c := div_pos n7Z n7V
  have hY : Z - a • W - c • V126 x = 0 := by
    refine Y_zero F _ ?_ ?_ ?_
    · simp only [inner_sub_right, real_inner_smul_right, n5_V126]
      have : a * ⟪F.N 5, W⟫ = ⟪F.N 5, Z⟫ := div_mul_cancel₀ _ n5W.ne
      linarith
    · simp only [inner_sub_right, real_inner_smul_right, n7W]
      have : c * ⟪F.N 7, V126 x⟫ = ⟪F.N 7, Z⟫ := div_mul_cancel₀ _ n7V.ne'
      linarith
    · simp only [inner_sub_right, real_inner_smul_right]
      rw [hZ2, hZ6, tW, tie_V126 F hO]
  have hZe : Z = a • W + c • V126 x := by linear_combination (norm := module) hY
  rw [hZe, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right]
  exact ⟨by nlinarith [mul_neg_of_pos_of_neg ha0 n2W, mul_neg_of_pos_of_neg hc0 n2V],
    by nlinarith [mul_neg_of_pos_of_neg ha0 n4W, mul_neg_of_pos_of_neg hc0 n4V]⟩

/-! ## (4) the wrapper -/

/-- The K3 height `H_j = (1 - b_j - c_j) / a_j`. -/
noncomputable def H5h (x : Fin 7 → ℝ³) (j : Fin 7) : ℝ := (1 - oblX2 x j - oblX6 x j) / oblX0 x j

/-- `Z` is the pencil view of height `H_j` (depths `(H_j, 1, 1)` on `A, B, C`). -/
def IsView (x : Fin 7 → ℝ³) (j : Fin 7) (Z : ℝ³) : Prop :=
  ⟪x 0 - x 1, Z⟫ = H5h x j ∧ ⟪x 2 - x 1, Z⟫ = 1 ∧ ⟪x 6 - x 1, Z⟫ = 1

/-- The context of `Wire60.Res236W` (before the A20 comparisons, which are not used). -/
def Ctx (B : Wire60.BoxP) (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  CoreRestDomain x F s t ∧ B x F ∧ Yf x 3 1 ≤ 1 ∧ Yf x 3 2 ≤ 1 ∧ U36g.Residue236 F

/-- **`SimTie`**: both K3 signs good and tied: `H4 = H5`, `N3.Z = 0` (so `a = d > 1`, `b + c = e + f`)
with `N6, N8 > 0` at `Z`. -/
def SimTie (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (Z : ℝ³) : Prop :=
  ⟪F.N 5, Z⟫ < 0 ∧ H5h x 4 = H5h x 5 ∧ ⟪F.N 3, Z⟫ = 0 ∧ oblX0 x 4 = oblX0 x 5 ∧ 1 < oblX0 x 5 ∧
    oblX2 x 4 + oblX6 x 4 = oblX2 x 5 + oblX6 x 5 ∧ 0 < ⟪F.N 6, Z⟫ ∧ 0 < ⟪F.N 8, Z⟫

/-- One-sided residue, orientation `5` good: Astra (13) (`N3 V126 >= 0` included). -/
def OneData5 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (Z5 : ℝ³) : Prop :=
  H5h x 4 ≤ h126 x 0 ∧ h126 x 0 < H5h x 5 ∧ 0 ≤ ⟪F.N 3, V126 x⟫ ∧ ⟪F.N 5, Z5⟫ < 0 ∧ 0 < ⟪F.N 3, Z5⟫ ∧
    ⟪F.N 6, Z5⟫ ≤ 0 ∧ ⟪F.N 6, V126 x⟫ < 0 ∧ 0 < ⟪F.N 8, V126 x⟫

/-- Mirror of `OneData5` (orientation `4` good; facets `6 <-> 8`). -/
def OneData4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (Z4 : ℝ³) : Prop :=
  H5h x 5 ≤ h126 x 0 ∧ h126 x 0 < H5h x 4 ∧ 0 ≤ ⟪F.N 3, V126 x⟫ ∧ ⟪F.N 5, Z4⟫ < 0 ∧ 0 < ⟪F.N 3, Z4⟫ ∧
    ⟪F.N 8, Z4⟫ ≤ 0 ∧ ⟪F.N 8, V126 x⟫ < 0 ∧ 0 < ⟪F.N 6, V126 x⟫

/-- Residue of sec. 2c: both K3 signs good and tied. -/
def SimTieRes (B : Wire60.BoxP) : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), Ctx B x F s t → ∀ Z : ℝ³,
    IsView x 5 Z → SimTie x F Z → False

/-- One-sided residue (sec. 3, up to reflection). -/
def OneSidedRes (B : Wire60.BoxP) : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), Ctx B x F s t → ∀ Z : ℝ³,
    (IsView x 5 Z ∧ OneData5 x F Z) ∨ (IsView x 4 Z ∧ OneData4 x F Z) → False

/-- Both-bad residue: both K3 signs fail (`N5.Z4, N5.Z5 >= 0`), `N3.V126 >= 0`, and at `Z` of height
`max (H4, H5)` the ordered closer's `N3.Z < 0` fails. -/
def BothBadRes (B : Wire60.BoxP) : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), Ctx B x F s t → ∀ Z4 Z5 Zm : ℝ³,
    IsView x 4 Z4 → IsView x 5 Z5 → 0 ≤ ⟪F.N 5, Z4⟫ → 0 ≤ ⟪F.N 5, Z5⟫ → 0 ≤ ⟪F.N 3, V126 x⟫ →
    ⟪x 0 - x 1, Zm⟫ = max (H5h x 4) (H5h x 5) → ⟪x 2 - x 1, Zm⟫ = 1 → ⟪x 6 - x 1, Zm⟫ = 1 →
    0 ≤ ⟪F.N 5, Zm⟫ → 0 ≤ ⟪F.N 3, Zm⟫ → False

/-- Reduction of secs. 2b-2d (NOT formalized; hand proof in Astra A51): both K3 signs good give `LexAny`,
`SplitAny` or `SimTie`. -/
def BothGoodRed (B : Wire60.BoxP) : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), Ctx B x F s t → ∀ Z4 Z5 : ℝ³,
    IsView x 4 Z4 → IsView x 5 Z5 → ⟪F.N 5, Z4⟫ < 0 → ⟪F.N 5, Z5⟫ < 0 →
    Gen.LexAny F ∨ Gen.SplitAny F ∨ SimTie x F Z5

/-- Reduction of sec. 3 (NOT formalized): exactly one K3 sign good gives `LexAny` or the one-sided data. -/
def OneGoodRed (B : Wire60.BoxP) : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), Ctx B x F s t → ∀ Z4 Z5 : ℝ³,
    IsView x 4 Z4 → IsView x 5 Z5 →
    (⟪F.N 5, Z5⟫ < 0 → 0 ≤ ⟪F.N 5, Z4⟫ → Gen.LexAny F ∨ OneData5 x F Z5) ∧
    (⟪F.N 5, Z4⟫ < 0 → 0 ≤ ⟪F.N 5, Z5⟫ → Gen.LexAny F ∨ OneData4 x F Z4)

theorem res236W_of_K3 (B : Wire60.BoxP) (hBothRed : BothGoodRed B) (hOneRed : OneGoodRed B)
    (hSim : SimTieRes B) (hOne : OneSidedRes B) (hBad : BothBadRes B)
    (hB : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → B x F →
      Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F →
      0 < ⟪F.N 7, x 4 - x 0⟫ ∧ 0 < ⟪F.N 7, x 5 - x 0⟫) :
    Wire60.Res236W B := by
  intro x F s t hCR hb hq hr hR _ _
  have ctx : Ctx B x F s t := ⟨hCR, hb, hq, hr, hR⟩
  have hLex : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hSpl : ¬ Gen.SplitAny F := A48b.noSplit_of_dom F hCR
  obtain ⟨Z5, hZ50, hZ52, hZ56⟩ := K3Common.exists_Z F
  have v5 : IsView x 5 Z5 := ⟨hZ50, hZ52, hZ56⟩
  obtain ⟨Z4, a4, b4, c4⟩ := Res236K.exists_view (det3_e026_ne F) (H5h x 4) 1 1
  have v4 : IsView x 4 Z4 := ⟨a4, b4, c4⟩
  by_cases h5 : ⟪F.N 5, Z5⟫ < 0
  · by_cases h4 : ⟪F.N 5, Z4⟫ < 0
    · rcases hBothRed x F s t ctx Z4 Z5 v4 v5 h4 h5 with h | h | h
      · exact hLex h
      · exact hSpl h
      · exact hSim x F s t ctx Z5 v5 h
    · push Not at h4
      rcases (hOneRed x F s t ctx Z4 Z5 v4 v5).1 h5 h4 with h | h
      · exact hLex h
      · exact hOne x F s t ctx Z5 (Or.inl ⟨v5, h⟩)
  push Not at h5
  by_cases hV : ⟪F.N 3, V126 x⟫ < 0
  · rcases A46.closer_neg_n3 F hCR hq hr hR Z5 hZ50 hZ52 hZ56 h5 hV with h | h
    · exact hLex h
    · exact hCR.2.1.1.2.1 h
  push Not at hV
  by_cases h4 : ⟪F.N 5, Z4⟫ < 0
  · rcases (hOneRed x F s t ctx Z4 Z5 v4 v5).2 h4 h5 with h | h
    · exact hLex h
    · exact hOne x F s t ctx Z4 (Or.inr ⟨v4, h⟩)
  push Not at h4
  obtain ⟨hB4, hB5⟩ := hB x F s t hCR hb hq hr hR
  obtain ⟨Zm, hZm0, hZm2, hZm6⟩ : ∃ Zm : ℝ³, ⟪x 0 - x 1, Zm⟫ = max (H5h x 4) (H5h x 5) ∧
      ⟪x 2 - x 1, Zm⟫ = 1 ∧ ⟪x 6 - x 1, Zm⟫ = 1 := by
    obtain ⟨Zm, a, b, c⟩ := Res236K.exists_view (det3_e026_ne F) (max (H5h x 4) (H5h x 5)) 1 1
    exact ⟨Zm, a, b, c⟩
  have hm5 : 0 ≤ ⟪F.N 5, Zm⟫ := by
    rcases le_total (H5h x 4) (H5h x 5) with h | h
    · have : Zm = Z5 := by
        have e : Zm - Z5 = 0 := by
          refine eq_zero_of_inner3 (det3_e026_ne F) ?_ ?_ ?_
          · rw [inner_sub_right, hZm0, max_eq_right h, hZ50]; unfold H5h; ring
          · rw [inner_sub_right, hZm2, hZ52]; ring
          · rw [inner_sub_right, hZm6, hZ56]; ring
        exact sub_eq_zero.1 e
      rw [this]; exact h5
    · have : Zm = Z4 := by
        have e : Zm - Z4 = 0 := by
          refine eq_zero_of_inner3 (det3_e026_ne F) ?_ ?_ ?_
          · rw [inner_sub_right, hZm0, max_eq_left h, a4]; ring
          · rw [inner_sub_right, hZm2, b4]; ring
          · rw [inner_sub_right, hZm6, c4]; ring
        exact sub_eq_zero.1 e
      rw [this]; exact h4
  by_cases hc : ⟪F.N 3, Zm⟫ < 0
  · exact hLex (A46b.ordered_closer_gen F hCR hq hr hR hB4 hB5 Zm (hZm0 ▸ le_max_right _ _)
      hZm2 hZm6 hm5 hc hV (hZm0 ▸ le_max_left _ _))
  · push Not at hc
    exact hBad x F s t ctx Z4 Z5 Zm v4 v5 h4 h5 hV hZm0 hZm2 hZm6 hm5 hc

end Minimality.A51
