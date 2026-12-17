module

public import Minimality.A635
public import Minimality.A8
public import Minimality.Lem256
public import Minimality.B17S5
public import Minimality.O38Pencil
public import Minimality.LC126Red
public import Minimality.ResidueRows

@[expose] public section

set_option autoImplicit false

/-!
# A46: Astra A46 on `Res236W` (Cell 1), sections 1 and 2 (hand proofs formalized)

1. the Gram exceptions `j > X+i+k`, `i > Y+j+k` are impossible (A8.pkg2 caps + HoleRows), so
   `N2.V126 < 0 ∧ N4.V126 < 0` (`n2n4_neg`);
2. with `N5.Z >= 0` (K3 failed): `1 <= h126 5`, `1 < h126 3`, neither alternation (`not_altA`, `not_altB`);
3. the tie-safe closer when `N3.V126 < 0`: `pencil_closer` (`Gen.LexAny F ∨ FacetCellF F`), view
   `V126 + eps P0 + eps^2 T` (lex triple `(V126, P0, T)`), all signs of facets 6, 8 and all depth ties.
-/

namespace Minimality.A46

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym

variable {x : Fin 7 → ℝ³}

/-! ### 1. Gram exceptions -/

theorem cap_pure {p q r g X i j k w m : ℝ} (hp : 0 < p) (hg : 0 < g) (hr : 0 ≤ r) (hi : 0 ≤ i)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hD : 0 < g * X - i ^ 2) (hq : q ≤ 1) (hpw : p * w = q + r - 1)
    (hm : m = ((X + i) * j + (g + i) * k) / (g * X - i ^ 2)) (hcap : 1 < p + q - r * m) :
    w * j < g := by
  have h1 : j / g ≤ m := by
    rw [hm, div_le_div_iff₀ hg hD]
    nlinarith [mul_nonneg (mul_nonneg hg.le hi) hj, mul_nonneg (sq_nonneg i) hj,
      mul_nonneg (mul_nonneg hg.le (add_nonneg hg.le hi)) hk]
  have h2 := mul_le_mul_of_nonneg_left h1 hr
  have h3 : r * j / g < p := by rw [mul_div_assoc]; linarith
  have h4 : r * j < p * g := (div_lt_iff₀ hg).1 h3
  have h5 : p * w ≤ r := by linarith
  have h6 : p * w * j ≤ r * j := mul_le_mul_of_nonneg_right h5 hj
  have h7 : p * (w * j) < p * g := by nlinarith
  exact lt_of_mul_lt_mul_left h7 hp.le

theorem a46_gram (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < Gm x 1 1 ∧ 0 < Gm x 0 0 ∧ Gm x 0 1 ≤ 0 ∧ Gm x 0 2 ≤ 0 ∧ Gm x 1 2 ≤ 0 := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have g11 : 0 < Gm x 1 1 := by simpa [Gm, frameGram] using real_inner_self_pos.mpr h21
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  have g00 : 0 < Gm x 0 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h g11.le, sq_nonneg (Gm x 0 1)]
  exact ⟨g11, g00, by simpa [Gm, frameGram] using hO.1, by simpa [Gm, frameGram] using hO.2.1,
    by simpa [Gm, frameGram] using hO.2.2⟩

/-- First strict cap bound `w j < g` (`A8.pkg2`). -/
theorem cap_first {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) {w : ℝ}
    (hw : Yf x 3 0 * w = Yf x 3 1 + Yf x 3 2 - 1) : w * (-Gm x 0 2) < Gm x 0 0 := by
  have hO : OB1 x := hCR.1
  have P := (A8.pkg2 hCR hr).2.2.1
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F hO
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  rw [h012_eq F hM22] at P
  have y := TailK1aClose.yf_obl F 3
  have hp : 0 < Yf x 3 0 := by rw [y.1]; exact p3_pos F
  have hr0 : 0 ≤ Yf x 3 2 := by
    rw [y.2.2]; exact ((M4.type24OfFac F).X6_pos (v := 3) (by decide)).le
  refine cap_pure (X := Gm x 1 1) (i := -Gm x 0 1) (k := -Gm x 1 2) (m := mu012 x) hp g00 hr0
    (by linarith) (by linarith) (by linarith) ?_ hq hw ?_ P
  · nlinarith [hM, neg_sq (Gm x 0 1)]
  · rw [mu012_eq]; congr 1; ring

theorem gm_pi24_00' (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := by
  simp [Gm, frameGram, pi24]
theorem gm_pi24_02' (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := by
  simp [Gm, frameGram, pi24]

/-- Second strict cap bound `w i < g` (mirror). -/
theorem cap_second {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) {w : ℝ}
    (hw : Yf x 3 0 * w = Yf x 3 1 + Yf x 3 2 - 1) : w * (-Gm x 0 1) < Gm x 0 0 := by
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have hCR' := G13Assembly2.coreRest_mirror hCR hR
  obtain ⟨y30, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have := cap_first hCR' (by rw [y31]; exact hr) (by rw [y32]; exact hq) (w := w)
    (by rw [y30, y31, y32]; linarith)
  rwa [gm_pi24_02', gm_pi24_00'] at this

/-- **(1)** Both Gram exceptions are impossible, so `N2.V126 < 0` and `N4.V126 < 0`
(with strict slack: `j < X + i`, `i < Y + j`). -/
theorem n2n4_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) :
    ⟪F.N 2, V126 x⟫ < 0 ∧ ⟪F.N 4, V126 x⟫ < 0 := by
  have hO : OB1 x := hCR.1
  have HR := Wire60.holeRows_of_qr hCR hq hr
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have e3 : Yf x 3 0 * omega3 x = Yf x 3 1 + Yf x 3 2 - 1 := by
    have y := TailK1aClose.yf_obl F 3
    rw [y.1, y.2.1, y.2.2]; linarith [(M4.type24OfFac F).eq3]
  have c1 := cap_first hCR hq hr e3
  have c2 := cap_second hCR hq hr e3
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F hO
  have r0 := HR.1
  have r2 := HR.2.2.1
  have hj : Gm x 0 1 ≤ Gm x 1 1 - Gm x 1 2 + Gm x 0 2 := by
    have : -Gm x 0 2 < Gm x 1 1 + -Gm x 0 1 := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg hw.le (sub_nonneg.2 h)]
    linarith
  have hi : Gm x 0 2 ≤ Gm x 2 2 - Gm x 1 2 + Gm x 0 1 := by
    have : -Gm x 0 1 < Gm x 2 2 + -Gm x 0 2 := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg hw.le (sub_nonneg.2 h)]
    linarith
  exact ⟨n2_V126_neg F hCR hq hr hR hj, n4_V126_neg F hCR hq hr hR hi⟩

/-! ### 2. the K3-failed sign: `h5 >= 1`, `h3 > 1`, no alternation -/

/-- `N5.Z >= 0` for the pencil view `Z` with `z2 = z6 = 1`, `z0 = H5` gives `1 <= h126 5` (statement (3)). -/
theorem h5_ge_one (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5)
    (h2 : ⟪x 2 - x 1, Z⟫ = 1) (h6 : ⟪x 6 - x 1, Z⟫ = 1) (hK3 : 0 ≤ ⟪F.N 5, Z⟫) :
    1 ≤ h126 x 5 := by
  obtain ⟨-, -, hM, -⟩ := v126_pos_of_ob1 F hO
  obtain ⟨α, β, γ, hZ⟩ := Res236K.exists_cap F Z
  have hid := Z_identity x α β γ (hZ ▸ h2) (hZ ▸ h6)
  rw [← hZ] at hid
  have hα : α ≤ 0 := by
    rw [hZ, Res236K.inner_cap5] at hK3
    by_contra hn
    push Not at hn
    nlinarith [F.neg 5 0 (by decide), mul_pos hn (neg_pos.2 (F.neg 5 0 (by decide)))]
  have hp5 : 0 < oblX0 x 5 := (M4.type24OfFac F).X0_pos (v := 5) (by decide)
  have hD := det_Gm_pos F
  have hz5 : ⟪x 5 - x 1, Z⟫ = 1 := by
    rw [Res236K.hrep' F 5]
    simp only [capView, inner_add_left, real_inner_smul_left]
    rw [hZ0, h2, h6]
    field_simp
    ring
  have hi := congrArg (fun v => ⟪x 5 - x 1, v⟫) hid
  simp only [inner_smul_right, inner_add_right, hz5, inner_obl_P0 F 5] at hi
  have hh : h126 x 5 = ⟪x 5 - x 1, V126 x⟫ / M00_126 x := rfl
  rw [hh, le_div_iff₀ hM]
  nlinarith [mul_nonneg (neg_nonneg.2 hα) (mul_pos hp5 hD).le]

/-- `h3 > 1` from `h5 >= 1` (strict support of `236` at vertex 5). -/
theorem h126_three_gt_one (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (h5 : 1 ≤ h126 x 5) : 1 < h126 x 3 := by
  obtain ⟨-, -, hM, -⟩ := v126_pos_of_ob1 F hO
  have e3 := h126_eq F hM.ne' 3
  have e5 := h126_eq F hM.ne' 5
  have y3 := TailK1aClose.yf_obl F 3
  have y5 := TailK1aClose.yf_obl F 5
  rw [y3.1, y3.2.1, y3.2.2] at e3
  rw [y5.1, y5.2.1, y5.2.2] at e5
  have ac := Res236K.apex_c F (y := 5) (by decide)
  have hd : 0 < oblX0 x 5 := (M4.type24OfFac F).X0_pos (v := 5) (by decide)
  have hp : 0 < oblX0 x 3 := p3_pos F
  have eq3 := (M4.type24OfFac F).eq3
  have hmu : mu126 x < omega3 x := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h hd.le]
  rw [e3]
  nlinarith [mul_lt_mul_of_pos_left hmu hp]

theorem not_both_ge (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h5 : 1 ≤ h126 x 5)
    (c4 : h126 x 3 ≤ h126 x 4) (c5 : h126 x 3 ≤ h126 x 5) : False := by
  obtain ⟨-, -, hM, hmu⟩ := v126_pos_of_ob1 F hO
  have H := T24.ResidueRows.facts_of_fac F hs ht hx3
  have h02 := h126_260 F hM.ne'
  have hL := h126_L F hM.ne' hx3
  have h3 := h126_three_gt_one F hO h5
  have hL' : h126 x 3 - h126 x 0 = s * (h126 x 4 - h126 x 0) + t * (h126 x 5 - h126 x 0) := by
    rw [h02.2.2]; rw [h02.1] at hL; linear_combination hL
  have h0 : h126 x 0 < h126 x 3 := by rw [h02.2.2]; linarith
  have hst : 1 < s + t := by linarith [H.hst]
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right c4 (h126 x 0)) hs.le,
    mul_le_mul_of_nonneg_left (sub_le_sub_right c5 (h126 x 0)) ht.le,
    mul_pos (sub_pos.2 hst) (sub_pos.2 h0)]

/-- **(2)** Alt-A is impossible when `h5 >= 1`. -/
theorem not_altA (h5 : 1 ≤ h126 x 5) : ¬ AltA x := by
  rintro ⟨-, h⟩
  have := lt_of_lt_of_le h (min_le_left _ _)
  linarith

/-- **(2)** Alt-B is impossible when `h5 >= 1`. -/
theorem not_altB (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h5 : 1 ≤ h126 x 5) : ¬ AltB x := by
  intro hB
  unfold AltB at hB
  have a4 := lt_of_le_of_lt (le_max_right _ _) hB
  exact not_both_ge F hO hs ht hx3 h5 (le_of_lt (lt_of_lt_of_le a4 (min_le_left _ _)))
    (le_of_lt (lt_of_lt_of_le a4 (min_le_right _ _)))

/-- **(2)**, with the K3 failure stated as `N5.Z >= 0` for the pencil view at `H5`:
neither alternation at `V126`. -/
theorem no_alternation (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5)
    (h2 : ⟪x 2 - x 1, Z⟫ = 1) (h6 : ⟪x 6 - x 1, Z⟫ = 1) (hK3 : 0 ≤ ⟪F.N 5, Z⟫) :
    ¬ AltA x ∧ ¬ AltB x := by
  have h5 := h5_ge_one F hO Z hZ0 h2 h6 hK3
  exact ⟨not_altA h5, not_altB F hO hs ht hx3 h5⟩

/-! ### 3. the tie-safe closer when `N3.V126 < 0` -/

theorem a46_oblX0_26 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : oblX0 x 2 = 0 ∧ oblX0 x 6 = 0 := by
  have H := T24.ResidueRows.facts_of_fac F hs ht hx3
  have y2 := (TailK1aClose.yf_obl F 2).1
  have y6 := (TailK1aClose.yf_obl F 6).1
  have e2 : Yf x 2 0 = 0 := by simpa using congrFun H.hY2 0
  have e6 : Yf x 6 0 = 0 := by simpa using congrFun H.hY6 0
  exact ⟨by rw [← y2]; exact e2, by rw [← y6]; exact e6⟩

/-- Facet `5` and the depth/facet data at the lex view `(V126, P0, T)`; the closer proper. -/
theorem pencil_closer (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h5 : 1 ≤ h126 x 5)
    (n2 : ⟪F.N 2, V126 x⟫ < 0) (n3 : ⟪F.N 3, V126 x⟫ < 0) (n4 : ⟪F.N 4, V126 x⟫ < 0) :
    Gen.LexAny F ∨ T24.Z0.FacetCellF F := by
  obtain ⟨hA, hB, hM, hmu⟩ := v126_pos_of_ob1 F hO
  have hD := det_Gm_pos F
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have h3 := h126_three_gt_one F hO h5
  have h02 := h126_260 F hM.ne'
  have hnb : h126 x 4 < h126 x 3 ∨ h126 x 5 < h126 x 3 := by
    by_contra h
    push Not at h
    exact not_both_ge F hO hs ht hx3 h5 h.1 h.2
  obtain ⟨o2, o6⟩ := a46_oblX0_26 F hs ht hx3
  have p4 : 0 < oblX0 x 4 := (M4.type24OfFac F).X0_pos (v := 4) (by decide)
  have p5 : 0 < oblX0 x 5 := (M4.type24OfFac F).X0_pos (v := 5) (by decide)
  -- facet data at `b = V126`, `d = P0`
  have nf0 : ⟪F.N 0, V126 x⟫ < 0 := by
    rw [V126_cap, Res236K.inner_cap0]; exact mul_neg_of_pos_of_neg hB (F.neg 0 6 (by decide))
  have nf1 : ⟪F.N 1, V126 x⟫ < 0 := by
    rw [V126_cap, Res236K.inner_cap1]; exact mul_neg_of_pos_of_neg hA (F.neg 1 2 (by decide))
  have nf7 : 0 < ⟪F.N 7, V126 x⟫ := by
    rw [V126_cap, Res236K.inner_cap7]
    exact mul_pos (neg_pos.2 (F.neg 7 1 (by decide))) (by linarith [mul_zero (omega3 x)])
  have n5b : ⟪F.N 5, V126 x⟫ = 0 := by
    rw [V126_cap, Res236K.inner_cap5]; ring
  have n5d : ⟪F.N 5, P0_126 x⟫ < 0 := by
    rw [P0_126, Res236K.inner_cap5]; exact mul_neg_of_pos_of_neg hM (F.neg 5 0 (by decide))
  -- a generic tilt `T` with `z6 < z2`
  obtain ⟨T0, t6, t8, t26⟩ := Lem256.generic3 (F.N 6) (F.N 8) (x 2 - x 6) (T24.ViewGen.N_ne_zero F 6)
    (T24.ViewGen.N_ne_zero F 8) (sub_ne_zero.2 (hinj.ne (by decide)))
  obtain ⟨T, t6', t8', t26'⟩ : ∃ T : ℝ³, ⟪F.N 6, T⟫ ≠ 0 ∧ ⟪F.N 8, T⟫ ≠ 0 ∧ 0 < ⟪x 2 - x 6, T⟫ := by
    rcases lt_or_gt_of_ne t26 with h | h
    · refine ⟨-T0, ?_, ?_, ?_⟩
      · rw [inner_neg_right]; exact neg_ne_zero.2 t6
      · rw [inner_neg_right]; exact neg_ne_zero.2 t8
      · rw [inner_neg_right]; linarith
    · exact ⟨T0, t6, t8, h⟩
  -- depth data
  have hVv : ∀ v : Fin 7, ⟪x v, V126 x⟫ = M00_126 x * h126 x v + ⟪x 1, V126 x⟫ := by
    intro v
    have : M00_126 x * h126 x v = ⟪x v - x 1, V126 x⟫ := by unfold h126; field_simp
    rw [inner_sub_left] at this; linarith
  have hPv : ∀ v : Fin 7, ⟪x v, P0_126 x⟫ = oblX0 x v * (Gm x).det + ⟪x 1, P0_126 x⟫ := by
    intro v
    have := inner_obl_P0 F v
    rw [inner_sub_left] at this; linarith
  have llh : ∀ v w : Fin 7, h126 x v < h126 x w → B17.LL x (V126 x) (P0_126 x) T v w := by
    intro v w h
    refine B17.ll_of_lt ?_
    rw [hVv v, hVv w]; nlinarith [mul_lt_mul_of_pos_left h hM]
  have llt : ∀ v w : Fin 7, h126 x v ≤ h126 x w → oblX0 x v < oblX0 x w →
      B17.LL x (V126 x) (P0_126 x) T v w := by
    intro v w h h'
    refine B17.ll_of_le_tie ?_ ?_
    · rw [hVv v, hVv w]; nlinarith [mul_le_mul_of_nonneg_left h hM.le]
    · rw [hPv v, hPv w]; nlinarith [mul_lt_mul_of_pos_right h' hD]
  have ll62 : B17.LL x (V126 x) (P0_126 x) T 6 2 := by
    refine B17.lp_tie2 ?_ ?_ ?_
    · show ⟪x 2, V126 x⟫ - ⟪x 6, V126 x⟫ = 0
      rw [hVv 2, hVv 6, h02.1, h02.2.1]; ring
    · show ⟪x 2, P0_126 x⟫ - ⟪x 6, P0_126 x⟫ = 0
      rw [hPv 2, hPv 6, o2, o6]; ring
    · show 0 < ⟪x 2, T⟫ - ⟪x 6, T⟫
      rw [← inner_sub_left]; exact t26'
  have ll25 : B17.LL x (V126 x) (P0_126 x) T 2 5 :=
    llt 2 5 (by rw [h02.1]; exact h5) (by rw [o2]; exact p5)
  have ll63 : B17.LL x (V126 x) (P0_126 x) T 6 3 := llh 6 3 (by rw [h02.2.1]; exact h3)
  have hdisj : B17.LL x (V126 x) (P0_126 x) T 4 3 ∨ B17.LL x (V126 x) (P0_126 x) T 5 3 :=
    hnb.imp (llh 4 3) (llh 5 3)
  -- facet classes
  have fd0 : B17.FD F (V126 x) (P0_126 x) T 0 := B17.lp_neg nf0
  have fd1 : B17.FD F (V126 x) (P0_126 x) T 1 := B17.lp_neg nf1
  have fd2 : B17.FD F (V126 x) (P0_126 x) T 2 := B17.lp_neg n2
  have fd3 : B17.FD F (V126 x) (P0_126 x) T 3 := B17.lp_neg n3
  have fd4 : B17.FD F (V126 x) (P0_126 x) T 4 := B17.lp_neg n4
  have fd5 : B17.FD F (V126 x) (P0_126 x) T 5 :=
    B17.lp_tie (by rw [n5b]; simp) (neg_pos.2 n5d)
  have fu7 : B17.FU F (V126 x) (P0_126 x) T 7 := B17.lp_pos nf7
  have cl6 := Lem256.lexG F (V126 x) (P0_126 x) T 6 t6'
  have cl8 := Lem256.lexG F (V126 x) (P0_126 x) T 8 t8'
  rcases cl6 with u6 | d6 <;> rcases cl8 with u8 | d8
  · -- 6 up, 8 up: rim 2-5-3-4-6
    left
    by_cases h4 : 1 ≤ h126 x 4
    · exact B17.mmLong_closer F _ _ _ u6 fu7 u8 fd2 fd3 fd4 fd5 ll25
        (llt 6 4 (by rw [h02.2.1]; exact h4) (by rw [o6]; exact p4)) hdisj
    · push Not at h4
      have ll46 : B17.LL x (V126 x) (P0_126 x) T 4 6 := llh 4 6 (by rw [h02.2.1]; exact h4)
      have ll43 : B17.LL x (V126 x) (P0_126 x) T 4 3 := llh 4 3 (by linarith)
      refine B17.gen_closer F B17.mmLong (by norm_num) B17.mmLong_inj _ _ B17.mmLong_cyc (V126 x) (P0_126 x) T ?_ ?_
        [(4, 0), (0, 1), (3, 4), (3, 2)] ?_ (by decide)
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      · intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ll62
        · exact ll25
        · exact ll46
        · exact ll43
  · -- 6 up, 8 down: rim 2-5-3-6
    left
    exact B17.mmShort_closer F _ _ _ u6 fu7 fd2 fd3 fd5 d8 ll25 ll63
  · -- 6 down, 8 up: rim 2-3-4-6
    left
    refine B17.gen_closer F Lem256.lr5c (by norm_num) Lem256.lr5_inj _ _ Lem256.lr5_cyc (V126 x) (P0_126 x) T ?_ ?_
      [(3, 0), (0, 1)] ?_ (by decide)
    · intro t ht
      simp only [Lem256.lr5U, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    · intro t ht
      simp only [Lem256.lr5D, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · exact ll62
      · exact llh 2 3 (by rw [h02.1]; exact h3)
  · -- 6 down, 8 down: triangle, the facet cell of 7
    right
    exact Lem256.facetCell_lex F _ _ _ fu7 fd5 d6 d8

/-- **(3) on `Res236W`**: with `N5.Z >= 0` (K3 failed) and `N3.V126 < 0`, a `LexAny` (or facet cell)
closer, with no `NoHTie` hypothesis and all ties allowed. -/
theorem closer_neg_n3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5)
    (h2 : ⟪x 2 - x 1, Z⟫ = 1) (h6 : ⟪x 6 - x 1, Z⟫ = 1) (hK3 : 0 ≤ ⟪F.N 5, Z⟫)
    (n3 : ⟪F.N 3, V126 x⟫ < 0) : Gen.LexAny F ∨ T24.Z0.FacetCellF F := by
  obtain ⟨n2, n4⟩ := n2n4_neg F hCR hq hr hR
  exact pencil_closer F hCR.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
    (h5_ge_one F hCR.1 Z hZ0 h2 h6 hK3) n2 n3 n4

end Minimality.A46
