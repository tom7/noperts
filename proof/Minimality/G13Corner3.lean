module

public import Minimality.G13Final

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Corner3: formalization of Carbon A373 (identities at `N7.V012 = 0`, the `h4 = 1` branch, the
two-subcase corner `B1LCorner3 = (R-N7) ∨ (R-H4)`)
-/

namespace Minimality.G13Corner3Proof

open scoped RealInnerProductSpace
open Filter Topology
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2 Minimality.G13Tie Minimality.G13Q
  Minimality.RimCell Minimality.Circle012Lex Minimality.RimBridge24 Minimality.RimBridge Minimality.ViewP
  Minimality.EdgeOrient24 Minimality.G13TieProof Minimality.G13TieCProof Minimality.G13NoAlt
  Minimality.G13CornerProof Minimality.HeadAltitude Minimality.T24.ResidueRows Minimality.G13FinalProof

variable {x : Fin 7 → ℝ³}

/-! ### 1. The three identities at `N7.V012 = 0` -/

/-- Pure form: `p (A (f0 - f1) + B (f2 - f1)) = A ((f3 - f1) + (r - 1)(f2 - f1) - r (f6 - f1))` when `B = o3 A`,
`q + r - o3 p = 1` and `f3 - f1 = p (f0 - f1) + q (f2 - f1) + r (f6 - f1)`. -/
theorem n_id_pure {p q r A B o3 f0 f1 f2 f6 f3 : ℝ} (hB : B = o3 * A) (e3 : q + r - o3 * p = 1)
    (he : f3 - f1 = p * (f0 - f1) + q * (f2 - f1) + r * (f6 - f1)) :
    p * (A * (f0 - f1) + B * (f2 - f1)) =
      A * ((f3 - f1) + (r - 1) * (f2 - f1) - r * (f6 - f1)) := by
  subst hB
  linear_combination (-A) * he + (-(A * (f2 - f1))) * e3

theorem b_eq_o3a (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t)
    (h7 : ⟪F.N 7, V012 x⟫ = 0) :
    Gm x 0 0 - Gm x 0 1 = omega3 x * (Gm x 1 1 - Gm x 0 1) := by
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  rw [n7_v012 F hch] at h7
  have := (mul_eq_zero.mp h7).resolve_left hk7.ne'
  linarith

theorem nk_V (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * (F.f k (x 0) - F.f k (x 1)) +
      (Gm x 0 0 - Gm x 0 1) * (F.f k (x 2) - F.f k (x 1)) := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub k 0 1,
    F.inner_sub k 2 1]

/-- Generic identity at `N7.V012 = 0` (`A = Gm11 - Gm01`). -/
theorem n_id (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t)
    (h7 : ⟪F.N 7, V012 x⟫ = 0) (k : Fin 9) :
    Yf x 3 0 * ⟪F.N k, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) *
      ((F.f k (x 3) - F.f k (x 1)) + (Yf x 3 2 - 1) * (F.f k (x 2) - F.f k (x 1)) -
        Yf x 3 2 * (F.f k (x 6) - F.f k (x 1))) := by
  rw [nk_V F k]
  exact n_id_pure (b_eq_o3a F hch h7) hch.cham.e3 (f_expand'' F k 3)

/-- **[ID-N6-AT-N7ZERO]** `p N6.V012 = A r (-f6(x6))`. -/
theorem n6_at_n7zero (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t)
    (h7 : ⟪F.N 7, V012 x⟫ = 0) :
    Yf x 3 0 * ⟪F.N 6, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * (Yf x 3 2 * (-F.f 6 (x 6))) := by
  have := n_id F hch h7 6
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at this
  linear_combination this

/-- **[ID-N8-AT-N7ZERO]** `p N8.V012 = A (r - 1) f8(x2)`. -/
theorem n8_at_n7zero (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t)
    (h7 : ⟪F.N 7, V012 x⟫ = 0) :
    Yf x 3 0 * ⟪F.N 8, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * ((Yf x 3 2 - 1) * F.f 8 (x 2)) := by
  have := n_id F hch h7 8
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at this
  linear_combination this

/-- **[ID-N3-AT-N7ZERO]** `p N3.V012 = A (r (-f3(x6)) - (r - 1)(-f3(x2)))`. -/
theorem n3_at_n7zero (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t)
    (h7 : ⟪F.N 7, V012 x⟫ = 0) :
    Yf x 3 0 * ⟪F.N 3, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) *
      (Yf x 3 2 * (-F.f 3 (x 6)) - (Yf x 3 2 - 1) * (-F.f 3 (x 2))) := by
  have := n_id F hch h7 3
  rw [F.zero 3 3 (by decide)] at this
  linear_combination this

/-- At `N7.V012 = 0`, `N6.V012 > 0` strictly: the `N6 = 0` and `N6 < 0` cases are empty. -/
theorem n6_pos_at_n7zero (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (h7 : ⟪F.N 7, V012 x⟫ = 0) : 0 < ⟪F.N 6, V012 x⟫ := by
  have hp := hch.cham.pa3
  have hA : 0 < Gm x 1 1 - Gm x 0 1 := (v012_pos_of_ob1 F hO).1
  have hr := x6_pos' F 3 (by simp)
  have hk : 0 < -F.f 6 (x 6) := neg_pos.mpr (F.neg 6 6 (by decide))
  have e := n6_at_n7zero F hch h7
  have h2 : 0 < Yf x 3 0 * ⟪F.N 6, V012 x⟫ := by rw [e]; positivity
  by_contra h; push Not at h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le h]

/-- At `N7.V012 = 0`: `N8.V012 ≤ 0 ↔ 1 ≤ r` (`r = Yf x 3 2`). -/
theorem n8_le_iff (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (h7 : ⟪F.N 7, V012 x⟫ = 0) : ⟪F.N 8, V012 x⟫ ≤ 0 ↔ 1 ≤ Yf x 3 2 := by
  have hp := hch.cham.pa3
  have hA : 0 < Gm x 1 1 - Gm x 0 1 := (v012_pos_of_ob1 F hO).1
  have hf2 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  have e := n8_at_n7zero F hch h7
  constructor
  · intro h
    by_contra hr; push Not at hr
    have : 0 < (Gm x 1 1 - Gm x 0 1) * ((Yf x 3 2 - 1) * F.f 8 (x 2)) :=
      mul_pos hA (mul_pos_of_neg_of_neg (by linarith) hf2)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le h]
  · intro hr
    have : (Gm x 1 1 - Gm x 0 1) * ((Yf x 3 2 - 1) * F.f 8 (x 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA.le (mul_nonpos_of_nonneg_of_nonpos (by linarith) hf2.le)
    by_contra h; push Not at h
    nlinarith [mul_pos hp h]

/-- At `N7.V012 = 0`: `N8.V012 > 0` forces `N3.V012 > 0`. -/
theorem n3_pos_of_n8_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (h7 : ⟪F.N 7, V012 x⟫ = 0) (h8 : 0 < ⟪F.N 8, V012 x⟫) : 0 < ⟪F.N 3, V012 x⟫ := by
  have hp := hch.cham.pa3
  have hA : 0 < Gm x 1 1 - Gm x 0 1 := (v012_pos_of_ob1 F hO).1
  have hr := x6_pos' F 3 (by simp)
  have hr1 : Yf x 3 2 < 1 := by
    by_contra h; push Not at h
    exact absurd ((n8_le_iff F hch hO h7).2 h) (not_le.2 h8)
  have k6 : 0 < -F.f 3 (x 6) := neg_pos.mpr (F.neg 3 6 (by decide))
  have k2 : 0 < -F.f 3 (x 2) := neg_pos.mpr (F.neg 3 2 (by decide))
  have e := n3_at_n7zero F hch h7
  have h2 : 0 < Yf x 3 0 * ⟪F.N 3, V012 x⟫ := by
    rw [e]; exact mul_pos hA (by nlinarith [mul_pos hr k6, mul_pos (sub_pos.2 hr1) k2])
  by_contra h; push Not at h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le h]

/-! ### 2. Mirror simplification -/

theorem n7_neg_of_n4_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (h4 : 0 < ⟪F.N 4, V012 x⟫) : ⟪F.N 7, V012 x⟫ < 0 := by
  obtain ⟨hA, hB, _, _⟩ := v012_pos_of_ob1 F hO
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  rw [n4_v012_eq' F] at h4
  rw [n7_v012 F hch]
  have a4 : 0 < (Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1) := by
    by_contra h; push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hk4.le h]
  have hp34 := hch.cham.p34
  have ho4 := hch.cham.po4
  by_contra h; push Not at h
  have a7 : 0 ≤ (Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1) := by
    by_contra h'; push Not at h'
    nlinarith [mul_pos hk7 (neg_pos.2 h')]
  nlinarith [mul_nonneg ho4.le a7, mul_pos hA (sub_pos.2 hp34)]

theorem sym24_N4 (F : S0xFac 9 s0x_S24 x) : (sym24 F).N 4 = F.N 2 := rfl

/-- **Mirror simplification.**  `G13b1` at the mirror is equivalent to `N2 . V016 > 0`
(`V016 = V012 (x ∘ pi24)`): `N7' . V016 < 0` is automatic. -/
theorem g13b1_mirror_iff (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) :
    G13b1 (x ∘ pi24) (sym24 F) ↔ 0 < ⟪F.N 2, V012 (x ∘ pi24)⟫ := by
  have hCRm := coreRest_mirror hCR hR
  have hch' := chamber24_of_hole hCRm
  have hO' : OB1 (x ∘ pi24) := hCRm.1
  rw [← sym24_N4 F]
  exact ⟨fun h => h.1, fun h => ⟨h, n7_neg_of_n4_pos (sym24 F) hch' hO' h⟩⟩

/-! ### 3. Lex version of Case 1 / Step B (generalizes `G13TieC` for `N4.V012 ≥ 0`) -/

theorem case1_lx (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h4n : 0 ≤ ⟪F.N 4, V012 x⟫) (h7n : ⟪F.N 7, V012 x⟫ < 0) {τ : ℝ} (hτ : 0 < τ)
    (fN4 : LexPos3 ⟪F.N 4, V012 x⟫ ⟪F.N 4, v1t F τ⟫ ⟪F.N 4, v2t F τ⟫)
    (h8 : LexPos3 ⟪F.N 8, V012 x⟫ ⟪F.N 8, v1t F τ⟫ ⟪F.N 8, v2t F τ⟫) : IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hMne := B.hMpos.ne'
  have hfr := fr_of_chamber hch
  have hN3 := l1_n3_pos F hO h4n
  obtain ⟨h0, h2, h6⟩ := h012_026 F hMne
  have hL2 := l2_strict F hMne hch hfr
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det F B hτ
  have hzinj : ∀ i j : Fin 7, zl (V012 x) (v1t F τ) (v2t F τ) (x i) = zl (V012 x) (v1t F τ) (v2t F τ) (x j) → i = j :=
    fun i j h => hinj (zl_inj' hd h)
  have fN0 := kit_N0 F B hτ
  have fN7 : LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1t F τ⟫) (-⟪F.N 7, v2t F τ⟫) := Or.inl (by linarith [h7n])
  have fN1 : LexPos3 (-⟪F.N 1, V012 x⟫) (-⟪F.N 1, v1t F τ⟫) (-⟪F.N 1, v2t F τ⟫) := Or.inl (by linarith [B.hf1])
  have fN2 : LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1t F τ⟫ ⟪F.N 2, v2t F τ⟫ := Or.inl B.hf2
  have fN3 : LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1t F τ⟫ ⟪F.N 3, v2t F τ⟫ := Or.inl hN3
  have o20 := kit_o20 F B τ
  have o06 := kit_o60 F B (v1t F τ) (v2t F τ)
  rcases LPv_trich (V012 x) (v1t F τ) (v2t F τ) (F.N 6) with h | h | h
  · refine v012_rim4 F _ _ _ B.hVne fN0 fN7 fN1 fN2 h h8 fN4 ?_
    obtain ⟨p, hp⟩ := uni4_pure
      (fun i : ZMod 4 => zl (V012 x) (v1t F τ) (v2t F τ) (x ((![0, 2, 3, 6] : ZMod 4 → Fin 7) i)))
      o06 o20 (fun e => absurd (hzinj _ _ e) (by decide))
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h' | h'
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h')
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h')
  · have hN6 : LexPos3 (-⟪F.N 6, V012 x⟫) (-⟪F.N 6, v1t F τ⟫) (-⟪F.N 6, v2t F τ⟫) := by
      have h' := h
      unfold LPv at h'
      simpa only [inner_neg_left] using h'
    refine v012_rim5 F _ _ _ B.hVne fN0 hN6 fN7 fN1 fN2 fN3 h8 fN4 ?_
    have hLz : zl (V012 x) (v1t F τ) (v2t F τ) (x 2) < zl (V012 x) (v1t F τ) (v2t F τ) (x 5) ∨
        zl (V012 x) (v1t F τ) (v2t F τ) (x 3) < zl (V012 x) (v1t F τ) (v2t F τ) (x 5) := by
      rcases hL2 with h' | h'
      · exact Or.inl (zl_lt_of_h B.hMpos _ _ h')
      · exact Or.inr (zl_lt_of_h B.hMpos _ _ h')
    obtain ⟨p, hp⟩ := uni5_pure
      (fun i : ZMod 5 => zl (V012 x) (v1t F τ) (v2t F τ) (x ((![0, 2, 5, 3, 6] : ZMod 5 → Fin 7) i)))
      o06 o20 (fun e => absurd (hzinj _ _ e) (by decide)) (fun e => absurd (hzinj _ _ e) (by decide))
      hLz
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h' | h'
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h')
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h')
  · exact absurd (zv_zero hd h.1 h.2.1 h.2.2) (n6_ne F)

/-- **Step B bridge.** With `N8` lex-negative, unimodality of the two rims `0-2-3-4-6` / `0-2-5-3-4-6`
gives `IsRupert`. -/
theorem stepB_rupert_lx (F : S0xFac 9 s0x_S24 x) (B : TCBase F) (h7n : ⟪F.N 7, V012 x⟫ < 0)
    (hN3 : 0 < ⟪F.N 3, V012 x⟫) {τ : ℝ} (hτ : 0 < τ) (fN4 : LexPos3 ⟪F.N 4, V012 x⟫ ⟪F.N 4, v1t F τ⟫ ⟪F.N 4, v2t F τ⟫)
    (hN8 : LexPos3 (-⟪F.N 8, V012 x⟫) (-⟪F.N 8, v1t F τ⟫) (-⟪F.N 8, v2t F τ⟫))
    (hu7 : UniC (fun i : ZMod 5 => zl (V012 x) (v1t F τ) (v2t F τ)
      (x ((![0, 2, 3, 4, 6] : ZMod 5 → Fin 7) i))))
    (hu6 : UniC (fun i : ZMod 6 => zl (V012 x) (v1t F τ) (v2t F τ)
      (x ((![0, 2, 5, 3, 4, 6] : ZMod 6 → Fin 7) i)))) : IsRupert (univ.image x) := by
  have hd := kit_det F B hτ
  have fN0 := kit_N0 F B hτ
  have fN7 : LexPos3 (-⟪F.N 7, V012 x⟫) (-⟪F.N 7, v1t F τ⟫) (-⟪F.N 7, v2t F τ⟫) := Or.inl (by linarith [h7n])
  have fN1 : LexPos3 (-⟪F.N 1, V012 x⟫) (-⟪F.N 1, v1t F τ⟫) (-⟪F.N 1, v2t F τ⟫) := Or.inl (by linarith [B.hf1])
  have fN2 : LexPos3 ⟪F.N 2, V012 x⟫ ⟪F.N 2, v1t F τ⟫ ⟪F.N 2, v2t F τ⟫ := Or.inl B.hf2
  have fN3 : LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1t F τ⟫ ⟪F.N 3, v2t F τ⟫ := Or.inl hN3
  rcases LPv_trich (V012 x) (v1t F τ) (v2t F τ) (F.N 6) with h | h | h
  · exact v012_rim7 F _ _ _ B.hVne fN0 fN7 hN8 fN1 fN2 h fN3 fN4 hu7
  · have hN6 : LexPos3 (-⟪F.N 6, V012 x⟫) (-⟪F.N 6, v1t F τ⟫) (-⟪F.N 6, v2t F τ⟫) := by
      have h' := h
      unfold LPv at h'
      simpa only [inner_neg_left] using h'
    exact v012_rim6 F _ _ _ B.hVne fN0 hN6 hN8 fN1 fN2 fN3 fN4 hu6
  · exact absurd (zv_zero hd h.1 h.2.1 h.2.2) (n6_ne F)

/-- **Step B (A369).** With `N8` lex-negative at `(V012, v1t τ, v2t τ)` and the level-1 conditions
`hc1, hc2, hc3`, either `IsRupert` or `h3 < 1 ∧ h3 < h4`. -/
theorem stepB_claims_lx (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h4n : 0 ≤ ⟪F.N 4, V012 x⟫) (h7n : ⟪F.N 7, V012 x⟫ < 0) {τ : ℝ} (hτ : 0 < τ)
    (fN4 : LexPos3 ⟪F.N 4, V012 x⟫ ⟪F.N 4, v1t F τ⟫ ⟪F.N 4, v2t F τ⟫)
    (hN8 : LexPos3 (-⟪F.N 8, V012 x⟫) (-⟪F.N 8, v1t F τ⟫) (-⟪F.N 8, v2t F τ⟫))
    (hc1 : 0 < ⟪x 3 - x 2, v1t F τ⟫) (hc2 : 0 < ⟪x 5 - x 2, v1t F τ⟫)
    (hc3 : Yf x 4 2 < Yf x 3 2 → 0 < ⟪x 3 - x 4, v1t F τ⟫) :
    IsRupert (univ.image x) ∨ (h012 x 3 < 1 ∧ h012 x 3 < h012 x 4) := by
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hMne := B.hMpos.ne'
  have hfr := fr_of_chamber hch
  have hN3 := l1_n3_pos F hO h4n
  have hL2 := l2_strict F hMne hch hfr
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hd := kit_det F B hτ
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl (V012 x) (v1t F τ) (v2t F τ) (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  have o60 : zz 6 < zz 0 := kit_o60 F B _ _
  have o02 : zz 0 < zz 2 := kit_o20 F B τ
  have hrel := h_rel F B hx3
  have hid := h34_pos F B ht hx3
  have hr : 0 < Yf x 3 2 := x6_pos' F 3 (by simp)
  have hZ : ∀ {i j : Fin 7}, h012 x i < h012 x j → zz i < zz j :=
    fun h => zl_lt_of_h B.hMpos _ _ h
  have hT : ∀ {i j : Fin 7}, h012 x i = h012 x j → 0 < ⟪x j - x i, v1t F τ⟫ → zz i < zz j :=
    fun h hv => zl_lt_of_tie B.hMpos _ _ h hv
  have hH : ∀ {i j : Fin 7}, zz i < zz j → h012 x i ≤ h012 x j :=
    fun h => h_le_of_zl B.hMpos _ _ h
  by_cases hA : h012 x 3 < 1
  · by_cases hB : h012 x 3 < h012 x 4
    · exact Or.inr ⟨hA, hB⟩
    · left
      push Not at hB
      have o43 : zz 4 < zz 3 := by
        rcases hB.lt_or_eq with h | h
        · exact hZ h
        · have hcr : Yf x 4 2 < Yf x 3 2 := by
            by_contra hh; push Not at hh
            rw [h] at hid
            nlinarith [mul_nonneg (sub_nonneg.2 hh) (sub_nonneg.2 hA.le)]
          exact hT h (hc3 hcr)
      have o30 : zz 3 < zz 0 := hZ (by rw [B.hh0]; exact hA)
      have o32 : zz 3 < zz 2 := lt_trans o30 o02
      have hu7 : UniC (fun i : ZMod 5 => zz ((![0, 2, 3, 4, 6] : ZMod 5 → Fin 7) i)) :=
        uni7_pure _ o60 o02 (Or.inr ⟨o32, o43⟩) o43.ne'
      have hu6 : UniC (fun i : ZMod 6 => zz ((![0, 2, 5, 3, 4, 6] : ZMod 6 → Fin 7) i)) := by
        rcases lt_trichotomy (h012 x 5) 1 with h5 | h5 | h5
        · have h35 : zz 3 < zz 5 := by
            rcases hL2 with h | h
            · rw [B.hh2] at h; linarith
            · exact hZ h
          have h50 : zz 5 < zz 0 := hZ (by rw [B.hh0]; exact h5)
          exact uni6_C _ o60 o02 o43 h35 (lt_trans h50 o02)
        · have o25 : zz 2 < zz 5 := hT (by rw [B.hh2, h5]) hc2
          exact uni6_B _ o60 o02 o25 o43 (lt_trans o32 o25)
        · have o25 : zz 2 < zz 5 := hZ (by rw [B.hh2]; exact h5)
          exact uni6_B _ o60 o02 o25 o43 (lt_trans o32 o25)
      exact stepB_rupert_lx F B h7n hN3 hτ fN4 hN8 hu7 hu6
  · left
    push Not at hA
    have h5gt : 1 < h012 x 5 := by
      rcases hL2 with h | h
      · rw [B.hh2] at h; exact h
      · linarith
    have o25 : zz 2 < zz 5 := hZ (by rw [B.hh2]; exact h5gt)
    rcases hA.lt_or_eq with h3 | h3
    · have o23 : zz 2 < zz 3 := hZ (by rw [B.hh2]; exact h3)
      have hu7 : UniC (fun i : ZMod 5 => zz ((![0, 2, 3, 4, 6] : ZMod 5 → Fin 7) i)) :=
        uni7_pure _ o60 o02 (Or.inl o23) (fun e => absurd (hzinj _ _ e) (by decide))
      have hu6 : UniC (fun i : ZMod 6 => zz ((![0, 2, 5, 3, 4, 6] : ZMod 6 → Fin 7) i)) := by
        refine uni6_A _ o60 o02 o25 ?_ (fun e => absurd (hzinj _ _ e) (by decide))
          (fun e => absurd (hzinj _ _ e) (by decide))
        rintro ⟨h35, h34⟩
        have a1 : h012 x 3 ≤ h012 x 5 := hH h35
        have a2 : h012 x 3 ≤ h012 x 4 := hH h34
        nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right a2 1) hs.le,
          mul_le_mul_of_nonneg_left (sub_le_sub_right a1 1) ht.le,
          mul_pos (show 0 < s + t - 1 by linarith [hch.hst]) (sub_pos.2 h3)]
      exact stepB_rupert_lx F B h7n hN3 hτ fN4 hN8 hu7 hu6
    · have h4lt : h012 x 4 < 1 := by
        rw [← h3] at hid
        by_contra hh; push Not at hh
        nlinarith [mul_nonneg hr.le (sub_nonneg.2 hh)]
      have o23 : zz 2 < zz 3 := hT (by rw [B.hh2, ← h3]) hc1
      have o43 : zz 4 < zz 3 := hZ (by rw [← h3]; exact h4lt)
      have o35 : zz 3 < zz 5 := hZ (by rw [← h3]; exact h5gt)
      have hu7 : UniC (fun i : ZMod 5 => zz ((![0, 2, 3, 4, 6] : ZMod 5 → Fin 7) i)) :=
        uni7_pure _ o60 o02 (Or.inl o23) o43.ne'
      have hu6 : UniC (fun i : ZMod 6 => zz ((![0, 2, 5, 3, 4, 6] : ZMod 6 → Fin 7) i)) :=
        uni6_B _ o60 o02 o25 o43 o35
      exact stepB_rupert_lx F B h7n hN3 hτ fN4 hN8 hu7 hu6



/-! ### 4. `h3 < 1 ∧ h3 < h4` with `N4.V012 ≥ 0` lex-positive at the views (generalizes `h3h34_core`) -/

theorem h3h34_core_lx (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (h4n : 0 ≤ ⟪F.N 4, V012 x⟫) (h7n : ⟪F.N 7, V012 x⟫ < 0)
    (fev : ∀ᶠ τ : ℝ in Filter.atTop,
      LexPos3 ⟪F.N 4, V012 x⟫ ⟪F.N 4, v1t F τ⟫ ⟪F.N 4, v2t F τ⟫) :
    h012 x 3 < 1 ∧ h012 x 3 < h012 x 4 := by
  have hch := chamber24_of_hole hCR
  have hCR' := hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hMne := B.hMpos.ne'
  have gt0 := Filter.eventually_gt_atTop (0 : ℝ)
  have hN8le : ⟪F.N 8, V012 x⟫ ≤ 0 := by
    by_contra h; push Not at h
    obtain ⟨τ, hf, hτ⟩ := (fev.and gt0).exists
    exact hR (case1_lx F hCR' h4n h7n hτ hf (Or.inl h))
  have hr : 0 < Yf x 3 2 := x6_pos' F 3 (by simp)
  have hf5 : 0 < Yf x 5 2 := x6_pos' F 5 (by simp)
  have ev1 : ∀ᶠ τ : ℝ in Filter.atTop, 0 < ⟪x 3 - x 2, v1t F τ⟫ := by
    have := aff_pos (a := ⟪x 3 - x 2, x 2 - x 0⟫) (b := (Yf x 3 2 - Yf x 2 2) * (-F.f 0 (x 6)))
      (Or.inl (mul_pos (by rw [B.hY22]; linarith) B.hK0))
    filter_upwards [this] with τ hτ
    rw [inner_v1t F τ 2 3]; exact hτ
  have ev2 : ∀ᶠ τ : ℝ in Filter.atTop, 0 < ⟪x 5 - x 2, v1t F τ⟫ := by
    have := aff_pos (a := ⟪x 5 - x 2, x 2 - x 0⟫) (b := (Yf x 5 2 - Yf x 2 2) * (-F.f 0 (x 6)))
      (Or.inl (mul_pos (by rw [B.hY22]; linarith) B.hK0))
    filter_upwards [this] with τ hτ
    rw [inner_v1t F τ 2 5]; exact hτ
  have ev3 : ∀ᶠ τ : ℝ in Filter.atTop, Yf x 4 2 < Yf x 3 2 → 0 < ⟪x 3 - x 4, v1t F τ⟫ := by
    by_cases hcr : Yf x 4 2 < Yf x 3 2
    · have := aff_pos (a := ⟪x 3 - x 4, x 2 - x 0⟫) (b := (Yf x 3 2 - Yf x 4 2) * (-F.f 0 (x 6)))
        (Or.inl (mul_pos (by linarith) B.hK0))
      filter_upwards [this] with τ hτ _
      rw [inner_v1t F τ 4 3]; exact hτ
    · exact Filter.Eventually.of_forall (fun τ h => absurd h hcr)
  have key : ∀ τ : ℝ, 0 < τ →
      LexPos3 ⟪F.N 4, V012 x⟫ ⟪F.N 4, v1t F τ⟫ ⟪F.N 4, v2t F τ⟫ →
      LexPos3 (-⟪F.N 8, V012 x⟫) (-⟪F.N 8, v1t F τ⟫) (-⟪F.N 8, v2t F τ⟫) →
      0 < ⟪x 3 - x 2, v1t F τ⟫ → 0 < ⟪x 5 - x 2, v1t F τ⟫ →
      (Yf x 4 2 < Yf x 3 2 → 0 < ⟪x 3 - x 4, v1t F τ⟫) → (h012 x 3 < 1 ∧ h012 x 3 < h012 x 4) := by
    intro τ hτ hf hN8 h1 h2 h3
    rcases stepB_claims_lx F hCR' h4n h7n hτ hf hN8 h1 h2 h3 with h | ⟨hh32, hh34⟩
    · exact absurd h hR
    · exact ⟨hh32, hh34⟩
  rcases hN8le.lt_or_eq with h | h
  · obtain ⟨τ, ⟨hf, h1, h2, h3⟩, hτ⟩ :=
      ((fev.and (ev1.and (ev2.and ev3))).and gt0).exists
    exact key τ hτ hf (Or.inl (neg_pos.2 h)) h1 h2 h3
  · by_cases hp : 0 < ⟪F.N 8, -F.N 0⟫ ∨ (⟪F.N 8, -F.N 0⟫ = 0 ∧ 0 < ⟪F.N 8, x 2 - x 0⟫)
    · exfalso
      obtain ⟨τ, ⟨hf, hτ1⟩, hτ⟩ := ((fev.and (aff_pos (a := ⟪F.N 8, x 2 - x 0⟫)
        (b := ⟪F.N 8, -F.N 0⟫) hp)).and gt0).exists
      exact hR (case1_lx F hCR' h4n h7n hτ hf (Or.inr ⟨h, Or.inl (by rw [n8_v1t]; exact hτ1)⟩))
    by_cases hn : ⟪F.N 8, -F.N 0⟫ < 0 ∨ (⟪F.N 8, -F.N 0⟫ = 0 ∧ ⟪F.N 8, x 2 - x 0⟫ < 0)
    · obtain ⟨τ, ⟨hf, h0, h1, h2, h3⟩, hτ⟩ :=
        ((fev.and ((aff_neg (a := ⟪F.N 8, x 2 - x 0⟫) (b := ⟪F.N 8, -F.N 0⟫) hn).and
          (ev1.and (ev2.and ev3)))).and gt0).exists
      exact key τ hτ hf (Or.inr ⟨by rw [h]; simp, Or.inl (by rw [n8_v1t]; linarith)⟩) h1 h2 h3
    · exfalso
      have hz : ⟪F.N 8, -F.N 0⟫ = 0 ∧ ⟪F.N 8, x 2 - x 0⟫ = 0 := by
        rcases lt_trichotomy ⟪F.N 8, -F.N 0⟫ 0 with hβ | hβ | hβ
        · exact absurd (Or.inl hβ) hn
        · rcases lt_trichotomy ⟪F.N 8, x 2 - x 0⟫ 0 with hα | hα | hα
          · exact absurd (Or.inr ⟨hβ, hα⟩) hn
          · exact ⟨hβ, hα⟩
          · exact absurd (Or.inr ⟨hβ, hα⟩) hp
        · exact absurd (Or.inl hβ) hp
      have hinj := Minimality.H24.SAT.inj_of_fac F
      have hN0ne : F.N 0 ≠ 0 := fun h0 => by
        have := B.hN0sq; rw [h0] at this; simp at this
      have hdet : Minimality.det3 (V012 x) (x 2 - x 0) (-F.N 0) ≠ 0 := by
        refine det3_ne_of_orth _ _ _ B.hVne (sub_ne_zero.mpr (hinj.ne (by decide)))
          (neg_ne_zero.mpr hN0ne) ?_ ?_ ?_
        · rw [real_inner_comm, inner_diff_h hMne, B.hh2, B.hh0]; ring
        · rw [inner_neg_right, real_inner_comm, B.hf0, neg_zero]
        · rw [inner_neg_right, real_inner_comm, B.hP0, neg_zero]
      exact n8_ne F (zv_zero hdet h hz.2 hz.1)

/-! ### 5. The `h4 = 1` branch -/

/-- On `BoxL1b` with `h4 = 1`: `a + b = 1`, `g02 = g12 = 0` (so `mu = 0`), and `h5 > 1`, `h3 > 1` strictly. -/
theorem h4one_facts (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hnot : ¬ (1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1)) (h4 : h012 x 4 = 1) :
    Yf x 4 0 + Yf x 4 1 = 1 ∧ Gm x 0 2 = 0 ∧ Gm x 1 2 = 0 ∧ 1 < h012 x 5 ∧ 1 < h012 x 3 := by
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hc := x6_pos' F 4 (by simp)
  have hr := x6_pos' F 3 (by simp)
  have hf := x6_pos' F 5 (by simp)
  have hid := h34_pos F B ht hx3
  have hMne := B.hMpos.ne'
  have hab : Yf x 4 0 + Yf x 4 1 ≤ 1 := by
    by_contra hh; push Not at hh
    have hpq : Yf x 3 0 + Yf x 3 1 ≤ 1 := by
      by_contra h'; push Not at h'; exact hnot ⟨hh, h'⟩
    have h3 : h012 x 3 ≤ 1 := by rw [h012_eq F hMne 3]; nlinarith [mul_nonneg B.hmu hr.le]
    rw [h4] at hid
    nlinarith [mul_nonneg hc.le (sub_nonneg.2 h3)]
  have hcm : Yf x 4 2 * mu012 x = 0 := by
    rw [h012_eq F hMne 4] at h4; nlinarith [mul_nonneg hc.le B.hmu]
  have hmu : mu012 x = 0 := (mul_eq_zero.mp hcm).resolve_left hc.ne'
  have hab1 : Yf x 4 0 + Yf x 4 1 = 1 := by
    rw [h012_eq F hMne 4, hmu] at h4; linarith
  obtain ⟨hA, hB', hM22, _⟩ := v012_pos_of_ob1 F hO
  have hg02 : Gm x 0 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.1
  have hg12 : Gm x 1 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.2
  have hnum : (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) = 0 := by
    have := mu012_eq x
    rw [hmu] at this
    exact (div_eq_zero_iff.mp this.symm).resolve_right hM22.ne'
  have e1 : (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) = 0 := by
    nlinarith [mul_nonneg hA.le (neg_nonneg.2 hg02), mul_nonneg hB'.le (neg_nonneg.2 hg12)]
  have e2 : (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) = 0 := by
    nlinarith [mul_nonneg hA.le (neg_nonneg.2 hg02), mul_nonneg hB'.le (neg_nonneg.2 hg12)]
  have g02 : Gm x 0 2 = 0 := by
    have := (mul_eq_zero.mp e1).resolve_left hA.ne'; linarith
  have g12 : Gm x 1 2 = 0 := by
    have := (mul_eq_zero.mp e2).resolve_left hB'.ne'; linarith
  have h5 : 1 < h012 x 5 := by
    rw [h012_eq F hMne 5, hmu]
    nlinarith [mul_pos hch.cham.po5 hf, hch.cham.e5]
  have hrel := h_rel F B hx3
  rw [h4] at hrel
  exact ⟨hab1, g02, g12, h5, by nlinarith [mul_pos ht (sub_pos.2 h5)]⟩

/-- With `g02 = g12 = 0`: `-N0` is a positive multiple of `x6 - x1`, hence `⟨N4, -N0⟩ > 0`. -/
theorem n4_n0_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hg02 : Gm x 0 2 = 0) (hg12 : Gm x 1 2 = 0) : 0 < ⟪F.N 4, -F.N 0⟫ := by
  obtain ⟨hO, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hd3 : Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := by
    have hdet := frameE_det_ne_of_fac F
    intro h; apply hdet
    rw [← h]
    simp only [frameE, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply, Minimality.det3_expand]
    ring
  have hg22 : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have i0 : ⟪x 6 - x 1, x 0 - x 1⟫ = 0 := by
    rw [real_inner_comm]; simpa [Gm, frameGram] using hg02
  have i1 : ⟪x 6 - x 1, x 2 - x 1⟫ = 0 := by
    rw [real_inner_comm]; simpa [Gm, frameGram] using hg12
  have n0e0 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
  have n0e1 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]; ring
  have n0e2 : ⟪F.N 0, x 6 - x 1⟫ = F.f 0 (x 6) := by
    rw [F.inner_sub, F.zero 0 1 (by decide)]; ring
  set κ : ℝ := (-F.f 0 (x 6)) / ⟪x 6 - x 1, x 6 - x 1⟫ with hκ
  have hκpos : 0 < κ := div_pos B.hK0 hg22
  have hw : -F.N 0 - κ • (x 6 - x 1) = 0 := by
    refine zv_zero hd3 ?_ ?_ ?_
    · rw [inner_sub_left, inner_neg_left, real_inner_smul_left, i0, n0e0]
      ring
    · rw [inner_sub_left, inner_neg_left, real_inner_smul_left, i1, n0e1]
      ring
    · rw [inner_sub_left, inner_neg_left, real_inner_smul_left, n0e2, hκ]
      field_simp
      ring
  have hN : -F.N 0 = κ • (x 6 - x 1) := sub_eq_zero.mp hw
  rw [hN, real_inner_smul_right, F.inner_sub 4 6 1, F.zero 4 6 (by decide)]
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  nlinarith [mul_pos hκpos hk4]

/-- **The `N4.V012 = 0 ∧ h4 = 1` kill (A373 sec. 3).** -/
theorem h4one_n4zero_closed (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hN4 : ⟪F.N 4, V012 x⟫ = 0) (hN7 : ⟪F.N 7, V012 x⟫ ≤ 0)
    (hg02 : Gm x 0 2 = 0) (hg12 : Gm x 1 2 = 0) (hh3 : 1 < h012 x 3) :
    IsRupert (univ.image x) := by
  by_contra hR
  have hch := chamber24_of_hole hCR
  have hO : OB1 x := hCR.1
  have hN7' : ⟪F.N 7, V012 x⟫ < 0 := lt_of_le_of_ne hN7 (n7_ne_of_n4 F hch hO hN4)
  have hb := n4_n0_pos F hCR hg02 hg12
  have ev := aff_pos (a := ⟪F.N 4, x 2 - x 0⟫) (b := ⟪F.N 4, -F.N 0⟫) (Or.inl hb)
  have fev : ∀ᶠ τ : ℝ in Filter.atTop,
      LexPos3 ⟪F.N 4, V012 x⟫ ⟪F.N 4, v1t F τ⟫ ⟪F.N 4, v2t F τ⟫ :=
    ev.mono fun τ h => Or.inr ⟨hN4, Or.inl (by rw [inner_v1t_gen]; exact h)⟩
  have := h3h34_core_lx F hCR hR hN4.ge hN7' fev
  linarith [this.1]

/-! ### 6. The `N7 = 0` closer with `N3 ≥ 0` -/

/-- Generalizes `e_close` to `N3.V012 ≥ 0` (lex-positive at the flipped view). -/
theorem e_close3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hN4 : ⟪F.N 4, V012 x⟫ < 0) (hh4 : h012 x 4 < 1) (h7 : ⟪F.N 7, V012 x⟫ = 0)
    (h3 : 0 ≤ ⟪F.N 3, V012 x⟫) (h6 : 0 < ⟪F.N 6, V012 x⟫) (hh3 : h012 x 3 < 1) :
    IsRupert (univ.image x) := by
  have e3 := ev_small_pos (a := -⟪F.N 3, x 2 - x 0⟫) (b := ⟪F.N 3, -F.N 0⟫) (by linarith [np3 F])
  obtain ⟨τ, ⟨h7', he⟩, hτ⟩ := (((ev7p_small F h7).and e3).and small_pos).exists
  have hN3 : LexPos3 ⟪F.N 3, V012 x⟫ ⟪F.N 3, v1p F τ⟫ ⟪F.N 3, v2p F τ⟫ := by
    rcases h3.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, Or.inl (by rw [inner_v1p]; exact he)⟩
  exact flip_pos_close F hCR hτ (Or.inl (neg_pos.2 hN4)) h7' hN3 (Or.inl h6) hh3 hh4

/-! ### 7. The corner `B1LCorner3` -/

/-- **(R-N7)** -/
def RN7 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, V012 x⟫ < 0 ∧ ⟪F.N 7, V012 x⟫ = 0 ∧ 0 ≤ ⟪F.N 7, -F.N 0⟫ ∧ 0 ≤ ⟪F.N 3, V012 x⟫ ∧
    ⟪F.N 8, V012 x⟫ ≤ 0 ∧ 0 < ⟪F.N 6, V012 x⟫ ∧ 1 ≤ Yf x 3 2 ∧ 1 ≤ h012 x 3 ∧ h012 x 4 < 1

/-- **(R-H4)** -/
def RH4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  Yf x 4 0 + Yf x 4 1 = 1 ∧ Gm x 0 2 = 0 ∧ Gm x 1 2 = 0 ∧ ⟪F.N 4, V012 x⟫ < 0 ∧
    ⟪F.N 7, V012 x⟫ ≤ 0

/-- **`B1LCorner3`**: what remains of `B1LCorner2` after A373. -/
def B1LCorner3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop := RN7 x F ∨ RH4 x F

theorem b1l_closed3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL1b : BoxL1b x F) (hc : ¬ B1LCorner3 x F) : IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
  have hO : OB1 x := hCR.1
  obtain ⟨⟨hN4le, hN7le⟩, hnot⟩ := hL1b
  have h4le := h4_le_one F hCR hnot
  rcases h4le.lt_or_eq with hh4 | hh4
  · rcases hN4le.lt_or_eq with hN4 | hN4
    · rcases hN7le.lt_or_eq with hN7 | hN7
      · exact corner_k7_closed F hCR hN4 hh4 (Or.inl hN7)
      · rcases lt_or_ge ⟪F.N 7, -F.N 0⟫ 0 with hb7 | hb7
        · exact corner_k7_closed F hCR hN4 hh4 (Or.inr ⟨hN7, hb7⟩)
        · rcases lt_or_ge ⟪F.N 3, V012 x⟫ 0 with h3 | h3
          · exact b_close F hCR hN7 h3
          · have h6 := n6_pos_at_n7zero F hch hO hN7
            by_cases hh3 : h012 x 3 < 1
            · exact e_close3 F hCR hN4 hh4 hN7 h3 h6 hh3
            · have h31 := not_lt.1 hh3
              by_cases h8 : ⟪F.N 8, V012 x⟫ ≤ 0
              · exact (hc (Or.inl ⟨hN4, hN7, hb7, h3, h8, h6,
                  (n8_le_iff F hch hO hN7).1 h8, h31, hh4⟩)).elim
              · push Not at h8
                exact c_close F hCR hN4 hh4 hN7 hb7 (n3_pos_of_n8_pos F hch hO hN7 h8) h8
    · exact case2C F hCR hN4 hN7le hh4
  · obtain ⟨hab, g02, g12, _, h3gt⟩ := h4one_facts F hCR hnot hh4
    rcases hN4le.lt_or_eq with hN4 | hN4
    · exact (hc (Or.inr ⟨hab, g02, g12, hN4, hN7le⟩)).elim
    · exact h4one_n4zero_closed F hCR hN4 hN7le g02 g12 h3gt

/-- **Open corner (left), A373.** -/
def G13TieB1L_open3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → (H3_num x ≤ 0 ∨ H4_num x ≤ 0) → LC012Tie x F → B1LCorner3 x F →
    G13b1 (x ∘ pi24) (sym24 F)

/-- **Open corner (right, mirror), A373.** -/
def G13TieB1R_open3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxR1b x F → (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) →
    LC012Tie (x ∘ pi24) (sym24 F) → B1LCorner3 (x ∘ pi24) (sym24 F) → G13b1 x F

theorem g13TieB1L_of_open3 (h : G13TieB1L_open3) : Minimality.G13Tie.G13TieB1L := by
  intro x F s t hh hbox hH ht
  by_cases hc : B1LCorner3 x F
  · exact h x F s t hh hbox hH ht hc
  · exact (hh.1.2.2.2.2.2.2.2 (Or.inl (b1l_closed3 F hh.1 hbox hc))).elim

theorem g13TieB1R_of_open3 (h : G13TieB1R_open3) : Minimality.G13Tie.G13TieB1R := by
  intro x F s t hh hbox hH ht
  by_cases hc : B1LCorner3 (x ∘ pi24) (sym24 F)
  · exact h x F s t hh hbox hH ht hc
  · have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
    exact (hR (isRupert_of_comp_pi24 (b1l_closed3 (sym24 F) (coreRest_mirror hh.1 hR) hbox hc))).elim

/-- **Assembly 7.**  `ChainTailG13_leaf2` from the two A373 corner Props. -/
theorem chainTailG13_leaf2_of_props7 (hL : G13TieB1L_open3) (hR : G13TieB1R_open3) :
    ChainTailG13_leaf2 := by
  refine chainTailG13_leaf2_of_props2 ?_ ?_ g13TieC_proof g13TieC'_proof (g13TieB1L_of_open3 hL)
    (g13TieB1R_of_open3 hR)
  · intro x F s t hh hb _
    exact g13Props_of_b1 F hh.1 (fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)) hb
  · intro x F s t hh hb _
    have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
    exact g13Props_of_b1 (sym24 F) (coreRest_mirror hh.1 hR)
      (fun h => hR (isRupert_of_comp_pi24 h)) hb

end Minimality.G13Corner3Proof
