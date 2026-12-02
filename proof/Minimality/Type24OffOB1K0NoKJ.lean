module

public import Minimality.Type24OffOB1K0VS

/-!
# Type24OffOB1K0NoKJ

The 5-sign V_BC and V_AC-star closers without K_aff = 0, for reuse on the J0 right-angle pieces (nopert229 notes/RISK-OFFOB1-1201.md A127 CHECK items 2-3: hkJ is used only for the f2, f6 signs): lexAny_of_vbc5_nokJ, lexAny_of_vacstar_nokJ. Copies of the templates with hkJ dropped. In the V_BC proofs, hkJ appears only in the signatures (vb_f2 and vb_f6 were not called from the _lt/_gt bodies). In V_AC-star, hkJ enters only through vs_f2, vs_f6 (replaced by h2, h6) and through vs_idB1 (unused there). The target h2/h6 are stated on vacU, so they are rewritten to vsU by rfl. (workflow lean-batch: haiku:PROVED).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- mu_* of V_AC-star (A126 item 1). -/
noncomputable def vacMu (x : Fin 7 → ℝ³) : ℝ :=
  if vmGa x ≤ ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x then (vmC x / vmA x + vmAl x / vmGa x) / 2
  else (max (vmC x / vmA x) ((vmAl x - ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x) / (vmGa x - ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x))
    + vmAl x / vmGa x) / 2
/-- Level-1 vector C e_A - mu_* A e_C of V_AC(mu_*, +1). -/
noncomputable def vacU (x : Fin 7 → ℝ³) : ℝ³ := vmC x • (x 0 - x 4) - (vacMu x * vmA x) • (x 6 - x 4)

theorem nkj_vbc5_lt (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : ⟪F.N 0, vbU x⟫ < 0) (h1 : ⟪F.N 1, vbU x⟫ < 0) (h5 : ⟪F.N 5, vbU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, vbU x⟫) (h6 : 0 < ⟪F.N 6, vbU x⟫)
    (hl : vmC x / vmB x < vmBe x / vmGa x) : Gen.LexAny F := by
  have hl0 := vb_lam_pos F hc hRA hdec
  obtain ⟨hlC, hlg⟩ := vb_lam_gt hl
  obtain ⟨l40, l02, l03⟩ := vb_lex2 F hc hRA hdec hlg
  refine lexAny_of_view F vbL2 (vbFr x) vbRim2 ({2, 3, 6} : Finset (Fin 9)) ({0, 1, 4, 5, 7, 8} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos),
      (7, 0, .neg), (8, 0, .zero), (8, 1, .neg)]
    ⟨h0, h1, h2, vb_f3 F hl0, vb_f4 F, h5, h6, vb_f7_neg F hlC, vb_f8 F, ?_⟩
    [] trivial [] trivial [[(4, 0)], [(0, 2)], [(0, 3)]] ⟨l40, l02, l03⟩ (by decide)
  show ⟪F.N 8, x 0 - x 4⟫ < 0
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  linarith

theorem nkj_vbc5_gt (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : ⟪F.N 0, vbU x⟫ < 0) (h1 : ⟪F.N 1, vbU x⟫ < 0) (h5 : ⟪F.N 5, vbU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, vbU x⟫) (h6 : 0 < ⟪F.N 6, vbU x⟫)
    (hg : vmBe x / vmGa x < vmC x / vmB x) : Gen.LexAny F := by
  have hl0 := vb_lam_pos F hc hRA hdec
  obtain ⟨hlg, hlC⟩ := vb_lam_lt hg
  obtain ⟨l04, l20, l60⟩ := vb_lex1 F hc hRA hdec hlg
  refine lexAny_of_view F vbL1 (vbFr x) vbRim1 ({2, 3, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 4, 5} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos),
      (7, 0, .pos), (8, 0, .zero), (8, 1, .pos)]
    ⟨h0, h1, h2, vb_f3 F hl0, vb_f4 F, h5, h6, vb_f7_pos F hlC, vb_f8 F, ?_⟩
    [] trivial [] trivial [[(0, 4)], [(2, 0)], [(6, 0)]] ⟨l04, l20, l60⟩ (by decide)
  show 0 < ⟪F.N 8, x 4 - x 0⟫
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  linarith

/-- General form of `lexAny_of_vbc5_nokJ`: drops the unused hypotheses `hs ht0 hst hDK hB3`. -/
theorem lexAny_of_vbc5_nokJ_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : ⟪F.N 0, vbU x⟫ < 0)
    (h1 : ⟪F.N 1, vbU x⟫ < 0)
    (h5 : ⟪F.N 5, vbU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, vbU x⟫)
    (h6 : 0 < ⟪F.N 6, vbU x⟫)
    (hne : vmC x / vmB x ≠ vmBe x / vmGa x)
    : Gen.LexAny F := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact nkj_vbc5_lt F hc hRA hdec h0 h1 h5 h2 h6 h
  · exact nkj_vbc5_gt F hc hRA hdec h0 h1 h5 h2 h6 h

/-- **5-sign V_BC without hkJ** (K_aff = 0 not needed: the five level-1 signs and f2, f6 are hypotheses). -/
theorem lexAny_of_vbc5_nokJ (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (h0 : ⟪F.N 0, vbU x⟫ < 0) (h1 : ⟪F.N 1, vbU x⟫ < 0) (h5 : ⟪F.N 5, vbU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, vbU x⟫) (h6 : 0 < ⟪F.N 6, vbU x⟫)
    (hne : vmC x / vmB x ≠ vmBe x / vmGa x) : Gen.LexAny F
  :=
  lexAny_of_vbc5_nokJ_g F hc hRA hdec h0 h1 h5 h2 h6 hne

theorem nkj_idB1 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) :
    vmAl x * vsGa1 x < vsAl1 x * vmGa x := by
  have T := Minimality.T24.M4.type24OfFac F
  have hD := T.det_ne
  have hq : x 3 - x 4 = t • (x 5 - x 4) + (1 - s - t) • (x 0 - x 4) := by
    linear_combination (norm := module) hdec
  have hV : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) = t * det3 (x 0 - x 4) (x 5 - x 4) (x 6 - x 4) := by
    rw [hq]
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have key := det3_comb (x 0 - x 4) (x 3 - x 4) (x 6 - x 4)
    (⟪x 1 - x 4, x 0 - x 4⟫ / vmA x) (⟪x 1 - x 4, x 3 - x 4⟫ / vmB x) (⟪x 1 - x 4, x 6 - x 4⟫ / vmC x)
    (⟪x 2 - x 4, x 0 - x 4⟫ / vmA x) (⟪x 2 - x 4, x 3 - x 4⟫ / vmB x) (⟪x 2 - x 4, x 6 - x 4⟫ / vmC x)
    0 1 0
  have e1 := vm_span F hc hRA hdec (x 1 - x 4)
  have e2 := vm_span F hc hRA hdec (x 2 - x 4)
  have e3 : x 3 - x 4 = (0:ℝ) • (x 0 - x 4) + (1:ℝ) • (x 3 - x 4) + (0:ℝ) • (x 6 - x 4) := by module
  rw [← e1, ← e2, ← e3] at key
  rw [vs_vol_det] at key
  have hX : det3 (x 1 - x 4) (x 2 - x 4) (x 3 - x 4) =
      (vmAl x * vsGa1 x - vsAl1 x * vmGa x) * det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) := by
    rw [key]; unfold vmAl vmGa vsAl1 vsGa1; ring
  rw [vs_T F, hV, vs_V5 F] at hX
  have hD4 := vs_D4_pos F
  set X := vmAl x * vsGa1 x - vsAl1 x * vmGa x with hXdef
  have h2 : (X * (t * (oblX2 x 4 * (1 - oblX0 x 5 - oblX6 x 5) + oblX2 x 5 * (oblX0 x 4 + oblX6 x 4 - 1))) -
      (oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4)) * det24 x = 0 := by linear_combination hX
  have h3 := (mul_eq_zero.mp h2).resolve_right hD
  have h4 : 0 < t * (oblX2 x 4 * (1 - oblX0 x 5 - oblX6 x 5) + oblX2 x 5 * (oblX0 x 4 + oblX6 x 4 - 1)) :=
    mul_pos ht0 hD4
  have : X < 0 := by
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hn h4.le]
  linarith

/-- General form of `nkj_vacstar_w`: drops the unused hypotheses `hs hDK ht1`. -/
theorem nkj_vacstar_w_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h7 : F.f 7 (x 0) < F.f 7 (x 4))
    (hreg : vmC x / vmA x < vmAl x / vmGa x)
    (hid : vmAl x * vsGa1 x < vsAl1 x * vmGa x)
    (h2 : 0 < ⟪F.N 2, vsU x⟫)
    (h6 : 0 < ⟪F.N 6, vsU x⟫)
    : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc hRA hdec
  have ha4 := vm_a4_pos F
  obtain ⟨hmlo, hmhi, hE⟩ := vs_mu_props hid hreg hga
  have hmuA : vmC x < vsMu x * vmA x := by rwa [div_lt_iff₀ hA] at hmlo
  have hmu0 : 0 < vsMu x := lt_trans (div_pos hC hA) hmlo
  have hmuA0 : 0 < vsMu x * vmA x := mul_pos hmu0 hA
  have f1 := vs_f1 F hmuA
  have f2 := h2
  have f3 := vs_f3 F hmu0 hA
  have f4 := vs_f4 F
  have f4b := vm_f4b F
  have f5 := vs_f5 F hmuA ha4 hC
  have f6 := h6
  have f7 := vs_f7 F h7 hmuA0 hC
  have f8 := vs_f8 F hC
  have f0pos := vs_f0pos F
  have d43 := vs_dep43 F hc hRA hdec
  have d32 := vs_dep32 F hc hRA hdec hmhi
  have d30 := vs_dep30 F hc hRA hdec
  have d21 := vs_dep21 F hmhi hE
  have d40 := vs_dep40 F hc hdec
  have l4 : LexPos3 (-⟪F.N 4, vsU x⟫) (-⟪F.N 4, x 3 - x 4⟫) (-⟪F.N 4, x 0 - x 4⟫) :=
    Or.inr ⟨by rw [f4]; ring, Or.inl (by linarith)⟩
  rcases vs_lex_split _ _ _ f0pos with hP | hN
  · refine lexAny_of_view F vsL (vsFr x) vsRim5 ({0, 2, 3, 6} : Finset (Fin 9)) ({1, 4, 5, 7, 8} : Finset (Fin 9))
      [(1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .zero), (5, 0, .neg), (6, 0, .pos), (7, 0, .neg),
        (8, 0, .neg)]
      ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [(0, true), (4, false)] ⟨hP, l4⟩
      [[(4, 3)], [(3, 2)], [(2, 1)], [(4, 0)]] ⟨d43, d32, d21, d40⟩ (by decide)
  · refine lexAny_of_view F vsL (vsFr x) vsRim4 ({2, 3, 6} : Finset (Fin 9)) ({0, 1, 4, 5, 7, 8} : Finset (Fin 9))
      [(1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .zero), (5, 0, .neg), (6, 0, .pos), (7, 0, .neg),
        (8, 0, .neg)]
      ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [(0, false), (4, false)] ⟨hN, l4⟩
      [[(4, 3)], [(3, 2)], [(3, 0)]] ⟨d43, d32, d30⟩ (by decide)

theorem nkj_vacstar_w (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (hDK : k0DK x < 0) (ht1 : 1 ≤ t)
    (h7 : F.f 7 (x 0) < F.f 7 (x 4))
    (hreg : vmC x / vmA x < vmAl x / vmGa x)
    (hid : vmAl x * vsGa1 x < vsAl1 x * vmGa x)
    (h2 : 0 < ⟪F.N 2, vsU x⟫) (h6 : 0 < ⟪F.N 6, vsU x⟫) : Gen.LexAny F :=
  nkj_vacstar_w_g F hc hRA hdec h7 hreg hid h2 h6

/-- General form of `lexAny_of_vacstar_nokJ`: drops the unused hypotheses `hst hB3`. -/
theorem lexAny_of_vacstar_nokJ_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s)
    (ht0 : 0 < t)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (h7 : F.f 7 (x 0) < F.f 7 (x 4))
    (hreg : vmC x / vmA x < vmAl x / vmGa x)
    (h2 : 0 < ⟪F.N 2, vacU x⟫)
    (h6 : 0 < ⟪F.N 6, vacU x⟫)
    : Gen.LexAny F := by
  have hU : vacU x = vsU x := rfl
  rw [hU] at h2 h6
  exact nkj_vacstar_w_g F hc hRA hdec h7 hreg (nkj_idB1 F hc hRA hdec hs ht0 hB1) h2 h6

/-- **V_AC-star without hkJ**: f2, f6 signs on the level-1 vector as hypotheses. -/
theorem lexAny_of_vacstar_nokJ (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (ht1 : 1 ≤ t)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (h7 : F.f 7 (x 0) < F.f 7 (x 4))
    (hreg : vmC x / vmA x < vmAl x / vmGa x)
    (h2 : 0 < ⟪F.N 2, vacU x⟫) (h6 : 0 < ⟪F.N 6, vacU x⟫) : Gen.LexAny F
  :=
  lexAny_of_vacstar_nokJ_g F hc hRA hdec hs ht0 hB1 h7 hreg h2 h6

end Minimality.T24.OSpec
