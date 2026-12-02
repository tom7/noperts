module

public import Minimality.Type24OffOB1Res33
public import Minimality.Type24OffOB1J0AsmI
public import Minimality.Type24OffOB1J0AsmII
public import Minimality.Type24OffOB1J0AsmII2
public import Minimality.Type24OffOB1J0AsmIII
public import Minimality.Type24OffOB1J0AsmIV

/-!
# Type24OffOB1Res34

All34: the four J0 pieces ResJ0aF..dF reduced by the regime trees j0asm_I, j0asm_II + j0asm_restII, j0asm_III, j0asm_IV on both chords (64 directly, 52 via the mirror x o pi24 / sym24 F with s, t swapped) to the regime residues J0ResA..D; the regime split uses the kOm sign identity kJ = (Delta_2 / t) det3(x0 - x4, x3 - x4, x6 - x4) with D * det24 < 0 (j0w_kJ, j0w_Ddet_neg).  Open statement: open24Rupert_of_split_All34 (OpenOB1, OpenSpecialAll34).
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

/-- `D det24 < 0` for `D = det3 (x0-x4) (x3-x4) (x6-x4)`. -/
theorem j0w_Ddet_neg (F : S0xFac 9 s0x_S24 x) :
    det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det24 x < 0 := by
  have T := type24OfFac F
  have hD := T.det_ne
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e : ∀ v : Fin 7, x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    intro v
    have h := cramer_vec (x 1) (x 0) (x 2) (x 6) (x v) hD
    conv_lhs => rw [h]
    simp only [oblX0, oblX2, oblX6, det24, vol3]; abel
  have d0 : x 0 - x 4 = (1 - oblX0 x 4) • (x 0 - x 1) + (-oblX2 x 4) • (x 2 - x 1) + (-oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 0 - x 4 = (x 0 - x 1) - (x 4 - x 1) by abel, e 4]; module
  have d3 : x 3 - x 4 = (oblX0 x 3 - oblX0 x 4) • (x 0 - x 1) + (oblX2 x 3 - oblX2 x 4) • (x 2 - x 1) + (oblX6 x 3 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) by abel, e 3, e 4]; module
  have d6 : x 6 - x 4 = (-oblX0 x 4) • (x 0 - x 1) + (-oblX2 x 4) • (x 2 - x 1) + (1 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, e 4]; module
  have c1 := det3_comb (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (1 - oblX0 x 4) (-oblX2 x 4) (-oblX6 x 4)
    (oblX0 x 3 - oblX0 x 4) (oblX2 x 3 - oblX2 x 4) (oblX6 x 3 - oblX6 x 4)
    (-oblX0 x 4) (-oblX2 x 4) (1 - oblX6 x 4)
  rw [← d0, ← d3, ← d6] at c1
  have hv : vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := rfl
  rw [hv] at c1
  rw [c1]
  have e4 := fac_eval F 4 4
  have e3 := fac_eval F 4 3
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e3
  have P : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have Q : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  set Tc := (1 - oblX0 x 4) * ((oblX2 x 3 - oblX2 x 4) * (1 - oblX6 x 4) - (oblX6 x 3 - oblX6 x 4) * (-oblX2 x 4)) -
      (-oblX2 x 4) * ((oblX0 x 3 - oblX0 x 4) * (1 - oblX6 x 4) - (oblX6 x 3 - oblX6 x 4) * (-oblX0 x 4)) +
      (-oblX6 x 4) * ((oblX0 x 3 - oblX0 x 4) * (-oblX2 x 4) - (oblX2 x 3 - oblX2 x 4) * (-oblX0 x 4)) with hTc
  have key : Tc * F.f 4 (x 1) = - oblX2 x 4 * F.f 4 (x 3) := by
    rw [hTc]
    first
    | linear_combination (-(oblX2 x 4)) * e3 + (oblX2 x 3) * e4
    | linear_combination (-(oblX2 x 4)) * e3 - (oblX2 x 3) * e4
    | linear_combination (oblX2 x 4) * e3 + (oblX2 x 3) * e4
    | linear_combination (oblX2 x 4) * e3 - (oblX2 x 3) * e4
  have hT : Tc < 0 := by
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg hh (neg_nonneg.2 P.le), mul_pos hb4 (neg_pos.2 Q)]
  have : 0 < det24 x ^ 2 := by positivity
  nlinarith [mul_neg_of_neg_of_pos hT this]


/-- `kJ` in the chord-64 frame: `kJ = (Delta_2 / t) * D`. -/
theorem j0w_kJ (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) :
    det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) =
      (vmAl x - (s + t - 1) * vmBe x) / t * det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hR : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  have hsp := vm_span F hc hR hd (x 2 - x 4)
  have ht' : t ≠ 0 := ht0.ne'
  have h50 : x 5 - x 0 = t⁻¹ • (x 3 - x 0 - s • (x 4 - x 0)) := by
    rw [eq_inv_smul_iff₀ ht', show x 3 - x 0 - s • (x 4 - x 0) = t • (x 5 - x 0) by rw [hd]; abel]
  have k5 : x 5 - x 6 = ((s + t - 1) / t) • (x 0 - x 4) + (1 / t) • (x 3 - x 4) + (-1 : ℝ) • (x 6 - x 4) := by
    rw [show x 5 - x 6 = (x 5 - x 0) + (x 0 - x 4) - (x 6 - x 4) by abel, h50,
      show x 3 - x 0 - s • (x 4 - x 0) = (x 3 - x 4) - (x 0 - x 4) + s • (x 0 - x 4) by
        rw [show x 4 - x 0 = -(x 0 - x 4) by abel]; module]
    match_scalars <;> field_simp <;> ring
  have k2 : x 2 - x 6 = vmAl x • (x 0 - x 4) + vmBe x • (x 3 - x 4) + (vmGa x - 1) • (x 6 - x 4) := by
    have : x 2 - x 6 = (x 2 - x 4) - (x 6 - x 4) := by abel
    rw [this]
    conv_lhs => rw [hsp]
    simp only [vmAl, vmBe, vmGa]
    module
  have k4 : x 4 - x 6 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (-1 : ℝ) • (x 6 - x 4) := by
    rw [show x 4 - x 6 = -(x 6 - x 4) by abel]; module
  have c := det3_comb (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ((s + t - 1) / t) (1 / t) (-1) (vmAl x) (vmBe x)
    (vmGa x - 1) 0 0 (-1)
  rw [← k5, ← k2, ← k4] at c
  have hv : vol3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) = det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) := by
    simp only [det3_expand, vol3]; ring
  rw [c, hv]
  field_simp
  ring

/-- **kOm vs Delta_2** (chord-64 frame): `kOm < 0 -> Delta_2 > 0`. -/
theorem j0w_delta_pos (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hK : kOm x < 0) :
    (s + t - 1) * vmBe x < vmAl x := by
  have hD := j0w_Ddet_neg F
  have hk : kOm x = (vmAl x - (s + t - 1) * vmBe x) / t * (det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det24 x) := by
    rw [kOm, j0w_kJ F hRA hd ht0]
    have hv : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by simp only [det24, det3_expand, vol3]; ring
    rw [hv]; ring
  rw [hk] at hK
  by_contra hh
  push Not at hh
  have : (vmAl x - (s + t - 1) * vmBe x) / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ht0.le
  nlinarith [mul_nonneg (neg_nonneg.2 this) (neg_nonneg.2 hD.le)]

/-- `0 < kOm -> Delta_2 < 0`. -/
theorem j0w_delta_neg (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hK : 0 < kOm x) :
    vmAl x < (s + t - 1) * vmBe x := by
  have hD := j0w_Ddet_neg F
  have hk : kOm x = (vmAl x - (s + t - 1) * vmBe x) / t * (det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det24 x) := by
    rw [kOm, j0w_kJ F hRA hd ht0]
    have hv : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by simp only [det24, det3_expand, vol3]; ring
    rw [hv]; ring
  rw [hk] at hK
  by_contra hh
  push Not at hh
  have : 0 ≤ (vmAl x - (s + t - 1) * vmBe x) / t := div_nonneg (by linarith) ht0.le
  nlinarith [mul_nonneg this (neg_nonneg.2 hD.le)]


/-! ### The four regimes at one chord-64 frame -/

theorem j0w_I (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hK : kOm x < 0) (hs1 : s ≤ 1) :
    Gen.LexAny F ∨ J0AsmRestI F s t :=
  j0asm_I F hRA hd hs ht0 hst h4 h5 (j0w_delta_pos F hRA hd ht0 hK) hs1

theorem j0w_II (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hc5 : 0 < oblX6 x 5)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) (hK : kOm x < 0) (hs1 : 1 < s) :
    Gen.LexAny F ∨ J0AsmRestII2 x s t := by
  have hD := j0w_delta_pos F hRA hd ht0 hK
  rcases j0asm_II F hRA hd hs ht0 hst h4 h5 hc5 hB1 hD hs1 with l | r
  · exact Or.inl l
  · exact j0asm_restII F hRA hd hs ht0 hst h4 h5 hc5 hB1 hD hs1 r

theorem j0w_III (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hK : 0 < kOm x) (ht1 : t ≤ 1) :
    Gen.LexAny F ∨ J0AsmRestIII x s t :=
  j0asm_III F hRA hd hs ht0 hst h4 h5 (j0w_delta_neg F hRA hd ht0 hK) ht1

theorem j0w_IV (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hc5 : 0 < oblX6 x 5)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) (ht1 : 1 < t) :
    Gen.LexAny F ∨ J0AsmRestIV F s t :=
  j0asm_IV F hRA hd hs ht0 hst h4 h5 hc5 hB1 ht1

/-! ### The mirror data for the chord-52 cells -/

theorem j0w_mirror_data (F : S0xFac 9 s0x_S24 x) (hRA : J64RA52 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) :
    J64RA64w (x ∘ Sym.pi24) ∧
    (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 0 =
      t • ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) + s • ((x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0) ∧
    1 ≤ oblX0 (x ∘ Sym.pi24) 4 ∧ 1 ≤ oblX0 (x ∘ Sym.pi24) 5 ∧ 0 < oblX6 (x ∘ Sym.pi24) 5 ∧
    oblX0 (x ∘ Sym.pi24) 4 * oblX6 (x ∘ Sym.pi24) 3 - oblX0 (x ∘ Sym.pi24) 3 * oblX6 (x ∘ Sym.pi24) 4 < 0 := by
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  obtain ⟨r1, r2, r3⟩ := hRA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [J64RA64w, Function.comp_apply, Sym.pi24_6, Sym.pi24_4, Sym.pi24_5, Sym.pi24_0]
    exact ⟨r1, r2, r3⟩
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hd]; abel
  · rw [Sym.oblX0_comp_pi24]; exact h5
  · rw [Sym.oblX0_comp_pi24]; exact h4
  · rw [Sym.oblX6_comp_pi24]; exact hb4
  · rw [Sym.oblX0_comp_pi24, Sym.oblX0_comp_pi24, Sym.oblX6_comp_pi24, Sym.oblX6_comp_pi24]
    simp only [Sym.pi24_4, Sym.pi24_3]
    linarith


/-! ### The eight cells -/

/-- Residue of `ResJ0aF` (kOm < 0, s <= 1): regime I on chord 64, regime III of the mirror on chord 52. -/
def J0ResA {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (J64RA64w x ∧ J0AsmRestI F s t) ∨ (J64RA52 x ∧ J0AsmRestIII (x ∘ Sym.pi24) t s)
/-- Residue of `ResJ0bF` (kOm < 0, 1 < s): regime II (after `j0asm_restII`) / mirror regime IV. -/
def J0ResB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (J64RA64w x ∧ J0AsmRestII2 x s t) ∨ (J64RA52 x ∧ J0AsmRestIV (Sym.sym24 F) t s)
/-- Residue of `ResJ0cF` (0 < kOm, t <= 1): regime III / mirror regime I. -/
def J0ResC {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (J64RA64w x ∧ J0AsmRestIII x s t) ∨ (J64RA52 x ∧ J0AsmRestI (Sym.sym24 F) t s)
/-- Residue of `ResJ0dF` (0 < kOm, 1 < t): regime IV / mirror regime II. -/
def J0ResD {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (J64RA64w x ∧ J0AsmRestIV F s t) ∨ (J64RA52 x ∧ J0AsmRestII2 (x ∘ Sym.pi24) t s)

/-- The hole facts used by every cell. -/
theorem j0w_facts {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) :
    1 ≤ oblX0 x 4 ∧ 1 ≤ oblX0 x 5 ∧ 0 < oblX6 x 5 ∧
    oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 ∧
    0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 := by
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  obtain ⟨b1, b2, -⟩ := resid24_frame_signs h.2.2.1 hO
  exact ⟨h4, h5, (type24OfFac F).X6_pos (v := 5) (by decide), b1, b2⟩

theorem j0a_reduce {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0aF F s) : Gen.LexAny F ∨ J0ResA F s t := by
  obtain ⟨h4, h5, hc5, b1, b2⟩ := j0w_facts h hO
  obtain ⟨-, -, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  have hK : kOm x < 0 := p.1.1.1.1.1
  have hs1 : s ≤ 1 := p.1.1.1.1.2.1
  rcases j0RACut_of_hole (holeFull_of_hole24 h) s t hs ht hst hd h4 h5 b1 b2 b3 b4 (Or.inl p) with hRA | hRA
  · rcases j0w_I F hRA hd hs ht hst h4 h5 hK hs1 with l | r
    · exact Or.inl l
    · exact Or.inr (Or.inl ⟨hRA, r⟩)
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := j0w_mirror_data F hRA hd h4 h5 b2
    have hK' : 0 < kOm (x ∘ Sym.pi24) := by rw [sp2_kOm_pi24]; linarith
    rcases j0w_III (Sym.sym24 F) m1 m2 ht hs (by linarith) m3 m4 hK' hs1 with l | r
    · exact Or.inl (Sym.lexAny_sym F l)
    · exact Or.inr (Or.inr ⟨hRA, r⟩)

theorem j0b_reduce {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0bF F s) : Gen.LexAny F ∨ J0ResB F s t := by
  obtain ⟨h4, h5, hc5, b1, b2⟩ := j0w_facts h hO
  obtain ⟨-, -, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  have hK : kOm x < 0 := p.1.1.1.1.1
  have hs1 : 1 < s := p.1.1.1.1.2.1
  rcases j0RACut_of_hole (holeFull_of_hole24 h) s t hs ht hst hd h4 h5 b1 b2 b3 b4 (Or.inr (Or.inl p)) with hRA | hRA
  · rcases j0w_II F hRA hd hs ht hst h4 h5 hc5 b1 hK hs1 with l | r
    · exact Or.inl l
    · exact Or.inr (Or.inl ⟨hRA, r⟩)
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := j0w_mirror_data F hRA hd h4 h5 b2
    rcases j0w_IV (Sym.sym24 F) m1 m2 ht hs (by linarith) m3 m4 m5 m6 hs1 with l | r
    · exact Or.inl (Sym.lexAny_sym F l)
    · exact Or.inr (Or.inr ⟨hRA, r⟩)

theorem j0c_reduce {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0cF F t) : Gen.LexAny F ∨ J0ResC F s t := by
  obtain ⟨h4, h5, hc5, b1, b2⟩ := j0w_facts h hO
  obtain ⟨-, -, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  have hK : 0 < kOm x := p.1.1.1.1.1
  have ht1 : t ≤ 1 := p.1.1.1.1.2.1
  rcases j0RACut_of_hole (holeFull_of_hole24 h) s t hs ht hst hd h4 h5 b1 b2 b3 b4 (Or.inr (Or.inr (Or.inl p))) with hRA | hRA
  · rcases j0w_III F hRA hd hs ht hst h4 h5 hK ht1 with l | r
    · exact Or.inl l
    · exact Or.inr (Or.inl ⟨hRA, r⟩)
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := j0w_mirror_data F hRA hd h4 h5 b2
    have hK' : kOm (x ∘ Sym.pi24) < 0 := by rw [sp2_kOm_pi24]; linarith
    rcases j0w_I (Sym.sym24 F) m1 m2 ht hs (by linarith) m3 m4 hK' ht1 with l | r
    · exact Or.inl (Sym.lexAny_sym F l)
    · exact Or.inr (Or.inr ⟨hRA, r⟩)

theorem j0d_reduce {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0dF F t) : Gen.LexAny F ∨ J0ResD F s t := by
  obtain ⟨h4, h5, hc5, b1, b2⟩ := j0w_facts h hO
  obtain ⟨-, -, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  have hK : 0 < kOm x := p.1.1.1.1.1
  have ht1 : 1 < t := p.1.1.1.1.2.1
  rcases j0RACut_of_hole (holeFull_of_hole24 h) s t hs ht hst hd h4 h5 b1 b2 b3 b4 (Or.inr (Or.inr (Or.inr p))) with hRA | hRA
  · rcases j0w_IV F hRA hd hs ht hst h4 h5 hc5 b1 ht1 with l | r
    · exact Or.inl l
    · exact Or.inr (Or.inl ⟨hRA, r⟩)
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := j0w_mirror_data F hRA hd h4 h5 b2
    have hK' : kOm (x ∘ Sym.pi24) < 0 := by rw [sp2_kOm_pi24]; linarith
    rcases j0w_II (Sym.sym24 F) m1 m2 ht hs (by linarith) m3 m4 m5 m6 hK' ht1 with l | r
    · exact Or.inl (Sym.lexAny_sym F l)
    · exact Or.inr (Or.inr ⟨hRA, r⟩)


/-! ### All34 -/

def Q45ResSTG34 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  J0ResA F s t ∨ J0ResB F s t ∨ K0RestRA3 F s t ∨ J0ResC F s t ∨ J0ResD F s t

def Q45ResWG34 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG34 F s t

/-- The four J0 pieces of `Q45ResSTG33` reduce to the regime residues (or `LexAny`, impossible on the hole). -/
theorem q45ResSTG34_of_33 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (p : Q45ResSTG33 F s t) : Q45ResSTG34 F s t := by
  have hL : ¬ Gen.LexAny F := (holeFull_of_hole24 h).1.2.2.2.1
  rcases p with p | p | p | p | p
  · rcases j0a_reduce h hO hd hs ht hst p with l | r
    exacts [(hL l).elim, Or.inl r]
  · rcases j0b_reduce h hO hd hs ht hst p with l | r
    exacts [(hL l).elim, Or.inr (Or.inl r)]
  · exact Or.inr (Or.inr (Or.inl p))
  · rcases j0c_reduce h hO hd hs ht hst p with l | r
    exacts [(hL l).elim, Or.inr (Or.inr (Or.inr (Or.inl r)))]
  · rcases j0d_reduce h hO hd hs ht hst p with l | r
    exacts [(hL l).elim, Or.inr (Or.inr (Or.inr (Or.inr r)))]

theorem resW_dispatch_all34 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG34 F := by
  rcases resW_dispatch_all33 h hO hR with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact Or.inl hr
  · exact Or.inr ⟨s, t, hs, ht, hst, hd, q45ResSTG34_of_33 h hO hs ht hst hd hp⟩

def OpenSpecialAll34 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG34 F → IsRupert (univ.image x)

theorem open24Rupert_of_split_All34 (h1 : OpenOB1) (h2 : OpenSpecialAll34) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all34 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g

end Minimality.T24.OSpec
