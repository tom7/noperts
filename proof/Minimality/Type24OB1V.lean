module

public import Minimality.Type24OB1Fix

/-!
# Type 24 on `OB1`: pairs with a V side (nopert229 notes/OB1-ASSEMBLY.md, section OB1V)

`OB1VOpenEmpty` (Type24OB1Fix) is reduced to the U Props of Type24OB1Fix and a V/E statement:

- `ob1v_phi3u_twin_id`: `b₃ φ₃(u') + c₃ φ₃(u) = -(1 + ω₃) f₃(x₁) > 0` (`u'` = the twin's `u`; facet `0345` and `ω₃`
  are `π₂₄`-invariant), so `ob1v_twin_phi3u_pos` / `ob1v_phi3u_pos_of_twin`: a V side never has a V twin, and
  `ob1v_res_EU`: the twin's residue is E or U.
- `ob1VOpenEmpty_of_VE`: a U twin is never open (`not_open'_of_uRes`), so `OB1UPlus → OB1UMinus → OB1UTie →
  OB1VEOpenEmpty → OB1VOpenEmpty`; `openOB1_of_parts_VE`.
- The V side closer: `P5E2Hyp` (the `P.t5_21_61` germ at the zero `l₂ = f₂(x₁) / f₂(x₆)` of `-φ₂`: four facet
  signs and `Rim5OK` at `w(l₂)`), `p5GermHyp_of_p5E2`; `OB1VClose := P5E2Hyp ∨ C164EndHyp'`.
- `OB1VEClose` [OPEN, SAMPLED]: on a V/E pair the V side has `OB1VClose`; `ob1VEOpenEmpty_of_close`,
  `ob1VOpenEmpty_of_close`, `openOB1_of_parts_close`.  (`P5E2Hyp` alone FAILS on 6 exact V/E pairs, closed there
  by `C164EndHyp`.)
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone
open Minimality.T24.Fibre236

variable {x : Fin 7 → ℝ³}

/-- **The `φ₃(u)` twin identity:** `b₃ φ₃(u') + c₃ φ₃(u) = -(1 + ω₃) f₃(x₁)`, where `u' = a2u (x ∘ π₂₄)`
is the twin's `u` and `f = F.f 3` (facet `0345` is fixed by `π₂₄`). -/
theorem ob1v_phi3u_twin_id (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 3 * ⟪(Sym.sym24 F).N 3, a2u (x ∘ Sym.pi24)⟫ + oblX6 x 3 * ⟪F.N 3, a2u x⟫ =
      -(1 + omega3 x) * F.f 3 (x 1) := by
  have T := type24OfFac F
  have hc3 : oblX6 x 3 = 1 + omega3 x * oblX0 x 3 - oblX2 x 3 := by linarith [T.eq3]
  have e33 := fac_eval F 3 3
  rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at e33
  have hN : (Sym.sym24 F).N 3 = F.N 3 := by simp [Sym.sym24_N]
  have hphi : ⟪F.N 3, a2u x⟫ = -(1 + omega3 x) * F.f 3 (x 1) + omega3 x * F.f 3 (x 6) := by
    rw [a2u, inner_add_right, real_inner_smul_right, ← F.hN 3 (x 0) (x 1), ← F.hN 3 (x 6) (x 1),
      F.zero 3 0 (by decide)]
    ring
  have hphi' : ⟪(Sym.sym24 F).N 3, a2u (x ∘ Sym.pi24)⟫ =
      -(1 + omega3 x) * F.f 3 (x 1) + omega3 x * F.f 3 (x 2) := by
    rw [hN, a2u, Sym.omega3_comp_pi24]
    simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_1, Sym.pi24_6]
    rw [inner_add_right, real_inner_smul_right, ← F.hN 3 (x 0) (x 1), ← F.hN 3 (x 2) (x 1),
      F.zero 3 0 (by decide)]
    ring
  rw [hphi, hphi']
  linear_combination (-omega3 x) * e33 - F.f 3 (x 1) * hc3

/-- **A V side has a U or E twin:** `φ₃(u) ≤ 0` on `x` gives `φ₃(u') > 0` on the twin. -/
theorem ob1v_twin_phi3u_pos (F : S0xFac 9 s0x_S24 x) (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) :
    0 < ⟪(Sym.sym24 F).N 3, a2u (x ∘ Sym.pi24)⟫ := by
  have T := type24OfFac F
  have hb3 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hc3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have h0 : 0 < 1 + omega3 x := by
    have := h236_pos_of_fac F (v := 0) (by decide); rwa [(h236_vals T).2.1] at this
  have hid := ob1v_phi3u_twin_id F
  by_contra hn; push Not at hn
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hb3.le hn, mul_nonpos_of_nonneg_of_nonpos hc3.le hN3,
    mul_pos h0 (neg_pos.mpr hf1)]

/-- The converse direction: `φ₃(u') ≤ 0` on the twin gives `φ₃(u) > 0` on `x`. -/
theorem ob1v_phi3u_pos_of_twin (F : S0xFac 9 s0x_S24 x)
    (hN3 : ⟪(Sym.sym24 F).N 3, a2u (x ∘ Sym.pi24)⟫ ≤ 0) : 0 < ⟪F.N 3, a2u x⟫ := by
  have T := type24OfFac F
  have hb3 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hc3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have h0 : 0 < 1 + omega3 x := by
    have := h236_pos_of_fac F (v := 0) (by decide); rwa [(h236_vals T).2.1] at this
  have hid := ob1v_phi3u_twin_id F
  by_contra hn; push Not at hn
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hb3.le hN3, mul_nonpos_of_nonneg_of_nonpos hc3.le hn,
    mul_pos h0 (neg_pos.mpr hf1)]

/-- With `φ₃(u) > 0`, the residue of a side is the E or the U residue (the V disjunct needs `φ₃(u) ≤ 0`). -/
theorem ob1v_res_EU (F : S0xFac 9 s0x_S24 x) (hN3 : 0 < ⟪F.N 3, a2u x⟫) (r : OB1Residue x F) :
    OB1ERes x F ∨ OB1URes x F := by
  rcases r with hE | hu | hv
  · exact Or.inl hE
  · exact Or.inr hu
  · exact absurd hv.2.1 (not_le.mpr hN3)

/-- **[OPEN] V/E pairs:** a V residue side whose twin is an E residue side (either orientation) is not open on
both sides.  [SAMPLED, notes OB1V: on every sampled V/E hole-form pair the V side carries `P5GermHyp`.] -/
def OB1VEOpenEmpty : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) ∨ OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F)) →
    OB1SideOpen' x F → OB1SideOpen' (x ∘ Sym.pi24) (Sym.sym24 F) → False

/-- **Reduction of `OB1VOpenEmpty`:** a V side never has a V twin (`ob1v_twin_phi3u_pos`), a U twin is never open
(the three U Props), so only V/E pairs remain. -/
theorem ob1VOpenEmpty_of_VE (hU : OB1UPlus) (hM : OB1UMinus) (hT : OB1UTie) (hVE : OB1VEOpenEmpty) :
    OB1VOpenEmpty := by
  intro x F hC hO hA hA' r r' hv o o'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have hO' : H24K.SAT.OB1 (x ∘ Sym.pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  rcases hv with hv | hv
  · rcases ob1v_res_EU (Sym.sym24 F) (ob1v_twin_phi3u_pos F hv.2.1) r' with hE' | hu'
    · exact hVE x F hC hO hA hA' (Or.inl ⟨hv, hE'⟩) o o'
    · exact not_open'_of_uRes hU hM hT (Sym.sym24 F) hC' hO' hA' hu' o'
  · rcases ob1v_res_EU F (ob1v_phi3u_pos_of_twin F hv.2.1) r with hE | hu
    · exact hVE x F hC hO hA hA' (Or.inr ⟨hE, hv⟩) o o'
    · exact not_open'_of_uRes hU hM hT F hC hO hA hu o

/-- **The chain with the V/E Prop:** `OB1VOpenEmpty` is replaced by the smaller `OB1VEOpenEmpty`. -/
theorem openOB1_of_parts_VE (hU : OB1UPlus) (hM : OB1UMinus) (hT : OB1UTie) (hEE : OB1EEOpenEmpty)
    (hVE : OB1VEOpenEmpty) : OpenOB1 :=
  openOB1_of_parts hU hM hT hEE (ob1VOpenEmpty_of_VE hU hM hT hVE)

/-! ## The `P.t5` germ at the zero of facet `025` -/

/-- The zero `l₂ = f₂(x₁) / f₂(x₆)` of `-φ₂` on the `P.t5_21_61` segment `w(l) = (1 - l)(x₂ - x₁) + l(x₆ - x₁)`
(`-φ₂(w(l)) = f₂(x₁) - l f₂(x₆)`). -/
noncomputable def ob1vL2 (F : S0xFac 9 s0x_S24 x) : ℝ := F.f 2 (x 1) / F.f 2 (x 6)

/-- The view `w(l₂)` on the `P.t5_21_61` segment. -/
noncomputable def ob1vW2 (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  (1 - ob1vL2 F) • (x 2 - x 1) + ob1vL2 F • (x 6 - x 1)

/-- **The `P.t5` germ letters at `l₂`:** `l₂ < 1`, the four other facet forms of `P.t5_21_61` positive at `w(l₂)`, and
`Rim5OK` on `(z₀, z₄, z₆, z₂, z₅)` there. -/
def P5E2Hyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ob1vL2 F < 1 ∧ 0 < ⟪F.N 3, ob1vW2 F⟫ ∧ 0 < ⟪-F.N 4, ob1vW2 F⟫ ∧ 0 < ⟪F.N 6, ob1vW2 F⟫ ∧
    0 < ⟪F.N 8, ob1vW2 F⟫ ∧
    Rim5OK ⟪x 0, ob1vW2 F⟫ ⟪x 4, ob1vW2 F⟫ ⟪x 6, ob1vW2 F⟫ ⟪x 2, ob1vW2 F⟫ ⟪x 5, ob1vW2 F⟫

/-- `-φ₂` vanishes at `w(l₂)` and rises along `E₁ - E₀` once `l₂ < 1`. -/
theorem ob1v_N2_W2 (F : S0xFac 9 s0x_S24 x) :
    ⟪-F.N 2, ob1vW2 F⟫ = 0 := by
  have h6 : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
  rw [ob1vW2, inner_neg_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    ← F.hN 2 (x 2) (x 1), ← F.hN 2 (x 6) (x 1), F.zero 2 2 (by decide), ob1vL2]
  have : F.f 2 (x 6) ≠ 0 := h6.ne
  field_simp
  ring

/-- **`P5E2Hyp` gives the `P.t5` germ bundle** (`l₀ = l₂`, `dir = E₁ - E₀`). -/
theorem p5GermHyp_of_p5E2 (F : S0xFac 9 s0x_S24 x) (h : P5E2Hyp x F) : P5GermHyp x F := by
  obtain ⟨hl1, h3, h4, h6, h8, hR⟩ := h
  have f1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have f6 : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
  have hl0 : 0 < ob1vL2 F := div_pos_of_neg_of_neg f1 f6
  have hrise : 0 < ⟪-F.N 2, (x 6 - x 1) - (x 2 - x 1)⟫ := by
    rw [inner_neg_left, inner_sub_right, ← F.hN 2 (x 2) (x 1), ← F.hN 2 (x 6) (x 1), F.zero 2 2 (by decide)]
    have : F.f 2 (x 1) / F.f 2 (x 6) < 1 := hl1
    rw [div_lt_one_of_neg f6] at this
    linarith
  refine ⟨ob1vL2 F, (x 6 - x 1) - (x 2 - x 1), hl0, hl1, Or.inl rfl, fun i => ?_, hR⟩
  fin_cases i
  · exact Or.inr ⟨ob1v_N2_W2 F, hrise⟩
  · exact Or.inl h3
  · exact Or.inl h4
  · exact Or.inl h6
  · exact Or.inl h8

/-- A side with `P5E2Hyp` is not open. -/
theorem not_open'_of_p5E2 (F : S0xFac 9 s0x_S24 x) (h : P5E2Hyp x F) : ¬ OB1SideOpen' x F :=
  fun o => o.2.2.2.2 (p5GermHyp_of_p5E2 F h)

/-- A side with the tie-tolerant `c0164` bundle `C164EndHyp'` is not open. -/
theorem not_open'_of_c164End' (F : S0xFac 9 s0x_S24 x) (h : C164EndHyp' x F) : ¬ OB1SideOpen' x F :=
  fun o => o.2.2.1 h

/-- The V side closers: the `P.t5` germ at `l₂` or the tie-tolerant `c0164` bundle. -/
def OB1VClose (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop := P5E2Hyp x F ∨ C164EndHyp' x F

theorem not_open'_of_vClose (F : S0xFac 9 s0x_S24 x) (h : OB1VClose x F) : ¬ OB1SideOpen' x F := by
  rcases h with h | h
  · exact not_open'_of_p5E2 F h
  · exact not_open'_of_c164End' F h

/-- **[OPEN] `OB1VEClose`:** on a V/E pair (`CbarIn`, `OB1`, `A236E` on both sides), the V side has `P5E2Hyp` or
`C164EndHyp'`.  [SAMPLED, notes OB1V: holds on all 3452 exact V/E hole-form pairs; `P5E2Hyp` alone fails on 6 of
them (nopert229 data/hard/holekit/ob1v_p5cx.lines), closed there by `C164EndHyp`.] -/
def OB1VEClose : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → OB1VClose x F) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) → OB1VClose (x ∘ Sym.pi24) (Sym.sym24 F))

theorem ob1VEOpenEmpty_of_close (h : OB1VEClose) : OB1VEOpenEmpty := by
  intro x F hC hO hA hA' hv o o'
  obtain ⟨h1, h2⟩ := h x F hC hO hA hA'
  rcases hv with hv | hv
  · exact not_open'_of_vClose F (h1 hv) o
  · exact not_open'_of_vClose (Sym.sym24 F) (h2 hv) o'

/-- **`OB1VOpenEmpty` from the U Props and `OB1VEClose`.** -/
theorem ob1VOpenEmpty_of_close (hU : OB1UPlus) (hM : OB1UMinus) (hT : OB1UTie) (h : OB1VEClose) :
    OB1VOpenEmpty :=
  ob1VOpenEmpty_of_VE hU hM hT (ob1VEOpenEmpty_of_close h)

/-- **The chain:** `OB1UPlus → OB1UMinus → OB1UTie → OB1EEOpenEmpty → OB1VEClose → OpenOB1`. -/
theorem openOB1_of_parts_close (hU : OB1UPlus) (hM : OB1UMinus) (hT : OB1UTie) (hEE : OB1EEOpenEmpty)
    (h : OB1VEClose) : OpenOB1 :=
  openOB1_of_parts_VE hU hM hT hEE (ob1VEOpenEmpty_of_close h)

end Minimality.T24.Cell
