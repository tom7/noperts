module

public import Minimality.Type24OB1EE2
public import Minimality.Type24OB1EEK
public import Minimality.Type24CorePieces27

/-!
# Type 24 on `OB1`: the E/E pair statement `OB1EE2Close` split by class (nopert229 notes/OB1-ASSEMBLY.md, OB1EE3)

`OB1EE2Close` (Type24OB1EE2) asks: on an E/E pair one side has `B0At46`, `B0EndGermEE` or `P5At3`.  Split by
`a₄, a₅` vs `1` (`π₂₄` swaps them):

- `OB1EE3O` (`a₄, a₅ ≤ 1`): the end germ on some side [OPEN, SAMPLED: 38 exact pairs];
- `OB1EE3MM` (`a₄, a₅ > 1`): `B0At46` on some side [OPEN, SAMPLED: 4 exact pairs; Carbon A102 Thm 3.1 says this class
  is empty, which is FALSE: the class is non-empty on exact E/E pairs];
- `OB1EE3Edge` (`a₅ = 1 < a₄` or `a₄ = 1 < a₅`) [OPEN, no sampled instance];
- `P` / `M` pairs (`a₅ < 1 < a₄` on the P side): proved here (`ob1ee3_pSide_of_rim`) that on a P side with the G-free
  letters `ob1ee3_PShape` (`ω₄ ω₅ > 1`, facets `6`, `8` positive at `w(l₃)`, `σ < 1`) the closers `P5At3` /
  `B0EndGermEE` reduce to RIM letters only: `Rim5OK` at `w(l₃)` or a `B0` certificate at `x₅ - x₀`.  Facets `2`, `3`,
  `4` at `w(l₃)` are automatic (`ob1ee3_P5fac`; `a₅ < 1 < a₄` makes the facet-`3` zero lie strictly between the `025`
  and `046` cuts).  Residue: `OB1EE3PShapeP` [OPEN, SAMPLED, G-free conclusion] and `OB1EE3PMRim` [OPEN, SAMPLED: rim
  letters on P, or `B0At46` on M].

`ob1ee2Close_of_ee3 : OB1EE3O → OB1EE3MM → OB1EE3Edge → OB1EE3PShapeP → OB1EE3PMRim → OB1EE2Close`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## The P side: facets of `P5At3` -/

/-- Forms at `w(l₃) = (1 - l₃)(x₂ - x₁) + l₃ (x₆ - x₁)`. -/
theorem ob1ee3_w3_inner (F : S0xFac 9 s0x_S24 x) (v : ℝ³) :
    ⟪v, ob1ee2_w3 F⟫ = (1 - ob1ee2_l3 F) * ⟪v, x 2 - x 1⟫ + ob1ee2_l3 F * ⟪v, x 6 - x 1⟫ := by
  simp only [ob1ee2_w3, inner_add_right, real_inner_smul_right]

/-- **Facets `2`, `3`, `4` of `P5At3` on a P side** (`a₅ < 1 < a₄`, `ω₄ > 0`, `ω₄ ω₅ > 1`): facet `3` is positive
at the `025` cut `w_{P5,L}` and negative at the `046` cut `w_{P5,R}` (Hydrogen `hm_N3_wP5L/R`), so its zero `l₃` lies
strictly between them, where `-N₂` (zero at `w_{P5,L}`, rising) and `-N₄` (zero at `w_{P5,R}`, falling) are
positive.  (`ω₅ > 0` is not assumed: it follows from `ω₄ > 0` and `ω₄ ω₅ > 1`.) -/
theorem ob1ee3_P5fac (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hω : 1 < omega4 x * omega5 x) (ha5 : oblX0 x 5 < 1) (ha4 : 1 < oblX0 x 4) :
    0 < ob1ee2_l3 F ∧ ob1ee2_l3 F < 1 ∧ 0 < ⟪F.N 3, x 2 - x 6⟫ ∧
      0 < ⟪-F.N 2, ob1ee2_w3 F⟫ ∧ 0 < ⟪-F.N 4, ob1ee2_w3 F⟫ := by
  have T := type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  set A := ⟪F.N 3, x 2 - x 1⟫ with hA
  set B := ⟪F.N 3, x 6 - x 1⟫ with hB
  have hL : ⟪F.N 3, hm_wP5L x⟫ = omega5 x * A + B := by
    simp only [hm_wP5L, inner_add_right, real_inner_smul_right, hA, hB]
  have hR : ⟪F.N 3, hm_wP5R x⟫ = A + omega4 x * B := by
    simp only [hm_wP5R, inner_add_right, real_inner_smul_right, hA, hB]
  have hLp : 0 < omega5 x * A + B := by
    have e := hm_N3_wP5L F
    have hf : 0 < -F.f 3 (x 2) := neg_pos.mpr (F.neg 3 2 (by decide))
    rw [hL] at e
    have : 0 < oblX6 x 5 * (omega5 x * A + B) := by rw [e]; exact mul_pos (by linarith) hf
    exact pos_of_mul_pos_right this hc5.le
  have hRn : A + omega4 x * B < 0 := by
    have e := hm_N3_wP5R F
    have hf : 0 < -F.f 3 (x 6) := neg_pos.mpr (F.neg 3 6 (by decide))
    rw [hR] at e
    have : oblX2 x 4 * (A + omega4 x * B) < 0 := by
      rw [e]; exact mul_neg_of_neg_of_pos (by linarith) hf
    by_contra h; push Not at h; nlinarith
  have hApos : 0 < A := by nlinarith
  have hBneg : B < 0 := by nlinarith
  have hd : ⟪F.N 3, x 2 - x 6⟫ = A - B := by
    rw [hA, hB, ← inner_sub_right]; congr 1; abel
  have hdpos : 0 < A - B := by linarith
  have hl : ob1ee2_l3 F * (A - B) = A := by
    rw [ob1ee2_l3, hd, div_mul_cancel₀ _ hdpos.ne']
  have hl0 : 0 < ob1ee2_l3 F := by
    rw [ob1ee2_l3, hd]; exact div_pos hApos hdpos
  have hl1 : ob1ee2_l3 F < 1 := by
    rw [ob1ee2_l3, hd, div_lt_one hdpos]; linarith
  -- facet 2 (`025`): zero at `w_{P5,L}`
  set P := ⟪F.N 2, x 2 - x 1⟫ with hP
  set Q := ⟪F.N 2, x 6 - x 1⟫ with hQ
  have hPpos : 0 < P := by
    rw [hP, ← F.hN 2 (x 2) (x 1), F.zero 2 2 (by decide)]
    linarith [F.neg 2 1 (by decide)]
  have hPQ : omega5 x * P + Q = 0 := by
    have h := congrArg (fun v => ⟪F.N 2, v⟫) (hm_wP5L_decomp F)
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, ← F.hN 2 (x 5) (x 0), ← F.hN 2 (x 0) (x 2), F.zero 2 5 (by decide), F.zero 2 0 (by decide),
      F.zero 2 2 (by decide)] at h
    have h' : ⟪F.N 2, hm_wP5L x⟫ = omega5 x * P + Q := by
      simp only [hm_wP5L, inner_add_right, real_inner_smul_right, hP, hQ]
    rw [h'] at h
    have : oblX6 x 5 * (omega5 x * P + Q) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hc5.ne'
    · exact h0
  -- facet 4 (`046`): zero at `w_{P5,R}`
  set R := ⟪F.N 4, x 2 - x 1⟫ with hRR
  set S := ⟪F.N 4, x 6 - x 1⟫ with hS
  have hSpos : 0 < S := by
    rw [hS, ← F.hN 4 (x 6) (x 1), F.zero 4 6 (by decide)]
    linarith [F.neg 4 1 (by decide)]
  have hRS : R + omega4 x * S = 0 := by
    have h := congrArg (fun v => ⟪F.N 4, v⟫) (hm_wP5R_decomp F)
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, ← F.hN 4 (x 4) (x 6), ← F.hN 4 (x 0) (x 6), F.zero 4 4 (by decide), F.zero 4 0 (by decide),
      F.zero 4 6 (by decide)] at h
    have h' : ⟪F.N 4, hm_wP5R x⟫ = R + omega4 x * S := by
      simp only [hm_wP5R, inner_add_right, real_inner_smul_right, hRR, hS]
    rw [h'] at h
    have : oblX2 x 4 * (R + omega4 x * S) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hb4.ne'
    · exact h0
  refine ⟨hl0, hl1, by rw [hd]; exact hdpos, ?_, ?_⟩
  · -- `⟪-N₂, w₃⟫ = P ((1 + ω₅) l₃ - 1)` and `((1 + ω₅) l₃ - 1)(A - B) = ω₅ A + B > 0`
    rw [inner_neg_left, ob1ee3_w3_inner F, ← hP, ← hQ]
    have k : ((1 + omega5 x) * ob1ee2_l3 F - 1) * (A - B) = omega5 x * A + B := by
      linear_combination (1 + omega5 x) * hl
    have k' : 0 < (1 + omega5 x) * ob1ee2_l3 F - 1 := by
      by_contra h; push Not at h; nlinarith
    have : -((1 - ob1ee2_l3 F) * P + ob1ee2_l3 F * Q) = P * ((1 + omega5 x) * ob1ee2_l3 F - 1) := by
      linear_combination (-(ob1ee2_l3 F)) * hPQ
    rw [this]; exact mul_pos hPpos k'
  · -- `⟪-N₄, w₃⟫ = S (ω₄ - (1 + ω₄) l₃)` and `(ω₄ - (1 + ω₄) l₃)(A - B) = -(A + ω₄ B) > 0`
    rw [inner_neg_left, ob1ee3_w3_inner F, ← hRR, ← hS]
    have k : (omega4 x - (1 + omega4 x) * ob1ee2_l3 F) * (A - B) = -(A + omega4 x * B) := by
      linear_combination (-(1 + omega4 x)) * hl
    have k' : 0 < omega4 x - (1 + omega4 x) * ob1ee2_l3 F := by
      by_contra h; push Not at h; nlinarith
    have : -((1 - ob1ee2_l3 F) * R + ob1ee2_l3 F * S) = S * (omega4 x - (1 + omega4 x) * ob1ee2_l3 F) := by
      linear_combination (-(1 - ob1ee2_l3 F)) * hRS
    rw [this]; exact mul_pos hSpos k'

/-! ## The P side: the end germ at `x₅ - x₀` -/

/-- **End germ from a certificate at `x₅ - x₀`** on a side with `a₅ ≤ 1` (`l* = 1`) and `σ < 1` (facet `8`, the `346`
endpoint law `ob1eek_N8_t2W_one`). -/
theorem ob1ee3_endGerm_of_cert (F : S0xFac 9 s0x_S24 x) (ha5 : oblX0 x 5 ≤ 1) {σ τ : ℝ} (hτ : 0 < τ)
    (hσ : σ < 1) (hdec : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0))
    (hc : ob1ee_B0Cert x (x 5 - x 0)) : B0EndGermEE x F := by
  have hl : ob1ee_lStar x = 1 := by unfold ob1ee_lStar; simp [ha5]
  have ht : t2W x 1 = x 5 - x 0 := by rw [t2W]; simp
  refine ⟨?_, ?_⟩ <;> rw [hl]
  · exact (ob1eek_N8_t2W_one F hτ hdec).2 hσ
  · rw [ht]; exact hc

/-! ## The P side: closers = rim letters -/

/-- **[G-free letters of a P side]** `ω₄ ω₅ > 1`, facets `6` and `8` positive at `w(l₃)`, and `σ < 1` in the `0345`
decomposition (nopert229 OB1EE3: all four hold on all 14509 sampled P sides; `σ, τ < 1` on all 29102 sides). -/
def ob1ee3_PShape (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  1 < omega4 x * omega5 x ∧ 0 < ⟪F.N 6, ob1ee2_w3 F⟫ ∧ 0 < ⟪F.N 8, ob1ee2_w3 F⟫ ∧
    ∃ σ τ : ℝ, 0 < τ ∧ σ < 1 ∧ x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)

/-- **The P-side rim letters:** `Rim5OK` on `(z₀, z₄, z₆, z₂, z₅)` at `w(l₃)`, or a `B0` certificate at `x₅ - x₀`. -/
def ob1ee3_PRim (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  Rim5OK ⟪x 0, ob1ee2_w3 F⟫ ⟪x 4, ob1ee2_w3 F⟫ ⟪x 6, ob1ee2_w3 F⟫ ⟪x 2, ob1ee2_w3 F⟫ ⟪x 5, ob1ee2_w3 F⟫ ∨
    ob1ee_B0Cert x (x 5 - x 0)

/-- **P-side reduction:** on a P side (`a₅ < 1 < a₄`, `CbarIn`) with the G-free letters, the rim letters give
`P5At3` or `B0EndGermEE`. -/
theorem ob1ee3_pSide_of_rim (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (ha5 : oblX0 x 5 < 1)
    (ha4 : 1 < oblX0 x 4) (hS : ob1ee3_PShape x F) (hR : ob1ee3_PRim x F) : P5At3 x F ∨ B0EndGermEE x F := by
  obtain ⟨hω, h6, h8, σ, τ, hτ, hσ, hdec⟩ := hS
  rcases hR with h | h
  · obtain ⟨hl0, hl1, hd, h2, h4⟩ := ob1ee3_P5fac F hC.2.1 hω ha5 ha4
    exact Or.inl ⟨hl0, hl1, hd, h2, h4, h6, h8, h⟩
  · exact Or.inr (ob1ee3_endGerm_of_cert F ha5.le hτ hσ hdec h)

/-! ## The class split -/

/-- **[OPEN, SAMPLED: 38 exact pairs, all closed by the end germ]** `a₄, a₅ ≤ 1`: the end germ on some side. -/
def OB1EE3O : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    oblX0 x 4 ≤ 1 → oblX0 x 5 ≤ 1 → B0EndGermEE x F ∨ B0EndGermEE (x ∘ Sym.pi24) (Sym.sym24 F)

/-- **[OPEN, SAMPLED: 4 exact pairs, all closed by `B0At46`]** `a₄, a₅ > 1`: `B0At46` on some side (Carbon A102
Thm 3.1, "this class is empty", is false: e.g. nopert229 r31s35_nb30_k0_e3e-02, `a₄ ≈ 1.0007`, `a₅ ≈ 1.079`). -/
def OB1EE3MM : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    1 < oblX0 x 4 → 1 < oblX0 x 5 → B0At46 x F ∨ B0At46 (x ∘ Sym.pi24) (Sym.sym24 F)

/-- **[OPEN, no sampled instance]** the edge classes `a₅ = 1 < a₄` / `a₄ = 1 < a₅`. -/
def OB1EE3Edge : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    (oblX0 x 5 = 1 ∧ 1 < oblX0 x 4) ∨ (oblX0 x 4 = 1 ∧ 1 < oblX0 x 5) →
    OB1EE2Side x F ∨ OB1EE2Side (x ∘ Sym.pi24) (Sym.sym24 F)

/-- **[OPEN, SAMPLED: 14509 / 14509 P sides; G-free conclusion]** an E side with `a₅ < 1 < a₄` has the G-free letters
`ob1ee3_PShape`. -/
def OB1EE3PShapeP : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1ERes x F →
    oblX0 x 5 < 1 → 1 < oblX0 x 4 → ob1ee3_PShape x F

/-- **[OPEN, SAMPLED: 0 failures on 14509 exact P/M pairs]** on a P/M pair the P side has its rim letters or the M
side has `B0At46` (both orientations). -/
def OB1EE3PMRim : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    (oblX0 x 5 < 1 → 1 < oblX0 x 4 → ob1ee3_PRim x F ∨ B0At46 (x ∘ Sym.pi24) (Sym.sym24 F)) ∧
    (oblX0 x 4 < 1 → 1 < oblX0 x 5 → ob1ee3_PRim (x ∘ Sym.pi24) (Sym.sym24 F) ∨ B0At46 x F)

/-- **Class split:** the five branch Props give `OB1EE2Close` (hence `OB1EEOpenEmpty`, `ob1EEOpenEmpty_of_ee2Close`). -/
theorem ob1ee2Close_of_ee3 (hO : OB1EE3O) (hM : OB1EE3MM) (hE : OB1EE3Edge) (hS : OB1EE3PShapeP)
    (hR : OB1EE3PMRim) : OB1EE2Close := by
  intro x F hC hO1 hA hA' r r'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have hO1' : H24K.SAT.OB1 (x ∘ Sym.pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO1
  have o4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; simp
  have o5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24]; simp
  by_cases h4 : oblX0 x 4 ≤ 1 <;> by_cases h5 : oblX0 x 5 ≤ 1
  · rcases hO x F hC hO1 hA hA' r r' h4 h5 with g | g
    · exact Or.inl (Or.inr (Or.inl g))
    · exact Or.inr (Or.inr (Or.inl g))
  · push Not at h5
    rcases lt_or_eq_of_le h4 with h4 | h4
    · rcases (hR x F hC hO1 hA hA' r r').2 h4 h5 with g | g
      · have hS' := hS _ _ hC' hO1' hA' r' (by rw [o5]; exact h4) (by rw [o4]; exact h5)
        rcases ob1ee3_pSide_of_rim _ hC' (by rw [o5]; exact h4) (by rw [o4]; exact h5) hS' g with p | p
        · exact Or.inr (Or.inr (Or.inr p))
        · exact Or.inr (Or.inr (Or.inl p))
      · exact Or.inl (Or.inl g)
    · exact hE x F hC hO1 hA hA' r r' (Or.inr ⟨h4, h5⟩)
  · push Not at h4
    rcases lt_or_eq_of_le h5 with h5 | h5
    · rcases (hR x F hC hO1 hA hA' r r').1 h5 h4 with g | g
      · rcases ob1ee3_pSide_of_rim F hC h5 h4 (hS x F hC hO1 hA r h5 h4) g with p | p
        · exact Or.inl (Or.inr (Or.inr p))
        · exact Or.inl (Or.inr (Or.inl p))
      · exact Or.inr (Or.inl g)
    · exact hE x F hC hO1 hA hA' r r' (Or.inl ⟨h5, h4⟩)
  · push Not at h4 h5
    rcases hM x F hC hO1 hA hA' r r' h4 h5 with g | g
    · exact Or.inl (Or.inl g)
    · exact Or.inr (Or.inl g)

/-- **Chain:** the five branch Props give `OB1EEOpenEmpty`. -/
theorem ob1EEOpenEmpty_of_ee3 (hO : OB1EE3O) (hM : OB1EE3MM) (hE : OB1EE3Edge) (hS : OB1EE3PShapeP)
    (hR : OB1EE3PMRim) : OB1EEOpenEmpty :=
  ob1EEOpenEmpty_of_ee2Close (ob1ee2Close_of_ee3 hO hM hE hS hR)

end Minimality.T24.Cell
