module

public import Minimality.MidQuad2
public import Minimality.MidTiltFix
public import Minimality.T056Acute
public import Minimality.MidT056ObtusePlug
public import Minimality.TailWire
public import Minimality.Type24CornerOpen

@[expose] public section

/-!
# Middle region assembly (s152): `middle_rupert`

Middle = `b3 > 1` (facet B down at `u = x3 - x2`) and `g >= 0` (facet E up / edge-on at `u`).
Everything not covered by the landed theorems (`MidQuad`, `MidQuad2`) is a named Prop below.
-/

set_option autoImplicit false

namespace Minimality.MidAssembly

open scoped RealInnerProductSpace Topology
open Finset Filter Topology Minimality Minimality.H21 Minimality.EdgeTilt Minimality.Frame
  Minimality.MidQuad Minimality.MidQuad2 Minimality.TailWire Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Corner Minimality.MidTiltFix Minimality.T056Acute

/-- `b3 = Y 3 1` in the frame `Y = frameY x 1 0 2 6`. -/
noncomputable def b3 (x : Fin 7 → ℝ³) : ℝ := frameY x 1 0 2 6 3 1

/-- `g = det[Y4 - Y0, Y6 - Y0, Y3 - Y2]`. -/
noncomputable def gdet (x : Fin 7 → ℝ³) : ℝ :=
  (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
    frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
    frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det

/-- Middle shapes: the `CoreRest` domain with `b3 > 1`. -/
def MidShape (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  CoreRestDomain x F s t ∧ 1 < b3 x

/-- Pairwise distinct depths at `u = x3 - x2` on `{0,5,6,2,3}` (the pair `{2,3}` excepted). -/
def MidDistinct (x : Fin 7 → ℝ³) : Prop :=
  ∀ i ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)), ∀ j ∈ ({0, 5, 6, 2, 3} : Finset (Fin 7)), i ≠ j →
    (¬ (i = 2 ∧ j = 3)) → (¬ (i = 3 ∧ j = 2)) → ⟪x i - x j, x 3 - x 2⟫ ≠ 0

/-- Triple tie `T056`: `z0 = z5 = z6` at `u = x3 - x2`. -/
def MidT056 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 5 - x 0, x 3 - x 2⟫ = 0 ∧ ⟪x 6 - x 0, x 3 - x 2⟫ = 0

/-- Acute part of `T056`: angle at 5 or at 6 (`x0-x5-x2`, `x0-x6-x2`) is acute. -/
def MidAcute (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 2 - x 5, x 5 - x 0⟫ < 0 ∨ ⟪x 2 - x 6, x 6 - x 0⟫ < 0

/-- `sigma1`. -/
noncomputable def sig1 (x : Fin 7 → ℝ³) : ℝ := det3 (x 5 - x 0) (x 6 - x 3) (x 3 - x 2)
/-- `sigma2`. -/
noncomputable def sig2 (x : Fin 7 → ℝ³) : ℝ := det3 (x 3 - x 5) (x 0 - x 6) (x 3 - x 2)

/-- Pairwise distinct depths at `u = x3 - x2` on `{0,5,6,2,3,4}` (the pair `{2,3}` excepted). -/
def MidDistinct6 (x : Fin 7 → ℝ³) : Prop :=
  ∀ i ∈ ({0, 5, 6, 2, 3, 4} : Finset (Fin 7)), ∀ j ∈ ({0, 5, 6, 2, 3, 4} : Finset (Fin 7)), i ≠ j →
    (¬ (i = 2 ∧ j = 3)) → (¬ (i = 3 ∧ j = 2)) → ⟪x i - x j, x 3 - x 2⟫ ≠ 0


/-- The side facts of `isRupert_mid_quad_g0_fixed` not derivable from `Facts` here: the eventual
parallel-pair conditions at views 23 / 32 and the second piercing `{2,4} | {0,3,6}`. -/
def G0Side (x : Fin 7 → ℝ³) : Prop :=
  (∃ pi : ZMod 4, ∀ a : ZMod 4,
      ∀ l : ℝ, 0 < l → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ParPairAt (fun i => x (cQuad23 i)) ((x 3 - x 2) + ε • (l • (x 6 - x 2) + (x 5 - x 2))) a (MidTiltFix.p23Z pi a)) ∧
  (∀ a : ZMod 5,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ParPairAt (fun i => x (cPent32 i)) ((x 2 - x 3) + ε • ((1 : ℝ) • (x 6 - x 3) + (x 0 - x 3))) a (MidTiltFix.p32Z a)) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ParPairAt (fun i => x (cPent32 i)) ((x 2 - x 3) + ε • ((2 : ℝ) • (x 6 - x 3) + (x 0 - x 3))) a (MidTiltFix.p32Z a))) ∧
  (∃ a0 a3 a6 m2 m4 : ℝ, 0 < a0 ∧ 0 < a3 ∧ 0 < a6 ∧ 0 < m2 ∧ 0 < m4 ∧
      a0 + a3 + a6 = 1 ∧ m2 + m4 = 1 ∧
      a0 • x 0 + a3 • x 3 + a6 • x 6 = m2 • x 2 + m4 • x 4)

/-! ### Named open Props (each: a middle shape with the stated special position is Rupert) -/

/-- `g = 0` with a depth tie among `{0,5,6,2,3,4}` at `u = x3 - x2`, or with `G0Side` failing. -/
def MidG0Open : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → gdet x = 0 → (¬ MidDistinct6 x ∨ ¬ G0Side x) → IsRupert (univ.image x)

/-- `T056` with both angles `x0-x5-x2`, `x0-x6-x2` non-acute (t056/REPORT145.md, sections 0 and 4).
Plug-in signature for HT153: exactly this, or the F-level form
`(F) (hs ht hx3) (hB : <N1,x3-x2> < 0) (hE : 0 < <N4,x3-x2>) (hT5 hT6) (hL : not acute) : IsRupert`. -/
def MidT056ObtuseOpen : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → 0 < gdet x → MidT056 x → ¬ MidAcute x → IsRupert (univ.image x)

/-- Any depth tie among the 9 pairs other than `T056`. -/
def MidTieOpen : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → 0 < gdet x → ¬ MidDistinct x → ¬ MidT056 x → IsRupert (univ.image x)

/-- `sigma1 = sigma2 = 0` (codim 2), distinct depths. -/
def MidS12ZeroOpen : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → 0 < gdet x → MidDistinct x → sig1 x = 0 → sig2 x = 0 → IsRupert (univ.image x)

/-! ### Facet-sign wiring -/

theorem mid_hB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hb : 1 < b3 x) :
    ⟪F.N 1, x 3 - x 2⟫ < 0 := by
  have h := (facB_iff F).mpr hb
  have : x 3 - x 2 = -(x 2 - x 3) := by abel
  rw [this, inner_neg_right]; exact neg_lt_zero.mpr h

theorem mid_hE {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hg : 0 < gdet x) :
    0 < ⟪F.N 4, x 3 - x 2⟫ := by
  have hne : ⟪F.N 4, x 2 - x 3⟫ ≠ 0 := fun h =>
    hg.ne' ((facE_eq_zero_iff F).mp h)
  have hnp : ¬ 0 < ⟪F.N 4, x 2 - x 3⟫ := fun h =>
    absurd ((facE_iff F).mp h) (not_lt.mpr hg.le)
  have hlt : ⟪F.N 4, x 2 - x 3⟫ < 0 := lt_of_le_of_ne (not_lt.mp hnp) hne
  have : x 3 - x 2 = -(x 2 - x 3) := by abel
  rw [this, inner_neg_right]; exact neg_pos.mpr hlt

theorem mid_hE0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hg : gdet x = 0) :
    ⟪F.N 4, x 3 - x 2⟫ = 0 := by
  have h := (facE_eq_zero_iff F).mpr hg
  have : x 3 - x 2 = -(x 2 - x 3) := by abel
  rw [this, inner_neg_right, h, neg_zero]

/-- FINDING: the `g = 0` hypotheses of `isRupert_mid_quad_g0` contradict each other
(`N4 . (l(x6-x2)+(x5-x2)) = N4 . (l(x6-x3)+(x5-x3))` when `N4 . (x3-x2) = 0`), so that theorem is vacuous. -/
theorem mid_g0_hyps_absurd {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h23 : 0 < ⟪F.N 4, (1 : ℝ) • (x 6 - x 2) + (x 5 - x 2)⟫)
    (h32 : ⟪F.N 4, (1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)⟫ < 0) : False := by
  have : (1 : ℝ) • (x 6 - x 2) + (x 5 - x 2) =
      ((1 : ℝ) • (x 6 - x 3) + (x 5 - x 3)) + (2 : ℝ) • (x 3 - x 2) := by
    simp only [one_smul, two_smul]; abel
  rw [this, inner_add_right, inner_smul_right, hE0] at h23
  linarith

/-- The obtuse triple tie at `g > 0` (Hydrogen HT156). -/
theorem midT056ObtuseOpen : MidT056ObtuseOpen := by
  intro x F s t ⟨hdom, hb⟩ hg hT ha
  obtain ⟨_, _, _, _, hs, ht, hx3, _⟩ := hdom
  have hna : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ ∧ 0 ≤ ⟪x 2 - x 6, x 6 - x 0⟫ := by
    dsimp [MidAcute] at ha
    push Not at ha
    exact ha
  exact MidT056ObtusePlug.midT056Obtuse_of_facts F hs ht hx3 hb hg.le hT.1 hT.2 hna.2

/-! ### The assembly -/

theorem middle_rupert {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hM : MidShape x F s t) (hg : 0 ≤ gdet x)
    (o0 : MidG0Open) (oO : MidT056ObtuseOpen) (oT : MidTieOpen) (o12 : MidS12ZeroOpen) :
    IsRupert (univ.image x) := by
  obtain ⟨hdom, hb⟩ := hM
  have hM' : MidShape x F s t := ⟨hdom, hb⟩
  obtain ⟨_, _, _, _, hs, ht, hx3, _⟩ := hdom
  have hB' := mid_hB F hb
  have hpierce := hpierce_of_facts F hs ht hx3
  rcases hg.eq_or_lt with hg0 | hgp
  · by_cases hc : MidDistinct6 x ∧ G0Side x
    · obtain ⟨hd6, hp23, hp32, hp2⟩ := hc
      exact isRupert_mid_quad_g0_fixed F hB' (mid_hE0 F hg0.symm) hp23 hp32 hpierce hp2 hd6
    · exact o0 x F s t hM' hg0.symm (not_and_or.mp hc)
  have hE' := mid_hE F hgp
  by_cases hd : MidDistinct x
  · by_cases h1 : sig1 x = 0
    · by_cases h2 : sig2 x = 0
      · exact o12 x F s t hM' hgp hd h1 h2
      · exact isRupert_mid_quad_s1_zero_of_facts F hs ht hx3 hB' hE' h1 h2 hd
    · by_cases h2 : sig2 x = 0
      · exact isRupert_mid_quad_s2_zero_of_facts F hs ht hx3 hB' hE' h1 h2 hd
      · exact isRupert_mid_quad F hB' hE' h1 h2 hpierce hd
  · by_cases hT : MidT056 x
    · by_cases ha : MidAcute x
      · exact isRupert_T056_acute_of_facts F hs ht hx3 hB' hE' hT.1 hT.2 ha
      · exact oO x F s t hM' hgp hT ha
    · exact oT x F s t hM' hgp hd hT

end Minimality.MidAssembly

#print axioms Minimality.MidAssembly.middle_rupert
