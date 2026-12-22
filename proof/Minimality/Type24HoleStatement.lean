module

public import Minimality.Type24HoleAtlas
public import Minimality.ThinCases

@[expose] public section

/-!
# The type-24 hole as one open problem

Companion of nopert229 notes/TYPE24-HOLE-STATEMENT.md.  The open problem (closed 2026-12-18) is stated as `def ... : Prop` (statements, nothing proved).  `Hole24`, `HoleLeaf`,
`Hole24Lemmas`, `Region24` are defined in Type24HoleReduce.lean.

Markers used in the docstrings:
* [PROVED] kernel-checked here (or a re-export of a tree theorem).
* [OPEN]   the open problem itself or a piece of it: a `def ... : Prop` that nobody can prove yet.
* [CONJECTURE] stronger than what the main theorem needs, supported by data only.

Sections:
1. The open statement as the main theorem needs it (`Open24`, `Open24Rupert`, `Open24RupertS`, `AllRupert24`).
2. Form A, leaf-negation form: `HoleLeaf` (in Type24HoleReduce) and `HoleFull` (adds the four proved-lemma flags).
3. Generic / special split: off `OB1` the hole lives on special-position strata.
4. Form B, chamber form: open chambers of the facet arrangement on the view sphere.
5. Form C, corner-frame form `x = c + E ∘ X` (shape `X`, linear map `E`, metric `G = Eᵀ E`), metric-free depths.
6. Form D, quantitative splits: deep-obtuse / near-right corner / cube-corner stratum; fatness from the box lemma.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell

namespace Minimality.T24.Stmt

/-! ## 1. The open statement -/

/-- [OPEN] **Rupert form** (weaker than `Open24`, exactly sufficient): every hole point is Rupert.  It admits
proofs by any Rupert mechanism (free views, second-order motions, ...), not only by the generic leaves that the
hole already negates. -/
def Open24Rupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ)
    (hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)),
    Hole24 x (mkFac24 fs hh) → IsRupert (univ.image x)

/-- [PROVED] What the main theorem's type-24 case needs: from the Rupert form, a hole point is not a nopert.
(In `Minimality.lean` the type-24 case also has "no face has an admissible view" (`byThm5Faces`) and injectivity of
`x` as hypotheses; an attempt may use them, this statement does not need them.) -/
theorem main_of_open24Rupert (h : Open24Rupert) {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hN : IsNopert (univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False :=
  ((isNopert_iff _).1 hN).2 (h x fs hh hH)

/-! ## 2. Form A: leaf-negation form -/

/-- **`HoleFull`**: `HoleLeaf` plus the four other free flags of the hole (Root T0, Lemma NC, Adjacency, Lemma E2
face pair), the proved-lemma flags `Hole24Lemmas`. -/
def HoleFull (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  HoleLeaf x F ∧ Hole24Lemmas x

/-- [PROVED] `Hole24 → HoleFull` (the two leading conjuncts of `Hole24`). -/
theorem holeFull_of_hole24 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) : HoleFull x F :=
  ⟨h.1, h.2.1⟩

/-! ## 3. Generic / special split -/

/-! ## 4. `Hole24` = generic leaf negations + proved lemmas + `Resid24` + region tag -/

/-! ## 4b. Form B: chamber form (open cells of the facet arrangement on the view sphere) -/

/-- Some `k ≥ 3` silhouette cycle has a view `u` with STRICT facings (pattern `pat`) carrying split rows. -/
def OpenCellSplit {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (c : ZMod k → Fin 7) (pat : Fin 9 → Bool) (u : ℝ³) (a cc : ZMod k) (σ : ℝ),
    3 ≤ k ∧ Function.Injective c ∧ S0xCycOK s0x_S24 c pat ∧
    (∀ t, (pat t = true → 0 < ⟪F.N t, u⟫) ∧ (pat t = false → ⟪F.N t, u⟫ < 0)) ∧
    cc ≠ a ∧ cc ≠ a + 1 ∧ Split.SplitRows (fun i => x (c i)) u a cc σ

/-- [PROVED] An open-cell split view is a split cell. -/
theorem splitAny_of_openCellSplit {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : OpenCellSplit F) :
    Gen.SplitAny F := by
  obtain ⟨k, hk0, c, pat, u, a, cc, σ, hk, hc, hcyc, hfac, hca, hca1, hrows⟩ := h
  refine ⟨k, hk0, c, pat, u, u, a, cc, σ, hk, hc, hcyc, fun t => ⟨fun ht => Or.inl ((hfac t).1 ht),
    fun ht => Or.inl (neg_pos.2 ((hfac t).2 ht))⟩, hca, hca1, hrows⟩

section Perturb
open Filter Topology

end Perturb

/-! ## 5. Form C: corner frame `x = c + E ∘ X` -/

/-- The linear map `w ↦ w₀ a + w₁ b + w₂ c` (columns `a`, `b`, `c`). -/
noncomputable def frameMap (a b c : ℝ³) : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun w := w 0 • a + w 1 • b + w 2 • c
  map_add' w w' := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' r w := by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

/-- The shape `X` is in the corner frame at vertex 1: `X₁ = 0`, `X₀ = e_a`, `X₂ = e_b`, `X₆ = e_c`. -/
def FrameNormal (X : Fin 7 → ℝ³) : Prop :=
  X 1 = !₂[0, 0, 0] ∧ X 0 = !₂[1, 0, 0] ∧ X 2 = !₂[0, 1, 0] ∧ X 6 = !₂[0, 0, 1]

/-- The corner-frame (oblique) coordinates of `x`: `(a_v, b_v, c_v) = (oblX0, oblX2, oblX6)`. -/
noncomputable def frameCoords (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ³ := !₂[oblX0 x v, oblX2 x v, oblX6 x v]

/-- [PROVED] Every type-24 configuration is `c + E ∘ X` with `c = x₁`, `E` = the corner edges, `X` = the
oblique coordinates, and `X` is in the corner frame. -/
theorem frame_decomp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    FrameNormal (frameCoords x) ∧
      x = fun v => x 1 + frameMap (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (frameCoords x v) := by
  have T := M4.type24OfFac F
  have hd := T.det_ne
  have a0 : oblX0 x 0 = 1 := by unfold oblX0; exact div_self hd
  have b2 : oblX2 x 2 = 1 := by unfold oblX2; exact div_self hd
  have c6 : oblX6 x 6 = 1 := by unfold oblX6; exact div_self hd
  have z : ∀ r : ℝ, (0 : ℝ) / r = 0 := fun r => zero_div r
  have a1 : oblX0 x 1 = 0 := by simp only [oblX0, sub_self, vol3]; simp
  have b1 : oblX2 x 1 = 0 := by simp only [oblX2, sub_self, vol3]; simp
  have c1 : oblX6 x 1 = 0 := by simp only [oblX6, sub_self, vol3]; simp
  have a2 : oblX0 x 2 = 0 := by simp only [oblX0, vol3]; ring_nf
  have a6 : oblX0 x 6 = 0 := by simp only [oblX0, vol3]; ring_nf
  have b0 : oblX2 x 0 = 0 := by simp only [oblX2, vol3]; ring_nf
  have b6 : oblX2 x 6 = 0 := by simp only [oblX2, vol3]; ring_nf
  have c0 : oblX6 x 0 = 0 := by simp only [oblX6, vol3]; ring_nf
  have c2 : oblX6 x 2 = 0 := by simp only [oblX6, vol3]; ring_nf
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [frameCoords, a1, b1, c1]
  · simp only [frameCoords, a0, b0, c0]
  · simp only [frameCoords, a2, b2, c2]
  · simp only [frameCoords, a6, b6, c6]
  · funext v
    rw [T.rep v]
    simp [frameMap, frameCoords, add_assoc]

/-- [PROVED] The metric: `⟪E a, E b⟫ = ⟪a, (Eᵀ E) b⟫`. -/
theorem frame_gram (E : ℝ³ →ₗ[ℝ] ℝ³) (a b : ℝ³) :
    ⟪E a, E b⟫ = ⟪a, (LinearMap.adjoint E ∘ₗ E) b⟫ := by
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]

/-! ## 6. Form D: quantitative splits (hypotheses for different proof styles) -/

/-- The three corner Gram entries at vertex 1 (`G_ab, G_ac, G_bc`). -/
noncomputable def gab (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 1, x 2 - x 1⟫
noncomputable def gac (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 1, x 6 - x 1⟫
noncomputable def gbc (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 1, x 6 - x 1⟫

end Minimality.T24.Stmt
