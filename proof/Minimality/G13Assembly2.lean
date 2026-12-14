module

public import Minimality.G13Generic
public import Minimality.OffBandWlog
public import Minimality.ChainTails6
public import Minimality.G13Kill

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Assembly2: `ChainTailG13_leaf2` verbatim from `g13_generic` (view A, at `x` and mirror) and tie-stratum Props.
`¬ IsRupert` comes from `CoreRestDomain` (`CarvedOut`'s first disjunct).
-/

namespace Minimality.G13Assembly2

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails13
  Minimality.G13Generic Minimality.G13Kill

variable {x : Fin 7 → ℝ³}

/-- The box `b1` of `g13_generic`: `0 < N4.V012`, `N7.V012 < 0`.  `b2` is `G13b1` of the mirror. -/
def G13b1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 4, V012 x⟫ ∧ ⟪F.N 7, V012 x⟫ < 0

/-- The hypotheses of `ChainTailG13_leaf2`, plus `¬ IsRupert`. -/
def G13Hyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
    CoreRestDomain x F s t ∧ ¬ FacetCellF (sym24 F) ∧
    (0 ≤ S5_num x ∨ 0 ≤ S4'_num x ∨ 0 ≤ S3''_num x) ∧
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) ∧
    (S5_num x ≤ 0 → H3_num x < 0 ∧ H4_num x < 0 ∧ 0 < c1_025 x) ∧
    (S4'_num x ≤ 0 → H3_num (x ∘ pi24) < 0 ∧ H4_num (x ∘ pi24) < 0 ∧ 0 < c1_025 (x ∘ pi24)) ∧
    ((S5_num x ≤ 0 ∧ S4'_num x ≤ 0) → 0 < c1_025 x ∧ 0 < c2_025 x) ∧
    ((S5_num x < 0 ∧ S4'_num x < 0) → 0 ≤ S3''_num x) ∧
    ((BoxL3 x F ∧ ⟪F.N 7, V012 x⟫ < 0 ∧ ((0 ≤ S5_num x ∧ H3_num x < H4_num x ∧ H4_num x < 0) → 1 < s)) ∨
     (BoxR3 x F ∧ ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ < 0 ∧
      ((0 ≤ S4'_num x ∧ H3_num (x ∘ pi24) < H4_num (x ∘ pi24) ∧ H4_num (x ∘ pi24) < 0) → 1 < t)) ∨
     (BoxL1b x F ∧ (H3_num x ≤ 0 ∨ H4_num x ≤ 0)) ∨
     (BoxR1b x F ∧ (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0))) ∧
    (LC012Fail x F ∨ LC012Tie x F) ∧
    (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) ∧
    (LC126Fail x F ∨ LC126Tie x F)

/-- **Residual (tie, cell b3 / b4):** `BoxL1b ∧ (H3 ≤ 0 ∨ H4 ≤ 0)` together with `LC012Tie x`. -/
def G13ResidBoxL1bTie : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → (H3_num x ≤ 0 ∨ H4_num x ≤ 0) → LC012Tie x F → False

/-- **Residual (mirror tie, cell b3 / b4):** `BoxR1b ∧ (H3' ≤ 0 ∨ H4' ≤ 0)` with `LC012Tie` at the mirror. -/
def G13ResidBoxR1bTie : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxR1b x F → (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) →
    LC012Tie (x ∘ pi24) (sym24 F) → False

/-- **Residual (tie / tie):** `b1` or `b2` holds, and both `x` and its mirror are `LC012Tie`. -/
def G13ResidTieTie : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    (G13b1 x F ∨ G13b1 (x ∘ pi24) (sym24 F)) → LC012Tie x F →
    LC012Tie (x ∘ pi24) (sym24 F) → False

/-- **Residual (one-sided):** `b1` and `LC012Tie x`, while the mirror is `LC012Fail` but off `b2`
(or the mirror-symmetric situation). -/
def G13ResidOneSided : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    ((G13b1 x F ∧ LC012Tie x F ∧ ¬ G13b1 (x ∘ pi24) (sym24 F) ∧ LC012Fail (x ∘ pi24) (sym24 F)) ∨
     (G13b1 (x ∘ pi24) (sym24 F) ∧ LC012Tie (x ∘ pi24) (sym24 F) ∧ ¬ G13b1 x F ∧ LC012Fail x F)) →
    False

/-- The two generic Props at one point (`G13N8b1` is now a theorem, `g13N8b1_of_core`). -/
def G13Props (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  G13WeakNoAlt x ∧ G13NoTwoMax5Hyp x F

/-- Facet data with the same values and normals are equal. -/
theorem s0xFac_ext {y : Fin 7 → ℝ³} (A B : S0xFac 9 s0x_S24 y) (h1 : A.f = B.f) (h2 : A.N = B.N) :
    A = B := by
  cases A; cases B; simp_all

/-- The mirror of a `CoreRestDomain` point, at `sym24 F`, unless Rupert. -/
theorem coreRest_mirror {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) : CoreRestDomain (x ∘ pi24) (sym24 F) t s := by
  rcases Minimality.OffBandWlog.mirror_dom' h with h' | ⟨G, hGf, hG⟩
  · exact absurd h' hR
  have hf : G.f = (sym24 F).f := funext fun t => funext (hGf t)
  have hN : G.N = (sym24 F).N := by
    funext t
    apply ext_inner_left ℝ
    intro v
    have h1 := G.hN t v 0
    have h2 := (sym24 F).hN t v 0
    rw [hf] at h1
    simp only [sub_zero] at h1 h2
    rw [real_inner_comm, ← h1, real_inner_comm, ← h2]
  have := s0xFac_ext G (sym24 F) hf hN
  subst this
  exact hG

theorem g13_here {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : G13b1 x F) (hfail : LC012Fail x F) (hp : G13Props x F)
    (hR : ¬ IsRupert (univ.image x)) : False :=
  hR (g13_generic F hCR hb.1 hb.2 hfail (g13N8b1_of_core F hCR) hp.1 hp.2)

theorem g13_mirror {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : G13b1 (x ∘ pi24) (sym24 F)) (hfail : LC012Fail (x ∘ pi24) (sym24 F))
    (hp : G13Props (x ∘ pi24) (sym24 F)) (hR : ¬ IsRupert (univ.image x)) : False :=
  hR (isRupert_of_comp_pi24
    (g13_generic (sym24 F) (coreRest_mirror hCR hR) hb.1 hb.2 hfail (g13N8b1_of_core (sym24 F) (coreRest_mirror hCR hR)) hp.1 hp.2))

/-- **Assembly:** `ChainTailG13_leaf2` verbatim. -/
theorem chainTailG13_leaf2_of_props
    (hP : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
      G13b1 x F → LC012Fail x F → G13Props x F)
    (hP' : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
      G13b1 (x ∘ pi24) (sym24 F) → LC012Fail (x ∘ pi24) (sym24 F) → G13Props (x ∘ pi24) (sym24 F))
    (hL : G13ResidBoxL1bTie) (hL' : G13ResidBoxR1bTie)
    (hT : G13ResidTieTie) (hO : G13ResidOneSided) : ChainTailG13_leaf2 := by
  intro x F s t hCR hFC hS hCb hg1 hg2 hg3 hg4 hBox h012 h012' h126
  have hh0 : G13Hyp x F s t := ⟨hCR, hFC, hS, hCb, hg1, hg2, hg3, hg4, hBox, h012, h012', h126⟩
  have hR : ¬ IsRupert (univ.image x) := fun h => hCR.2.2.2.2.2.2.2 (Or.inl h)
  have hCRm := coreRest_mirror hCR hR
  by_cases hA : G13b1 x F ∧ LC012Fail x F
  · exact g13_here hCR hA.1 hA.2 (hP x F s t hh0 hA.1 hA.2) hR
  by_cases hB : G13b1 (x ∘ pi24) (sym24 F) ∧ LC012Fail (x ∘ pi24) (sym24 F)
  · exact g13_mirror hCR hB.1 hB.2 (hP' x F s t hh0 hB.1 hB.2) hR
  have tx : G13b1 x F → LC012Tie x F := fun hb =>
    h012.resolve_left fun hf => hA ⟨hb, hf⟩
  have tm : G13b1 (x ∘ pi24) (sym24 F) → LC012Tie (x ∘ pi24) (sym24 F) := fun hb =>
    h012'.resolve_left fun hf => hB ⟨hb, hf⟩
  have hb1 : G13b1 x F → False := by
    intro hb
    rcases h012' with hf | ht
    · exact hO x F s t hh0 (Or.inl ⟨hb, tx hb, fun hb2 => hB ⟨hb2, hf⟩, hf⟩)
    · exact hT x F s t hh0 (Or.inl hb) (tx hb) ht
  have hb2 : G13b1 (x ∘ pi24) (sym24 F) → False := by
    intro hb
    rcases h012 with hf | ht
    · exact hO x F s t hh0 (Or.inr ⟨hb, tm hb, fun hb1' => hA ⟨hb1', hf⟩, hf⟩)
    · exact hT x F s t hh0 (Or.inr hb) ht (tm hb)
  rcases hBox with ⟨h3, h7, _⟩ | ⟨h3, h7, _⟩ | ⟨h, hh⟩ | ⟨h, hh⟩
  · exact hb1 ⟨h3.1, h7⟩
  · exact hb2 ⟨h3.1, h7⟩
  · by_cases ht : LC012Tie x F
    · exact hL x F s t hh0 h hh ht
    · exact boxL1b_fail_false_of_core F hCR h ht (h012.resolve_right ht)
  · by_cases ht : LC012Tie (x ∘ pi24) (sym24 F)
    · exact hL' x F s t hh0 h hh ht
    · exact boxL1b_fail_false_of_core (sym24 F) hCRm h ht (h012'.resolve_right ht)

end Minimality.G13Assembly2
