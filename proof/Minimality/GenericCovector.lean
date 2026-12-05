module

public import Minimality.GenericLeaves

/-!
# GenericCovector

Type-independent lex-view and covector-view constructors of `Gen.SplitAny`:
a lex view `b + ε d1 + ε² d2` (or three covectors) satisfying the facet and split-row
conditions gives `SplitAny F` for any `S0xFac m S x`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter
open scoped Topology

namespace Minimality.Gen

open Minimality Minimality.H21 Minimality.FaceChord Minimality.LexCell Minimality.Split

private theorem det3_add_smul_smul' (u v b d1 d2 : ℝ³) (ε : ℝ) :
    Minimality.det3 u v (b + ε • d1 + ε ^ 2 • d2) =
      Minimality.det3 u v b + ε * Minimality.det3 u v d1 + ε ^ 2 * Minimality.det3 u v d2 := by
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem splitAny_of_lex3 {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : ZMod k → Fin n) (hc : Function.Injective c)
    (pat : Fin m → Bool) (hcyc : S0xCycOK S c pat)
    (b d1 d2 : ℝ³)
    (hfac : ∀ t : Fin m,
      LexPos3 (if pat t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
              (if pat t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
              (if pat t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫))
    (a cc : ZMod k) (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (σ : ℝ)
    (hrows : ∀ i : ZMod k, i ≠ a → ∀ j : ZMod k, (j = i ∨ j = i + 1) → j ≠ cc →
      ∃ s : ℝ,
        LexPos3 (s * ⟪x (c j) - x (c cc), b⟫) (s * ⟪x (c j) - x (c cc), d1⟫)
                (s * ⟪x (c j) - x (c cc), d2⟫) ∧
        LexPos3 (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) b)
                (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) d1)
                (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) d2)) :
    SplitAny F := by
  have hev_fac : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ t : Fin m, 0 < (if pat t then ⟪F.N t, b + ε • d1 + ε ^ 2 • d2⟫ else
        -⟪F.N t, b + ε • d1 + ε ^ 2 • d2⟫) := by
    rw [eventually_all]
    intro t
    filter_upwards [ev_lexPos3 (hfac t)] with ε hε
    by_cases ht : pat t <;> simp only [ht, ↓reduceIte, Bool.false_eq_true] at hε ⊢ <;>
      simp only [inner_add_right, inner_smul_right] <;> linarith
  have hev_rows : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i + 1) → j ≠ cc →
        0 < σ * (⟪x (c j) - x (c cc), b + ε • d1 + ε ^ 2 • d2⟫ *
          Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a))
            (b + ε • d1 + ε ^ 2 • d2)) := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro j
    by_cases hia : i ≠ a
    · by_cases hj : j = i ∨ j = i + 1
      · by_cases hjc : j ≠ cc
        · obtain ⟨s, hlex, hdet⟩ := hrows i hia j hj hjc
          have hs_ne : s ≠ 0 := by
            rintro rfl
            simp only [zero_mul] at hlex
            rcases hlex with h | ⟨_, h | ⟨_, h⟩⟩ <;> linarith
          have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              0 < s * ⟪x (c j) - x (c cc), b + ε • d1 + ε ^ 2 • d2⟫ := by
            filter_upwards [ev_lexPos3 hlex] with ε hε
            simp only [inner_add_right, inner_smul_right]
            linarith
          have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              0 < σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a))
                (b + ε • d1 + ε ^ 2 • d2) := by
            have hdet' : ∀ ε : ℝ,
                σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a))
                  (b + ε • d1 + ε ^ 2 • d2) =
                (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) b) +
                ε * (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) d1) +
                ε ^ 2 * (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) d2) := by
              intro ε; rw [det3_add_smul_smul']; ring
            filter_upwards [ev_lexPos3 hdet] with ε hε
            rw [hdet']; exact hε
          filter_upwards [h1, h2] with ε hε1 hε2 _ _ _
          have hprod : 0 < (s * ⟪x (c j) - x (c cc), b + ε • d1 + ε ^ 2 • d2⟫) *
              (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a))
                (b + ε • d1 + ε ^ 2 • d2)) := mul_pos hε1 hε2
          have hs2 : 0 < s * s := mul_self_pos.mpr hs_ne
          nlinarith
        · exact Eventually.of_forall fun _ _ _ h => absurd h hjc
      · exact Eventually.of_forall fun _ _ h => absurd h hj
    · exact Eventually.of_forall fun _ h => absurd h hia
  obtain ⟨ε, ⟨hfac_ε, hrows_ε⟩, _⟩ := ((hev_fac.and hev_rows).and self_mem_nhdsWithin).exists
  have hdet_eq : ∀ u v w : ℝ³, Minimality.Split.det3 u v w = Minimality.det3 u v w := by
    intro u v w
    simp [Minimality.Split.det3, Minimality.det3_expand]
  refine ⟨k, inferInstance, c, pat, b + ε • d1 + ε ^ 2 • d2, 0, a, cc, σ, hk, hc, hcyc, ?_,
    hca, hca1, fun i j hia hj hjc => by
      simpa only [hdet_eq] using hrows_ε i j hia hj hjc⟩
  intro t
  have ht := hfac_ε t
  constructor
  · intro hpt; simp only [hpt, ↓reduceIte] at ht; exact Or.inl ht
  · intro hpt; simp only [hpt, Bool.false_eq_true, ↓reduceIte] at ht; exact Or.inl ht


/-- Covector view: the lex view vectors are the Riesz representatives of three functionals. -/
theorem splitAny_of_covectorView {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x)
    (φ1 φ2 φ3 : StrongDual ℝ ℝ³)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : ZMod k → Fin n) (hc : Function.Injective c)
    (pat : Fin m → Bool) (hcyc : S0xCycOK S c pat)
    (hfac : ∀ t : Fin m,
      LexPos3 (if pat t then φ1 (F.N t) else -φ1 (F.N t))
              (if pat t then φ2 (F.N t) else -φ2 (F.N t))
              (if pat t then φ3 (F.N t) else -φ3 (F.N t)))
    (a cc : ZMod k) (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (σ : ℝ)
    (hrows : ∀ i : ZMod k, i ≠ a → ∀ j : ZMod k, (j = i ∨ j = i + 1) → j ≠ cc →
      ∃ s : ℝ,
        LexPos3 (s * φ1 (x (c j) - x (c cc))) (s * φ2 (x (c j) - x (c cc)))
                (s * φ3 (x (c j) - x (c cc))) ∧
        LexPos3 (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a))
                  ((InnerProductSpace.toDual ℝ ℝ³).symm φ1))
                (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a))
                  ((InnerProductSpace.toDual ℝ ℝ³).symm φ2))
                (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a))
                  ((InnerProductSpace.toDual ℝ ℝ³).symm φ3))) :
    SplitAny F := by
  have key : ∀ (φ : StrongDual ℝ ℝ³) (d : ℝ³),
      ⟪d, (InnerProductSpace.toDual ℝ ℝ³).symm φ⟫ = φ d := by
    intro φ d
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
  refine splitAny_of_lex3 F hk c hc pat hcyc
    ((InnerProductSpace.toDual ℝ ℝ³).symm φ1) ((InnerProductSpace.toDual ℝ ℝ³).symm φ2)
    ((InnerProductSpace.toDual ℝ ℝ³).symm φ3) ?_ a cc hca hca1 σ ?_
  · intro t
    simpa only [key] using hfac t
  · intro i hi j hj hjc
    obtain ⟨s, h1, h2⟩ := hrows i hi j hj hjc
    exact ⟨s, by simpa only [key] using h1, h2⟩

end Minimality.Gen

#print axioms Minimality.Gen.splitAny_of_lex3
#print axioms Minimality.Gen.splitAny_of_covectorView
