module

public import Minimality.ChainTails3
public import Minimality.Tilt
public import Minimality.RimCellView
public import Minimality.HiddenEnd
public import Minimality.CornerFrame
public import Minimality.Type24CoverOB1
public import Minimality.FrameMotionRows

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Circle012Lex — Circle-012/016 family facings & 3-level event lex-view bridge (HT255)

1. **Circle-012 family `w012 lam eps = ![lam, 1, eps]`** in `frameY x 1 0 2 6` (and `016`-circle
   mirror `w016 lam eps = ![lam, eps, 1]`):
   - Unconditional facings (`012 -`, `016 -`, `126 -`, `025 +` for `lam > 0`, `eps > 0` small).
   - Exact flip formulas for `236` (at `lam = 1 / omega3 x`) and `046` (at `lam = omega4 x`),
     with `1 / omega3 x < omega4 x` from `ChainTails3.omega34_gt_one`.
   - Exact mirror flip formulas on `016` (`236` at `1 / omega3 x`, `025` at `omega5 x`,
     `1 / omega3 x < omega5 x` from `ChainTails3.omega35_gt_one`).
2. **Exact 3-level lex-view bridge (`isRupert_of_lex3_unimodal`)** via `Tilt.isRupert_of_tilted_unimodal'`,
   plus instantiation `isRupert_of_c012_flip_f2_mm` for `c012:flip_f2-e-`
   (`u₀ = x 2 - x 0`, `v₁ = (x 0 - x 1) + (x 2 - x 1)`, `v₂ = x 1 - x 6`).
-/

namespace Minimality.Circle012Lex

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.Frame
  Minimality.T24.TailCerts Minimality.ChainTails3 Minimality.FrameMotionRows Minimality.RimCell

/-! ### 1. Facet inner products in `frameE x 1 0 2 6` -/

private theorem emb_frameE_eq (x : Fin 7 → ℝ³) (v : Fin 3 → ℝ) :
    emb (frameE x 1 0 2 6) v = v 0 • (x 0 - x 1) + v 1 • (x 2 - x 1) + v 2 • (x 6 - x 1) := by
  ext k
  simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private theorem inner_N_emb {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 3 → ℝ) :
    ⟪F.N t, emb (frameE x 1 0 2 6) v⟫ =
      v 0 * (F.f t (x 0) - F.f t (x 1)) + v 1 * (F.f t (x 2) - F.f t (x 1)) +
      v 2 * (F.f t (x 6) - F.f t (x 1)) := by
  rw [emb_frameE_eq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, F.inner_sub t 0 1, F.inner_sub t 2 1, F.inner_sub t 6 1]

private theorem fac_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7)
    (hi : i ∈ s0x_S24 t) : F.f t (x i) = 0 :=
  F.zero t i hi

private theorem fac_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7)
    (hi : i ∉ s0x_S24 t) : F.f t (x i) < 0 :=
  F.neg t i hi

private theorem f_expand_frameY {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      frameY x 1 0 2 6 i 0 * (F.f t (x 0) - F.f t (x 1)) +
      frameY x 1 0 2 6 i 1 * (F.f t (x 2) - F.f t (x 1)) +
      frameY x 1 0 2 6 i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hE := frameE_det_ne_of_fac F
  have hx : x i - x 1 =
      frameY x 1 0 2 6 i 0 • (x 0 - x 1) + frameY x 1 0 2 6 i 1 • (x 2 - x 1) +
      frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
    have hx_emb : emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) = x i - x 1 := by
      ext k
      simp only [emb, frameY, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hE),
        Matrix.one_mulVec, PiLp.sub_apply]
    rw [emb_frameE_eq] at hx_emb
    exact hx_emb.symm
  have hL : F.f t (x i) - F.f t (x 1) = ⟪F.N t, x i - x 1⟫ := F.inner_sub t i 1 |>.symm
  rw [hL, hx, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, F.inner_sub t 0 1, F.inner_sub t 2 1, F.inner_sub t 6 1]

/-- Circle-012 family in `frameY x 1 0 2 6`: `w012 lam eps = ![lam, 1, eps]`. -/
def w012 (lam eps : ℝ) : Fin 3 → ℝ := ![lam, 1, eps]

/-! ### 1b. Mirror `016` circle `w016 lam eps = ![lam, eps, 1]` -/

/-! ### 2. Exact 3-level lex-view bridge (`isRupert_of_lex3_unimodal`) & `c012:flip_f2-e-` -/

/-- 3-level strict lexicographic positivity. -/
def LexPos3 (a₀ a₁ a₂ : ℝ) : Prop :=
  0 < a₀ ∨ (a₀ = 0 ∧ (0 < a₁ ∨ (a₁ = 0 ∧ 0 < a₂)))

/-- Open, scale-invariant strict cyclic unimodality predicate on `ZMod k → ℝ`. -/
def StrictUnimodalQ {k : ℕ} [NeZero k] (z : ZMod k → ℝ) : Prop :=
  ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p → z i < z (i - 1) ∨ z i < z (i + 1)

theorem strictUnimodalQ_isOpen {k : ℕ} [NeZero k] : IsOpen {z : ZMod k → ℝ | StrictUnimodalQ z} := by
  have heq : {z : ZMod k → ℝ | StrictUnimodalQ z} =
      ⋃ p : ZMod k, ⋂ i : ZMod k,
        ({z : ZMod k → ℝ | i = p} ∪ {z : ZMod k → ℝ | z i < z (i - 1)} ∪
          {z : ZMod k → ℝ | z i < z (i + 1)}) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_union, StrictUnimodalQ]
    constructor
    · rintro ⟨p, hp⟩; refine ⟨p, fun i => ?_⟩
      by_cases h : i = p
      · exact Or.inl (Or.inl h)
      · rcases hp i h with h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
    · rintro ⟨p, hp⟩; refine ⟨p, fun i hi => ?_⟩
      rcases hp i with (h | h) | h
      · exact absurd h hi
      · exact Or.inl h
      · exact Or.inr h
  rw [heq]
  refine isOpen_iUnion fun p => isOpen_iInter_of_finite fun i => IsOpen.union (IsOpen.union ?_ ?_) ?_
  · by_cases h : i = p <;> simp [h, isOpen_const]
  · exact isOpen_lt (continuous_apply i) (continuous_apply (i - 1))
  · exact isOpen_lt (continuous_apply i) (continuous_apply (i + 1))

theorem strictUnimodalQ_scale {k : ℕ} [NeZero k] (z : ZMod k → ℝ) (c : ℝ) (hc : 0 < c)
    (hz : StrictUnimodalQ z) : StrictUnimodalQ (fun i => c * z i) := by
  obtain ⟨p, hp⟩ := hz
  refine ⟨p, fun i hi => ?_⟩
  rcases hp i hi with h | h
  · exact Or.inl (mul_lt_mul_of_pos_left h hc)
  · exact Or.inr (mul_lt_mul_of_pos_left h hc)

theorem strictUnimodalQ_isCyclicUnimodal {k : ℕ} [NeZero k] (hk : 3 ≤ k) (z : ZMod k → ℝ)
    (hinj : Function.Injective z) (hz : StrictUnimodalQ z) : IsCyclicUnimodal z := by
  obtain ⟨p, hp⟩ := hz
  refine ⟨hinj, ?_⟩
  obtain ⟨m, _, hm⟩ := Finset.univ.exists_max_image z Finset.univ_nonempty
  have hm_lt : z (m - 1) < z m ∧ z (m + 1) < z m := by
    have h1k : (1 : ZMod k) ≠ 0 := by
      have : Fact (1 < k) := ⟨by omega⟩
      exact one_ne_zero
    have h1 : m - 1 ≠ m := fun h => h1k (by linear_combination -h)
    have h2 : m + 1 ≠ m := fun h => h1k (by linear_combination h)
    exact ⟨lt_of_le_of_ne (hm (m - 1) (mem_univ _)) (fun h => h1 (hinj h)),
           lt_of_le_of_ne (hm (m + 1) (mem_univ _)) (fun h => h2 (hinj h))⟩
  have hmp : m = p := by
    by_contra hne
    rcases hp m hne with h | h <;> linarith
  subst hmp
  have hfilt : Finset.univ.filter (fun i : ZMod k => z (i - 1) < z i ∧ z (i + 1) < z i) = {m} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro ⟨h1, h2⟩
      by_contra hne
      rcases hp i hne with h | h <;> linarith
    · rintro rfl; exact hm_lt
  rw [hfilt, card_singleton]

/-- `LexPos3` on `(a₀, a₁, a₂)` gives `a₀ + δ a₁ > 0 ∨ (a₀ + δ a₁ = 0 ∧ a₂ > 0)` for all small `δ > 0`. -/
private theorem lexPos3_eventually_tiltSign {a b u₀ v₁ v₂ : ℝ³}
    (h : LexPos3 (Minimality.det3 a b u₀) (Minimality.det3 a b v₁)
      (Minimality.det3 a b v₂)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Minimality.TiltSign a b (u₀ + δ • v₁) v₂ := by
  have hdet : ∀ δ : ℝ, Minimality.det3 a b (u₀ + δ • v₁) =
      Minimality.det3 a b u₀ + δ * Minimality.det3 a b v₁ := by
    intro δ; simp only [Minimality.det3_add_smul]
  rcases h with h0 | ⟨h0, h1 | ⟨h1, h2⟩⟩
  · have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        0 < Minimality.det3 a b u₀ + δ * Minimality.det3 a b v₁ := by
      have hc : Continuous (fun δ : ℝ => Minimality.det3 a b u₀ + δ * Minimality.det3 a b v₁) := by
        fun_prop
      exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using h0))).filter_mono nhdsWithin_le_nhds
    exact hev.mono fun δ hδ => Or.inl (by rw [hdet]; exact hδ)
  · refine Eventually.mono (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ) fun δ hδ => ?_
    exact Or.inl (by rw [hdet, h0, zero_add]; exact mul_pos hδ h1)
  · exact Eventually.of_forall fun δ => Or.inr ⟨by rw [hdet, h0, h1, mul_zero, add_zero], h2⟩

/-- `LexPos3` on height differences `(h_{u₀}, h_{v₁}, h_{v₂})` gives strict inequality for
`⟪·, (u₀ + δ • v₁) + ε • v₂⟫` eventually in `δ > 0` and then `ε > 0`. -/
private theorem lexPos3_eventually_inner_lt {y₁ y₂ u₀ v₁ v₂ : ℝ³}
    (h : LexPos3 (⟪y₂ - y₁, u₀⟫) (⟪y₂ - y₁, v₁⟫) (⟪y₂ - y₁, v₂⟫)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ⟪y₁, (u₀ + δ • v₁) + ε • v₂⟫ < ⟪y₂, (u₀ + δ • v₁) + ε • v₂⟫ := by
  have hdiff : ∀ δ ε : ℝ,
      ⟪y₂, (u₀ + δ • v₁) + ε • v₂⟫ - ⟪y₁, (u₀ + δ • v₁) + ε • v₂⟫ =
        (⟪y₂ - y₁, u₀⟫ + δ * ⟪y₂ - y₁, v₁⟫) + ε * ⟪y₂ - y₁, v₂⟫ := by
    intro δ ε
    rw [← inner_sub_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
  have hstep : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < ⟪y₂ - y₁, u₀⟫ + δ * ⟪y₂ - y₁, v₁⟫ ∨
      (⟪y₂ - y₁, u₀⟫ + δ * ⟪y₂ - y₁, v₁⟫ = 0 ∧ 0 < ⟪y₂ - y₁, v₂⟫) := by
    rcases h with h0 | ⟨h0, h1 | ⟨h1, h2⟩⟩
    · have hc : Continuous (fun δ : ℝ => ⟪y₂ - y₁, u₀⟫ + δ * ⟪y₂ - y₁, v₁⟫) := by fun_prop
      exact ((hc.continuousAt.eventually (lt_mem_nhds (by simpa using h0))).filter_mono nhdsWithin_le_nhds).mono
        fun _ hδ => Or.inl hδ
    · exact Eventually.mono (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ)
        fun δ hδ => Or.inl (by rw [h0, zero_add]; exact mul_pos hδ h1)
    · exact Eventually.of_forall fun δ => Or.inr ⟨by rw [h0, h1, mul_zero, add_zero], h2⟩
  refine hstep.mono fun δ hδ => ?_
  rcases hδ with hpos | ⟨heq, h2⟩
  · have hc : Continuous (fun ε : ℝ => (⟪y₂ - y₁, u₀⟫ + δ * ⟪y₂ - y₁, v₁⟫) + ε * ⟪y₂ - y₁, v₂⟫) := by
      fun_prop
    exact ((hc.continuousAt.eventually (lt_mem_nhds (by simpa using hpos))).filter_mono nhdsWithin_le_nhds).mono
      fun ε hε => by linarith [hdiff δ ε]
  · exact Eventually.mono (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε) fun ε hε => by
      have hp : 0 < (⟪y₂ - y₁, u₀⟫ + δ * ⟪y₂ - y₁, v₁⟫) + ε * ⟪y₂ - y₁, v₂⟫ := by
        rw [heq, zero_add]; exact mul_pos hε h2
      linarith [hdiff δ ε]

/-- **3-level exact lex-view bridge (HT255):**
A rim cycle `r : ZMod k → ℝ³` (`k ≥ 3`) with `LexPos3` on every rim-edge determinant along
`(u₀, v₁, v₂)` and strict 3-level lex unimodality of depths along `(u₀, v₁, v₂)` certifies `IsRupert V`
via `Minimality.isRupert_of_tilted_unimodal'`. -/
theorem isRupert_of_lex3_unimodal (V : Finset ℝ³) (u₀ v₁ v₂ : ℝ³) (hu₀ : u₀ ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → ℝ³) (hrV : ∀ i, r i ∈ V)
    (hcyc : ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 →
      LexPos3 (Minimality.det3 (r (i + 1) - r i) (r j - r i) u₀)
              (Minimality.det3 (r (i + 1) - r i) (r j - r i) v₁)
              (Minimality.det3 (r (i + 1) - r i) (r j - r i) v₂))
    (hrest : ∀ y ∈ V, (∀ j : ZMod k, y ≠ r j) → ∀ i : ZMod k,
      LexPos3 (Minimality.det3 (r (i + 1) - r i) (y - r i) u₀)
              (Minimality.det3 (r (i + 1) - r i) (y - r i) v₁)
              (Minimality.det3 (r (i + 1) - r i) (y - r i) v₂))
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 (⟪r (i - 1) - r i, u₀⟫) (⟪r (i - 1) - r i, v₁⟫) (⟪r (i - 1) - r i, v₂⟫) ∨
      LexPos3 (⟪r (i + 1) - r i, u₀⟫) (⟪r (i + 1) - r i, v₁⟫) (⟪r (i + 1) - r i, v₂⟫)) :
    IsRupert V := by
  classical
  obtain ⟨p, hp⟩ := huni
  have hne : ∀ᶠ δ in 𝓝[>] (0 : ℝ), u₀ + δ • v₁ ≠ 0 := by
    have hc : Continuous (fun δ : ℝ => u₀ + δ • v₁) := by fun_prop
    exact (hc.continuousAt.eventually_ne (by simpa using hu₀)).filter_mono nhdsWithin_le_nhds
  have hev_cyc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ i j, j ≠ i → j ≠ i + 1 → Minimality.TiltSign (r (i + 1) - r i) (r j - r i) (u₀ + δ • v₁) v₂ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hj : j ≠ i ∧ j ≠ i + 1
    · exact (lexPos3_eventually_tiltSign (hcyc i j hj.1 hj.2)).mono fun _ h _ _ => h
    · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hj
  have hev_rest : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ y ∈ V, (∀ j, y ≠ r j) → ∀ i, Minimality.TiltSign (r (i + 1) - r i) (y - r i) (u₀ + δ • v₁) v₂ := by
    refine (eventually_all_finset V).2 fun y hy => ?_
    by_cases hy' : ∀ j, y ≠ r j
    · exact (eventually_all.2 fun i => lexPos3_eventually_tiltSign (hrest y hy hy' i)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hy'
  have hev_uni : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      StrictUnimodalQ (fun i : ZMod k => ⟪r i, (u₀ + δ • v₁) + ε • v₂⟫) := by
    have hpi : ∀ i : ZMod k, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        i ≠ p → ⟪r i, (u₀ + δ • v₁) + ε • v₂⟫ < ⟪r (i - 1), (u₀ + δ • v₁) + ε • v₂⟫ ∨
                ⟪r i, (u₀ + δ • v₁) + ε • v₂⟫ < ⟪r (i + 1), (u₀ + δ • v₁) + ε • v₂⟫ := by
      intro i
      by_cases hi : i ≠ p
      · rcases hp i hi with h | h
        · exact (lexPos3_eventually_inner_lt h).mono fun δ hδ => hδ.mono fun ε hε _ => Or.inl hε
        · exact (lexPos3_eventually_inner_lt h).mono fun δ hδ => hδ.mono fun ε hε _ => Or.inr hε
      · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => absurd h hi
    refine (eventually_all.2 hpi).mono fun δ hδ => ?_
    exact (eventually_all.2 hδ).mono fun ε hε => ⟨p, fun i hi => hε i hi⟩
  obtain ⟨δ, hδ_ne, hδ_cyc, hδ_rest, hδ_uni⟩ :=
    (hne.and (hev_cyc.and (hev_rest.and hev_uni))).exists
  exact Minimality.isRupert_of_tilted_unimodal' V (u₀ + δ • v₁) v₂ hδ_ne hk r hrV
    hδ_cyc hδ_rest StrictUnimodalQ strictUnimodalQ_isOpen strictUnimodalQ_scale
    hδ_uni (fun z hinj hz => strictUnimodalQ_isCyclicUnimodal hk z hinj hz)

end Minimality.Circle012Lex
