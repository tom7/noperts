module

public import Minimality.SplitApex
public import Minimality.Type24Corner
public import Minimality.EdgeViewLink
public import Minimality.M4Sym24
public import Minimality.Type24HoleAtlas
public import Minimality.Type24HiddenCone
public import Minimality.MonoCorner
public import Minimality.Q4Lex
public import Minimality.Sym24Transport
public import Minimality.Type24RayQuad

@[expose] public section

/-!
# Type 24: the one-parameter Split family in the sector next to the wall `c_a = 0` (Carbon A70, Theorem 1.1)

Merge of Carbon A70 Theorem 1.1 (referee A70 REFEREE 2).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.Split

namespace Minimality.T24.SF

variable {x : Fin 7 → ℝ³}

/-- Heights above the base edge `[1,2]` at the view `capView x (-x0) 1 γ`. -/
noncomputable def Hh (x : Fin 7 → ℝ³) (x0 γ : ℝ) (v : Fin 7) : ℝ :=
  oblX0 x v * γ + oblX6 x v * x0

/-- Rim determinants of a strict rim have one global sign. -/
theorem rim_det_sign (F : S0xFac 9 s0x_S24 x) {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (c : ZMod k → Fin 7) (hc : Function.Injective c) (pat : Fin 9 → Bool)
    (hcyc : S0xCycOK s0x_S24 c pat) (u : ℝ³)
    (hfac : ∀ t, (pat t = true → 0 < ⟪F.N t, u⟫) ∧ (pat t = false → ⟪F.N t, u⟫ < 0)) :
    ∃ ρ : ℝ, (ρ = 1 ∨ ρ = -1) ∧ ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 →
      0 < ρ * det3 (x (c (i + 1)) - x (c i)) (x (c j) - x (c i)) u := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have hS0 : S0xFacOK F pat u 0 := fun t =>
    ⟨fun h => Or.inl ((hfac t).1 h), fun h => Or.inl (by simpa using (hfac t).2 h)⟩
  obtain ⟨D⟩ := s0x_silL F hcyc hS0
  choose μ hμ0 hμ using fun i => h21b_exists_mu hk hx hc D i
  have hsign := h21b_sign_agree hk hx hc D μ hμ0 hμ
  have Q : ∀ i m, m ≠ c i → m ≠ c (i + 1) →
      0 < D.fA i (x m) * ⟪D.B i, u⟫ - D.fB i (x m) * ⟪D.A i, u⟫ := by
    intro i m h0 h1
    have := h21b_Q_pos D i m h0 h1
    simp only [inner_zero_right, mul_zero, sub_zero, h21b_LP] at this
    rcases this with h | ⟨_, h⟩
    · exact h
    · exact absurd h (lt_irrefl _)
  have key : ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 →
      det3 (x (c (i + 1)) - x (c i)) (x (c j) - x (c i)) u =
        μ i * (D.fA i (x (c j)) * ⟪D.B i, u⟫ - D.fB i (x (c j)) * ⟪D.A i, u⟫) := by
    intro i j _ _
    exact h21b_det_eq D i (μ i) (hμ i) (c j) u
  rcases hsign with h | h
  · refine ⟨1, Or.inl rfl, fun i j hji hj1 => ?_⟩
    rw [key i j hji hj1, one_mul]
    exact mul_pos (h i) (Q i _ (fun e => hji (hc e)) (fun e => hj1 (hc e)))
  · refine ⟨-1, Or.inr rfl, fun i j hji hj1 => ?_⟩
    rw [key i j hji hj1]
    have := Q i _ (fun e => hji (hc e)) (fun e => hj1 (hc e))
    nlinarith [h i]

/-- Depth `⟪x v - x 1, u⟫`. -/
noncomputable def zz (x : Fin 7 → ℝ³) (u : ℝ³) (v : Fin 7) : ℝ := ⟪x v - x 1, u⟫

/-- **FW1 (`oc_splitAny_of_cell`, Carbon A87 §0/1):** at any open cell `CellAt F U Dn w`
(`U ∪ Dn = univ`) with rim `c : ZMod k → Fin 7` (`k ≥ 3`), a strict height apex `cc ∉ {a, a+1}`
over base edge `c a → c (a+1)` with one open arc strictly above `z(c cc)` and the other
strictly below (either orientation) yields `Gen.SplitAny F` directly via
`Split.splitRows_of_unimodal_separated` and `rim_det_sign`, with **no** `hD` (`⟪d, w⟫ ≠ 0`)
and **no** `HiddenInTriangles` hypothesis. -/
theorem oc_splitAny_of_cell (F : S0xFac 9 s0x_S24 x) {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (c : ZMod k → Fin 7) (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcov : ∀ t : Fin 9, t ∈ U ∨ t ∈ Dn)
    (hcyc : S0xCycUD s0x_S24 c U Dn) {w : ℝ³} (hcell : CellAt F U Dn w)
    {a cc : ZMod k} (hca : cc ≠ a) (hca1 : cc ≠ a + 1)
    (hext : ∀ j : ZMod k, j ≠ a → j ≠ a + 1 → j ≠ cc →
      |Split.det3 (x (c j) - x (c a)) (x (c (a + 1)) - x (c a)) w| <
        |Split.det3 (x (c cc) - x (c a)) (x (c (a + 1)) - x (c a)) w|)
    (hsep : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ j : ZMod k, (j - a - 1).val < (cc - a - 1).val → σ * (⟪x (c j), w⟫ - ⟪x (c cc), w⟫) < 0) ∧
      (∀ j : ZMod k, (cc - a - 1).val < (j - a - 1).val → 0 < σ * (⟪x (c j), w⟫ - ⟪x (c cc), w⟫))) :
    Gen.SplitAny F := by
  let pat : Fin 9 → Bool := fun t => decide (t ∈ U)
  have hfac : ∀ t, (pat t = true → 0 < ⟪F.N t, w⟫) ∧ (pat t = false → ⟪F.N t, w⟫ < 0) := by
    intro t
    refine ⟨fun ht => hcell.1 t (by simpa [pat] using ht), fun ht => ?_⟩
    have hnot : t ∉ U := by simpa [pat] using ht
    rcases hcov t with hU | hD
    · exact absurd hU hnot
    · exact hcell.2 t hD
  have hcycOK : S0xCycOK s0x_S24 c pat := by
    intro i
    obtain ⟨ea, hea, eb, heb, h1, h2, h3, h4, hs⟩ := hcyc i
    have hpa : pat ea = true := by simpa [pat] using hea
    have hpb : pat eb = false := by
      by_contra h
      have hU : eb ∈ U := by simpa [pat] using h
      exact absurd (hcell.1 eb hU) (not_lt.mpr (hcell.2 eb heb).le)
    exact ⟨ea, eb, hpa, hpb, h1, h2, h3, h4, hs⟩
  obtain ⟨ρ, hρ, hrim⟩ := rim_det_sign F hk c hc pat hcycOK w hfac
  have hρ2 : ρ * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
  have hneg : ∀ j : ZMod k, j ≠ a → j ≠ a + 1 →
      ρ * Split.det3 (x (c j) - x (c a)) (x (c (a + 1)) - x (c a)) w < 0 := by
    intro j hja hja1
    have hpos := hrim a j hja hja1
    rw [← Split.det3_eq_minimality] at hpos
    have hswap : Split.det3 (x (c (a + 1)) - x (c a)) (x (c j) - x (c a)) w =
        -Split.det3 (x (c j) - x (c a)) (x (c (a + 1)) - x (c a)) w := by
      simp only [Split.det3, PiLp.sub_apply]; ring
    rw [hswap] at hpos
    linarith
  have hext' : ∀ j : ZMod k, j ≠ a → j ≠ a + 1 → j ≠ cc →
      ρ * Split.det3 (x (c cc) - x (c a)) (x (c (a + 1)) - x (c a)) w <
        ρ * Split.det3 (x (c j) - x (c a)) (x (c (a + 1)) - x (c a)) w := by
    intro j hja hja1 hjc
    have hj_neg := hneg j hja hja1
    have hcc_neg := hneg cc hca hca1
    have habs := hext j hja hja1 hjc
    have h1 : |Split.det3 (x (c j) - x (c a)) (x (c (a + 1)) - x (c a)) w| =
        -(ρ * Split.det3 (x (c j) - x (c a)) (x (c (a + 1)) - x (c a)) w) := by
      rcases hρ with rfl | rfl
      · simp only [one_mul] at hj_neg ⊢; exact abs_of_neg hj_neg
      · simp only [neg_mul, one_mul, neg_neg] at hj_neg ⊢
        rw [abs_of_pos (by linarith)]
    have h2 : |Split.det3 (x (c cc) - x (c a)) (x (c (a + 1)) - x (c a)) w| =
        -(ρ * Split.det3 (x (c cc) - x (c a)) (x (c (a + 1)) - x (c a)) w) := by
      rcases hρ with rfl | rfl
      · simp only [one_mul] at hcc_neg ⊢; exact abs_of_neg hcc_neg
      · simp only [neg_mul, one_mul, neg_neg] at hcc_neg ⊢
        rw [abs_of_pos (by linarith)]
    linarith
  obtain ⟨σ, hσ, hfirst, hsecond⟩ := hsep
  have hrows : SplitRows (fun i => x (c i)) w a cc (σ * ρ) := by
    refine splitRows_of_unimodal_separated (ρ := ρ) (σ := σ * ρ) hk
      (fun i j hji hj1 => by rw [Split.det3_eq_minimality]; exact hrim i j hji hj1)
      hca hca1 hext' ?_ ?_
    · intro j hj
      have : σ * ρ * ρ * (⟪x (c j), w⟫ - ⟪x (c cc), w⟫) =
          σ * (⟪x (c j), w⟫ - ⟪x (c cc), w⟫) := by
        calc σ * ρ * ρ * (⟪x (c j), w⟫ - ⟪x (c cc), w⟫)
            = σ * (ρ * ρ) * (⟪x (c j), w⟫ - ⟪x (c cc), w⟫) := by ring
          _ = σ * (⟪x (c j), w⟫ - ⟪x (c cc), w⟫) := by rw [hρ2, mul_one]
      rw [this]; exact hfirst j hj
    · intro j hj
      have : σ * ρ * ρ * (⟪x (c j), w⟫ - ⟪x (c cc), w⟫) =
          σ * (⟪x (c j), w⟫ - ⟪x (c cc), w⟫) := by
        calc σ * ρ * ρ * (⟪x (c j), w⟫ - ⟪x (c cc), w⟫)
            = σ * (ρ * ρ) * (⟪x (c j), w⟫ - ⟪x (c cc), w⟫) := by ring
          _ = σ * (⟪x (c j), w⟫ - ⟪x (c cc), w⟫) := by rw [hρ2, mul_one]
      rw [this]; exact hsecond j hj
  exact ⟨k, inferInstance, c, pat, w, w, a, cc, σ * ρ, hk, hc, hcycOK,
    fun t => ⟨fun h => Or.inl ((hfac t).1 h), fun h => Or.inl (by simpa using (hfac t).2 h)⟩,
    hca, hca1, hrows⟩

/-! ## The unconditional facet signs -/

theorem inner_cap (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (α β γ : ℝ) :
    ⟪F.N t, capView x α β γ⟫ = α * (F.f t (x 0) - F.f t (x 1)) +
      β * (F.f t (x 2) - F.f t (x 1)) + γ * (F.f t (x 6) - F.f t (x 1)) := by
  unfold capView
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub]

variable (F : S0xFac 9 s0x_S24 x)

/-- The family `c^(b)(x0, δ) = (-x0, 1, (1 - x0 + δ) / ω5)` as a view. -/
noncomputable def uF (x : Fin 7 → ℝ³) (x0 δ : ℝ) : ℝ³ :=
  capView x (-x0) 1 ((1 - x0 + δ) / omega5 x)

theorem ev_pos {g : ℝ → ℝ} (hg : Continuous g) (h0 : 0 < g 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < g δ :=
  (hg.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds

/-! ## The four systems -/

/-- The base view `c^(b)(x0, 0)` of the family. -/
noncomputable def uB (x : Fin 7 → ℝ³) (x0 : ℝ) : ℝ³ := capView x (-x0) 1 ((1 - x0) / omega5 x)

def cA : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
def cB : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]
/-- Up facets `5, 6, 7, 8`. -/
def patB : Fin 9 → Bool := fun t => decide (t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8)

theorem cA_inj : Function.Injective cA := by decide
theorem cB_inj : Function.Injective cB := by decide
theorem cB_cyc : S0xCycOK s0x_S24 cB patB := by unfold S0xCycOK; decide

/-- System `S4+`: 6-rim `1.2.5.3.4.6`, edge `[1,2]`, apex `4`. -/
def S4p (F : S0xFac 9 s0x_S24 x) (x0 : ℝ) : Prop :=
  0 < ⟪F.N 6, uB x x0⟫ ∧ 0 < ⟪F.N 8, uB x x0⟫ ∧
  x0 < Hh x x0 ((1 - x0) / omega5 x) 4 ∧ Hh x x0 ((1 - x0) / omega5 x) 3 <
    Hh x x0 ((1 - x0) / omega5 x) 4 ∧
  Hh x x0 ((1 - x0) / omega5 x) 5 < Hh x x0 ((1 - x0) / omega5 x) 4 ∧
  0 < zz x (uB x x0) 4 ∧ zz x (uB x x0) 6 < zz x (uB x x0) 4 ∧
  zz x (uB x x0) 4 < zz x (uB x x0) 2 ∧ zz x (uB x x0) 4 < zz x (uB x x0) 5 ∧
  zz x (uB x x0) 4 < zz x (uB x x0) 3

end Minimality.T24.SF
