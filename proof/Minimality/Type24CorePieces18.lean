module

public import Minimality.Type24CorePieces17

/-!
# Type 24 Core Pieces 18 (Task HB)

Closes the remaining OB1 residue clusters:

- **HB1 (`B0.t3_30_50` and `B0.t3_30_40` interior apex lemmas):**
  - `hForm_B0_iff`: exact determinant characterization of `hForm` on `cellB0`.
  - `not_wallE_B0_t3_30_50_of_apex_interior` and `not_wallE_B0_t3_30_40_of_apex_interior`,
    plus `CoreWallE''` corollaries `not_coreWallE''_of_B0_t3_30_50_apex_interior` and
    `not_coreWallE''_of_B0_t3_30_40_apex_interior`.
- **HB2 (`A2.t0_02_12` interior apex lemma):**
  - `dForm_A2_iff` and `hForm_A2_iff`: exact depth and determinant characterizations on `cellA2`.
  - `not_wallE_A2_t0_of_apex_interior` and `not_coreWallE'_of_A2_t0_apex_interior`.
- **HB3 (`A2.t2_02_52`, `A0.t0_10_20`, `D.t6_25_35` interior lemmas & `AllWallE2S` projection):**
  - `not_wallE_A2_t2_of_interior` (`rForm` or apex `(a, m, σ)`, including `a = 4, m = 2, σ = -1`
    for base `1 -> 0`, apex `3`, sign `-1`) and `CoreWallE1` corollary `not_coreWallE1_of_A2_t2_interior`.
  - `not_wallE_A0_t0_of_interior` (`rForm` or apex `(a, m, σ)`, including `a = 1, m = 4, σ = 1`
    for base `2 -> 5`, apex `6`, sign `+1`) and `CoreWallE1` corollary `not_coreWallE1_of_A0_t0_interior`.
  - `not_wallE_D_t6_of_interior` (`rForm` or apex `(a, m, σ)`) and `AllWallE2S` projection
    `wallE_D_t6_25_35_of_allWallE2S` (since `D.t6_25_35` is not in `CoreWallE4`).
- Joint rational satisfiability examples for HB1, HB2, and HB3.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone

variable {x : Fin 7 → ℝ³}

/-! ## HB1: `B0.t3_30_50` and `B0.t3_30_40` interior apex lemmas -/

/-- Exact `hForm` determinant characterization on `cellB0` (`r = ![1, 2, 5, 3, 4, 6]`). -/
lemma hForm_B0_iff (a m : ZMod cellB0.k) (s : ℝ) (w : ℝ³) :
    (∀ j : {j : ZMod cellB0.k // j ≠ a ∧ j ≠ a + 1 ∧ j ≠ m},
        0 < ⟪hForm (fun i => x (cellB0.r i)) s a m j, w⟫) ↔
      ∀ j : ZMod cellB0.k, j ≠ a → j ≠ a + 1 → j ≠ m →
        0 < s * Split.det3 (x (cellB0.r j) - x (cellB0.r m))
          (x (cellB0.r (a + 1)) - x (cellB0.r a)) w := by
  constructor
  · intro h j hja hja1 hjm
    have hj := h ⟨j, hja, hja1, hjm⟩
    simpa only [hForm, real_inner_smul_left, ← Split.det3_eq_inner] using hj
  · intro h ⟨j, hja, hja1, hjm⟩
    simpa only [hForm, real_inner_smul_left, ← Split.det3_eq_inner] using h j hja hja1 hjm

/-- **HB1 (`B0.t3_30_50` interior apex certificate):** -/
theorem not_wallE_B0_t3_30_50_of_apex_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h5 : 0 < ⟪F.N 5, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    (h7 : 0 < ⟪F.N 7, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    (h8 : 0 < ⟪F.N 8, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    {a m : ZMod cellB0.k} (hma : m ≠ a) (hma1 : m ≠ a + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m j,
      (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cellB0.r i)) a m σ j,
      (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫) :
    ¬ WallE_cellB0_t3_30_50 x F := by
  set W := wall_cellB0_t3_30_50 F
  set w0 := (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)
  have hfac : ∀ i, 0 < ⟪W.fac i, w0⟫ := by
    intro i; fin_cases i
    · exact h5
    · exact h7
    · exact h8
  have hgerm : GermAtE0
      (Sum.elim W.fac (Sum.elim
        (hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m)
        (dForm (fun i => x (cellB0.r i)) a m σ))) w0 W.E1 := by
    rw [germAtE0_elim_iff]
    refine ⟨fun i => Or.inl (hfac i), ?_⟩
    rw [germAtE0_elim_iff]
    exact ⟨fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩
  have : NeZero cellB0.k := inferInstanceAs (NeZero 6)
  exact fun hW => hW.2 a m σ hma hma1 hσ (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)

/-- **HB1 (`B0.t3_30_40` interior apex certificate):** -/
theorem not_wallE_B0_t3_30_40_of_apex_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h5 : 0 < ⟪F.N 5, (1 - l) • (x 3 - x 0) + l • (x 4 - x 0)⟫)
    (h6 : 0 < ⟪F.N 6, (1 - l) • (x 3 - x 0) + l • (x 4 - x 0)⟫)
    (h7 : 0 < ⟪F.N 7, (1 - l) • (x 3 - x 0) + l • (x 4 - x 0)⟫)
    {a m : ZMod cellB0.k} (hma : m ≠ a) (hma1 : m ≠ a + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m j,
      (1 - l) • (x 3 - x 0) + l • (x 4 - x 0)⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cellB0.r i)) a m σ j,
      (1 - l) • (x 3 - x 0) + l • (x 4 - x 0)⟫) :
    ¬ WallE_cellB0_t3_30_40 x F := by
  set W := wall_cellB0_t3_30_40 F
  set w0 := (1 - l) • (x 3 - x 0) + l • (x 4 - x 0)
  have hfac : ∀ i, 0 < ⟪W.fac i, w0⟫ := by
    intro i; fin_cases i
    · exact h5
    · exact h6
    · exact h7
  have hgerm : GermAtE0
      (Sum.elim W.fac (Sum.elim
        (hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m)
        (dForm (fun i => x (cellB0.r i)) a m σ))) w0 W.E1 := by
    rw [germAtE0_elim_iff]
    refine ⟨fun i => Or.inl (hfac i), ?_⟩
    rw [germAtE0_elim_iff]
    exact ⟨fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩
  have : NeZero cellB0.k := inferInstanceAs (NeZero 6)
  exact fun hW => hW.2 a m σ hma hma1 hσ (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)

theorem not_coreWallE''_of_B0_t3_30_50_apex_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h5 : 0 < ⟪F.N 5, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    (h7 : 0 < ⟪F.N 7, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    (h8 : 0 < ⟪F.N 8, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    {a m : ZMod cellB0.k} (hma : m ≠ a) (hma1 : m ≠ a + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m j,
      (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cellB0.r i)) a m σ j,
      (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫) :
    ¬ CoreWallE'' x F :=
  fun hCW => not_wallE_B0_t3_30_50_of_apex_interior F hl0 hl1 h5 h7 h8 hma hma1 hσ hh hd hCW.1.2.1

theorem not_coreWallE''_of_B0_t3_30_40_apex_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h5 : 0 < ⟪F.N 5, (1 - l) • (x 3 - x 0) + l • (x 4 - x 0)⟫)
    (h6 : 0 < ⟪F.N 6, (1 - l) • (x 3 - x 0) + l • (x 4 - x 0)⟫)
    (h7 : 0 < ⟪F.N 7, (1 - l) • (x 3 - x 0) + l • (x 4 - x 0)⟫)
    {a m : ZMod cellB0.k} (hma : m ≠ a) (hma1 : m ≠ a + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m j,
      (1 - l) • (x 3 - x 0) + l • (x 4 - x 0)⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cellB0.r i)) a m σ j,
      (1 - l) • (x 3 - x 0) + l • (x 4 - x 0)⟫) :
    ¬ CoreWallE'' x F :=
  fun hCW => not_wallE_B0_t3_30_40_of_apex_interior F hl0 hl1 h5 h6 h7 hma hma1 hσ hh hd hCW.1.2.2.1

/-! ## HB2: `A2.t0_02_12` interior apex lemma -/

lemma dForm_A2_iff (a m : ZMod cellA2.k) (σ : ℝ) (w : ℝ³) :
    (∀ j : {j : ZMod cellA2.k // j ≠ m},
        0 < ⟪dForm (fun i => x (cellA2.r i)) a m σ j, w⟫) ↔
      ∀ j : ZMod cellA2.k, j ≠ m →
        if (j - a - 1).val < (m - a - 1).val
        then 0 < σ * (⟪x (cellA2.r m), w⟫ - ⟪x (cellA2.r j), w⟫)
        else 0 < σ * (⟪x (cellA2.r j), w⟫ - ⟪x (cellA2.r m), w⟫) := by
  constructor
  · intro h j hj
    have hj' := h ⟨j, hj⟩
    simp only [dForm] at hj'
    split_ifs at hj' ⊢ with hlt
    · rwa [real_inner_smul_left, inner_sub_left] at hj'
    · rwa [real_inner_smul_left, inner_sub_left] at hj'
  · intro h ⟨j, hj⟩
    have hj' := h j hj
    simp only [dForm]
    split_ifs at hj' ⊢ with hlt
    · rwa [real_inner_smul_left, inner_sub_left]
    · rwa [real_inner_smul_left, inner_sub_left]

lemma hForm_A2_iff (a m : ZMod cellA2.k) (s : ℝ) (w : ℝ³) :
    (∀ j : {j : ZMod cellA2.k // j ≠ a ∧ j ≠ a + 1 ∧ j ≠ m},
        0 < ⟪hForm (fun i => x (cellA2.r i)) s a m j, w⟫) ↔
      ∀ j : ZMod cellA2.k, j ≠ a → j ≠ a + 1 → j ≠ m →
        0 < s * Split.det3 (x (cellA2.r j) - x (cellA2.r m))
          (x (cellA2.r (a + 1)) - x (cellA2.r a)) w := by
  constructor
  · intro h j hja hja1 hjm
    have hj := h ⟨j, hja, hja1, hjm⟩
    simpa only [hForm, real_inner_smul_left, ← Split.det3_eq_inner] using hj
  · intro h ⟨j, hja, hja1, hjm⟩
    simpa only [hForm, real_inner_smul_left, ← Split.det3_eq_inner] using h j hja hja1 hjm

/-- **HB2 (`A2.t0_02_12` interior apex certificate):** -/
theorem not_wallE_A2_t0_of_apex_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h3 : 0 < ⟪F.N 3, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h4 : 0 < ⟪F.N 4, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h8 : 0 < ⟪F.N 8, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    {a m : ZMod cellA2.k} (hma : m ≠ a) (hma1 : m ≠ a + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cellA2.r i)) (cellRimScalar cellA2 0 2 3 1 x) a m j,
      (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cellA2.r i)) a m σ j,
      (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫) :
    ¬ WallE_cellA2_t0_02_12 x F := by
  set W := wall_cellA2_t0_02_12 F
  set w0 := (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)
  have hfac : ∀ i, 0 < ⟪W.fac i, w0⟫ := by
    intro i; fin_cases i
    · exact h3
    · exact h4
    · exact h8
  have hgerm : GermAtE0
      (Sum.elim W.fac (Sum.elim
        (hForm (fun i => x (cellA2.r i)) (cellRimScalar cellA2 0 2 3 1 x) a m)
        (dForm (fun i => x (cellA2.r i)) a m σ))) w0 W.E1 := by
    rw [germAtE0_elim_iff]
    refine ⟨fun i => Or.inl (hfac i), ?_⟩
    rw [germAtE0_elim_iff]
    exact ⟨fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩
  have : NeZero cellA2.k := inferInstanceAs (NeZero 5)
  exact fun hW => hW.2 a m σ hma hma1 hσ (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)

theorem not_coreWallE'_of_A2_t0_apex_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h3 : 0 < ⟪F.N 3, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h4 : 0 < ⟪F.N 4, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h8 : 0 < ⟪F.N 8, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    {a m : ZMod cellA2.k} (hma : m ≠ a) (hma1 : m ≠ a + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cellA2.r i)) (cellRimScalar cellA2 0 2 3 1 x) a m j,
      (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cellA2.r i)) a m σ j,
      (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫) :
    ¬ CoreWallE' x F :=
  fun hC => not_wallE_A2_t0_of_apex_interior F hl0 hl1 h3 h4 h8 hma hma1 hσ hh hd hC.1.2.2

/-! ## HB3: `A2.t2_02_52`, `A0.t0_10_20`, `D.t6_25_35` interior lemmas & `AllWallE2S` projection -/

/-- **HB3 (`A2.t2_02_52` interior `rForm` / `ApexCert`):** -/
theorem not_wallE_A2_t2_of_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h1 : 0 < ⟪F.N 1, (1 - l) • (x 0 - x 2) + l • (x 5 - x 2)⟫)
    (h4 : 0 < ⟪F.N 4, (1 - l) • (x 0 - x 2) + l • (x 5 - x 2)⟫)
    (h8 : 0 < ⟪F.N 8, (1 - l) • (x 0 - x 2) + l • (x 5 - x 2)⟫)
    (hcert : (∃ (i0 : ZMod cellA2.k) (L : ℕ),
        ∀ j : ZMod cellA2.k,
          0 < ⟪rForm (fun i => x (cellA2.r i)) i0 L j,
            (1 - l) • (x 0 - x 2) + l • (x 5 - x 2)⟫) ∨
      (∃ (a m : ZMod cellA2.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
        (∀ j, 0 < ⟪hForm (fun i => x (cellA2.r i)) (cellRimScalar cellA2 0 2 3 1 x) a m j,
          (1 - l) • (x 0 - x 2) + l • (x 5 - x 2)⟫) ∧
        (∀ j, 0 < ⟪dForm (fun i => x (cellA2.r i)) a m σ j,
          (1 - l) • (x 0 - x 2) + l • (x 5 - x 2)⟫))) :
    ¬ WallE_cellA2_t2_02_52 x F := by
  set W := wall_cellA2_t2_02_52 F
  set w0 := (1 - l) • (x 0 - x 2) + l • (x 5 - x 2)
  have hfac : ∀ i, 0 < ⟪W.fac i, w0⟫ := by
    intro i; fin_cases i
    · exact h1
    · exact h4
    · exact h8
  have : NeZero cellA2.k := inferInstanceAs (NeZero 5)
  rcases hcert with ⟨i0, L, hr⟩ | ⟨a, m, σ, hma, hma1, hσ, hh, hd⟩
  · have hgerm : GermAtE0 (Sum.elim W.fac (rForm (fun i => x (cellA2.r i)) i0 L)) w0 W.E1 := by
      rw [germAtE0_elim_iff]
      exact ⟨fun i => Or.inl (hfac i), fun j => Or.inl (hr j)⟩
    exact fun hW => hW.1 i0 L (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)
  · have hgerm : GermAtE0
        (Sum.elim W.fac (Sum.elim
          (hForm (fun i => x (cellA2.r i)) (cellRimScalar cellA2 0 2 3 1 x) a m)
          (dForm (fun i => x (cellA2.r i)) a m σ))) w0 W.E1 := by
      rw [germAtE0_elim_iff]
      refine ⟨fun i => Or.inl (hfac i), ?_⟩
      rw [germAtE0_elim_iff]
      exact ⟨fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩
    exact fun hW => hW.2 a m σ hma hma1 hσ (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)

theorem not_coreWallE1_of_A2_t2_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h1 : 0 < ⟪F.N 1, (1 - l) • (x 0 - x 2) + l • (x 5 - x 2)⟫)
    (h4 : 0 < ⟪F.N 4, (1 - l) • (x 0 - x 2) + l • (x 5 - x 2)⟫)
    (h8 : 0 < ⟪F.N 8, (1 - l) • (x 0 - x 2) + l • (x 5 - x 2)⟫)
    (hcert : (∃ (i0 : ZMod cellA2.k) (L : ℕ),
        ∀ j : ZMod cellA2.k,
          0 < ⟪rForm (fun i => x (cellA2.r i)) i0 L j,
            (1 - l) • (x 0 - x 2) + l • (x 5 - x 2)⟫) ∨
      (∃ (a m : ZMod cellA2.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
        (∀ j, 0 < ⟪hForm (fun i => x (cellA2.r i)) (cellRimScalar cellA2 0 2 3 1 x) a m j,
          (1 - l) • (x 0 - x 2) + l • (x 5 - x 2)⟫) ∧
        (∀ j, 0 < ⟪dForm (fun i => x (cellA2.r i)) a m σ j,
          (1 - l) • (x 0 - x 2) + l • (x 5 - x 2)⟫))) :
    ¬ CoreWallE1 x F :=
  fun hC => not_wallE_A2_t2_of_interior F hl0 hl1 h1 h4 h8 hcert
    hC.2.2.2.2.2.2.2.2.2.1

/-- **HB3 (`A0.t0_10_20` interior `rForm` / `ApexCert`):** -/
theorem not_wallE_A0_t0_of_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h6 : 0 < ⟪F.N 6, (1 - l) • (x 1 - x 0) + l • (x 2 - x 0)⟫)
    (h7 : 0 < ⟪F.N 7, (1 - l) • (x 1 - x 0) + l • (x 2 - x 0)⟫)
    (h8 : 0 < ⟪-F.N 8, (1 - l) • (x 1 - x 0) + l • (x 2 - x 0)⟫)
    (hcert : (∃ (i0 : ZMod cellA0.k) (L : ℕ),
        ∀ j : ZMod cellA0.k,
          0 < ⟪rForm (fun i => x (cellA0.r i)) i0 L j,
            (1 - l) • (x 1 - x 0) + l • (x 2 - x 0)⟫) ∨
      (∃ (a m : ZMod cellA0.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
        (∀ j, 0 < ⟪hForm (fun i => x (cellA0.r i)) (cellRimScalar cellA0 0 4 5 0 x) a m j,
          (1 - l) • (x 1 - x 0) + l • (x 2 - x 0)⟫) ∧
        (∀ j, 0 < ⟪dForm (fun i => x (cellA0.r i)) a m σ j,
          (1 - l) • (x 1 - x 0) + l • (x 2 - x 0)⟫))) :
    ¬ WallE_cellA0_t0_10_20 x F := by
  set W := wall_cellA0_t0_10_20 F
  set w0 := (1 - l) • (x 1 - x 0) + l • (x 2 - x 0)
  have hfac : ∀ i, 0 < ⟪W.fac i, w0⟫ := by
    intro i; fin_cases i
    · exact h6
    · exact h7
    · exact h8
  have : NeZero cellA0.k := inferInstanceAs (NeZero 5)
  rcases hcert with ⟨i0, L, hr⟩ | ⟨a, m, σ, hma, hma1, hσ, hh, hd⟩
  · have hgerm : GermAtE0 (Sum.elim W.fac (rForm (fun i => x (cellA0.r i)) i0 L)) w0 W.E1 := by
      rw [germAtE0_elim_iff]
      exact ⟨fun i => Or.inl (hfac i), fun j => Or.inl (hr j)⟩
    exact fun hW => hW.1 i0 L (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)
  · have hgerm : GermAtE0
        (Sum.elim W.fac (Sum.elim
          (hForm (fun i => x (cellA0.r i)) (cellRimScalar cellA0 0 4 5 0 x) a m)
          (dForm (fun i => x (cellA0.r i)) a m σ))) w0 W.E1 := by
      rw [germAtE0_elim_iff]
      refine ⟨fun i => Or.inl (hfac i), ?_⟩
      rw [germAtE0_elim_iff]
      exact ⟨fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩
    exact fun hW => hW.2 a m σ hma hma1 hσ (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)

theorem not_coreWallE1_of_A0_t0_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h6 : 0 < ⟪F.N 6, (1 - l) • (x 1 - x 0) + l • (x 2 - x 0)⟫)
    (h7 : 0 < ⟪F.N 7, (1 - l) • (x 1 - x 0) + l • (x 2 - x 0)⟫)
    (h8 : 0 < ⟪-F.N 8, (1 - l) • (x 1 - x 0) + l • (x 2 - x 0)⟫)
    (hcert : (∃ (i0 : ZMod cellA0.k) (L : ℕ),
        ∀ j : ZMod cellA0.k,
          0 < ⟪rForm (fun i => x (cellA0.r i)) i0 L j,
            (1 - l) • (x 1 - x 0) + l • (x 2 - x 0)⟫) ∨
      (∃ (a m : ZMod cellA0.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
        (∀ j, 0 < ⟪hForm (fun i => x (cellA0.r i)) (cellRimScalar cellA0 0 4 5 0 x) a m j,
          (1 - l) • (x 1 - x 0) + l • (x 2 - x 0)⟫) ∧
        (∀ j, 0 < ⟪dForm (fun i => x (cellA0.r i)) a m σ j,
          (1 - l) • (x 1 - x 0) + l • (x 2 - x 0)⟫))) :
    ¬ CoreWallE1 x F :=
  fun hC => not_wallE_A0_t0_of_interior F hl0 hl1 h6 h7 h8 hcert
    hC.2.2.2.2.2.2.2.1

/-- **HB3 (`D.t6_25_35` interior `rForm` / `ApexCert`):** -/
theorem not_wallE_D_t6_of_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h0 : 0 < ⟪-F.N 0, (1 - l) • (x 2 - x 5) + l • (x 3 - x 5)⟫)
    (h1 : 0 < ⟪F.N 1, (1 - l) • (x 2 - x 5) + l • (x 3 - x 5)⟫)
    (h4 : 0 < ⟪-F.N 4, (1 - l) • (x 2 - x 5) + l • (x 3 - x 5)⟫)
    (h5 : 0 < ⟪F.N 5, (1 - l) • (x 2 - x 5) + l • (x 3 - x 5)⟫)
    (h8 : 0 < ⟪-F.N 8, (1 - l) • (x 2 - x 5) + l • (x 3 - x 5)⟫)
    (hcert : (∃ (i0 : ZMod cellD.k) (L : ℕ),
        ∀ j : ZMod cellD.k,
          0 < ⟪rForm (fun i => x (cellD.r i)) i0 L j,
            (1 - l) • (x 2 - x 5) + l • (x 3 - x 5)⟫) ∨
      (∃ (a m : ZMod cellD.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
        (∀ j, 0 < ⟪hForm (fun i => x (cellD.r i)) (cellRimScalar cellD 0 2 0 3 x) a m j,
          (1 - l) • (x 2 - x 5) + l • (x 3 - x 5)⟫) ∧
        (∀ j, 0 < ⟪dForm (fun i => x (cellD.r i)) a m σ j,
          (1 - l) • (x 2 - x 5) + l • (x 3 - x 5)⟫))) :
    ¬ WallE_cellD_t6_25_35 x F := by
  set W := wall_cellD_t6_25_35 F
  set w0 := (1 - l) • (x 2 - x 5) + l • (x 3 - x 5)
  have hfac : ∀ i, 0 < ⟪W.fac i, w0⟫ := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h4
    · exact h5
    · exact h8
  have : NeZero cellD.k := inferInstanceAs (NeZero 5)
  rcases hcert with ⟨i0, L, hr⟩ | ⟨a, m, σ, hma, hma1, hσ, hh, hd⟩
  · have hgerm : GermAtE0 (Sum.elim W.fac (rForm (fun i => x (cellD.r i)) i0 L)) w0 W.E1 := by
      rw [germAtE0_elim_iff]
      exact ⟨fun i => Or.inl (hfac i), fun j => Or.inl (hr j)⟩
    exact fun hW => hW.1 i0 L (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)
  · have hgerm : GermAtE0
        (Sum.elim W.fac (Sum.elim
          (hForm (fun i => x (cellD.r i)) (cellRimScalar cellD 0 2 0 3 x) a m)
          (dForm (fun i => x (cellD.r i)) a m σ))) w0 W.E1 := by
      rw [germAtE0_elim_iff]
      refine ⟨fun i => Or.inl (hfac i), ?_⟩
      rw [germAtE0_elim_iff]
      exact ⟨fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩
    exact fun hW => hW.2 a m σ hma hma1 hσ (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)

/-- **HB3 (`AllWallE2S` projection):** `AllWallE2S x F` projects to `WallE_cellD_t6_25_35 x F`
(without extending `CoreWallE4`). -/
theorem wallE_D_t6_25_35_of_allWallE2S {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE2S x F) : WallE_cellD_t6_25_35 x F :=
  ((allWallE2S_iff x F).1 h).1.1.2.2.2.2.2.2.2.2.2.1

/-! ## Joint rational satisfiability examples -/

/-- **HB1 & HB3 joint rational satisfiability (`B0.t3_30_50` and `A2.t2_02_52` at `l = 1/2`):** -/
example :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧
      0 < ⟪F.N 5, (1/2 : ℝ) • (x 3 - x 0) + (1/2 : ℝ) • (x 5 - x 0)⟫ ∧
      0 < ⟪F.N 7, (1/2 : ℝ) • (x 3 - x 0) + (1/2 : ℝ) • (x 5 - x 0)⟫ ∧
      0 < ⟪F.N 8, (1/2 : ℝ) • (x 3 - x 0) + (1/2 : ℝ) • (x 5 - x 0)⟫ ∧
      0 < ⟪F.N 1, (1/2 : ℝ) • (x 0 - x 2) + (1/2 : ℝ) • (x 5 - x 2)⟫ ∧
      0 < ⟪F.N 4, (1/2 : ℝ) • (x 0 - x 2) + (1/2 : ℝ) • (x 5 - x 2)⟫ ∧
      0 < ⟪F.N 8, (1/2 : ℝ) • (x 0 - x 2) + (1/2 : ℝ) • (x 5 - x 2)⟫ := by
  let x : Fin 7 → ℝ³ := ![
    !₂[1, 0, 0],
    !₂[0, 0, 0],
    !₂[0, 1, 0],
    !₂[1/4, 5/2, 1],
    !₂[1, 1/2, 1/2],
    !₂[1/2, 3/2, 1/2],
    !₂[0, 0, 1]
  ]
  let N : Fin 9 → ℝ³ := ![
    !₂[0, 0, -1],
    !₂[0, -1, 0],
    !₂[1, 1, -2],
    !₂[2, 1, -1],
    !₂[1, -1, 1],
    !₂[-1, 0, 0],
    !₂[2, 3, -5],
    !₂[-10, 1, 1],
    !₂[10, -1, 19]
  ]
  let c : Fin 9 → ℝ := ![0, 0, -1, -2, -1, 0, -3, -1, -19]
  let f : Fin 9 → ℝ³ → ℝ := fun t p => ⟪N t, p⟫ + c t
  have hN : ∀ t p q, f t p - f t q = ⟪N t, p - q⟫ := fun t p q => by
    simp only [f, inner_sub_right]; ring
  have hzero : ∀ t v, v ∈ s0x_S24 t → f t (x v) = 0 := by
    intro t v hv
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [f, N, x, c, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  have hneg : ∀ t v, v ∉ s0x_S24 t → f t (x v) < 0 := by
    intro t v hv
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [f, N, x, c, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  have hdet : det24 x = 1 := by
    simp [det24, vol3, det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]
  have ha3 : oblX0 x 3 = 1/4 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hb3 : oblX2 x 3 = 5/2 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hc3 : oblX6 x 3 = 1 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have ha4 : oblX0 x 4 = 1 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hb4 : oblX2 x 4 = 1/2 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hc4 : oblX6 x 4 = 1/2 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have ha5 : oblX0 x 5 = 1/2 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hb5 : oblX2 x 5 = 3/2 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hc5 : oblX6 x 5 = 1/2 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hw3 : omega3 x = 10 := by simp [omega3, ha3, hb3, hc3]; norm_num
  have hw4 : omega4 x = 1 := by simp [omega4, ha4, hb4, hc4]
  have hw5 : omega5 x = 2 := by simp [omega5, ha5, hb5, hc5]; norm_num
  have hC : CbarIn x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hw3]; norm_num
    · rw [hw4]; norm_num
    · rw [hw5]; norm_num
    · simp [Delta24, hw3, hw4, hw5]; norm_num
  have hOB1 : H24K.SAT.OB1 x := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [x, PiLp.inner_apply, Fin.sum_univ_three]
  have hfac : ∀ F' : S0xFac 9 s0x_S24 x, F'.N = N →
      0 < ⟪F'.N 5, (1/2 : ℝ) • (x 3 - x 0) + (1/2 : ℝ) • (x 5 - x 0)⟫ ∧
      0 < ⟪F'.N 7, (1/2 : ℝ) • (x 3 - x 0) + (1/2 : ℝ) • (x 5 - x 0)⟫ ∧
      0 < ⟪F'.N 8, (1/2 : ℝ) • (x 3 - x 0) + (1/2 : ℝ) • (x 5 - x 0)⟫ ∧
      0 < ⟪F'.N 1, (1/2 : ℝ) • (x 0 - x 2) + (1/2 : ℝ) • (x 5 - x 2)⟫ ∧
      0 < ⟪F'.N 4, (1/2 : ℝ) • (x 0 - x 2) + (1/2 : ℝ) • (x 5 - x 2)⟫ ∧
      0 < ⟪F'.N 8, (1/2 : ℝ) • (x 0 - x 2) + (1/2 : ℝ) • (x 5 - x 2)⟫ := by
    intro F' hFN; rw [hFN]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp [N, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  let F : S0xFac 9 s0x_S24 x :=
    { N := N, f := f, hN := hN, zero := hzero, neg := hneg }
  obtain ⟨hf5, hf7, hf8, ha1, ha4, ha8⟩ := hfac F rfl
  exact ⟨x, F, hC, hOB1, hf5, hf7, hf8, ha1, ha4, ha8⟩

end Minimality.T24.Cell
