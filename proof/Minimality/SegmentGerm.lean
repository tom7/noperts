module

public import Minimality.Type24P126Cover

/-!
# SegmentGerm: Endpoint Germ Lemma (`Germ-E1` / `Germ-E0`) on top of `SegmentHelly` (Task GH)

Formalizes Carbon A91 ("Lemma Germ-E1 / Germ-E0") on top of `Minimality.exists_on_segment_iff`
and `Minimality.T24.Cell.SegLet` / `wall_cert_or_E`:

* **GH1 (generic):**
  - `exists_on_segment_of_germ_right` (`Germ-E1`): if for every `i`, `b i > 0` or
    `b i = 0 ∧ a i > 0`, then `∃ t ∈ (0, 1), ∀ i, 0 < (1 - t) * a i + t * b i`.
  - `exists_on_segment_of_germ_left` (`Germ-E0`): symmetric at `a`.
  - `segLet_of_germ_E1`, `segLet_of_germ_E0`: `GermAtE1 n E0 E1 → SegLet n E0 E1` and
    `GermAtE0 n E0 E1 → SegLet n E0 E1`.
* **GH2 (`CellWall` corollary):**
  - `not_wallE_of_germ_E1`, `not_wallE_of_germ_E0`: if `W.fac` and either some `RobUni`
    system `rForm` or some apex system `(hForm, dForm)` satisfy `GermAtE1` (resp. `GermAtE0`),
    then `¬ WallE F c W s`.
  - `lexOrSplit_of_wall_germ_E1`, `lexOrSplit_of_wall_germ_E0`: together with the cell's
    rim-sign hypothesis `hs` for `wall_cert_or_E`, `Gen.LexAny F ∨ Gen.SplitAny F`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality

/-! ## GH1: Generic Endpoint Germ Lemmas -/

/-- **Endpoint Germ Lemma at `1` (`Germ-E1`):** if for every `i`, `b i > 0` or
`b i = 0 ∧ a i > 0`, then all affine forms `(1 - t) * a i + t * b i` are simultaneously
strictly positive at some interior point `t ∈ (0, 1)`. -/
theorem exists_on_segment_of_germ_right {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (h : ∀ i, 0 < b i ∨ (b i = 0 ∧ 0 < a i)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i, 0 < (1 - t) * a i + t * b i := by
  refine (exists_on_segment_iff a b).2 ⟨fun i => ?_, fun i j _ hbj hbi haj => ?_⟩
  · rcases h i with hb | ⟨_, ha⟩
    · exact Or.inr hb
    · exact Or.inl ha
  · rcases h j with hbj_pos | ⟨hbj_zero, _⟩
    · exact absurd hbj_pos (not_lt.2 hbj)
    · rw [hbj_zero, mul_zero, zero_sub]
      exact neg_neg_of_pos (mul_pos hbi haj)

/-- **Endpoint Germ Lemma at `0` (`Germ-E0`):** if for every `i`, `a i > 0` or
`a i = 0 ∧ b i > 0`, then all affine forms `(1 - t) * a i + t * b i` are simultaneously
strictly positive at some interior point `t ∈ (0, 1)`. -/
theorem exists_on_segment_of_germ_left {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (h : ∀ i, 0 < a i ∨ (a i = 0 ∧ 0 < b i)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i, 0 < (1 - t) * a i + t * b i := by
  refine (exists_on_segment_iff a b).2 ⟨fun i => ?_, fun i j hai _ hbi haj => ?_⟩
  · rcases h i with ha | ⟨_, hb⟩
    · exact Or.inl ha
    · exact Or.inr hb
  · rcases h i with hai_pos | ⟨hai_zero, _⟩
    · exact absurd hai_pos (not_lt.2 hai)
    · rw [hai_zero, zero_mul, zero_sub]
      exact neg_neg_of_pos (mul_pos hbi haj)

end Minimality

namespace Minimality.T24.Cell

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

/-- Endpoint germ condition at `E1`: every form `⟪n i, ·⟫` is `> 0` at `E1`, or `= 0` at `E1`
and `> 0` at `E0`. -/
def GermAtE1 {ι : Type*} (n : ι → ℝ³) (E0 E1 : ℝ³) : Prop :=
  ∀ i, 0 < ⟪n i, E1⟫ ∨ (⟪n i, E1⟫ = 0 ∧ 0 < ⟪n i, E0⟫)

/-- Endpoint germ condition at `E0`: every form `⟪n i, ·⟫` is `> 0` at `E0`, or `= 0` at `E0`
and `> 0` at `E1`. -/
def GermAtE0 {ι : Type*} (n : ι → ℝ³) (E0 E1 : ℝ³) : Prop :=
  ∀ i, 0 < ⟪n i, E0⟫ ∨ (⟪n i, E0⟫ = 0 ∧ 0 < ⟪n i, E1⟫)

theorem germAtE1_elim_iff {ι κ : Type*} (f : ι → ℝ³) (g : κ → ℝ³) (E0 E1 : ℝ³) :
    GermAtE1 (Sum.elim f g) E0 E1 ↔ GermAtE1 f E0 E1 ∧ GermAtE1 g E0 E1 := by
  simp only [GermAtE1, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem germAtE0_elim_iff {ι κ : Type*} (f : ι → ℝ³) (g : κ → ℝ³) (E0 E1 : ℝ³) :
    GermAtE0 (Sum.elim f g) E0 E1 ↔ GermAtE0 f E0 E1 ∧ GermAtE0 g E0 E1 := by
  simp only [GermAtE0, Sum.forall, Sum.elim_inl, Sum.elim_inr]

/-- `GermAtE1` implies `SegLet`. -/
theorem segLet_of_germ_E1 {ι : Type*} [Fintype ι] (n : ι → ℝ³) (E0 E1 : ℝ³)
    (h : GermAtE1 n E0 E1) : SegLet n E0 E1 := by
  rw [segLet_iff]
  simpa only [inner_add_right, real_inner_smul_right] using
    exists_on_segment_of_germ_right (fun i => ⟪n i, E0⟫) (fun i => ⟪n i, E1⟫) h

/-- `GermAtE0` implies `SegLet`. -/
theorem segLet_of_germ_E0 {ι : Type*} [Fintype ι] (n : ι → ℝ³) (E0 E1 : ℝ³)
    (h : GermAtE0 n E0 E1) : SegLet n E0 E1 := by
  rw [segLet_iff]
  simpa only [inner_add_right, real_inner_smul_right] using
    exists_on_segment_of_germ_left (fun i => ⟪n i, E0⟫) (fun i => ⟪n i, E1⟫) h

/-! ## GH2: Corollaries for `CellWall` and `wall_cert_or_E` -/

/-- If `W.fac` and either a `RobUni` system `rForm` or an apex system `(hForm, dForm)` satisfy
`GermAtE1`, then `¬ WallE F c W s`. -/
theorem not_wallE_of_germ_E1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (c : Cell24)
    (W : CellWall F c) (s : ℝ)
    (hfac : GermAtE1 W.fac W.E0 W.E1)
    (hsys : (∃ (i0 : ZMod c.k) (L : ℕ), GermAtE1 (rForm (fun i => x (c.r i)) i0 L) W.E0 W.E1) ∨
      ∃ (a m : ZMod c.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
        GermAtE1 (hForm (fun i => x (c.r i)) s a m) W.E0 W.E1 ∧
        GermAtE1 (dForm (fun i => x (c.r i)) a m σ) W.E0 W.E1) :
    ¬ WallE F c W s := by
  intro hW
  rcases hsys with ⟨i0, L, hr⟩ | ⟨a, m, σ, hma, hma1, hσ, hh, hd⟩
  · exact hW.1 i0 L (segLet_of_germ_E1 _ W.E0 W.E1 ((germAtE1_elim_iff _ _ _ _).2 ⟨hfac, hr⟩))
  · exact hW.2 a m σ hma hma1 hσ
      (segLet_of_germ_E1 _ W.E0 W.E1
        ((germAtE1_elim_iff _ _ _ _).2 ⟨hfac, (germAtE1_elim_iff _ _ _ _).2 ⟨hh, hd⟩⟩))

/-- Symmetric `¬ WallE` corollary at `E0` (`GermAtE0`). -/
theorem not_wallE_of_germ_E0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (c : Cell24)
    (W : CellWall F c) (s : ℝ)
    (hfac : GermAtE0 W.fac W.E0 W.E1)
    (hsys : (∃ (i0 : ZMod c.k) (L : ℕ), GermAtE0 (rForm (fun i => x (c.r i)) i0 L) W.E0 W.E1) ∨
      ∃ (a m : ZMod c.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
        GermAtE0 (hForm (fun i => x (c.r i)) s a m) W.E0 W.E1 ∧
        GermAtE0 (dForm (fun i => x (c.r i)) a m σ) W.E0 W.E1) :
    ¬ WallE F c W s := by
  intro hW
  rcases hsys with ⟨i0, L, hr⟩ | ⟨a, m, σ, hma, hma1, hσ, hh, hd⟩
  · exact hW.1 i0 L (segLet_of_germ_E0 _ W.E0 W.E1 ((germAtE0_elim_iff _ _ _ _).2 ⟨hfac, hr⟩))
  · exact hW.2 a m σ hma hma1 hσ
      (segLet_of_germ_E0 _ W.E0 W.E1
        ((germAtE0_elim_iff _ _ _ _).2 ⟨hfac, (germAtE0_elim_iff _ _ _ _).2 ⟨hh, hd⟩⟩))

/-- **`CellWall` + `GermAtE1` gives `Gen.LexAny F ∨ Gen.SplitAny F`** via `wall_cert_or_E`. -/
theorem lexOrSplit_of_wall_germ_E1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (c : Cell24)
    (W : CellWall F c) {s : ℝ}
    (hs : ∀ w : ℝ³, CellAt F c.U (univ \ c.U) w → ∀ ρ : ℝ, (ρ = 1 ∨ ρ = -1) →
      (∀ i j : ZMod c.k, j ≠ i → j ≠ i + 1 →
        0 < ρ * Split.det3 (x (c.r (i + 1)) - x (c.r i)) (x (c.r j) - x (c.r i)) w) → 0 < ρ * s)
    (hfac : GermAtE1 W.fac W.E0 W.E1)
    (hsys : (∃ (i0 : ZMod c.k) (L : ℕ), GermAtE1 (rForm (fun i => x (c.r i)) i0 L) W.E0 W.E1) ∨
      ∃ (a m : ZMod c.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
        GermAtE1 (hForm (fun i => x (c.r i)) s a m) W.E0 W.E1 ∧
        GermAtE1 (dForm (fun i => x (c.r i)) a m σ) W.E0 W.E1) :
    Gen.LexAny F ∨ Gen.SplitAny F := by
  rcases wall_cert_or_E F c W hs with hL | hS | hW
  · exact Or.inl hL
  · exact Or.inr hS
  · exact absurd hW (not_wallE_of_germ_E1 F c W s hfac hsys)

/-- **`CellWall` + `GermAtE0` gives `Gen.LexAny F ∨ Gen.SplitAny F`** via `wall_cert_or_E`. -/
theorem lexOrSplit_of_wall_germ_E0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (c : Cell24)
    (W : CellWall F c) {s : ℝ}
    (hs : ∀ w : ℝ³, CellAt F c.U (univ \ c.U) w → ∀ ρ : ℝ, (ρ = 1 ∨ ρ = -1) →
      (∀ i j : ZMod c.k, j ≠ i → j ≠ i + 1 →
        0 < ρ * Split.det3 (x (c.r (i + 1)) - x (c.r i)) (x (c.r j) - x (c.r i)) w) → 0 < ρ * s)
    (hfac : GermAtE0 W.fac W.E0 W.E1)
    (hsys : (∃ (i0 : ZMod c.k) (L : ℕ), GermAtE0 (rForm (fun i => x (c.r i)) i0 L) W.E0 W.E1) ∨
      ∃ (a m : ZMod c.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
        GermAtE0 (hForm (fun i => x (c.r i)) s a m) W.E0 W.E1 ∧
        GermAtE0 (dForm (fun i => x (c.r i)) a m σ) W.E0 W.E1) :
    Gen.LexAny F ∨ Gen.SplitAny F := by
  rcases wall_cert_or_E F c W hs with hL | hS | hW
  · exact Or.inl hL
  · exact Or.inr hS
  · exact absurd hW (not_wallE_of_germ_E0 F c W s hfac hsys)

end Minimality.T24.Cell
