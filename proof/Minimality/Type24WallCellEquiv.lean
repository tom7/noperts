module

public import Minimality.Type24WallsTwin

/-!
# Type24WallCellEquiv: walls give cell certificates (equivalence of wall and cell Props, Task GF)

* **GF1:** `wall_cellCert_or_E` proves `(∃ w, CellCert F c w) ∨ WallE F c W s` for any `CellWall`
  via the same `SegLet` / push argument as `wall_cert_or_E`; `cellWall_cellCert_or_E` specializes it
  to `cellRhoOf`. `allWallE2_of_no_cellCert` derives `AllWallE2 x F` from `∀ c ∈ cells28, ∀ w, ¬ CellCert F c w`.
* **GF2:** `cellCoverEmpty_iff_all2` (`CellCoverEmpty L ↔ CellCoverEmptyAll2 L` for any `L`
  containing `cells28`), `cellCoverEmpty28_iff_all2` (`CellCoverEmpty cells28 ↔ CellCoverEmptyAll2 cells28`),
  and `cellCoverEmpty28_iff_all2S` (`CellCoverEmpty cells28 ↔ CellCoverEmptyAll2S cells28`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-! ## GF1: `wall_cellCert_or_E` and `cellWall_cellCert_or_E` -/

/-- **Generic cell-certificate-or-wall-E:** for any `CellWall` of `c`, if `s` has the sign of the
rim orientation on the open cell, then either `c` has a `CellCert` at a pushed open-cell view or
`WallE F c W s` holds. -/
theorem wall_cellCert_or_E (F : S0xFac 9 s0x_S24 x) (c : Cell24) (W : CellWall F c) {s : ℝ}
    (hs : ∀ w : ℝ³, CellAt F c.U (univ \ c.U) w → ∀ ρ : ℝ, (ρ = 1 ∨ ρ = -1) →
      (∀ i j : ZMod c.k, j ≠ i → j ≠ i + 1 →
        0 < ρ * Split.det3 (x (c.r (i + 1)) - x (c.r i)) (x (c.r j) - x (c.r i)) w) → 0 < ρ * s) :
    (∃ w : ℝ³, CellCert F c w) ∨ WallE F c W s := by
  by_cases hR : ∃ (i0 : ZMod c.k) (L : ℕ), SegLet (Sum.elim W.fac (rForm (fun i => x (c.r i)) i0 L)) W.E0 W.E1
  · obtain ⟨i0, L, hseg⟩ := hR
    obtain ⟨l, hl0, hl1, hall⟩ := (segLet_iff _ _ _).1 hseg
    obtain ⟨hU, hD⟩ := W.face l hl0 hl1 (fun i => hall (Sum.inl i))
    have evC := cellAt_eventually_of_wall F c.U hU hD
    have evL : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ j : ZMod c.k,
        0 < ⟪rForm (fun i => x (c.r i)) i0 L j, (1 - l) • W.E0 + l • W.E1 + η • W.v⟫ := by
      rw [eventually_all]
      intro j
      exact ev_inner_pos (hall (Sum.inr j))
    obtain ⟨η, hc, hl⟩ := (evC.and evL).exists
    exact Or.inl ⟨_, hc, Or.inl (robUni_of_rForm c.hk i0 hl)⟩
  by_cases hA : ∃ (a m : ZMod c.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
      SegLet (Sum.elim W.fac (Sum.elim (hForm (fun i => x (c.r i)) s a m) (dForm (fun i => x (c.r i)) a m σ)))
        W.E0 W.E1
  · obtain ⟨a, m, σ, hma, hma1, hσ, hseg⟩ := hA
    obtain ⟨l, hl0, hl1, hall⟩ := (segLet_iff _ _ _).1 hseg
    obtain ⟨hU, hD⟩ := W.face l hl0 hl1 (fun i => hall (Sum.inl i))
    have evC := cellAt_eventually_of_wall F c.U hU hD
    have evL : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i, 0 < ⟪Sum.elim (hForm (fun i => x (c.r i)) s a m)
        (dForm (fun i => x (c.r i)) a m σ) i, (1 - l) • W.E0 + l • W.E1 + η • W.v⟫ := by
      rw [eventually_all]
      intro i
      exact ev_inner_pos (hall (Sum.inr i))
    obtain ⟨η, hc, hl⟩ := (evC.and evL).exists
    obtain ⟨ρ, hρ, hrim⟩ := rimSign_of_cell F c hc
    have hρs := hs _ hc ρ hρ hrim
    refine Or.inl ⟨_, hc, Or.inr (Or.inl (apexCert_of_letters hρ hrim hma hma1 ?_ hσ ?_ ?_))⟩
    · intro j h0 h1 h2
      have := hl (Sum.inl ⟨j, h0, h1, h2⟩)
      simp only [Sum.elim_inl, hForm, real_inner_smul_left, ← Split.det3_eq_inner] at this
      exact pos_rho_of_pos_s hρ hρs this
    · intro j hj
      have hjm : j ≠ m := by rintro rfl; exact lt_irrefl _ hj
      have := hl (Sum.inr ⟨j, hjm⟩)
      simp only [Sum.elim_inr, dForm, hj, ↓reduceIte, real_inner_smul_left, inner_sub_left] at this
      linarith
    · intro j hj
      have hjm : j ≠ m := by rintro rfl; exact lt_irrefl _ hj
      have hn : ¬ (j - a - 1).val < (m - a - 1).val := by omega
      have := hl (Sum.inr ⟨j, hjm⟩)
      simp only [Sum.elim_inr, dForm, hn, ↓reduceIte, real_inner_smul_left, inner_sub_left] at this
      exact this
  · push Not at hR hA
    exact Or.inr ⟨fun i0 L => hR i0 L, fun a m σ h1 h2 h3 => hA a m σ h1 h2 h3⟩

/-- Specialization of `wall_cellCert_or_E` using `cellRhoOf`. -/
theorem cellWall_cellCert_or_E (F : S0xFac 9 s0x_S24 x) (c : Cell24)
    (i j : ZMod c.k) (t_rim : Fin 9) (qv : Fin 7)
    (hji : j ≠ i) (hji1 : j ≠ i + 1)
    (hi : c.r i ∈ s0x_S24 t_rim) (hi1 : c.r (i + 1) ∈ s0x_S24 t_rim) (hj : c.r j ∈ s0x_S24 t_rim)
    (hqv : qv ∉ s0x_S24 t_rim)
    (W : CellWall F c) :
    (∃ w : ℝ³, CellCert F c w) ∨ WallE F c W (cellRimScalar c i j t_rim qv x) :=
  wall_cellCert_or_E F c W (fun _ hc _ _ hrim => cellRhoOf F c i j t_rim qv hji hji1 hi hi1 hj hqv hc hrim)

private lemma wallE_of_no_cellCert (F : S0xFac 9 s0x_S24 x) (c : Cell24)
    (i j : ZMod c.k) (t_rim : Fin 9) (qv : Fin 7)
    (hji : j ≠ i) (hji1 : j ≠ i + 1)
    (hi : c.r i ∈ s0x_S24 t_rim) (hi1 : c.r (i + 1) ∈ s0x_S24 t_rim) (hj : c.r j ∈ s0x_S24 t_rim)
    (hqv : qv ∉ s0x_S24 t_rim)
    (W : CellWall F c)
    (hno : ∀ w : ℝ³, ¬ CellCert F c w) :
    WallE F c W (cellRimScalar c i j t_rim qv x) :=
  (cellWall_cellCert_or_E F c i j t_rim qv hji hji1 hi hi1 hj hqv W).resolve_left
    (fun ⟨w, hw⟩ => hno w hw)

/-! ## All 594 walls from `¬ CellCert` on `cells28` -/

private lemma allWallE_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ c ∈ cells28, ∀ w : ℝ³, ¬ CellCert F c w) : AllWallE x F := by
  have h_cellC : ∀ w : ℝ³, ¬ CellCert F cellC w := hno cellC (by simp [cells28, cells24])
  have h_cellD : ∀ w : ℝ³, ¬ CellCert F cellD w := hno cellD (by simp [cells28, cells24])
  have h_cellD6 : ∀ w : ℝ³, ¬ CellCert F cellD6 w := hno cellD6 (by simp [cells28, cells24])
  have h_cellA2 : ∀ w : ℝ³, ¬ CellCert F cellA2 w := hno cellA2 (by simp [cells28, cells24])
  have h_cellB2 : ∀ w : ℝ³, ¬ CellCert F cellB2 w := hno cellB2 (by simp [cells28, cells24])
  have h_cellA0 : ∀ w : ℝ³, ¬ CellCert F cellA0 w := hno cellA0 (by simp [cells28, cells24])
  have h_cellB0 : ∀ w : ℝ³, ¬ CellCert F cellB0 w := hno cellB0 (by simp [cells28, cells24])
  have h_cellCp : ∀ w : ℝ³, ¬ CellCert F cellC' w := hno cellC' (by simp [cells28, cells24])
  have h_cell0236 : ∀ w : ℝ³, ¬ CellCert F cell0236 w := hno cell0236 (by simp [cells28, cells24])
  have h_cell0536 : ∀ w : ℝ³, ¬ CellCert F cell0536 w := hno cell0536 (by simp [cells28, cells24])
  have h_cellP : ∀ w : ℝ³, ¬ CellCert F cellP w := hno cellP (by simp [cells28, cells24])
  have h_cell0164 : ∀ w : ℝ³, ¬ CellCert F cell0164 w := hno cell0164 (by simp [cells28, cells24])
  have h_cell01634 : ∀ w : ℝ³, ¬ CellCert F cell01634 w := hno cell01634 (by simp [cells28, cells24])
  have h_cell05326 : ∀ w : ℝ³, ¬ CellCert F cell05326 w := hno cell05326 (by simp [cells28, cells24])
  have h_cell046125 : ∀ w : ℝ³, ¬ CellCert F cell046125 w := hno cell046125 (by simp [cells28, cells24])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t1_01_61 F) h_cellC
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t2_50_52 F) h_cellC
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t4_40_46 F) h_cellC
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t6_32_52 F) h_cellC
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t7_32_36 F) h_cellC
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t8_43_46 F) h_cellC
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t0_10_12 F) h_cellD
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t1_10_60 F) h_cellD
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t4_04_64 F) h_cellD
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t6_25_35 F) h_cellD
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t8_34_64 F) h_cellD
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t0_10_12 F) h_cellD6
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t1_10_60 F) h_cellD6
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t4_60_64 F) h_cellD6
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t6_25_35 F) h_cellD6
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t8_34_64 F) h_cellD6
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t0_02_12 F) h_cellA2
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t1_01_61 F) h_cellA2
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t2_02_52 F) h_cellA2
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_05_35 F) h_cellA2
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_05_45 F) h_cellA2
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_35_45 F) h_cellA2
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_40_43 F) h_cellA2
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_40_45 F) h_cellA2
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_43_45 F) h_cellA2
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t5_12_62 F) h_cellA2
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t6_32_52 F) h_cellA2
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t7_32_62 F) h_cellA2
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t8_43_46 F) h_cellA2
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t0_02_12 F) h_cellB2
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t1_01_61 F) h_cellB2
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t2_02_52 F) h_cellB2
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_03_43 F) h_cellB2
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_05_35 F) h_cellB2
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_05_45 F) h_cellB2
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_43_53 F) h_cellB2
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t5_12_62 F) h_cellB2
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t6_32_52 F) h_cellB2
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t8_43_46 F) h_cellB2
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t0_10_20 F) h_cellA0
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t1_10_60 F) h_cellA0
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t2_20_50 F) h_cellA0
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_04_34 F) h_cellA0
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_30_50 F) h_cellA0
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_34_54 F) h_cellA0
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_40_50 F) h_cellA0
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t5_21_61 F) h_cellA0
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t6_25_35 F) h_cellA0
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t8_34_64 F) h_cellA0
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t0_10_20 F) h_cellB0
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t1_10_60 F) h_cellB0
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t2_20_50 F) h_cellB0
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_30_34 F) h_cellB0
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_30_35 F) h_cellB0
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_30_40 F) h_cellB0
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_30_50 F) h_cellB0
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_34_35 F) h_cellB0
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_40_50 F) h_cellB0
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t4_40_60 F) h_cellB0
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t5_21_61 F) h_cellB0
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t6_25_35 F) h_cellB0
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t8_34_64 F) h_cellB0
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t1_01_61 F) h_cellCp
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_30_35 F) h_cellCp
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_34_35 F) h_cellCp
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_40_43 F) h_cellCp
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_40_45 F) h_cellCp
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t4_40_46 F) h_cellCp
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t5_21_61 F) h_cellCp
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t6_32_35 F) h_cellCp
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t7_32_36 F) h_cellCp
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t0_01_21 F) h_cell0236
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t1_01_61 F) h_cell0236
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t2_50_52 F) h_cell0236
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t4_40_46 F) h_cell0236
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t6_52_53 F) h_cell0236
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t8_43_46 F) h_cell0236
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t1_01_61 F) h_cell0536
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t2_02_52 F) h_cell0536
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_05_35 F) h_cell0536
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_05_45 F) h_cell0536
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_35_45 F) h_cell0536
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_40_43 F) h_cell0536
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_40_45 F) h_cell0536
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_43_45 F) h_cell0536
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t4_40_46 F) h_cell0536
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t6_32_52 F) h_cell0536
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t7_32_62 F) h_cell0536
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t8_43_46 F) h_cell0536
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t2_50_52 F) h_cellP
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_30_34 F) h_cellP
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_30_35 F) h_cellP
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_30_40 F) h_cellP
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_30_50 F) h_cellP
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_34_35 F) h_cellP
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_40_50 F) h_cellP
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t4_40_46 F) h_cellP
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t5_21_61 F) h_cellP
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t6_32_35 F) h_cellP
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t7_32_36 F) h_cellP
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t8_34_36 F) h_cellP
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t0_02_12 F) h_cell0164
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t1_01_61 F) h_cell0164
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_03_43 F) h_cell0164
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_05_35 F) h_cell0164
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_05_45 F) h_cell0164
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_43_53 F) h_cell0164
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t5_12_62 F) h_cell0164
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t8_43_63 F) h_cell0164
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t0_02_12 F) h_cell01634
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t1_01_61 F) h_cell01634
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_05_35 F) h_cell01634
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_05_45 F) h_cell01634
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_35_45 F) h_cell01634
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_40_43 F) h_cell01634
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_40_45 F) h_cell01634
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_43_45 F) h_cell01634
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t5_12_62 F) h_cell01634
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t7_32_62 F) h_cell01634
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t8_43_63 F) h_cell01634
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t1_01_61 F) h_cell05326
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_05_35 F) h_cell05326
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_35_45 F) h_cell05326
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_40_43 F) h_cell05326
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_40_45 F) h_cell05326
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t4_40_46 F) h_cell05326
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t5_21_61 F) h_cell05326
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t6_32_35 F) h_cell05326
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t7_32_62 F) h_cell05326
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t2_50_52 F) h_cell046125
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_30_34 F) h_cell046125
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_30_35 F) h_cell046125
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_30_40 F) h_cell046125
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_30_50 F) h_cell046125
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_34_35 F) h_cell046125
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_40_50 F) h_cell046125
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t4_40_46 F) h_cell046125
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t5_21_61 F) h_cell046125
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t6_32_35 F) h_cell046125
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t8_34_36 F) h_cell046125

private lemma allWallE2_cellC_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cellC w) : AllWallE2_cellC x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t1_01_60 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t1_06_61 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t2_02_50 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t2_20_52 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_03_40 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_04_45 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_05_30 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_05_40 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_30_43 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_30_45 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_30_53 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_34_45 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_35_40 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_35_50 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_35_54 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_40_43 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_40_45 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t3_45_50 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t4_06_40 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t4_46_60 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t6_32_53 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t6_35_52 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t7_26_32 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t7_36_62 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t8_36_43 F) hno
  · exact wallE_of_no_cellCert F cellC 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellC_t8_46_63 F) hno

private lemma allWallE2_cellD_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cellD w) : AllWallE2_cellD x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t0_02_10 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t0_12_20 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t1_10_61 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t1_16_60 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t3_03_34 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t3_03_35 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t3_04_30 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t3_04_34 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t3_05_30 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t3_05_35 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t3_40_54 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t3_43_54 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t3_45_50 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t3_45_53 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t4_04_60 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t4_06_64 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t5_12_61 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t5_21_62 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t6_23_35 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t6_25_32 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t7_23_62 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t7_23_63 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t7_26_63 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t8_34_63 F) hno
  · exact wallE_of_no_cellCert F cellD 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD_t8_36_64 F) hno

private lemma allWallE2_cellD6_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cellD6 w) : AllWallE2_cellD6 x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t0_02_10 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t0_12_20 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t1_10_61 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t1_16_60 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_03_35 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_04_30 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_05_30 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_05_35 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_30_43 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_30_45 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_34_40 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_34_45 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_35_40 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_35_43 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_35_45 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_40_54 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_45_50 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t3_45_53 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t4_04_60 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t4_40_64 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t5_12_61 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t5_21_62 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t6_23_35 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t6_25_32 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t7_23_62 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t7_32_63 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t8_34_63 F) hno
  · exact wallE_of_no_cellCert F cellD6 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellD6_t8_36_64 F) hno

private lemma allWallE2_cellA2_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cellA2 w) : AllWallE2_cellA2 x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t0_01_12 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t0_02_10 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t1_01_60 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t1_06_61 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t2_02_50 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t2_05_52 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_03_35 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_03_40 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_03_45 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_04_45 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_05_30 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_05_40 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_05_43 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_30_43 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_30_45 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_34_45 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_35_40 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_35_43 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_45_50 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t3_45_53 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t5_12_61 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t5_16_62 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t6_32_53 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t6_35_52 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t7_32_63 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t7_36_62 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t8_36_43 F) hno
  · exact wallE_of_no_cellCert F cellA2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA2_t8_46_63 F) hno

private lemma allWallE2_cellB2_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cellB2 w) : AllWallE2_cellB2 x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t0_01_12 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t0_02_10 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t1_01_60 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t1_06_61 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t2_02_50 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t2_05_52 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_03_34 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_03_35 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_03_40 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_03_45 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_04_43 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_04_45 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_05_30 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_05_40 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_05_43 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_43_54 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_45_50 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t3_45_53 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t4_04_46 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t4_06_64 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t5_12_61 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t5_16_62 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t6_32_53 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t6_35_52 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t8_36_43 F) hno
  · exact wallE_of_no_cellCert F cellB2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB2_t8_46_63 F) hno

private lemma allWallE2_cellA0_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cellA0 w) : AllWallE2_cellA0 x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t0_10_21 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t0_12_20 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t1_10_61 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t1_16_60 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t2_20_52 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t2_25_50 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_03_34 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_04_30 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_05_30 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_30_53 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_30_54 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_34_50 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_34_53 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_35_50 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_35_54 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_40_54 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_43_54 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t3_45_50 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t5_21_62 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t5_26_61 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t6_23_35 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t6_25_32 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t7_23_36 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t7_26_63 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t8_34_63 F) hno
  · exact wallE_of_no_cellCert F cellA0 0 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellA0_t8_36_64 F) hno

private lemma allWallE2_cellB0_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cellB0 w) : AllWallE2_cellB0 x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t0_10_21 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t0_12_20 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t1_10_61 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t1_16_60 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t2_20_52 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t2_25_50 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_04_30 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_05_30 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_30_43 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_30_45 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_30_53 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_30_54 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_34_40 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_34_45 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_34_50 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_35_40 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_35_50 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_35_54 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_40_54 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t3_45_50 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t4_40_64 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t4_46_60 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t5_21_62 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t5_26_61 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t6_23_35 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t6_25_32 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t8_34_63 F) hno
  · exact wallE_of_no_cellCert F cellB0 0 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellB0_t8_36_64 F) hno

private lemma allWallE2_cellCp_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cellC' w) : AllWallE2_cellCp x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t1_01_60 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t1_06_61 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t2_02_50 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t2_20_52 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t2_50_52 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_03_40 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_04_45 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_05_30 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_05_40 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_30_43 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_30_45 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_30_53 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_34_45 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_35_40 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_35_50 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_35_54 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t3_45_50 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t4_06_40 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t4_46_60 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t5_21_62 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t5_26_61 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t6_25_32 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t6_35_52 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t7_26_32 F) hno
  · exact wallE_of_no_cellCert F cellC' 0 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellCp_t7_36_62 F) hno

private lemma allWallE2_cell0236_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cell0236 w) : AllWallE2_cell0236 x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t0_01_20 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t0_02_21 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t1_01_60 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t1_06_61 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t2_02_50 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t2_20_52 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t3_03_40 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t3_03_50 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t3_04_45 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t3_05_54 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t3_30_43 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t3_30_53 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t3_34_45 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t3_35_54 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t3_40_43 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t3_50_53 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t4_06_40 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t4_46_60 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t6_23_52 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t6_32_53 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t7_26_32 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t7_32_36 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t7_36_62 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t8_36_43 F) hno
  · exact wallE_of_no_cellCert F cell0236 1 3 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0236_t8_46_63 F) hno

private lemma allWallE2_cell0536_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cell0536 w) : AllWallE2_cell0536 x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t1_01_60 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t1_06_61 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t2_02_50 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t2_05_52 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_03_35 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_03_40 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_03_45 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_04_45 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_05_30 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_05_40 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_05_43 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_30_43 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_30_45 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_34_45 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_35_40 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_35_43 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_45_50 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t3_45_53 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t4_06_40 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t4_46_60 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t6_32_53 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t6_35_52 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t7_32_63 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t7_36_62 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t8_36_43 F) hno
  · exact wallE_of_no_cellCert F cell0536 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0536_t8_46_63 F) hno

private lemma allWallE2_cellP_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cellP w) : AllWallE2_cellP x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t2_02_50 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t2_20_52 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_04_30 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_05_30 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_30_43 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_30_45 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_30_53 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_30_54 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_34_40 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_34_45 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_34_50 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_35_40 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_35_50 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_35_54 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_40_54 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t3_45_50 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t4_06_40 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t4_46_60 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t5_21_62 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t5_26_61 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t6_25_32 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t6_35_52 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t7_26_32 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t7_36_62 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t8_34_46 F) hno
  · exact wallE_of_no_cellCert F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cellP_t8_36_64 F) hno

private lemma allWallE2_cell0164_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cell0164 w) : AllWallE2_cell0164 x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t0_01_12 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t0_02_10 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t1_01_60 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t1_06_61 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_03_34 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_03_35 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_03_40 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_03_45 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_04_43 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_04_45 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_05_30 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_05_40 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_05_43 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_43_54 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_45_50 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t3_45_53 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t4_04_60 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t4_04_64 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t4_06_64 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t5_12_61 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t5_16_62 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t8_43_64 F) hno
  · exact wallE_of_no_cellCert F cell0164 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell0164_t8_46_63 F) hno

private lemma allWallE2_cell01634_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cell01634 w) : AllWallE2_cell01634 x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t0_01_12 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t0_02_10 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t1_01_60 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t1_06_61 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_03_35 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_03_40 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_03_45 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_04_45 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_05_30 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_05_40 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_05_43 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_30_43 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_30_45 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_34_45 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_35_40 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_35_43 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_45_50 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t3_45_53 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t4_04_60 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t4_40_64 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t5_12_61 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t5_16_62 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t7_32_63 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t7_36_62 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t8_43_64 F) hno
  · exact wallE_of_no_cellCert F cell01634 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell01634_t8_46_63 F) hno

private lemma allWallE2_cell05326_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cell05326 w) : AllWallE2_cell05326 x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t1_01_60 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t1_06_61 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t2_02_50 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t2_05_52 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_03_35 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_03_40 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_03_45 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_04_45 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_05_30 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_05_40 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_05_43 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_05_45 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_30_43 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_30_45 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_34_45 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_35_40 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_35_43 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_43_45 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_45_50 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t3_45_53 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t4_06_40 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t4_46_60 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t5_21_62 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t5_26_61 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t6_25_32 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t6_35_52 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t7_32_63 F) hno
  · exact wallE_of_no_cellCert F cell05326 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell05326_t7_36_62 F) hno

private lemma allWallE2_cell046125_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ w : ℝ³, ¬ CellCert F cell046125 w) : AllWallE2_cell046125 x F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t0_10_21 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t0_12_20 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t1_10_61 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t1_16_60 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t2_02_50 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t2_20_52 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_04_30 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_04_35 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_05_30 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_05_34 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_30_43 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_30_45 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_30_53 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_30_54 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_34_40 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_34_45 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_34_50 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_35_40 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_35_50 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_35_54 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_40_53 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_40_54 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_43_50 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t3_45_50 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t4_06_40 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t4_46_60 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t5_21_62 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t5_26_61 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t6_25_32 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t6_35_52 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t8_34_46 F) hno
  · exact wallE_of_no_cellCert F cell046125 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (wall_cell046125_t8_36_64 F) hno

/-- If no cell in `cells28` carries a `CellCert F c w`, then `AllWallE2 x F` holds. -/
theorem allWallE2_of_no_cellCert (F : S0xFac 9 s0x_S24 x)
    (hno : ∀ c ∈ cells28, ∀ w : ℝ³, ¬ CellCert F c w) : AllWallE2 x F :=
  ⟨allWallE_of_no_cellCert F hno, allWallE2_cellC_of_no_cellCert F (hno cellC (by simp [cells28, cells24])), allWallE2_cellD_of_no_cellCert F (hno cellD (by simp [cells28, cells24])), allWallE2_cellD6_of_no_cellCert F (hno cellD6 (by simp [cells28, cells24])), allWallE2_cellA2_of_no_cellCert F (hno cellA2 (by simp [cells28, cells24])), allWallE2_cellB2_of_no_cellCert F (hno cellB2 (by simp [cells28, cells24])), allWallE2_cellA0_of_no_cellCert F (hno cellA0 (by simp [cells28, cells24])), allWallE2_cellB0_of_no_cellCert F (hno cellB0 (by simp [cells28, cells24])), allWallE2_cellCp_of_no_cellCert F (hno cellC' (by simp [cells28, cells24])), allWallE2_cell0236_of_no_cellCert F (hno cell0236 (by simp [cells28, cells24])), allWallE2_cell0536_of_no_cellCert F (hno cell0536 (by simp [cells28, cells24])), allWallE2_cellP_of_no_cellCert F (hno cellP (by simp [cells28, cells24])), allWallE2_cell0164_of_no_cellCert F (hno cell0164 (by simp [cells28, cells24])), allWallE2_cell01634_of_no_cellCert F (hno cell01634 (by simp [cells28, cells24])), allWallE2_cell05326_of_no_cellCert F (hno cell05326 (by simp [cells28, cells24])), allWallE2_cell046125_of_no_cellCert F (hno cell046125 (by simp [cells28, cells24]))⟩

/-! ## GF2: Equivalence of `CellCoverEmpty` and `CellCoverEmptyAll2` / `CellCoverEmptyAll2S` -/

/-- For any cell list `L` containing `cells28`, `CellCoverEmpty L ↔ CellCoverEmptyAll2 L`. -/
theorem cellCoverEmpty_iff_all2 {L : List Cell24} (hL : ∀ c ∈ cells28, c ∈ L) :
    CellCoverEmpty L ↔ CellCoverEmptyAll2 L := by
  constructor
  · intro h x F hC hO _ _
    exact h x F hC hO
  · intro h x F hC hO hres
    have h1 : AllWallE2 x F :=
      allWallE2_of_no_cellCert F (fun c hc w => (hres.2.2.2 c (hL c hc) w).1)
    have h2 : AllWallE2 (x ∘ Sym.pi24) (Sym.sym24 F) :=
      allWallE2_of_no_cellCert (Sym.sym24 F) (fun c hc w => (hres.2.2.2 c (hL c hc) w).2)
    exact h x F hC hO h1 h2 hres

/-- **Main equivalence:** `CellCoverEmpty cells28 ↔ CellCoverEmptyAll2 cells28`. -/
theorem cellCoverEmpty28_iff_all2 :
    CellCoverEmpty cells28 ↔ CellCoverEmptyAll2 cells28 :=
  cellCoverEmpty_iff_all2 (fun _ hc => hc)

/-- **One-sided equivalence:** `CellCoverEmpty cells28 ↔ CellCoverEmptyAll2S cells28`. -/
theorem cellCoverEmpty28_iff_all2S :
    CellCoverEmpty cells28 ↔ CellCoverEmptyAll2S cells28 :=
  cellCoverEmpty28_iff_all2.trans (cellCoverEmptyAll2S_iff_cellCoverEmptyAll2 cells28).symm

end Minimality.T24.Cell
