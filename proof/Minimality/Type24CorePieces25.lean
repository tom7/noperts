module

public import Minimality.Type24FaceU
public import Minimality.Type24CorePieces20

/-!
# Type 24 Core Pieces 25 (Task HK)

Tie-tolerant `FaceU` germs at `E0 = x 3 - x 2` when `z5(E0) = z0(E0)` (`⟪x 5, E0⟫ = ⟪x 0, E0⟫`),
with `1 < oblX2 x 3`, `0 < ⟪F.N 4, E0⟫`, and `0 < ⟪-F.N 2, E0⟫`:

- **Single tie (`⟪x 5, x 6 - x 2⟫ ≠ ⟪x 0, x 6 - x 2⟫`):**
  - `not_wallE_c0536t7_of_z5_eq_z0_lt`: if `⟪x 5, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫` (so `z5 < z0`
    just inside `0536.t7_32_62`) and `¬ (z6 < z0 ∧ z5 < z3)` at `E0` (with `z0 ≠ z6`, `z6 ≠ z3`,
    `z3 ≠ z5`), then `¬ WallE_cell0536_t7_32_62 x F` via `GermAtE0`.
  - `not_wallE_c0536t7_of_z5_eq_z0_gt`: symmetrically, if `⟪x 0, x 6 - x 2⟫ < ⟪x 5, x 6 - x 2⟫`
    and `¬ (z0 < z6 ∧ z3 < z5)` at `E0`, then `¬ WallE_cell0536_t7_32_62 x F`.
  - `not_wallE_Cp_t7_of_z5_eq_z0_lt` / `_gt`: when `0536` stays crowned (`z6 < z0 = z5 < z3`
    with `z5(E1) < z0(E1)`, or `z3 < z0 = z5 < z6` with `z0(E1) < z5(E1)`), the opposite-signed
    direction `x 3 - x 6 = E0 - (x 6 - x 2)` on `Cp.t7_32_36` breaks the `Cp` crown at `E0`,
    yielding `¬ WallE_cellCp_t7_32_36 x F` via `GermAtE0`.
  - `not_wallE_c0536t7_or_Cp_of_z5_eq_z0`: combined dichotomy for both signs of
    `⟪x 5 - x 0, x 6 - x 2⟫ ≠ 0`: `¬ WallE_cell0536_t7_32_62 x F ∨ ¬ WallE_cellCp_t7_32_36 x F`.
- **Double tie (`⟪x 5, x 6 - x 2⟫ = ⟪x 0, x 6 - x 2⟫`):**
  - `not_wallE_c0536t7_of_apex_E0` and `not_wallE_Cp_t7_of_apex_E0`: direct `GermAtE0` apex
    closers when an apex system `(a, m, σ)` has positive `hForm` and `dForm` at `E0 = x 3 - x 2`.
- **Check on `ex24_x` (from Task HJ):**
  - `hk_ex24_not_wallE_0536` and `hk_ex24_not_wallE_Cp`: **both** `WallE_cell0536_t7_32_62`
    and `WallE_cellCp_t7_32_36` fail at `hk_ex24_x, hk_ex24_F` (since `z2 < z6 < z3 < z0 = z5`
    at `E0` and `⟪x 5 - x 0, x 6 - x 2⟫ = -44/5 < 0`), and `hk_witness` witnesses all hypotheses
    jointly.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## Generic `GermAtE0` helper for a 4-rim wall with a tie at `E0` broken at `E1` -/

private lemma fac_c0536t7_E0_pos (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫) :
    ∀ i, 0 < ⟪(wall_cell0536_t7_32_62 F).fac i, x 3 - x 2⟫ := by
  intro i
  dsimp only [wall_cell0536_t7_32_62, cellWallOf]
  fin_cases i
  · exact neg_N1_E0_pos F hb3
  · exact a236_N3_E0 F
  · exact h4

private lemma fac_Cp_t7_E0_pos (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h2 : 0 < ⟪-F.N 2, x 3 - x 2⟫) (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫) :
    ∀ i, 0 < ⟪(wall_cellCp_t7_32_36 F).fac i, x 3 - x 2⟫ := by
  intro i
  dsimp only [wall_cellCp_t7_32_36, cellWallOf]
  fin_cases i <;> dsimp
  · rw [inner_neg_left, ← F.hN 0 (x 3) (x 2), F.zero 0 2 (by decide), sub_zero]
    exact neg_pos.mpr (F.neg 0 3 (by decide))
  · exact neg_N1_E0_pos F hb3
  · exact h2
  · exact h4

private lemma not_wallE_of_E0_tie4 {F : S0xFac 9 s0x_S24 x} {c : Cell24}
    {W : CellWall F c} {s : ℝ} (hc4 : c.k = 4)
    (hfac : ∀ i, 0 < ⟪W.fac i, W.E0⟫)
    (h01 : ⟪x (c.r 0), W.E0⟫ ≠ ⟪x (c.r 1), W.E0⟫ ∨
           (⟪x (c.r 0), W.E0⟫ = ⟪x (c.r 1), W.E0⟫ ∧ ⟪x (c.r 0), W.E1⟫ ≠ ⟪x (c.r 1), W.E1⟫))
    (h12 : ⟪x (c.r 1), W.E0⟫ ≠ ⟪x (c.r 2), W.E0⟫)
    (h23 : ⟪x (c.r 2), W.E0⟫ ≠ ⟪x (c.r 3), W.E0⟫)
    (h30 : ⟪x (c.r 3), W.E0⟫ ≠ ⟪x (c.r 0), W.E0⟫ ∨
           (⟪x (c.r 3), W.E0⟫ = ⟪x (c.r 0), W.E0⟫ ∧ ⟪x (c.r 3), W.E1⟫ ≠ ⟪x (c.r 0), W.E1⟫))
    (hnc02 : ⟪x (c.r 0), W.E0⟫ < ⟪x (c.r 1), W.E0⟫ ∨
             ⟪x (c.r 0), W.E0⟫ < ⟪x (c.r 3), W.E0⟫ ∨
             ⟪x (c.r 2), W.E0⟫ < ⟪x (c.r 1), W.E0⟫ ∨
             ⟪x (c.r 2), W.E0⟫ < ⟪x (c.r 3), W.E0⟫ ∨
             (⟪x (c.r 0), W.E0⟫ = ⟪x (c.r 1), W.E0⟫ ∧ ⟪x (c.r 0), W.E1⟫ < ⟪x (c.r 1), W.E1⟫) ∨
             (⟪x (c.r 0), W.E0⟫ = ⟪x (c.r 3), W.E0⟫ ∧ ⟪x (c.r 0), W.E1⟫ < ⟪x (c.r 3), W.E1⟫))
    (hnc13 : ⟪x (c.r 1), W.E0⟫ < ⟪x (c.r 0), W.E0⟫ ∨
             ⟪x (c.r 1), W.E0⟫ < ⟪x (c.r 2), W.E0⟫ ∨
             ⟪x (c.r 3), W.E0⟫ < ⟪x (c.r 0), W.E0⟫ ∨
             ⟪x (c.r 3), W.E0⟫ < ⟪x (c.r 2), W.E0⟫ ∨
             (⟪x (c.r 1), W.E0⟫ = ⟪x (c.r 0), W.E0⟫ ∧ ⟪x (c.r 1), W.E1⟫ < ⟪x (c.r 0), W.E1⟫) ∨
             (⟪x (c.r 3), W.E0⟫ = ⟪x (c.r 0), W.E0⟫ ∧ ⟪x (c.r 3), W.E1⟫ < ⟪x (c.r 0), W.E1⟫)) :
    ¬ WallE F c W s := by
  rcases c with ⟨k, hk, r, U, inj, cyc⟩
  dsimp only at *
  subst hc4
  have mk_pair : ∀ (a b : ℝ³),
      (⟪a, W.E0⟫ ≠ ⟪b, W.E0⟫ ∨ (⟪a, W.E0⟫ = ⟪b, W.E0⟫ ∧ ⟪a, W.E1⟫ ≠ ⟪b, W.E1⟫)) →
      ∃ n : ℝ³, (0 < ⟪n, W.E0⟫ ∨ (⟪n, W.E0⟫ = 0 ∧ 0 < ⟪n, W.E1⟫)) ∧ (n = a - b ∨ n = b - a) := by
    intro a b hab
    rcases hab with h | ⟨heq, h1⟩
    · rcases lt_or_gt_of_ne h with h' | h'
      · exact ⟨b - a, Or.inl (by rw [inner_sub_left]; linarith), Or.inr rfl⟩
      · exact ⟨a - b, Or.inl (by rw [inner_sub_left]; linarith), Or.inl rfl⟩
    · rcases lt_or_gt_of_ne h1 with h' | h'
      · exact ⟨b - a, Or.inr ⟨by rw [inner_sub_left, heq, sub_self], by rw [inner_sub_left]; linarith⟩,
          Or.inr rfl⟩
      · exact ⟨a - b, Or.inr ⟨by rw [inner_sub_left, heq, sub_self], by rw [inner_sub_left]; linarith⟩,
          Or.inl rfl⟩
  obtain ⟨n01, hn01, h01_eq⟩ := mk_pair (x (r 0)) (x (r 1)) h01
  obtain ⟨n12, hn12, h12_eq⟩ := mk_pair (x (r 1)) (x (r 2)) (Or.inl h12)
  obtain ⟨n23, hn23, h23_eq⟩ := mk_pair (x (r 2)) (x (r 3)) (Or.inl h23)
  obtain ⟨n30, hn30, h30_eq⟩ := mk_pair (x (r 3)) (x (r 0)) h30
  obtain ⟨nc02, hnc02_g, hc02_eq⟩ : ∃ n : ℝ³,
      (0 < ⟪n, W.E0⟫ ∨ (⟪n, W.E0⟫ = 0 ∧ 0 < ⟪n, W.E1⟫)) ∧
        (n = x (r 1) - x (r 0) ∨ n = x (r 3) - x (r 0) ∨
         n = x (r 1) - x (r 2) ∨ n = x (r 3) - x (r 2)) := by
    rcases hnc02 with h | h | h | h | ⟨heq, h1⟩ | ⟨heq, h1⟩
    · exact ⟨x (r 1) - x (r 0), Or.inl (by rw [inner_sub_left]; linarith), Or.inl rfl⟩
    · exact ⟨x (r 3) - x (r 0), Or.inl (by rw [inner_sub_left]; linarith), Or.inr (Or.inl rfl)⟩
    · exact ⟨x (r 1) - x (r 2), Or.inl (by rw [inner_sub_left]; linarith), Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨x (r 3) - x (r 2), Or.inl (by rw [inner_sub_left]; linarith), Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨x (r 1) - x (r 0), Or.inr ⟨by rw [inner_sub_left, heq, sub_self],
        by rw [inner_sub_left]; linarith⟩, Or.inl rfl⟩
    · exact ⟨x (r 3) - x (r 0), Or.inr ⟨by rw [inner_sub_left, heq, sub_self],
        by rw [inner_sub_left]; linarith⟩, Or.inr (Or.inl rfl)⟩
  obtain ⟨nc13, hnc13_g, hc13_eq⟩ : ∃ n : ℝ³,
      (0 < ⟪n, W.E0⟫ ∨ (⟪n, W.E0⟫ = 0 ∧ 0 < ⟪n, W.E1⟫)) ∧
        (n = x (r 0) - x (r 1) ∨ n = x (r 2) - x (r 1) ∨
         n = x (r 0) - x (r 3) ∨ n = x (r 2) - x (r 3)) := by
    rcases hnc13 with h | h | h | h | ⟨heq, h1⟩ | ⟨heq, h1⟩
    · exact ⟨x (r 0) - x (r 1), Or.inl (by rw [inner_sub_left]; linarith), Or.inl rfl⟩
    · exact ⟨x (r 2) - x (r 1), Or.inl (by rw [inner_sub_left]; linarith), Or.inr (Or.inl rfl)⟩
    · exact ⟨x (r 0) - x (r 3), Or.inl (by rw [inner_sub_left]; linarith), Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨x (r 2) - x (r 3), Or.inl (by rw [inner_sub_left]; linarith), Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨x (r 0) - x (r 1), Or.inr ⟨by rw [inner_sub_left, heq, sub_self],
        by rw [inner_sub_left]; linarith⟩, Or.inl rfl⟩
    · exact ⟨x (r 0) - x (r 3), Or.inr ⟨by rw [inner_sub_left, heq, sub_self],
        by rw [inner_sub_left]; linarith⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  let g : Fin W.n ⊕ Fin 6 → ℝ³ := Sum.elim W.fac ![n01, n12, n23, n30, nc02, nc13]
  have hgerm : GermAtE0 g W.E0 W.E1 := by
    intro k
    rcases k with i | j
    · exact Or.inl (hfac i)
    · fin_cases j
      · exact hn01
      · exact hn12
      · exact hn23
      · exact hn30
      · exact hnc02_g
      · exact hnc13_g
  obtain ⟨l, hl0, hl1, hall⟩ := (segLet_iff g W.E0 W.E1).1 (segLet_of_germ_E0 g W.E0 W.E1 hgerm)
  set w0 := (1 - l) • W.E0 + l • W.E1
  have hne_of : ∀ {a b n : ℝ³}, 0 < ⟪n, w0⟫ → (n = a - b ∨ n = b - a) → ⟪a, w0⟫ ≠ ⟪b, w0⟫ := by
    intro a b n hn h_eq heq
    rcases h_eq with rfl | rfl <;> rw [inner_sub_left, heq, sub_self] at hn <;> exact lt_irrefl 0 hn
  have h01' := hne_of (hall (Sum.inr 0)) h01_eq
  have h12' := hne_of (hall (Sum.inr 1)) h12_eq
  have h23' := hne_of (hall (Sum.inr 2)) h23_eq
  have h30' := hne_of (hall (Sum.inr 3)) h30_eq
  have hnc02' : ¬ (max ⟪x (r 1), w0⟫ ⟪x (r 3), w0⟫ ≤ min ⟪x (r 0), w0⟫ ⟪x (r 2), w0⟫) := by
    have hpos : 0 < ⟪nc02, w0⟫ := hall (Sum.inr 4)
    intro hle
    rcases hc02_eq with rfl | rfl | rfl | rfl
    · have := le_trans (le_max_left _ _) (hle.trans (min_le_left _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_right _ _) (hle.trans (min_le_left _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_left _ _) (hle.trans (min_le_right _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_right _ _) (hle.trans (min_le_right _ _))
      rw [inner_sub_left] at hpos; linarith
  have hnc13' : ¬ (max ⟪x (r 0), w0⟫ ⟪x (r 2), w0⟫ ≤ min ⟪x (r 1), w0⟫ ⟪x (r 3), w0⟫) := by
    have hpos : 0 < ⟪nc13, w0⟫ := hall (Sum.inr 5)
    intro hle
    rcases hc13_eq with rfl | rfl | rfl | rfl
    · have := le_trans (le_max_left _ _) (hle.trans (min_le_left _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_right _ _) (hle.trans (min_le_left _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_left _ _) (hle.trans (min_le_right _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_right _ _) (hle.trans (min_le_right _ _))
      rw [inner_sub_left] at hpos; linarith
  obtain ⟨i0, L, hr⟩ := rForm4_of_non_crown (fun i => x (r i)) w0 h01' h12' h23' h30' hnc02' hnc13'
  intro hW
  exact hW.1 i0 L (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 (by
    rw [germAtE0_elim_iff]
    exact ⟨fun i => Or.inl (hall (Sum.inl i)), fun j => Or.inl (hr j)⟩))

/-! ## Single-tie `E0` closers for `0536.t7_32_62` and `Cp.t7_32_36` -/

/-- **HK1a (`0536.t7_32_62` with `z5(E0) = z0(E0)` and `z5(E1) < z0(E1)`):**
when `z5(E0) = z0(E0)`, `⟪x 5, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫` breaks `{6, 5} ≥ {0, 3}`
automatically, so `¬ (z6(E0) < z0(E0) ∧ z5(E0) < z3(E0))` suffices for `¬ WallE_cell0536_t7_32_62`. -/
theorem not_wallE_c0536t7_of_z5_eq_z0_lt (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (h06 : ⟪x 0, x 3 - x 2⟫ ≠ ⟪x 6, x 3 - x 2⟫)
    (h63 : ⟪x 6, x 3 - x 2⟫ ≠ ⟪x 3, x 3 - x 2⟫)
    (h35 : ⟪x 3, x 3 - x 2⟫ ≠ ⟪x 5, x 3 - x 2⟫)
    (htie : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (hE1 : ⟪x 5, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫)
    (hnc : ¬ (⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ ∧ ⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫)) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  have hnc02 : ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ ∨
               ⟪x 0, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ ∨
               ⟪x 3, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ ∨
               ⟪x 3, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ ∨
               (⟪x 0, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫ ∧ ⟪x 0, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫) ∨
               (⟪x 0, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫ ∧ ⟪x 0, x 6 - x 2⟫ < ⟪x 5, x 6 - x 2⟫) := by
    by_contra hc; push Not at hc
    exact hnc ⟨lt_of_le_of_ne hc.1 h06.symm, lt_of_le_of_ne hc.2.2.2.1 h35.symm⟩
  exact not_wallE_of_E0_tie4 rfl (fac_c0536t7_E0_pos F hb3 h4) (Or.inl h06) h63 h35
    (Or.inr ⟨htie, hE1.ne⟩) hnc02 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨htie, hE1⟩)))))

/-- **HK1b (`0536.t7_32_62` with `z5(E0) = z0(E0)` and `z0(E1) < z5(E1)`):**
when `z5(E0) = z0(E0)`, `⟪x 0, x 6 - x 2⟫ < ⟪x 5, x 6 - x 2⟫` breaks `{0, 3} ≥ {6, 5}`
automatically, so `¬ (z0(E0) < z6(E0) ∧ z3(E0) < z5(E0))` suffices for `¬ WallE_cell0536_t7_32_62`. -/
theorem not_wallE_c0536t7_of_z5_eq_z0_gt (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (h06 : ⟪x 0, x 3 - x 2⟫ ≠ ⟪x 6, x 3 - x 2⟫)
    (h63 : ⟪x 6, x 3 - x 2⟫ ≠ ⟪x 3, x 3 - x 2⟫)
    (h35 : ⟪x 3, x 3 - x 2⟫ ≠ ⟪x 5, x 3 - x 2⟫)
    (htie : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (hE1 : ⟪x 0, x 6 - x 2⟫ < ⟪x 5, x 6 - x 2⟫)
    (hnc : ¬ (⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ ∧ ⟪x 3, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫)) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  have hnc13 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ ∨
               ⟪x 6, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ ∨
               ⟪x 5, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ ∨
               ⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ ∨
               (⟪x 6, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ ∧ ⟪x 6, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫) ∨
               (⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ ∧ ⟪x 5, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫) := by
    by_contra hc; push Not at hc
    exact hnc ⟨lt_of_le_of_ne hc.1 h06, lt_of_le_of_ne hc.2.2.2.1 h35⟩
  exact not_wallE_of_E0_tie4 rfl (fac_c0536t7_E0_pos F hb3 h4) (Or.inl h06) h63 h35
    (Or.inr ⟨htie, hE1.ne'⟩) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨htie.symm, hE1⟩))))) hnc13

/-- **HK1c (`Cp.t7_32_36` with `z5(E0) = z0(E0)` when `0536` stays crowned):**
if `z6(E0) < z0(E0)` and `⟪x 5, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫`, then on `Cp.t7_32_36`
(`E1 = x 3 - x 6 = E0 - (x 6 - x 2)`), `⟪x 0, E1⟫ < ⟪x 5, E1⟫` breaks `{0, 2} ≥ {5, 6}`
and `z6(E0) < z0(E0)` breaks `{5, 6} ≥ {0, 2}`, giving `¬ WallE_cellCp_t7_32_36 x F`. -/
theorem not_wallE_Cp_t7_of_z5_eq_z0_lt (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h2 : 0 < ⟪-F.N 2, x 3 - x 2⟫) (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (h52 : ⟪x 5, x 3 - x 2⟫ ≠ ⟪x 2, x 3 - x 2⟫)
    (h26 : ⟪x 2, x 3 - x 2⟫ ≠ ⟪x 6, x 3 - x 2⟫)
    (htie : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (hE1 : ⟪x 5, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫) :
    ¬ WallE_cellCp_t7_32_36 x F := by
  have hCp_E1 : ⟪x 0, x 3 - x 6⟫ < ⟪x 5, x 3 - x 6⟫ := by
    have hsp : ∀ v : ℝ³, ⟪v, x 3 - x 6⟫ = ⟪v, x 3 - x 2⟫ - ⟪v, x 6 - x 2⟫ := fun v => by
      rw [show x 3 - x 6 = (x 3 - x 2) - (x 6 - x 2) by abel, inner_sub_right]
    rw [hsp, hsp, htie]
    linarith
  exact not_wallE_of_E0_tie4 rfl (fac_Cp_t7_E0_pos F hb3 h2 h4)
    (Or.inr ⟨htie.symm, hCp_E1.ne⟩) h52 h26 (Or.inl h60.ne)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨htie.symm, hCp_E1⟩)))))
    (Or.inr (Or.inr (Or.inl h60)))

/-- **HK1d (`Cp.t7_32_36` with `z5(E0) = z0(E0)` when `0536` stays crowned in the opposite sign):**
if `z0(E0) < z6(E0)` and `⟪x 0, x 6 - x 2⟫ < ⟪x 5, x 6 - x 2⟫`, then on `Cp.t7_32_36`,
`⟪x 5, E1⟫ < ⟪x 0, E1⟫` breaks `{5, 6} ≥ {0, 2}` and `z0(E0) < z6(E0)` breaks `{0, 2} ≥ {5, 6}`,
giving `¬ WallE_cellCp_t7_32_36 x F`. -/
theorem not_wallE_Cp_t7_of_z5_eq_z0_gt (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h2 : 0 < ⟪-F.N 2, x 3 - x 2⟫) (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (h52 : ⟪x 5, x 3 - x 2⟫ ≠ ⟪x 2, x 3 - x 2⟫)
    (h26 : ⟪x 2, x 3 - x 2⟫ ≠ ⟪x 6, x 3 - x 2⟫)
    (htie : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h06 : ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫)
    (hE1 : ⟪x 0, x 6 - x 2⟫ < ⟪x 5, x 6 - x 2⟫) :
    ¬ WallE_cellCp_t7_32_36 x F := by
  have hCp_E1 : ⟪x 5, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ := by
    have hsp : ∀ v : ℝ³, ⟪v, x 3 - x 6⟫ = ⟪v, x 3 - x 2⟫ - ⟪v, x 6 - x 2⟫ := fun v => by
      rw [show x 3 - x 6 = (x 3 - x 2) - (x 6 - x 2) by abel, inner_sub_right]
    rw [hsp, hsp, htie]
    linarith
  exact not_wallE_of_E0_tie4 rfl (fac_Cp_t7_E0_pos F hb3 h2 h4)
    (Or.inr ⟨htie.symm, hCp_E1.ne'⟩) h52 h26 (Or.inl h06.ne')
    (Or.inr (Or.inl h06))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨htie, hCp_E1⟩)))))

/-- **HK1 combined dichotomy (`z5(E0) = z0(E0)` and `⟪x 5, x 6 - x 2⟫ ≠ ⟪x 0, x 6 - x 2⟫`):**
under `1 < b3`, `0 < ⟪F.N 4, E0⟫`, `0 < ⟪-F.N 2, E0⟫`, `z5(E0) = z0(E0)`,
`⟪x 5, x 6 - x 2⟫ ≠ ⟪x 0, x 6 - x 2⟫`, and non-tied adjacent depths at `E0`,
at least one of `WallE_cell0536_t7_32_62 x F` or `WallE_cellCp_t7_32_36 x F` fails. -/
theorem not_wallE_c0536t7_or_Cp_of_z5_eq_z0 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h2 : 0 < ⟪-F.N 2, x 3 - x 2⟫) (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (h06 : ⟪x 0, x 3 - x 2⟫ ≠ ⟪x 6, x 3 - x 2⟫)
    (h63 : ⟪x 6, x 3 - x 2⟫ ≠ ⟪x 3, x 3 - x 2⟫)
    (h35 : ⟪x 3, x 3 - x 2⟫ ≠ ⟪x 5, x 3 - x 2⟫)
    (h52 : ⟪x 5, x 3 - x 2⟫ ≠ ⟪x 2, x 3 - x 2⟫)
    (h26 : ⟪x 2, x 3 - x 2⟫ ≠ ⟪x 6, x 3 - x 2⟫)
    (htie : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (hne_E1 : ⟪x 5, x 6 - x 2⟫ ≠ ⟪x 0, x 6 - x 2⟫) :
    ¬ WallE_cell0536_t7_32_62 x F ∨ ¬ WallE_cellCp_t7_32_36 x F := by
  rcases lt_or_gt_of_ne hne_E1 with hlt | hgt
  · by_cases hc : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ ∧ ⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫
    · exact Or.inr (not_wallE_Cp_t7_of_z5_eq_z0_lt F hb3 h2 h4 h52 h26 htie hc.1 hlt)
    · exact Or.inl (not_wallE_c0536t7_of_z5_eq_z0_lt F hb3 h4 h06 h63 h35 htie hlt hc)
  · by_cases hc : ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ ∧ ⟪x 3, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫
    · exact Or.inr (not_wallE_Cp_t7_of_z5_eq_z0_gt F hb3 h2 h4 h52 h26 htie hc.1 hgt)
    · exact Or.inl (not_wallE_c0536t7_of_z5_eq_z0_gt F hb3 h4 h06 h63 h35 htie hgt hc)

/-! ## Double-tie `E0` apex closers (`⟪x 5, x 6 - x 2⟫ = ⟪x 0, x 6 - x 2⟫`) -/

/-- **HK1e (`0536.t7_32_62` apex closer at `E0 = x 3 - x 2`):**
for double ties (`⟪x 5 - x 0, E0⟫ = 0` and `⟪x 5 - x 0, E1⟫ = 0`), an apex system `(a, m, σ)`
with positive `hForm` and `dForm` at `E0` closes `WallE_cell0536_t7_32_62 x F` via `GermAtE0`. -/
theorem not_wallE_c0536t7_of_apex_E0 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (a m : ZMod 4) (σ : ℝ) (hma : m ≠ a) (hma1 : m ≠ a + 1) (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cell0536.r i)) (cellRimScalar cell0536 2 0 3 1 x) a m j,
      x 3 - x 2⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cell0536.r i)) a m σ j, x 3 - x 2⟫) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  set W := wall_cell0536_t7_32_62 F
  exact not_wallE_of_germ_E0 F cell0536 W _
    (fun i => Or.inl (fac_c0536t7_E0_pos F hb3 h4 i))
    (Or.inr ⟨a, m, σ, hma, hma1, hσ, fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩)

/-- **HK1f (`Cp.t7_32_36` apex closer at `E0 = x 3 - x 2`):**
for double ties, an apex system `(a, m, σ)` with positive `hForm` and `dForm` at `E0`
closes `WallE_cellCp_t7_32_36 x F` via `GermAtE0`. -/
theorem not_wallE_Cp_t7_of_apex_E0 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h2 : 0 < ⟪-F.N 2, x 3 - x 2⟫) (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (a m : ZMod 4) (σ : ℝ) (hma : m ≠ a) (hma1 : m ≠ a + 1) (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cellC'.r i)) (cellRimScalar cellC' 0 2 2 1 x) a m j,
      x 3 - x 2⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cellC'.r i)) a m σ j, x 3 - x 2⟫) :
    ¬ WallE_cellCp_t7_32_36 x F := by
  set W := wall_cellCp_t7_32_36 F
  exact not_wallE_of_germ_E0 F cellC' W _
    (fun i => Or.inl (fac_Cp_t7_E0_pos F hb3 h2 h4 i))
    (Or.inr ⟨a, m, σ, hma, hma1, hσ, fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩)

/-! ## Verification on `ex24_x` (Task HJ counterexample) & joint rational witness -/

noncomputable def hk_ex24_x : Fin 7 → ℝ³ := ![
  !₂[6, 0, 0],
  !₂[0, 0, 0],
  !₂[0, 2, 0],
  !₂[31/10, 27/10, 5/2],
  !₂[25/8, 1/2, 3],
  !₂[24/5, 23/5, 1/5],
  !₂[0, 0, 2]
]

noncomputable def hk_ex24_N : Fin 9 → ℝ³ := ![
  !₂[0, 0, -1],
  !₂[0, -1, 0],
  !₂[1, 3, -63],
  !₂[548, 121, 505],
  !₂[4, -49, 12],
  !₂[-1, 0, 0],
  !₂[-318, 569, 235],
  !₂[-32, 31, 31],
  !₂[-196, 123, 551]
]

noncomputable def hk_ex24_F : S0xFac 9 s0x_S24 hk_ex24_x where
  f t p := ⟪hk_ex24_N t, p⟫ + (![0, 0, -6, -3288, -24, 0, -1138, -62, -1102] : Fin 9 → ℝ) t
  N := hk_ex24_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [hk_ex24_N, hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [hk_ex24_N, hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

/-- **HK2a:** at `hk_ex24_x, hk_ex24_F`, `WallE_cell0536_t7_32_62` fails
(since `z6 < z3 < z0 = z5` at `E0` and `⟪x 5, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫`). -/
theorem hk_ex24_not_wallE_0536 : ¬ WallE_cell0536_t7_32_62 hk_ex24_x hk_ex24_F := by
  have hdet : det24 hk_ex24_x = 24 := by simp [det24, vol3, hk_ex24_x]; norm_num
  have hb3 : 1 < oblX2 hk_ex24_x 3 := by
    rw [oblX2, vol3, hdet]; simp [hk_ex24_x]; norm_num
  refine not_wallE_c0536t7_of_z5_eq_z0_lt hk_ex24_F hb3 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [hk_ex24_F, hk_ex24_N, hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · intro ⟨_, h53⟩
    simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three] at h53
    norm_num at h53

/-- **HK2b:** at `hk_ex24_x, hk_ex24_F`, `WallE_cellCp_t7_32_36` ALSO fails
(since `z6 < z0 = z5` at `E0` and `⟪x 5, x 6 - x 2⟫ < ⟪x 0, x 6 - x 2⟫`). -/
theorem hk_ex24_not_wallE_Cp : ¬ WallE_cellCp_t7_32_36 hk_ex24_x hk_ex24_F := by
  have hdet : det24 hk_ex24_x = 24 := by simp [det24, vol3, hk_ex24_x]; norm_num
  have hb3 : 1 < oblX2 hk_ex24_x 3 := by
    rw [oblX2, vol3, hdet]; simp [hk_ex24_x]; norm_num
  refine not_wallE_Cp_t7_of_z5_eq_z0_lt hk_ex24_F hb3 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [hk_ex24_F, hk_ex24_N, hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_F, hk_ex24_N, hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- **Joint rational witness for `not_wallE_c0536t7_or_Cp_of_z5_eq_z0`:**
`hk_ex24_x, hk_ex24_F` satisfies `CbarIn x`, `H24K.SAT.OB1 x`, `1 < oblX2 x 3`,
`0 < ⟪-F.N 2, x 3 - x 2⟫`, `0 < ⟪F.N 4, x 3 - x 2⟫`, all five non-tied adjacent distinctness
hypotheses, `⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫`, and `⟪x 5, x 6 - x 2⟫ ≠ ⟪x 0, x 6 - x 2⟫`. -/
theorem hk_witness :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ 1 < oblX2 x 3 ∧
      0 < ⟪-F.N 2, x 3 - x 2⟫ ∧ 0 < ⟪F.N 4, x 3 - x 2⟫ ∧
      ⟪x 0, x 3 - x 2⟫ ≠ ⟪x 6, x 3 - x 2⟫ ∧
      ⟪x 6, x 3 - x 2⟫ ≠ ⟪x 3, x 3 - x 2⟫ ∧
      ⟪x 3, x 3 - x 2⟫ ≠ ⟪x 5, x 3 - x 2⟫ ∧
      ⟪x 5, x 3 - x 2⟫ ≠ ⟪x 2, x 3 - x 2⟫ ∧
      ⟪x 2, x 3 - x 2⟫ ≠ ⟪x 6, x 3 - x 2⟫ ∧
      ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ ∧
      ⟪x 5, x 6 - x 2⟫ ≠ ⟪x 0, x 6 - x 2⟫ := by
  refine ⟨hk_ex24_x, hk_ex24_F, ?_⟩
  have hdet : det24 hk_ex24_x = 24 := by simp [det24, vol3, hk_ex24_x]; norm_num
  have ha3 : oblX0 hk_ex24_x 3 = 31/60 := by
    rw [oblX0, vol3, hdet]; simp [hk_ex24_x]; norm_num
  have hb3 : oblX2 hk_ex24_x 3 = 27/20 := by
    rw [oblX2, vol3, hdet]; simp [hk_ex24_x]; norm_num
  have hc3 : oblX6 hk_ex24_x 3 = 5/4 := by
    rw [oblX6, vol3, hdet]; simp [hk_ex24_x]; norm_num
  have ha4 : oblX0 hk_ex24_x 4 = 25/48 := by
    rw [oblX0, vol3, hdet]; simp [hk_ex24_x]; norm_num
  have hb4 : oblX2 hk_ex24_x 4 = 1/4 := by
    rw [oblX2, vol3, hdet]; simp [hk_ex24_x]; norm_num
  have hc4 : oblX6 hk_ex24_x 4 = 3/2 := by
    rw [oblX6, vol3, hdet]; simp [hk_ex24_x]; norm_num
  have ha5 : oblX0 hk_ex24_x 5 = 4/5 := by
    rw [oblX0, vol3, hdet]; simp [hk_ex24_x]; norm_num
  have hb5 : oblX2 hk_ex24_x 5 = 23/10 := by
    rw [oblX2, vol3, hdet]; simp [hk_ex24_x]; norm_num
  have hc5 : oblX6 hk_ex24_x 5 = 1/10 := by
    rw [oblX6, vol3, hdet]; simp [hk_ex24_x]; norm_num
  have hw3 : omega3 hk_ex24_x = 96/31 := by rw [omega3, ha3, hb3, hc3]; norm_num
  have hw4 : omega4 hk_ex24_x = 49/12 := by rw [omega4, ha4, hb4, hc4]; norm_num
  have hw5 : omega5 hk_ex24_x = 21 := by rw [omega5, ha5, hb5, hc5]; norm_num
  have hD : 0 ≤ Delta24 hk_ex24_x := by rw [Delta24, hw3, hw4, hw5]; norm_num
  refine ⟨⟨by rw [hw3]; norm_num, by rw [hw4]; norm_num, by rw [hw5]; norm_num, hD⟩,
    ⟨?_, ?_, ?_⟩, by rw [hb3]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [hk_ex24_F, hk_ex24_N, hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_F, hk_ex24_N, hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hk_ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

end Minimality.T24.Cell
