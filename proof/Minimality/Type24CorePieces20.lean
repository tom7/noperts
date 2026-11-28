module

public import Minimality.Type24CorePieces19
public import Minimality.Type24Fibre236

/-!
# Type 24 Core Pieces 20 (Task HE)

Tie-free `cell0164` end closer at `v = x 4 - x 3` and the identity `C164K`:

- **HE1 (Tie-tolerant `cell0164` end closers):**
  - `not_wallE_c0164t3_of_not_crown06_tieFree` and `not_wallE_c0164t8_of_not_crown06_tieFree`:
    at `v = x 4 - x 3`, `¬ Crown_06(v)` (`¬ (max z1 z4 ≤ min z0 z6)`) and `CbarIn x` rule out
    `WallE_cell0164_t3_03_43 x F` (resp. `WallE_cell0164_t8_43_63 x F`) **without** requiring
    adjacent depths to be distinct at `v`. Ties at `v` are broken by a germ into the open
    wall segment (`E0 = x 0 - x 3` for `t3_03_43`, where `z4 = z0` is broken automatically by
    `⟪x 4 - x 0, x 0 - x 3⟫ = -‖x 4 - x 0‖^2 < 0`; `E1 = x 6 - x 3` for `t8_43_63`).
- **HE2 (Identity `C164K`):**
  - `C164K x := ⟪h236 x 0 • (x 4 - x 6) - h236 x 4 • (x 0 - x 6), x 4 - x 3⟫`.
  - `C164K_identity`: `h236 x 4 * (z4 - z0)(v) + (h236 x 0 - h236 x 4) * (z4 - z6)(v) = C164K x`.
  - `not_crown06_of_C164K_pos`: if `0 ≤ h236 x 4 ≤ h236 x 0` and `0 < C164K x`, then
    `¬ Crown_06(x 4 - x 3)`.
  - `C164K_fibre236_const`: `C164K (fibre236 x t) = C164K x` for all `t ≠ 0`.
- **HE3 (Combined `cell0164.t3_03_43` closer):**
  - `not_wallE_c0164t3_of_C164K`: under `CbarIn x`, the four `P2b` shape signs (`c3 < c4`,
    `b4 < b3`, `a3 < a4`, `(a4 - a3) + (b4 - b3) < omega5 * (c4 - c3)`), `0 ≤ h4 ≤ h0`,
    `0 < C164K x`, and second-level distinctness on `(0, 1), (1, 6), (6, 4)` at `x 0 - x 3`,
    `¬ WallE_cell0164_t3_03_43 x F` holds.
- Joint rational example with an exact tie `⟪x 4, x 4 - x 3⟫ = ⟪x 0, x 4 - x 3⟫`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone
open Minimality.T24.Fibre236

variable {x : Fin 7 → ℝ³}

/-! ## HE1: Tie-tolerant `cell0164` end closers at `v = x 4 - x 3` -/

private lemma eventually_ne_along_seg (a b w0 w1 : ℝ³)
    (h : ⟪a, w0⟫ ≠ ⟪b, w0⟫ ∨ ⟪a, w1⟫ ≠ ⟪b, w1⟫) :
    ∀ᶠ l : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ⟪a, (1 - l) • w0 + l • w1⟫ ≠ ⟪b, (1 - l) • w0 + l • w1⟫ := by
  have hlin : ∀ l : ℝ, ⟪a, (1 - l) • w0 + l • w1⟫ - ⟪b, (1 - l) • w0 + l • w1⟫ =
      (⟪a, w0⟫ - ⟪b, w0⟫) + l * ((⟪a, w1⟫ - ⟪b, w1⟫) - (⟪a, w0⟫ - ⟪b, w0⟫)) := by
    intro l
    simp only [inner_add_right, real_inner_smul_right]
    ring
  by_cases h0 : ⟪a, w0⟫ ≠ ⟪b, w0⟫
  · have h0' : ⟪a, w0⟫ - ⟪b, w0⟫ ≠ 0 := sub_ne_zero.mpr h0
    have hc : Continuous (fun l : ℝ => (⟪a, w0⟫ - ⟪b, w0⟫) +
        l * ((⟪a, w1⟫ - ⟪b, w1⟫) - (⟪a, w0⟫ - ⟪b, w0⟫))) := by fun_prop
    have htend : Filter.Tendsto (fun l : ℝ => ⟪a, (1 - l) • w0 + l • w1⟫ -
        ⟪b, (1 - l) • w0 + l • w1⟫) (nhdsWithin 0 (Set.Ioi 0)) (nhds (⟪a, w0⟫ - ⟪b, w0⟫)) := by
      simpa only [hlin, zero_mul, add_zero] using
        (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
    exact (htend.eventually_ne h0').mono fun l hl => sub_ne_zero.mp hl
  · have h1 : ⟪a, w1⟫ ≠ ⟪b, w1⟫ := h.resolve_left h0
    have h0eq : ⟪a, w0⟫ = ⟪b, w0⟫ := not_ne_iff.mp h0
    have h0' : ⟪a, w0⟫ - ⟪b, w0⟫ = 0 := sub_eq_zero.mpr h0eq
    have h1' : ⟪a, w1⟫ - ⟪b, w1⟫ ≠ 0 := sub_ne_zero.mpr h1
    have hIoo : ∀ᶠ l : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < l ∧ l < 1 :=
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hIoo] with l hl
    intro heq
    have hz := sub_eq_zero.mpr heq
    rw [hlin l, h0', zero_add, sub_zero] at hz
    rcases mul_eq_zero.mp hz with hl0 | h10
    · linarith [hl.1]
    · exact h1' h10

private lemma eventually_not_crown06_along_seg (x : Fin 7 → ℝ³) (w0 w1 : ℝ³)
    (hnc06 : ¬ (max ⟪x 1, w0⟫ ⟪x 4, w0⟫ ≤ min ⟪x 0, w0⟫ ⟪x 6, w0⟫)) :
    ∀ᶠ l : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ¬ (max ⟪x 1, (1 - l) • w0 + l • w1⟫ ⟪x 4, (1 - l) • w0 + l • w1⟫ ≤
          min ⟪x 0, (1 - l) • w0 + l • w1⟫ ⟪x 6, (1 - l) • w0 + l • w1⟫) := by
  simp only [not_le, min_lt_iff, lt_max_iff] at hnc06 ⊢
  have ev_lt : ∀ a b : Fin 7, ⟪x a, w0⟫ < ⟪x b, w0⟫ →
      ∀ᶠ l : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ⟪x a, (1 - l) • w0 + l • w1⟫ < ⟪x b, (1 - l) • w0 + l • w1⟫ := by
    intro a b hab
    have hc : Continuous (fun l : ℝ => ⟪x b, (1 - l) • w0 + l • w1⟫ -
        ⟪x a, (1 - l) • w0 + l • w1⟫) := by
      simp only [inner_add_right, real_inner_smul_right]; fun_prop
    have htend : Filter.Tendsto (fun l : ℝ => ⟪x b, (1 - l) • w0 + l • w1⟫ -
        ⟪x a, (1 - l) • w0 + l • w1⟫) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (⟪x b, w0⟫ - ⟪x a, w0⟫)) := by
      simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
    exact (htend.eventually (lt_mem_nhds (sub_pos.mpr hab))).mono fun l hl => sub_pos.mp hl
  rcases hnc06 with (h | h) | (h | h)
  · exact (ev_lt 0 1 h).mono fun l hl => Or.inl (Or.inl hl)
  · exact (ev_lt 6 1 h).mono fun l hl => Or.inl (Or.inr hl)
  · exact (ev_lt 0 4 h).mono fun l hl => Or.inr (Or.inl hl)
  · exact (ev_lt 6 4 h).mono fun l hl => Or.inr (Or.inr hl)

private lemma c0164t3_tie40_auto (F : S0xFac 9 s0x_S24 x)
    (h40 : ⟪x 4, x 4 - x 3⟫ = ⟪x 0, x 4 - x 3⟫) :
    ⟪x 4, x 0 - x 3⟫ ≠ ⟪x 0, x 0 - x 3⟫ := by
  have hne : x 4 - x 0 ≠ 0 := by
    intro h0
    have h40' : x 4 = x 0 := sub_eq_zero.mp h0
    have hf1 : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
    rw [h40', F.zero 1 0 (by decide)] at hf1
    exact lt_irrefl _ hf1
  have hsq : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.mpr hne
  have heq : ⟪x 4 - x 0, x 4 - x 3⟫ = 0 := by rw [inner_sub_left, h40, sub_self]
  intro h
  have heq2 : ⟪x 4 - x 0, x 0 - x 3⟫ = 0 := by rw [inner_sub_left, h, sub_self]
  have hdiff : ⟪x 4 - x 0, x 4 - x 0⟫ = ⟪x 4 - x 0, x 4 - x 3⟫ - ⟪x 4 - x 0, x 0 - x 3⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [heq, heq2, sub_zero] at hdiff
  linarith

/-- **HE1 (`cell0164.t3_03_43` tie-tolerant closer at `v = x 4 - x 3`):**
`CbarIn x`, the four facet positivity signs at `v = x 4 - x 3`, `¬ Crown_06(v)`, and
second-level distinctness on `(0, 1), (1, 6), (6, 4)` at `x 0 - x 3` (with `(4, 0)`
broken automatically when `z4 = z0`) rule out `WallE_cell0164_t3_03_43 x F`
without any depth-distinctness hypothesis at `v`. -/
theorem not_wallE_c0164t3_of_not_crown06_tieFree (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫ ∨ ⟪x 0, x 0 - x 3⟫ ≠ ⟪x 1, x 0 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫ ∨ ⟪x 1, x 0 - x 3⟫ ≠ ⟪x 6, x 0 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫ ∨ ⟪x 6, x 0 - x 3⟫ ≠ ⟪x 4, x 0 - x 3⟫) :
    ¬ WallE_cell0164_t3_03_43 x F := by
  have hiff := c0164t8_E0_facet_iff F
  have hfacE1 : ∀ i, 0 < ⟪(wall_cell0164_t3_03_43 F).fac i, x 4 - x 3⟫ := by
    intro i; fin_cases i
    · exact hiff.1.mpr hc34
    · exact hiff.2.1.mpr hb43
    · exact hf2
    · exact hiff.2.2.mpr ha34
  have h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫ ∨ ⟪x 4, x 0 - x 3⟫ ≠ ⟪x 0, x 0 - x 3⟫ := by
    by_cases h : ⟪x 4, x 4 - x 3⟫ = ⟪x 0, x 4 - x 3⟫
    · exact Or.inr (c0164t3_tie40_auto F h)
    · exact Or.inl h
  have ev_fac : ∀ i : Fin 4, ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < ⟪(wall_cell0164_t3_03_43 F).fac i, (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫ := by
    intro i
    have hc : Continuous (fun η : ℝ => ⟪(wall_cell0164_t3_03_43 F).fac i,
        (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫) := by
      simp only [inner_add_right, real_inner_smul_right]; fun_prop
    have htend : Filter.Tendsto (fun η : ℝ => ⟪(wall_cell0164_t3_03_43 F).fac i,
        (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ⟪(wall_cell0164_t3_03_43 F).fac i, x 4 - x 3⟫) := by
      simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
    exact htend.eventually (lt_mem_nhds (hfacE1 i))
  have hIoo : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < η ∧ η < 1 :=
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
  have ev_all : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (0 < η ∧ η < 1) ∧
      (∀ i : Fin 4, 0 < ⟪(wall_cell0164_t3_03_43 F).fac i,
        (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫) ∧
      ⟪x 0, (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫ ≠
        ⟪x 1, (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫ ∧
      ⟪x 1, (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫ ≠
        ⟪x 6, (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫ ∧
      ⟪x 6, (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫ ≠
        ⟪x 4, (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫ ∧
      ⟪x 4, (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫ ≠
        ⟪x 0, (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫ ∧
      ¬ (max ⟪x 1, (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫
             ⟪x 4, (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫ ≤
         min ⟪x 0, (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫
             ⟪x 6, (1 - η) • (x 4 - x 3) + η • (x 0 - x 3)⟫) := by
    refine hIoo.and
      ((Filter.eventually_all.mpr ev_fac).and
        ((eventually_ne_along_seg (x 0) (x 1) (x 4 - x 3) (x 0 - x 3) h01).and
          ((eventually_ne_along_seg (x 1) (x 6) (x 4 - x 3) (x 0 - x 3) h16).and
            ((eventually_ne_along_seg (x 6) (x 4) (x 4 - x 3) (x 0 - x 3) h64).and
              ((eventually_ne_along_seg (x 4) (x 0) (x 4 - x 3) (x 0 - x 3) h40).and
                (eventually_not_crown06_along_seg x (x 4 - x 3) (x 0 - x 3) hnc06))))))
  obtain ⟨η, ⟨hη0, hη1⟩, hfac', hn01, hn16, hn64, hn40, hnc⟩ := ev_all.exists
  have hw_eq : (1 - (1 - η)) • (x 0 - x 3) + (1 - η) • (x 4 - x 3) =
      (1 - η) • (x 4 - x 3) + η • (x 0 - x 3) := by module
  have hfac'' : ∀ i, 0 < ⟪(wall_cell0164_t3_03_43 F).fac i,
      (1 - (1 - η)) • (x 0 - x 3) + (1 - η) • (x 4 - x 3)⟫ := by
    intro i; rw [hw_eq]; exact hfac' i
  rw [← hw_eq] at hn01 hn16 hn64 hn40 hnc
  exact not_wallE_c0164t3_of_interior_not_crown06 F hC (by linarith) (by linarith)
    hfac'' hn01 hn16 hn64 hn40 hnc

/-- **HE1 (`cell0164.t8_43_63` tie-tolerant closer at `v = x 4 - x 3`):**
`CbarIn x`, the four facet positivity signs at `v = x 4 - x 3`, `¬ Crown_06(v)`, and
second-level distinctness on `(0, 1), (1, 6), (6, 4), (4, 0)` at `x 6 - x 3`
rule out `WallE_cell0164_t8_43_63 x F` without depth distinctness at `v`. -/
theorem not_wallE_c0164t8_of_not_crown06_tieFree (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫ ∨ ⟪x 0, x 6 - x 3⟫ ≠ ⟪x 1, x 6 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫ ∨ ⟪x 1, x 6 - x 3⟫ ≠ ⟪x 6, x 6 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫ ∨ ⟪x 6, x 6 - x 3⟫ ≠ ⟪x 4, x 6 - x 3⟫)
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫ ∨ ⟪x 4, x 6 - x 3⟫ ≠ ⟪x 0, x 6 - x 3⟫) :
    ¬ WallE_cell0164_t8_43_63 x F := by
  have hiff := c0164t8_E0_facet_iff F
  have hfacE0 : ∀ i, 0 < ⟪(wall_cell0164_t8_43_63 F).fac i, x 4 - x 3⟫ := by
    intro i; fin_cases i
    · exact hiff.1.mpr hc34
    · exact hiff.2.1.mpr hb43
    · exact hf2
    · exact hiff.2.2.mpr ha34
  have ev_fac : ∀ i : Fin 4, ∀ᶠ l : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < ⟪(wall_cell0164_t8_43_63 F).fac i, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ := by
    intro i
    have hc : Continuous (fun l : ℝ => ⟪(wall_cell0164_t8_43_63 F).fac i,
        (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫) := by
      simp only [inner_add_right, real_inner_smul_right]; fun_prop
    have htend : Filter.Tendsto (fun l : ℝ => ⟪(wall_cell0164_t8_43_63 F).fac i,
        (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ⟪(wall_cell0164_t8_43_63 F).fac i, x 4 - x 3⟫) := by
      simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
    exact htend.eventually (lt_mem_nhds (hfacE0 i))
  have hIoo : ∀ᶠ l : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < l ∧ l < 1 :=
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
  have ev_all : ∀ᶠ l : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (0 < l ∧ l < 1) ∧
      (∀ i : Fin 4, 0 < ⟪(wall_cell0164_t8_43_63 F).fac i,
        (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫) ∧
      ⟪x 0, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≠
        ⟪x 1, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ∧
      ⟪x 1, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≠
        ⟪x 6, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ∧
      ⟪x 6, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≠
        ⟪x 4, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ∧
      ⟪x 4, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≠
        ⟪x 0, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ∧
      ¬ (max ⟪x 1, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫
             ⟪x 4, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≤
         min ⟪x 0, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫
             ⟪x 6, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫) := by
    refine hIoo.and
      ((Filter.eventually_all.mpr ev_fac).and
        ((eventually_ne_along_seg (x 0) (x 1) (x 4 - x 3) (x 6 - x 3) h01).and
          ((eventually_ne_along_seg (x 1) (x 6) (x 4 - x 3) (x 6 - x 3) h16).and
            ((eventually_ne_along_seg (x 6) (x 4) (x 4 - x 3) (x 6 - x 3) h64).and
              ((eventually_ne_along_seg (x 4) (x 0) (x 4 - x 3) (x 6 - x 3) h40).and
                (eventually_not_crown06_along_seg x (x 4 - x 3) (x 6 - x 3) hnc06))))))
  obtain ⟨l, ⟨hl0, hl1⟩, hfac', hn01, hn16, hn64, hn40, hnc⟩ := ev_all.exists
  exact not_wallE_c0164t8_of_interior_not_crown06 F hC hl0 hl1 hfac' hn01 hn16 hn64 hn40 hnc

/-! ## HE2: Identity `C164K` and `236`-fibre invariance -/

/-- `C164K x := ⟪h0 (x 4 - x 6) - h4 (x 0 - x 6), x 4 - x 3⟫` with `h_w = h236 x w`. -/
noncomputable def C164K (x : Fin 7 → ℝ³) : ℝ :=
  ⟪h236 x 0 • (x 4 - x 6) - h236 x 4 • (x 0 - x 6), x 4 - x 3⟫

/-- **HE2 (`C164K` identity):**
`h4 * (z4 - z0)(v) + (h0 - h4) * (z4 - z6)(v) = C164K x` at `v = x 4 - x 3`. -/
theorem C164K_identity (x : Fin 7 → ℝ³) :
    h236 x 4 * (⟪x 4, x 4 - x 3⟫ - ⟪x 0, x 4 - x 3⟫) +
      (h236 x 0 - h236 x 4) * (⟪x 4, x 4 - x 3⟫ - ⟪x 6, x 4 - x 3⟫) = C164K x := by
  simp only [C164K, inner_sub_left, real_inner_smul_left]
  ring

/-- **HE2 (`C164K > 0` rules out `Crown_06`):**
if `0 ≤ h4 ≤ h0` and `0 < C164K x`, then `¬ Crown_06(x 4 - x 3)`. -/
theorem not_crown06_of_C164K_pos (x : Fin 7 → ℝ³)
    (hh4 : 0 ≤ h236 x 4) (hh40 : h236 x 4 ≤ h236 x 0) (hK : 0 < C164K x) :
    ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
        min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫) := by
  intro hc
  have h40 : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 0, x 4 - x 3⟫ :=
    le_trans (le_max_right _ _) (le_trans hc (min_le_left _ _))
  have h46 : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 6, x 4 - x 3⟫ :=
    le_trans (le_max_right _ _) (le_trans hc (min_le_right _ _))
  have hid := C164K_identity x
  have h1 : h236 x 4 * (⟪x 4, x 4 - x 3⟫ - ⟪x 0, x 4 - x 3⟫) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hh4 (sub_nonpos.mpr h40)
  have h2 : (h236 x 0 - h236 x 4) * (⟪x 4, x 4 - x 3⟫ - ⟪x 6, x 4 - x 3⟫) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh40) (sub_nonpos.mpr h46)
  linarith

/-- **HE2 (`C164K` is constant along the `236` fibre):**
for `T : Type24 x` and `t ≠ 0`, `C164K (fibre236 x t) = C164K x`. -/
theorem C164K_fibre236_const (T : Type24 x) {t : ℝ} (ht : t ≠ 0) :
    C164K (fibre236 x t) = C164K x := by
  have hobl : ∀ w : Fin 7, h236 (fibre236 x t) w = h236 x w := fun w => by
    have ho := fibre236_oblX T.det_ne ht w
    have hw := (fibre236_omega_CbarIn T.det_ne ht).1
    simp only [h236, ho.1, ho.2.1, ho.2.2, hw]
  have hv := h236_vals T
  have hd46 := fibre236_depth T t 4 6 (x 4 - x 3)
  have hd06 := fibre236_depth T t 0 6 (x 4 - x 3)
  rw [hv.2.2.2.1, zero_sub] at hd46 hd06
  simp only [C164K, hobl 0, hobl 4]
  simp only [inner_sub_left, real_inner_smul_left, fibre236, stretch236_sub]
  dsimp only [fibre236] at hd46 hd06
  rw [stretch236_sub] at hd46 hd06
  rw [hd46, hd06]
  simp only [inner_sub_left]
  ring

/-! ## HE3: Combined `cell0164.t3_03_43` closer from `P2b` shape signs + `C164K > 0` -/

/-- **HE3 (`cell0164.t3_03_43` combined closer):**
under `CbarIn x`, the four `P2b` shape signs (`c3 < c4`, `b4 < b3`, `a3 < a4`,
`a4 - a3 + (b4 - b3) < omega5 * (c4 - c3)`), `0 ≤ h236 x 4 ≤ h236 x 0`, `0 < C164K x`,
and second-level distinctness on `(0, 1), (1, 6), (6, 4)` at `x 0 - x 3`,
`WallE_cell0164_t3_03_43 x F` fails. -/
theorem not_wallE_c0164t3_of_C164K (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4)
    (h2 : (oblX0 x 4 - oblX0 x 3) + (oblX2 x 4 - oblX2 x 3) <
      omega5 x * (oblX6 x 4 - oblX6 x 3))
    (hh4 : 0 ≤ h236 x 4) (hh40 : h236 x 4 ≤ h236 x 0) (hK : 0 < C164K x)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫ ∨ ⟪x 0, x 0 - x 3⟫ ≠ ⟪x 1, x 0 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫ ∨ ⟪x 1, x 0 - x 3⟫ ≠ ⟪x 6, x 0 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫ ∨ ⟪x 6, x 0 - x 3⟫ ≠ ⟪x 4, x 0 - x 3⟫) :
    ¬ WallE_cell0164_t3_03_43 x F := by
  have T := type24OfFac F
  have hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫ := by
    have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    have e52 := fac_eval F 2 5
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e52
    have heq5 := T.eq5
    have h61 : F.f 2 (x 6) - F.f 2 (x 1) = omega5 x * F.f 2 (x 1) := by
      have hmul : oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) =
          oblX6 x 5 * (omega5 x * F.f 2 (x 1)) := by
        linear_combination -e52 + F.f 2 (x 1) * heq5
      exact mul_left_cancel₀ hc5.ne' hmul
    have e42 := fac_eval F 2 4
    have e32 := fac_eval F 2 3
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e42 e32
    have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    rw [inner_neg_left, ← F.hN 2 (x 4) (x 3)]
    have heq : F.f 2 (x 4) - F.f 2 (x 3) =
        (omega5 x * (oblX6 x 4 - oblX6 x 3) - (oblX0 x 4 - oblX0 x 3) -
          (oblX2 x 4 - oblX2 x 3)) * F.f 2 (x 1) := by
      linear_combination e42 - e32 + (oblX6 x 4 - oblX6 x 3) * h61
    rw [heq]; nlinarith
  have hnc06 := not_crown06_of_C164K_pos x hh4 hh40 hK
  exact not_wallE_c0164t3_of_not_crown06_tieFree F hC hc34 hb43 ha34 hf2 hnc06 h01 h16 h64

/-! ## Rational joint witness with exact `z4 = z0` tie at `v = x 4 - x 3` -/

private noncomputable def ex20_x : Fin 7 → ℝ³ := ![
  !₂[1, 0, 0],
  !₂[0, 0, 0],
  !₂[0, 1, 0],
  !₂[1, 3/4, 15/16],
  !₂[5/4, 1/4, 1],
  !₂[25/44, 1, 1/16],
  !₂[0, 0, 1]
]

private noncomputable def ex20_N : Fin 9 → ℝ³ := ![
  !₂[0, 0, -1],
  !₂[0, -1, 0],
  !₂[1, 1, -100/11],
  !₂[1, 5/11, -4/11],
  !₂[1, -5, 1],
  !₂[-1, 0, 0],
  !₂[-11/331, 1, 100/331],
  !₂[-11/16, 1, 1],
  !₂[-1/44, 5/44, 1]
]

private noncomputable def ex20_F : S0xFac 9 s0x_S24 ex20_x where
  f t p := ⟪ex20_N t, p⟫ + (![0, 0, -1, -1, -1, 0, -1, -1, -1] : Fin 9 → ℝ) t
  N := ex20_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex20_N, ex20_x, PiLp.inner_apply, Fin.sum_univ_three, PiLp.norm_sq_eq_of_L2]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex20_N, ex20_x, PiLp.inner_apply, Fin.sum_univ_three, PiLp.norm_sq_eq_of_L2]; try norm_num)

/-- Joint rational witness for `not_wallE_c0164t3_of_C164K` with an exact depth tie
`⟪x 4, x 4 - x 3⟫ = ⟪x 0, x 4 - x 3⟫` at `v = x 4 - x 3`. -/
example :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧
      oblX6 x 3 < oblX6 x 4 ∧ oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 3 < oblX0 x 4 ∧
      (oblX0 x 4 - oblX0 x 3) + (oblX2 x 4 - oblX2 x 3) <
        omega5 x * (oblX6 x 4 - oblX6 x 3) ∧
      0 ≤ h236 x 4 ∧ h236 x 4 ≤ h236 x 0 ∧ 0 < C164K x ∧
      ⟪x 4, x 4 - x 3⟫ = ⟪x 0, x 4 - x 3⟫ ∧
      ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫ ∧
      ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫ ∧
      ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫ ∧
      ¬ WallE_cell0164_t3_03_43 x F := by
  have T : Type24 ex20_x := type24OfFac ex20_F
  have hdet : det24 ex20_x = 1 := by
    simp [det24, vol3, det3, cross, ex20_x, PiLp.inner_apply, Fin.sum_univ_three]
  have ha3 : oblX0 ex20_x 3 = 1 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, ex20_x, PiLp.inner_apply, Fin.sum_univ_three]
  have hb3 : oblX2 ex20_x 3 = 3/4 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, ex20_x, PiLp.inner_apply, Fin.sum_univ_three]
  have hc3 : oblX6 ex20_x 3 = 15/16 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, ex20_x, PiLp.inner_apply, Fin.sum_univ_three]
  have ha4 : oblX0 ex20_x 4 = 5/4 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, ex20_x, PiLp.inner_apply, Fin.sum_univ_three]
  have hb4 : oblX2 ex20_x 4 = 1/4 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, ex20_x, PiLp.inner_apply, Fin.sum_univ_three]
  have hc4 : oblX6 ex20_x 4 = 1 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, ex20_x, PiLp.inner_apply, Fin.sum_univ_three]
  have ha5 : oblX0 ex20_x 5 = 25/44 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, ex20_x, PiLp.inner_apply, Fin.sum_univ_three]
  have hb5 : oblX2 ex20_x 5 = 1 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, ex20_x, PiLp.inner_apply, Fin.sum_univ_three]
  have hc5 : oblX6 ex20_x 5 = 1/16 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, ex20_x, PiLp.inner_apply, Fin.sum_univ_three]
  have hw3 : omega3 ex20_x = 11/16 := by simp [omega3, ha3, hb3, hc3]; norm_num
  have hw4 : omega4 ex20_x = 5 := by simp [omega4, ha4, hb4, hc4]
  have hw5 : omega5 ex20_x = 100/11 := by simp [omega5, ha5, hb5, hc5]; norm_num
  have hC : CbarIn ex20_x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hw3]; norm_num
    · rw [hw4]; norm_num
    · rw [hw5]; norm_num
    · simp [Delta24, hw3, hw4, hw5]; norm_num
  have hv := h236_vals T
  have hh0 : h236 ex20_x 0 = 27/16 := by rw [hv.2.1, hw3]; norm_num
  have hh4 : h236 ex20_x 4 = 39/64 := by simp [h236, hw3, ha4, hb4, hc4]; norm_num
  have hz40 : ⟪ex20_x 4, ex20_x 4 - ex20_x 3⟫ = ⟪ex20_x 0, ex20_x 4 - ex20_x 3⟫ := by
    simp [ex20_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hz4 : ⟪ex20_x 4, ex20_x 4 - ex20_x 3⟫ = 1/4 := by
    simp [ex20_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hz0 : ⟪ex20_x 0, ex20_x 4 - ex20_x 3⟫ = 1/4 := by rw [← hz40, hz4]
  have hz1 : ⟪ex20_x 1, ex20_x 4 - ex20_x 3⟫ = 0 := by
    simp [ex20_x, PiLp.inner_apply, Fin.sum_univ_three]
  have hz6 : ⟪ex20_x 6, ex20_x 4 - ex20_x 3⟫ = 1/16 := by
    simp [ex20_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hK : 0 < C164K ex20_x := by
    rw [← C164K_identity, hh0, hh4, hz4, hz0, hz6]; norm_num
  have hc34 : oblX6 ex20_x 3 < oblX6 ex20_x 4 := by rw [hc3, hc4]; norm_num
  have hb43 : oblX2 ex20_x 4 < oblX2 ex20_x 3 := by rw [hb3, hb4]; norm_num
  have ha34 : oblX0 ex20_x 3 < oblX0 ex20_x 4 := by rw [ha3, ha4]; norm_num
  have h2 : (oblX0 ex20_x 4 - oblX0 ex20_x 3) + (oblX2 ex20_x 4 - oblX2 ex20_x 3) <
      omega5 ex20_x * (oblX6 ex20_x 4 - oblX6 ex20_x 3) := by
    rw [ha3, ha4, hb3, hb4, hc3, hc4, hw5]; norm_num
  have h01 : ⟪ex20_x 0, ex20_x 4 - ex20_x 3⟫ ≠ ⟪ex20_x 1, ex20_x 4 - ex20_x 3⟫ := by
    rw [hz0, hz1]; norm_num
  have h16 : ⟪ex20_x 1, ex20_x 4 - ex20_x 3⟫ ≠ ⟪ex20_x 6, ex20_x 4 - ex20_x 3⟫ := by
    rw [hz1, hz6]; norm_num
  have h64 : ⟪ex20_x 6, ex20_x 4 - ex20_x 3⟫ ≠ ⟪ex20_x 4, ex20_x 4 - ex20_x 3⟫ := by
    rw [hz6, hz4]; norm_num
  have hW := not_wallE_c0164t3_of_C164K ex20_F hC hc34 hb43 ha34 h2
    (by rw [hh4]; norm_num) (by rw [hh4, hh0]; norm_num) hK
    (Or.inl h01) (Or.inl h16) (Or.inl h64)
  exact ⟨ex20_x, ex20_F, hC, hc34, hb43, ha34, h2,
    by rw [hh4]; norm_num, by rw [hh4, hh0]; norm_num, hK,
    hz40, h01, h16, h64, hW⟩

end Minimality.T24.Cell
