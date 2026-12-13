module

public import Minimality.TailQ45Loci
public import Minimality.TailQ45Rewire
public import Minimality.TriView246Tie
public import Minimality.Type24ViewGen
public import Minimality.Type24Regions
public import Minimality.Chamber24
public import Minimality.ResidueRWindow
public import Minimality.TailR0Cells

@[expose] public section

/-!
# TailQ45Loci2: branch-tagged Q45 loci on `s < 1`, `S2` in-plane elimination, and closers

* **Part 1 (`Q45SpecialLt1`, `q45SpecialLt1_of_core`):** reruns `Q45.q45_half_cell_local`
  under `s < 1` so the `s = 1` and `1 < s` branches (`TieB2`, `S4B2`, `S2B2`, `TieBs1`,
  `S4Bs1`, `S2Bs1`, `S2J0_e34`) drop out, and eliminates `S2` pairs `{i, j} ⊆ {0, 3, 4, 5}`
  via `S2Pair26`.
* **Part 2 (`close_S3_u26`, `close_TieB1`, `close_TieC2`, `close_TieC1`):** closes
  `S3` via `u_26 = x 2 - x 6` (both tilts, modulo the 5-cycle `RobUni5` needle residual),
  `TieB1` via `TriView246Tie` at `b = -(x 5 - x 0)`, `TieC2` via `TriView246Tie.lexAny_t246_pos`
  at `b = -(x 3 - x 5)`, and `TieC1` via `Type24ViewGen.lexAny_of_view_R` at `b = -(x 4 - x 0)`.
* **Part 3 (`TailQ45K1bA2`, `TailQ45K1cA2`, `K1bA1_of_2`, `K1cA1_of_2`):** narrows
  `TailQ45Rewire.TailQ45K1bA1` and `TailQ45Rewire.TailQ45K1cA1` to the remaining unclosed
  loci/residuals `Q45LocusRes2`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.TailQ45Loci2

open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Corner
  Minimality.TailSplit Minimality.TailK2Wire Minimality.TailFlipFacet Minimality.TailK2Close
  Minimality.TailLam2Split Minimality.T24.Q45 Minimality.TailQ45Loci Minimality.TailQ45Rewire
  Minimality.TriView246Tie Minimality.TriView246 Minimality.T24.ViewGen Minimality.LexCell
  Minimality.TailK1Facts Minimality.TailK1cClose2 Minimality.FaceChord

variable {x : Fin 7 → ℝ³}

/-! ### Part 1: `S2` in-plane elimination and branch-tagged `Q45SpecialLt1` -/

/-- Surviving `S2` depth-collision pair: at least one vertex is in `{2, 6}`, distinct from the
other vertex in `{0, 2, 3, 4, 5, 6}`, and `x i - x j` is orthogonal to `w1` and `w2`. -/
def S2Pair26 (x : Fin 7 → ℝ³) (w1 w2 : ℝ³) : Prop :=
  ∃ i ∈ ({2, 6} : Finset (Fin 7)), ∃ j ∈ ({0, 2, 3, 4, 5, 6} : Finset (Fin 7)),
    i ≠ j ∧ ⟪x i - x j, w1⟫ = 0 ∧ ⟪x i - x j, w2⟫ = 0

private theorem s0x_S24_sep {u v : Fin 7} (huv : u ≠ v) :
    ∃ t : Fin 9, (u ∈ s0x_S24 t ∧ v ∉ s0x_S24 t) ∨ (v ∈ s0x_S24 t ∧ u ∉ s0x_S24 t) := by
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide

private theorem inplane_ne_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {u v : Fin 7} (huv : u ≠ v) : x u - x v ≠ 0 := by
  intro h
  have heq : x u = x v := sub_eq_zero.1 h
  obtain ⟨t, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := s0x_S24_sep huv
  · have a := F.zero t u hu
    have b := F.neg t v hv
    rw [heq] at a; linarith
  · have a := F.zero t v hv
    have b := F.neg t u hu
    rw [← heq] at a; linarith

private theorem perp_span_absurd (F : S0xFac 9 s0x_S24 x) {u v : Fin 7} (huv : u ≠ v)
    {w1 w2 : ℝ³} (c1 c2 : ℝ) (hspan : x u - x v = c1 • w1 + c2 • w2)
    (h1 : ⟪x u - x v, w1⟫ = 0) (h2 : ⟪x u - x v, w2⟫ = 0) : False := by
  have hzero : ⟪x u - x v, c1 • w1 + c2 • w2⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
    ring
  rw [← hspan] at hzero
  exact inplane_ne_zero F huv (inner_self_eq_zero.1 hzero)

private theorem s2_extract {x : Fin 7 → ℝ³} {v0 v1 v2 v3 w1 w2 : ℝ³}
    (h : ¬ (∀ i j : ZMod 4, i ≠ j → ⟪quad v0 v1 v2 v3 i - quad v0 v1 v2 v3 j, w1⟫ ≠ 0 ∨
      ⟪quad v0 v1 v2 v3 i - quad v0 v1 v2 v3 j, w2⟫ ≠ 0)) :
    ∃ i j : ZMod 4, i ≠ j ∧
      ⟪quad v0 v1 v2 v3 i - quad v0 v1 v2 v3 j, w1⟫ = 0 ∧
      ⟪quad v0 v1 v2 v3 i - quad v0 v1 v2 v3 j, w2⟫ = 0 := by
  let _ := x
  push Not at h; exact h

theorem s2Pair26_of_B1 (F : S0xFac 9 s0x_S24 x) (h : Q45S2LocusB1 x) :
    S2Pair26 x (x 5 - x 0) (x 4 - x 0) := by
  obtain ⟨i, j, hij, h1, h2⟩ := s2_extract (x := x) h
  fin_cases i <;> fin_cases j <;> simp [quad] at hij h1 h2
  all_goals first
    | exact absurd rfl hij
    | exact ⟨2, by decide, _, by decide, by decide, h1, h2⟩
    | exact ⟨6, by decide, _, by decide, by decide, h1, h2⟩
    | (rw [← neg_sub (x 2) (x 0), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨2, by decide, 0, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 2) (x 4), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨2, by decide, 4, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 6) (x 4), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨6, by decide, 4, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 6) (x 0), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨6, by decide, 0, by decide, by decide, h1, h2⟩)
    | exact False.elim (inplane_ne_zero F (by decide) h2)
    | (rw [← neg_sub, inner_neg_left, neg_eq_zero, inner_self_eq_zero] at h2
       exact False.elim (inplane_ne_zero F (by decide) h2))

theorem s2Pair26_of_C1 (F : S0xFac 9 s0x_S24 x) (h : Q45S2LocusC1 x) :
    S2Pair26 x (x 4 - x 0) (x 5 - x 0) := by
  obtain ⟨i, j, hij, h1, h2⟩ := s2_extract (x := x) h
  fin_cases i <;> fin_cases j <;> simp [quad] at hij h1 h2
  all_goals first
    | exact absurd rfl hij
    | exact ⟨2, by decide, _, by decide, by decide, h1, h2⟩
    | exact ⟨6, by decide, _, by decide, by decide, h1, h2⟩
    | (rw [← neg_sub (x 2) (x 0), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨2, by decide, 0, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 2) (x 5), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨2, by decide, 5, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 6) (x 5), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨6, by decide, 5, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 6) (x 0), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨6, by decide, 0, by decide, by decide, h1, h2⟩)
    | exact False.elim (inplane_ne_zero F (by decide) h2)
    | (rw [← neg_sub, inner_neg_left, neg_eq_zero, inner_self_eq_zero] at h2
       exact False.elim (inplane_ne_zero F (by decide) h2))

theorem s2Pair26_of_Ct1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdecomp : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : Q45S2LocusCt1 x) :
    S2Pair26 x (x 4 - x 0) (x 5 - x 0) := by
  obtain ⟨i, j, hij, h1, h2⟩ := s2_extract (x := x) h
  fin_cases i <;> fin_cases j <;> simp [quad] at hij h1 h2
  all_goals first
    | exact absurd rfl hij
    | exact ⟨2, by decide, _, by decide, by decide, h1, h2⟩
    | exact ⟨6, by decide, _, by decide, by decide, h1, h2⟩
    | (rw [← neg_sub (x 2) (x 0), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨2, by decide, 0, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 2) (x 3), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨2, by decide, 3, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 6) (x 3), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨6, by decide, 3, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 6) (x 0), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨6, by decide, 0, by decide, by decide, h1, h2⟩)
    | exact False.elim (perp_span_absurd F (by decide) s t hdecomp h1 h2)
    | exact False.elim (perp_span_absurd F (by decide) (-s) (-t) (by rw [← neg_sub (x 3) (x 0), hdecomp]; module) h1 h2)

theorem s2Pair26_of_C2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 1 < t)
    (hdecomp : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : Q45S2LocusC2 x) :
    S2Pair26 x (x 3 - x 5) (x 4 - x 0) := by
  obtain ⟨i, j, hij, h1, h2⟩ := s2_extract (x := x) h
  have h35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
    rw [this, hdecomp]; module
  have h43 : x 4 - x 3 = (1 - s) • (x 4 - x 0) - t • (x 5 - x 0) := by
    have : x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) := by abel
    rw [this, hdecomp]; module
  have ht0 : t - 1 ≠ 0 := by linarith
  fin_cases i <;> fin_cases j <;> simp [quad] at hij h1 h2
  all_goals first
    | exact absurd rfl hij
    | exact ⟨2, by decide, _, by decide, by decide, h1, h2⟩
    | exact ⟨6, by decide, _, by decide, by decide, h1, h2⟩
    | (rw [← neg_sub (x 2) (x 4), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨2, by decide, 4, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 2) (x 3), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨2, by decide, 3, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 6) (x 3), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨6, by decide, 3, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 6) (x 4), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨6, by decide, 4, by decide, by decide, h1, h2⟩)
    | (have h35' : x 4 - x 3 = (1 - s + t * s / (t - 1)) • (x 4 - x 0) - (t / (t - 1)) • (x 3 - x 5) := by
        rw [h35, h43]; ext k; simp; field_simp; ring
       exact False.elim (perp_span_absurd F (by decide) (-(t / (t - 1))) (1 - s + t * s / (t - 1))
        (by rw [h35']; module) h1 h2))
    | (have h34' : x 3 - x 4 = (t / (t - 1)) • (x 3 - x 5) - (1 - s + t * s / (t - 1)) • (x 4 - x 0) := by
        have : x 3 - x 4 = -(x 4 - x 3) := by abel
        rw [this, h43, h35]; ext k; simp; field_simp; ring
       exact False.elim (perp_span_absurd F (by decide) (t / (t - 1)) (-(1 - s + t * s / (t - 1)))
        (by rw [h34']; module) h1 h2))

theorem s2Pair26_of_J0e5 (F : S0xFac 9 s0x_S24 x) (h : Q45S2LocusJ0_e5 x) :
    S2Pair26 x (x 5 - x 0) (x 4 - x 0) := by
  obtain ⟨i, j, hij, h1, h2⟩ := s2_extract (x := x) h
  fin_cases i <;> fin_cases j <;> simp [quad] at hij h1 h2
  all_goals first
    | exact absurd rfl hij
    | exact ⟨2, by decide, _, by decide, by decide, h1, h2⟩
    | exact ⟨6, by decide, _, by decide, by decide, h1, h2⟩
    | (rw [← neg_sub (x 2) (x 4), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨2, by decide, 4, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 2) (x 5), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨2, by decide, 5, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 6) (x 5), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨6, by decide, 5, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 6) (x 4), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨6, by decide, 4, by decide, by decide, h1, h2⟩)
    | exact False.elim (perp_span_absurd F (by decide) 1 (-1) (by module) h1 h2)
    | exact False.elim (perp_span_absurd F (by decide) (-1) 1 (by module) h1 h2)

theorem s2Pair26_of_J0e35 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs0 : 0 < s)
    (hdecomp : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : Q45S2LocusJ0_e35 x) :
    S2Pair26 x (x 3 - x 5) (x 5 - x 0) := by
  obtain ⟨i, j, hij, h1, h2⟩ := s2_extract (x := x) h
  have h35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
    rw [this, hdecomp]; module
  have h45 : x 4 - x 5 = (1 / s) • (x 3 - x 5) - ((t - 1) / s + 1) • (x 5 - x 0) := by
    have hsne : s ≠ 0 := hs0.ne'
    have h40 : x 4 - x 0 = (1 / s) • (x 3 - x 5) - ((t - 1) / s) • (x 5 - x 0) := by
      rw [h35]
      ext k; simp; field_simp; ring
    have hsub : x 4 - x 5 = (x 4 - x 0) - (x 5 - x 0) := by abel
    rw [hsub, h40]; module
  fin_cases i <;> fin_cases j <;> simp [quad] at hij h1 h2
  all_goals first
    | exact absurd rfl hij
    | exact ⟨2, by decide, _, by decide, by decide, h1, h2⟩
    | exact ⟨6, by decide, _, by decide, by decide, h1, h2⟩
    | (rw [← neg_sub (x 2) (x 4), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨2, by decide, 4, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 2) (x 5), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨2, by decide, 5, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 6) (x 5), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨6, by decide, 5, by decide, by decide, h1, h2⟩)
    | (rw [← neg_sub (x 6) (x 4), inner_neg_left, neg_eq_zero] at h1 h2
       exact ⟨6, by decide, 4, by decide, by decide, h1, h2⟩)
    | exact False.elim (perp_span_absurd F (by decide) (1 / s) (-((t - 1) / s + 1)) (by rw [h45]; module) h1 h2)
    | exact False.elim (perp_span_absurd F (by decide) (-(1 / s)) ((t - 1) / s + 1)
        (by rw [← neg_sub (x 4) (x 5), h45]; module) h1 h2)

/-- Branch-tagged `Q45Special'` on `s < 1` (A300 §2): drops `TieB2, S4B2, S2B2, TieBs1,
S4Bs1, S2Bs1, S2J0_e34` and eliminates in-plane `S2` pairs via `S2Pair26`. -/
def Q45SpecialLt1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  let kJ := det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6)
  let Ω := det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)
  Q45S3Locus F ∨
  (kJ * Ω < 0 ∧ s < 1 ∧ ¬ HlexB1 x ∧ Q45TieLocusB1 x) ∨
  (kJ * Ω < 0 ∧ s < 1 ∧ ¬ HlexB1 x ∧ Q45S4LocusB1 F) ∨
  (kJ * Ω < 0 ∧ s < 1 ∧ ¬ HlexB1 x ∧ S2Pair26 x (x 5 - x 0) (x 4 - x 0)) ∨
  (0 < kJ * Ω ∧ t < 1 ∧ ¬ HlexC1 x ∧ Q45TieLocusC1 x) ∨
  (0 < kJ * Ω ∧ t < 1 ∧ ¬ HlexC1 x ∧ Q45S4LocusC1 F) ∨
  (0 < kJ * Ω ∧ t < 1 ∧ ¬ HlexC1 x ∧ S2Pair26 x (x 4 - x 0) (x 5 - x 0)) ∨
  (0 < kJ * Ω ∧ t = 1 ∧ Q45TieLocusCt1 x) ∨
  (0 < kJ * Ω ∧ t = 1 ∧ Q45S4LocusCt1 F) ∨
  (0 < kJ * Ω ∧ t = 1 ∧ S2Pair26 x (x 4 - x 0) (x 5 - x 0)) ∨
  (0 < kJ * Ω ∧ 1 < t ∧ ¬ HlexC2 x ∧ Q45TieLocusC2 x) ∨
  (0 < kJ * Ω ∧ 1 < t ∧ ¬ HlexC2 x ∧ Q45S4LocusC2 F) ∨
  (0 < kJ * Ω ∧ 1 < t ∧ ¬ HlexC2 x ∧ S2Pair26 x (x 3 - x 5) (x 4 - x 0)) ∨
  Q45S4LocusJ0 F ∨
  S2Pair26 x (x 5 - x 0) (x 4 - x 0) ∨
  (0 < kJ * Ω ∧ 1 < t ∧ S2Pair26 x (x 3 - x 5) (x 5 - x 0))

/-- On `CoreRestDomain` with `s < 1`, `Q45HalfPred F`, and `¬ IsRupert`,
`Q45SpecialLt1 F s t` holds. -/
theorem q45SpecialLt1_of_core {s t : ℝ} (F : S0xFac 9 s0x_S24 x)
    (hdom : CoreRestDomain x F s t) (_hT : Tail x) (hs1 : s < 1) (hq : Q45HalfPred F)
    (hnot : ¬ IsRupert (univ.image x)) :
    Q45SpecialLt1 F s t := by
  have C24 := T24.chamber24_of_hole hdom
  have hs0 : 0 < s := hdom.2.2.2.2.1
  have ht : 0 < t := hdom.2.2.2.2.2.1
  have h1st : 1 < s + t := C24.hst
  have hdecomp : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hdom.2.2.2.2.2.2.1
  have hsign := hq s t hs0 ht h1st hdecomp
  set kJ := det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6)
  set Ω := det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)
  have h_om := omega_ne_zero F
  rcases lt_trichotomy (kJ * Ω) 0 with hk_neg | hk_zero | hk_pos
  · have h_Kplus := hsign.1 hk_neg
    have ha5 := h_Kplus.1 hs1.le
    by_cases h6hi : max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫
    · by_cases hlex : HlexB1 x
      · exact False.elim (hnot (q45_B1_cell F ha5 s t hs0 ht h1st hdecomp hs1 hlex))
      · by_cases htie : ¬ Q45TieLocusB1 x
        · by_cases hs3 : F.f 3 (x 2) ≠ F.f 3 (x 6)
          · by_cases hs4 : ¬ Q45S4LocusB1 F
            · by_cases hs2 : ¬ Q45S2LocusB1 x
              · exact False.elim (hnot (isRupert_of_faceChordView F
                  (q45_B1 F ha5 s t hs0 ht h1st hdecomp hs1 h6hi htie (not_not.mp hs2) hs3 (not_not.mp hs4))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk_neg, hs1, hlex, s2Pair26_of_B1 F (not_not.mp hs2)⟩)))
            · exact Or.inr (Or.inr (Or.inl ⟨hk_neg, hs1, hlex, not_not.mp hs4⟩))
          · exact Or.inl (not_not.mp hs3)
        · exact Or.inr (Or.inl ⟨hk_neg, hs1, hlex, not_not.mp htie⟩)
    · have h6lo : min ⟪x 6, x 5 - x 0⟫ ⟪x 5, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ :=
        lt_of_le_of_lt (min_le_left _ _) (not_le.mp h6hi)
      by_cases hs3 : F.f 3 (x 2) ≠ F.f 3 (x 6)
      · by_cases hs4 : ¬ Q45S4LocusJ0 F
        · by_cases hs2 : ¬ Q45S2LocusJ0_e5 x
          · exact False.elim (hnot (isRupert_of_faceChordView F
              (q45_Kplus_s_le_one F ha5 s t hs0 ht h1st hdecomp hk_neg hs1.le h6lo (not_not.mp hs2) hs3 (not_not.mp hs4))))
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (s2Pair26_of_J0e5 F (not_not.mp hs2))
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (not_not.mp hs4)
      · exact Or.inl (not_not.mp hs3)
  · have hk0 : kJ = 0 := (mul_eq_zero.mp hk_zero).resolve_right h_om
    have hK0_signs := hsign.2.2 hk0
    by_cases hs3 : F.f 3 (x 2) ≠ F.f 3 (x 6)
    · by_cases hs4 : ¬ Q45S4LocusJ0 F
      · by_cases hs2 : ¬ Q45S2LocusJ0_e5 x
        · exact False.elim (hnot (isRupert_of_faceChordView F
            (q45_K0 F hK0_signs.1 hK0_signs.2 s t hs0 ht h1st hdecomp hk0 (not_not.mp hs2) hs3 (not_not.mp hs4))))
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (s2Pair26_of_J0e5 F (not_not.mp hs2))
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (not_not.mp hs4)
    · exact Or.inl (not_not.mp hs3)
  · have h_Kminus := hsign.2.1 hk_pos
    rcases le_or_gt t 1 with ht1_le | ht1_gt
    · have ha4 := h_Kminus.1 ht1_le
      by_cases h2hi : max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫
      · rcases lt_or_eq_of_le ht1_le with ht_lt | ht_eq
        · by_cases hlex : HlexC1 x
          · exact False.elim (hnot (q45_C1_cell F ha4 s t hs0 ht h1st hdecomp ht_lt hlex))
          · by_cases htie : ¬ Q45TieLocusC1 x
            · by_cases hs3 : F.f 3 (x 2) ≠ F.f 3 (x 6)
              · by_cases hs4 : ¬ Q45S4LocusC1 F
                · by_cases hs2 : ¬ Q45S2LocusC1 x
                  · exact False.elim (hnot (isRupert_of_faceChordView F
                      (q45_C1 F ha4 s t hs0 ht h1st hdecomp ht_lt h2hi htie (not_not.mp hs2) hs3 (not_not.mp hs4))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk_pos, ht_lt, hlex, s2Pair26_of_C1 F (not_not.mp hs2)⟩))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk_pos, ht_lt, hlex, not_not.mp hs4⟩)))))
              · exact Or.inl (not_not.mp hs3)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk_pos, ht_lt, hlex, not_not.mp htie⟩))))
        · by_cases htie : ¬ Q45TieLocusCt1 x
          · by_cases hs3 : F.f 3 (x 2) ≠ F.f 3 (x 6)
            · by_cases hs4 : ¬ Q45S4LocusCt1 F
              · by_cases hs2 : ¬ Q45S2LocusCt1 x
                · exact False.elim (hnot (isRupert_of_faceChordView F
                    (q45_Ct1 F ha4 s t hs0 hdecomp ht_eq h2hi htie (not_not.mp hs2) hs3 (not_not.mp hs4))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk_pos, ht_eq, s2Pair26_of_Ct1 F hdecomp (not_not.mp hs2)⟩)))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk_pos, ht_eq, not_not.mp hs4⟩))))))))
            · exact Or.inl (not_not.mp hs3)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk_pos, ht_eq, not_not.mp htie⟩)))))))
      · have h2lo : min ⟪x 4, x 4 - x 0⟫ ⟪x 2, x 4 - x 0⟫ < max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ :=
          lt_of_le_of_lt (min_le_right _ _) (not_le.mp h2hi)
        by_cases hs3 : F.f 3 (x 2) ≠ F.f 3 (x 6)
        · by_cases hs4 : ¬ Q45S4LocusJ0 F
          · by_cases hs2 : ¬ Q45S2LocusJ0_e5 x
            · have hs2' : ∀ i j : ZMod 4, i ≠ j →
                ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, x 4 - x 0⟫ ≠ 0 ∨
                ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, x 5 - x 0⟫ ≠ 0 := by
                intro i j hij; exact ((not_not.mp hs2) i j hij).symm
              exact False.elim (hnot (isRupert_of_faceChordView F
                (q45_Kminus_t_le_one F ha4 s t hs0 ht h1st hdecomp hk_pos ht1_le h2lo hs2' hs3 (not_not.mp hs4))))
            · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (s2Pair26_of_J0e5 F (not_not.mp hs2))
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (not_not.mp hs4)
        · exact Or.inl (not_not.mp hs3)
    · have ha35 := h_Kminus.2 ht1_gt
      by_cases h2hi : max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫ ≤ min ⟪x 2, x 3 - x 5⟫ ⟪x 4, x 3 - x 5⟫
      · by_cases hlex : HlexC2 x
        · exact False.elim (hnot (q45_C2_cell F ha35 s t hs0 hdecomp ht1_gt hlex))
        · by_cases htie : ¬ Q45TieLocusC2 x
          · by_cases hs3 : F.f 3 (x 2) ≠ F.f 3 (x 6)
            · by_cases hs4 : ¬ Q45S4LocusC2 F
              · by_cases hs2 : ¬ Q45S2LocusC2 x
                · exact False.elim (hnot (isRupert_of_faceChordView F
                    (q45_C2 F ha35 s t hs0 hdecomp ht1_gt h2hi htie (not_not.mp hs2) hs3 (not_not.mp hs4))))
                · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hk_pos, ht1_gt, hlex, s2Pair26_of_C2 F ht1_gt hdecomp (not_not.mp hs2)⟩
              · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hk_pos, ht1_gt, hlex, not_not.mp hs4⟩
            · exact Or.inl (not_not.mp hs3)
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hk_pos, ht1_gt, hlex, not_not.mp htie⟩
      · have h2lo : min ⟪x 4, x 3 - x 5⟫ ⟪x 2, x 3 - x 5⟫ < max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫ := by
          rw [min_comm]; exact not_le.mp h2hi
        by_cases hs3 : F.f 3 (x 2) ≠ F.f 3 (x 6)
        · by_cases hs4 : ¬ Q45S4LocusJ0 F
          · by_cases hs2 : ¬ Q45S2LocusJ0_e35 x
            · exact False.elim (hnot (isRupert_of_faceChordView F
                (q45_Kminus_t_gt_one F ha35 s t hs0 ht h1st hdecomp hk_pos ht1_gt h2lo (not_not.mp hs2) hs3 (not_not.mp hs4))))
            · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨hk_pos, ht1_gt, s2Pair26_of_J0e35 F hs0 hdecomp (not_not.mp hs2)⟩
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (not_not.mp hs4)
        · exact Or.inl (not_not.mp hs3)

/-! ### Part 2: Closers for `S3`, `TieB1`, `TieC2`, and `TieC1` -/

/-- Level-0 5-cycle `RobUni5` along direction `u` for rim `c : ZMod 5 → Fin 7`. -/
def RobUni5 (x : Fin 7 → ℝ³) (u : ℝ³) (c : ZMod 5 → Fin 7) : Prop :=
  RobUniLex (fun i : ZMod 5 => (⟪x (c i), u⟫, (0 : ℝ), (0 : ℝ)))

private theorem robUniLex_of_robUni5 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    {a b : Fin 7} {l1 l2 : Lev} {fr : Fin 3 → ℝ³} {c : ZMod 5 → Fin 7}
    (h5 : RobUni5 x (x a - x b) c) :
    RobUniLex (fun i => lexZ F ![Lev.pair a b, l1, l2] fr (c i)) := by
  intro B i1 i2 i3 hi1 hi2 hi3 hk
  rcases h5 B i1 i2 i3 hi1 hi2 hi3 hk with h | h | h | h
  · simp [LexLt3] at h
    exact Or.inl (Or.inl (by simpa [lexZ, Lev.vec, LexPos3] using h))
  · simp [LexLt3] at h
    exact Or.inr (Or.inl (Or.inl (by simpa [lexZ, Lev.vec, LexPos3] using h)))
  · simp [LexLt3] at h
    exact Or.inr (Or.inr (Or.inl (Or.inl (by simpa [lexZ, Lev.vec, LexPos3] using h))))
  · simp [LexLt3] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [lexZ, Lev.vec, LexPos3] using h))))

/-- **A300 `S3` closer via `u_26 = x 2 - x 6`:** closes `Gen.LexAny F` whenever either
`0-1-2-3-4` or `0-1-6-3-5` is `RobUni5` along `x 2 - x 6`. -/
theorem close_S3_u26 (F : S0xFac 9 s0x_S24 x) (hS3 : Q45S3Locus F)
    (huni : RobUni5 x (x 2 - x 6) ![0, 1, 2, 3, 4] ∨ RobUni5 x (x 2 - x 6) ![0, 1, 6, 3, 5]) :
    Gen.LexAny F := by
  have f0 : 0 < ⟪F.N 0, x 2 - x 6⟫ := by
    rw [F.inner_sub, F.zero 0 2 (by decide), zero_sub]; exact neg_pos.2 (F.neg 0 6 (by decide))
  have f1 : ⟪F.N 1, x 2 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 6 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
  have f2 : 0 < ⟪F.N 2, x 2 - x 6⟫ := by
    rw [F.inner_sub, F.zero 2 2 (by decide), zero_sub]; exact neg_pos.2 (F.neg 2 6 (by decide))
  have f3 : ⟪F.N 3, x 2 - x 6⟫ = 0 := by rw [F.inner_sub, hS3, sub_self]
  have f4 : ⟪F.N 4, x 2 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 6 (by decide), sub_zero]; exact F.neg 4 2 (by decide)
  have f5 : ⟪F.N 5, x 2 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 6 (by decide), sub_self]
  have f6 : 0 < ⟪F.N 6, x 2 - x 6⟫ := by
    rw [F.inner_sub, F.zero 6 2 (by decide), zero_sub]; exact neg_pos.2 (F.neg 6 6 (by decide))
  have f7 : ⟪F.N 7, x 2 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 2 (by decide), F.zero 7 6 (by decide), sub_self]
  have f8 : ⟪F.N 8, x 2 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 8 6 (by decide), sub_zero]; exact F.neg 8 2 (by decide)
  have d3 : 0 < ⟪F.N 3, x 0 - x 2⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide), zero_sub]; exact neg_pos.2 (F.neg 3 2 (by decide))
  have d5 : ⟪F.N 5, x 0 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), sub_zero]; exact F.neg 5 0 (by decide)
  have d7 : ⟪F.N 7, x 0 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 7 2 (by decide), sub_zero]; exact F.neg 7 0 (by decide)
  rcases huni with h1 | h2
  · refine lexAny_of_view_R F ![Lev.pair 2 6, Lev.pair 0 2, Lev.free] (fun _ => 0)
      ![0, 1, 2, 3, 4] {0, 2, 3, 6} {1, 4, 5, 7, 8}
      [(0, 0, .pos), (1, 0, .neg), (2, 0, .pos), (3, 0, .zero), (3, 1, .pos),
       (4, 0, .neg), (5, 0, .zero), (5, 1, .neg), (6, 0, .pos), (7, 0, .zero), (7, 1, .neg), (8, 0, .neg)]
      ?_ [] trivial (by decide) (robUniLex_of_robUni5 h1)
    simp only [FacFacts, AllP, SgnRel, Lev.vec]
    exact ⟨f0, f1, f2, f3, d3, f4, f5, d5, f6, f7, d7, f8⟩
  · have d3' : ⟪F.N 3, x 2 - x 0⟫ < 0 := by
      rw [show x 2 - x 0 = -(x 0 - x 2) by abel, inner_neg_right]; linarith
    have d5' : 0 < ⟪F.N 5, x 2 - x 0⟫ := by
      rw [show x 2 - x 0 = -(x 0 - x 2) by abel, inner_neg_right]; linarith
    have d7' : 0 < ⟪F.N 7, x 2 - x 0⟫ := by
      rw [show x 2 - x 0 = -(x 0 - x 2) by abel, inner_neg_right]; linarith
    refine lexAny_of_view_R F ![Lev.pair 2 6, Lev.pair 2 0, Lev.free] (fun _ => 0)
      ![0, 1, 6, 3, 5] {0, 2, 5, 6, 7} {1, 3, 4, 8}
      [(0, 0, .pos), (1, 0, .neg), (2, 0, .pos), (3, 0, .zero), (3, 1, .neg),
       (4, 0, .neg), (5, 0, .zero), (5, 1, .pos), (6, 0, .pos), (7, 0, .zero), (7, 1, .pos), (8, 0, .neg)]
      ?_ [] trivial (by decide) (robUniLex_of_robUni5 h2)
    simp only [FacFacts, AllP, SgnRel, Lev.vec]
    exact ⟨f0, f1, f2, f3, d3', f4, f5, d5', f6, f7, d7', f8⟩

/-- **A300 `TieB1` closer via `TriView246Tie` at `b = -(x 5 - x 0)`:**
`012, 016, 046, 126` UP, `235, 236, 346` DOWN, `025, 0345` edge-on. -/
theorem close_TieB1 {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hdom : CoreRestDomain x F s t)
    (hT : Tail x) (hs1 : s < 1) (hd1 : 1 < Yf x 5 0) (htie : Q45TieLocusB1 x)
    (h0 : 0 < ⟪x 0 - x 2, -(x 5 - x 0)⟫) (h1 : 0 < ⟪x 1 - x 2, -(x 5 - x 0)⟫)
    (h3 : ⟪x 3 - x 2, -(x 5 - x 0)⟫ < 0) (h5 : ⟪x 5 - x 2, -(x 5 - x 0)⟫ < 0)
    (hd_ok : ∃ d : ℝ³, ⟪x 2, d⟫ < ⟪x 6, d⟫ ∧ ⟪x 6, d⟫ < ⟪x 4, d⟫ ∧
      (∀ t, ⟪F.N t, d⟫ ≠ 0) ∧ (0 < ⟪F.N 2, d⟫ ∨ ⟪F.N 3, d⟫ < 0)) :
    Gen.LexAny F := by
  have C := tailCtx_of hdom hT
  have C24 := T24.chamber24_of_hole hdom
  have h := C24.cham
  set b := -(x 5 - x 0)
  have hb4 : ⟪x 4 - x 2, b⟫ = 0 := by
    have : ⟪x 4 - x 2, x 5 - x 0⟫ = 0 := by rw [inner_sub_left]; linarith [htie.1, htie.2]
    dsimp only [b]; rw [inner_neg_right, this, neg_zero]
  have hb6 : ⟪x 6 - x 2, b⟫ = 0 := by
    have : ⟪x 6 - x 2, x 5 - x 0⟫ = 0 := by rw [inner_sub_left]; linarith [htie.1, htie.2]
    dsimp only [b]; rw [inner_neg_right, this, neg_zero]
  have hbne : b ≠ 0 := TriView246Tie.ne_of_pos_height h0
  have f0 : 0 < ⟪F.N 0, b⟫ := by
    have ev := TailR0Cells.fac_eval_Yf F 0 5
    rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at ev
    have k : ⟪F.N 0, b⟫ = -(F.f 0 (x 5) - F.f 0 (x 0)) := by simp [b, F.inner_sub]
    rw [k, F.zero 0 0 (by decide), sub_zero]
    have h5 : F.f 0 (x 5) = Yf x 5 2 * F.f 0 (x 6) := by linarith
    rw [h5]
    exact neg_pos.2 (mul_neg_of_pos_of_neg h.pc5 (F.neg 0 6 (by decide)))
  have f1 : 0 < ⟪F.N 1, b⟫ := by
    have ev := TailR0Cells.fac_eval_Yf F 1 5
    rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at ev
    have k : ⟪F.N 1, b⟫ = -(F.f 1 (x 5) - F.f 1 (x 0)) := by simp [b, F.inner_sub]
    rw [k, F.zero 1 0 (by decide), sub_zero]
    have h5 : F.f 1 (x 5) = Yf x 5 1 * F.f 1 (x 2) := by linarith
    rw [h5]
    exact neg_pos.2 (mul_neg_of_pos_of_neg h.pb5 (F.neg 1 2 (by decide)))
  have f2 : ⟪F.N 2, b⟫ = 0 := by
    simp [b, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]
  have f3 : ⟪F.N 3, b⟫ = 0 := by
    simp [b, F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]
  have f4 : 0 < ⟪F.N 4, b⟫ := by
    have h41 : 0 < -F.f 4 (x 1) := by linarith [F.neg 4 1 (by decide)]
    have e44 := TailR0Cells.fac_eval_Yf F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e44
    have h21 : F.f 4 (x 2) - F.f 4 (x 1) = -(omega4 x) * (-F.f 4 (x 1)) := by
      have he4 : Yf x 4 0 + Yf x 4 2 - omega4 x * Yf x 4 1 = 1 := h.e4
      have : Yf x 4 1 * (F.f 4 (x 2) - F.f 4 (x 1)) = Yf x 4 1 * (-(omega4 x) * (-F.f 4 (x 1))) := by
        linear_combination -e44 + F.f 4 (x 1) * he4
      exact mul_left_cancel₀ h.pb4.ne' this
    have e45 := TailR0Cells.fac_eval_Yf F 4 5
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e45
    have h51 : F.f 4 (x 5) - F.f 4 (x 1) = (Yf x 5 0 + Yf x 5 2 - omega4 x * Yf x 5 1) * (-F.f 4 (x 1)) := by
      linear_combination e45 + Yf x 5 1 * h21
    have k : ⟪F.N 4, b⟫ = -(F.f 4 (x 5) - F.f 4 (x 0)) := by simp [b, F.inner_sub]
    rw [k, F.zero 4 0 (by decide), sub_zero]
    have h5 : F.f 4 (x 5) = (Yf x 5 0 + Yf x 5 2 - omega4 x * Yf x 5 1 - 1) * (-F.f 4 (x 1)) := by linarith
    rw [h5]
    exact neg_pos.2 (mul_neg_of_neg_of_pos (by linarith [h.l046_5]) h41)
  have f5 : 0 < ⟪F.N 5, b⟫ := by
    have e55 := TailR0Cells.fac_eval_Yf F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e55
    have k : ⟪F.N 5, b⟫ = -(F.f 5 (x 5) - F.f 5 (x 0)) := by simp [b, F.inner_sub]
    rw [k]
    have h50 : F.f 5 (x 5) - F.f 5 (x 0) = (Yf x 5 0 - 1) * F.f 5 (x 0) := by linarith
    rw [h50]
    exact neg_pos.2 (mul_neg_of_pos_of_neg (sub_pos.2 hd1) (F.neg 5 0 (by decide)))
  have f6 : ⟪F.N 6, b⟫ < 0 := by
    have k : ⟪F.N 6, b⟫ = -(F.f 6 (x 5) - F.f 6 (x 0)) := by simp [b, F.inner_sub]
    rw [k, F.zero 6 5 (by decide), zero_sub, neg_neg]
    exact F.neg 6 0 (by decide)
  have f7 : ⟪F.N 7, b⟫ < 0 := by
    have h71 : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
    have e73 := TailR0Cells.fac_eval_Yf F 7 3
    rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e73
    have h01 : F.f 7 (x 0) - F.f 7 (x 1) = -(omega3 x) * (-F.f 7 (x 1)) := by
      have he3 : Yf x 3 1 + Yf x 3 2 - omega3 x * Yf x 3 0 = 1 := h.e3
      have : Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1)) = Yf x 3 0 * (-(omega3 x) * (-F.f 7 (x 1))) := by
        linear_combination -e73 + F.f 7 (x 1) * he3
      exact mul_left_cancel₀ h.pa3.ne' this
    have e75 := TailR0Cells.fac_eval_Yf F 7 5
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e75
    have h50 : F.f 7 (x 5) - F.f 7 (x 0) =
        (-(omega3 x) * (Yf x 5 0 - 1) + Yf x 5 1 + Yf x 5 2) * (-F.f 7 (x 1)) := by
      linear_combination e75 + (Yf x 5 0 - 1) * h01
    have hef : 0 < -(omega3 x) * (Yf x 5 0 - 1) + Yf x 5 1 + Yf x 5 2 := by
      have hmul : t * (omega3 x * (Yf x 5 0 - 1) - Yf x 5 1 - Yf x 5 2) =
          (omega3 x * Yf x 3 0 - Yf x 3 1 - Yf x 3 2 + 1) - 1 - omega3 x +
            s * (Yf x 4 1 + Yf x 4 2 - omega3 x * Yf x 4 0 - 1) + s * (1 + omega3 x) := by
        have hp : Yf x 3 0 - 1 = s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) := h.qa
        have hq : Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := h.qb
        have hr : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := h.qc
        linear_combination -(omega3 x) * hp + hq + hr
      have he3 : Yf x 3 1 + Yf x 3 2 - omega3 x * Yf x 3 0 = 1 := h.e3
      have hl4 : Yf x 4 1 + Yf x 4 2 - omega3 x * Yf x 4 0 - 1 < 0 := by linarith [h.l236_4]
      have h1o3 : 0 < 1 + omega3 x := by linarith [h.po3]
      have hneg_t : t * (omega3 x * (Yf x 5 0 - 1) - Yf x 5 1 - Yf x 5 2) < 0 := by
        rw [hmul]
        nlinarith [mul_neg_of_pos_of_neg h.ps hl4, mul_pos (sub_pos.2 hs1) h1o3]
      by_contra hc; push Not at hc
      have hc' : 0 ≤ omega3 x * (Yf x 5 0 - 1) - Yf x 5 1 - Yf x 5 2 := by linarith
      nlinarith [mul_nonneg h.pt.le hc']
    have k : ⟪F.N 7, b⟫ = -(F.f 7 (x 5) - F.f 7 (x 0)) := by simp [b, F.inner_sub]
    rw [k, h50]
    exact neg_neg_of_pos (mul_pos hef h71)
  have f8 : ⟪F.N 8, b⟫ < 0 := by
    have hdecomp : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hdom.2.2.2.2.2.2.1
    have ev := congrArg (fun v => ⟪F.N 8, v⟫) hdecomp
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.inner_sub, F.inner_sub, F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at ev
    have k : ⟪F.N 8, b⟫ = -⟪F.N 8, x 5 - x 0⟫ := by
      dsimp only [b]; rw [inner_neg_right]
    have ht8 : t * ⟪F.N 8, b⟫ = (1 - s) * F.f 8 (x 0) := by
      rw [k, F.inner_sub]; linarith
    have hprod : t * ⟪F.N 8, b⟫ < 0 := by
      rw [ht8]; exact mul_neg_of_pos_of_neg (sub_pos.2 hs1) (F.neg 8 0 (by decide))
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg h.pt.le hc]
  obtain ⟨d, hd1, hd2, hd, hd23⟩ := hd_ok
  have hη : ∀ v ∈ offs, SgnRel (sg246 ((![true, true, false, false, false, false, false] : Fin 7 → Bool) v))
      ⟪x v - x 2, b⟫ := by
    intro v hv
    simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [h0, h1, h3, h5]
  by_cases hd2p : 0 < ⟪F.N 2, d⟫
  · rcases lt_trichotomy ⟪F.N 3, d⟫ 0 with hd3 | hd3 | hd3
    · refine lexAny_of_t246_tie F b d
        ![.pos, .pos, .zero, .zero, .pos, .pos, .neg, .neg, .neg]
        ![.zero, .zero, .pos, .neg, .zero, .zero, .zero, .zero, .zero]
        ![true, true, false, false, false, false, false]
        (fun t => by fin_cases t <;> simp [SgnRel] <;>
          first | exact f0 | exact f1 | exact f2 | exact f3 | exact f4 | exact f5 | exact f6 | exact f7 | exact f8)
        (fun t ht => by fin_cases t <;> simp at ht <;> simp [SgnRel] <;> first | exact hd2p | exact hd3)
        hη hb4 hb6 2 6 4 hd1 hd2 (by decide)
    · exact False.elim (hd 3 hd3)
    · refine lexAny_of_t246_tie F b d
        ![.pos, .pos, .zero, .zero, .pos, .pos, .neg, .neg, .neg]
        ![.zero, .zero, .pos, .pos, .zero, .zero, .zero, .zero, .zero]
        ![true, true, false, false, false, false, false]
        (fun t => by fin_cases t <;> simp [SgnRel] <;>
          first | exact f0 | exact f1 | exact f2 | exact f3 | exact f4 | exact f5 | exact f6 | exact f7 | exact f8)
        (fun t ht => by fin_cases t <;> simp at ht <;> simp [SgnRel] <;> first | exact hd2p | exact hd3)
        hη hb4 hb6 2 6 4 hd1 hd2 (by decide)
  · have hd2n : ⟪F.N 2, d⟫ < 0 := lt_of_le_of_ne (not_lt.1 hd2p) (hd 2)
    have hd3n : ⟪F.N 3, d⟫ < 0 := hd23.resolve_left hd2p
    refine lexAny_of_t246_tie F b d
      ![.pos, .pos, .zero, .zero, .pos, .pos, .neg, .neg, .neg]
      ![.zero, .zero, .neg, .neg, .zero, .zero, .zero, .zero, .zero]
      ![true, true, false, false, false, false, false]
      (fun t => by fin_cases t <;> simp [SgnRel] <;>
        first | exact f0 | exact f1 | exact f2 | exact f3 | exact f4 | exact f5 | exact f6 | exact f7 | exact f8)
      (fun t ht => by fin_cases t <;> simp at ht <;> simp [SgnRel] <;> first | exact hd2n | exact hd3n)
      hη hb4 hb6 2 6 4 hd1 hd2 (by decide)

/-- **A300 `TieC2` closer via `TriView246Tie.lexAny_t246_pos` at `b = -(x 3 - x 5)`:**
`025` is strictly UP (`0 < ⟪F.N 2, b⟫`), `126` is UP (`p > d`), `012, 016` UP, `346` DOWN. -/
theorem close_TieC2 {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hdom : CoreRestDomain x F s t)
    (hT : Tail x) (ht1 : 1 < t) (ha1 : 1 < Yf x 4 0) (hd1 : 1 < Yf x 5 0) (htie : Q45TieLocusC2 x)
    (h0 : 0 < ⟪x 0 - x 2, -(x 3 - x 5)⟫) (h1 : 0 < ⟪x 1 - x 2, -(x 3 - x 5)⟫)
    (h3 : ⟪x 3 - x 2, -(x 3 - x 5)⟫ < 0) (h5 : ⟪x 5 - x 2, -(x 3 - x 5)⟫ < 0)
    (f7 : ⟪F.N 7, -(x 3 - x 5)⟫ < 0) :
    Gen.LexAny F := by
  have C := tailCtx_of hdom hT
  have C24 := T24.chamber24_of_hole hdom
  have h := C24.cham
  set b := -(x 3 - x 5)
  have hb4 : ⟪x 4 - x 2, b⟫ = 0 := by
    have : ⟪x 4 - x 2, x 3 - x 5⟫ = 0 := by rw [inner_sub_left]; linarith [htie.1, htie.2]
    dsimp only [b]; rw [inner_neg_right, this, neg_zero]
  have hb6 : ⟪x 6 - x 2, b⟫ = 0 := by
    have : ⟪x 6 - x 2, x 3 - x 5⟫ = 0 := by rw [inner_sub_left]; linarith [htie.1, htie.2]
    dsimp only [b]; rw [inner_neg_right, this, neg_zero]
  have hdecomp : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hdom.2.2.2.2.2.2.1
  have h35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
    rw [this, hdecomp]; module
  have f0 : 0 < ⟪F.N 0, b⟫ := by
    have ev4 := TailR0Cells.fac_eval_Yf F 0 4
    have ev5 := TailR0Cells.fac_eval_Yf F 0 5
    rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at ev4 ev5
    have h40 : ⟪F.N 0, x 4 - x 0⟫ < 0 := by
      have h04 : F.f 0 (x 4) = Yf x 4 2 * F.f 0 (x 6) := by linarith
      rw [F.inner_sub, F.zero 0 0 (by decide), sub_zero, h04]
      exact mul_neg_of_pos_of_neg h.pc4 (F.neg 0 6 (by decide))
    have h50 : ⟪F.N 0, x 5 - x 0⟫ < 0 := by
      have h05 : F.f 0 (x 5) = Yf x 5 2 * F.f 0 (x 6) := by linarith
      rw [F.inner_sub, F.zero 0 0 (by decide), sub_zero, h05]
      exact mul_neg_of_pos_of_neg h.pc5 (F.neg 0 6 (by decide))
    have k : ⟪F.N 0, b⟫ = -(s * ⟪F.N 0, x 4 - x 0⟫ + (t - 1) * ⟪F.N 0, x 5 - x 0⟫) := by
      simp only [b, inner_neg_right, h35, inner_add_right, real_inner_smul_right]
    rw [k]
    exact neg_pos.2 (add_neg (mul_neg_of_pos_of_neg h.ps h40) (mul_neg_of_pos_of_neg (sub_pos.2 ht1) h50))
  have f1 : 0 < ⟪F.N 1, b⟫ := by
    have ev4 := TailR0Cells.fac_eval_Yf F 1 4
    have ev5 := TailR0Cells.fac_eval_Yf F 1 5
    rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at ev4 ev5
    have h40 : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
      have h14 : F.f 1 (x 4) = Yf x 4 1 * F.f 1 (x 2) := by linarith
      rw [F.inner_sub, F.zero 1 0 (by decide), sub_zero, h14]
      exact mul_neg_of_pos_of_neg h.pb4 (F.neg 1 2 (by decide))
    have h50 : ⟪F.N 1, x 5 - x 0⟫ < 0 := by
      have h15 : F.f 1 (x 5) = Yf x 5 1 * F.f 1 (x 2) := by linarith
      rw [F.inner_sub, F.zero 1 0 (by decide), sub_zero, h15]
      exact mul_neg_of_pos_of_neg h.pb5 (F.neg 1 2 (by decide))
    have k : ⟪F.N 1, b⟫ = -(s * ⟪F.N 1, x 4 - x 0⟫ + (t - 1) * ⟪F.N 1, x 5 - x 0⟫) := by
      simp only [b, inner_neg_right, h35, inner_add_right, real_inner_smul_right]
    rw [k]
    exact neg_pos.2 (add_neg (mul_neg_of_pos_of_neg h.ps h40) (mul_neg_of_pos_of_neg (sub_pos.2 ht1) h50))
  have f2 : 0 < ⟪F.N 2, b⟫ := by
    have k : ⟪F.N 2, b⟫ = -(s * ⟪F.N 2, x 4 - x 0⟫ + (t - 1) * ⟪F.N 2, x 5 - x 0⟫) := by
      simp only [b, inner_neg_right, h35, inner_add_right, real_inner_smul_right]
    rw [k, F.inner_sub, F.inner_sub, F.zero 2 0 (by decide), F.zero 2 5 (by decide), sub_zero, sub_zero,
      mul_zero, add_zero]
    exact neg_pos.2 (mul_neg_of_pos_of_neg h.ps (F.neg 2 4 (by decide)))
  have f5 : 0 < ⟪F.N 5, b⟫ := by
    have ev3 := TailR0Cells.fac_eval_Yf F 5 3
    have ev5 := TailR0Cells.fac_eval_Yf F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at ev3 ev5
    have hpd : 0 < Yf x 3 0 - Yf x 5 0 := by
      have hqa := h.qa
      nlinarith [mul_pos h.ps (sub_pos.2 ha1), mul_pos (sub_pos.2 ht1) (sub_pos.2 hd1)]
    have k : ⟪F.N 5, b⟫ = -(F.f 5 (x 3) - F.f 5 (x 5)) := by simp [b, F.inner_sub]
    rw [k]
    have h35' : F.f 5 (x 3) - F.f 5 (x 5) = (Yf x 3 0 - Yf x 5 0) * F.f 5 (x 0) := by linarith
    rw [h35']
    exact neg_pos.2 (mul_neg_of_pos_of_neg hpd (F.neg 5 0 (by decide)))
  have f8 : ⟪F.N 8, b⟫ < 0 := by
    have k : ⟪F.N 8, b⟫ = -(F.f 8 (x 3) - F.f 8 (x 5)) := by simp [b, F.inner_sub]
    rw [k, F.zero 8 3 (by decide), zero_sub, neg_neg]
    exact F.neg 8 5 (by decide)
  exact lexAny_t246_pos F b hb4 hb6 h0 h1 h3 h5 f0 f1 f5 f7 f8 f2

/-- **A300 `TieC1` closer via `Type24ViewGen.lexAny_of_view_R` at `b = -(x 4 - x 0)`:**
`012, 016, 025, 126` UP (`a > 1`), `346` DOWN, `0345, 046` edge-on; tilts `0345` UP and `046` UP
and closes via `RobUni5` on the 5-cycle `2 - 5 - 3 - 4 - 6`. -/
theorem close_TieC1 (F : S0xFac 9 s0x_S24 x) (ha1 : 1 < Yf x 4 0) (_htie : Q45TieLocusC1 x)
    (_h0Y : Yf x 0 = ![1, 0, 0]) (f6 : ⟪F.N 6, -(x 4 - x 0)⟫ < 0) (f7 : ⟪F.N 7, -(x 4 - x 0)⟫ < 0)
    (huni : RobUni5 x (-(x 4 - x 0)) ![2, 5, 3, 4, 6]) :
    Gen.LexAny F := by
  set b := -(x 4 - x 0)
  have hb : b = x 0 - x 4 := by dsimp only [b]; abel
  have f0 : 0 < ⟪F.N 0, b⟫ := by
    rw [hb, F.inner_sub, F.zero 0 0 (by decide), zero_sub]
    exact neg_pos.2 (F.neg 0 4 (by decide))
  have f1 : 0 < ⟪F.N 1, b⟫ := by
    rw [hb, F.inner_sub, F.zero 1 0 (by decide), zero_sub]
    exact neg_pos.2 (F.neg 1 4 (by decide))
  have f2 : 0 < ⟪F.N 2, b⟫ := by
    rw [hb, F.inner_sub, F.zero 2 0 (by decide), zero_sub]
    exact neg_pos.2 (F.neg 2 4 (by decide))
  have f3 : ⟪F.N 3, b⟫ = 0 := by
    rw [hb, F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide), sub_self]
  have f4 : ⟪F.N 4, b⟫ = 0 := by
    rw [hb, F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide), sub_self]
  have f5 : 0 < ⟪F.N 5, b⟫ := by
    have ev4 := TailR0Cells.fac_eval_Yf F 5 4
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at ev4
    have h40 : F.f 5 (x 4) - F.f 5 (x 0) = (Yf x 4 0 - 1) * F.f 5 (x 0) := by linarith
    rw [hb, F.inner_sub, ← neg_sub (F.f 5 (x 4)) (F.f 5 (x 0)), h40]
    exact neg_pos.2 (mul_neg_of_pos_of_neg (sub_pos.2 ha1) (F.neg 5 0 (by decide)))
  have f8 : ⟪F.N 8, b⟫ < 0 := by
    rw [hb, F.inner_sub, F.zero 8 4 (by decide), sub_zero]
    exact F.neg 8 0 (by decide)
  have hn3 : F.N 3 ≠ 0 := by
    intro h0
    have h2 := F.neg 3 2 (by decide)
    have h03 := F.zero 3 0 (by decide)
    have hN := F.inner_sub 3 2 0
    rw [h0, inner_zero_left] at hN; linarith
  have hn4 : F.N 4 ≠ 0 := by
    intro h0
    have h2 := F.neg 4 2 (by decide)
    have h04 := F.zero 4 0 (by decide)
    have hN := F.inner_sub 4 2 0
    rw [h0, inner_zero_left] at hN; linarith
  have h3p : 0 < ‖F.N 3‖ := norm_pos_iff.2 hn3
  have h4p : 0 < ‖F.N 4‖ := norm_pos_iff.2 hn4
  let u34 : ℝ³ := ‖F.N 4‖ • F.N 3 + ‖F.N 3‖ • F.N 4
  have hu34_ne : u34 ≠ 0 := by
    intro hz
    have h2 := congrArg (fun v => ⟪v, x 2 - x 0⟫) hz
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      F.inner_sub 3 2 0, F.inner_sub 4 2 0, F.zero 3 0 (by decide), F.zero 4 0 (by decide),
      sub_zero, sub_zero, inner_zero_left] at h2
    have t1 : ‖F.N 4‖ * F.f 3 (x 2) < 0 := mul_neg_of_pos_of_neg h4p (F.neg 3 2 (by decide))
    have t2 : ‖F.N 3‖ * F.f 4 (x 2) < 0 := mul_neg_of_pos_of_neg h3p (F.neg 4 2 (by decide))
    linarith
  have hne_anti : ⟪F.N 3, F.N 4⟫ ≠ -(‖F.N 3‖ * ‖F.N 4‖) := by
    intro heq'
    have h0 : ⟪u34, u34⟫ = 0 := by
      have hexp : ⟪u34, u34⟫ = ‖F.N 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫ +
          2 * ‖F.N 3‖ * ‖F.N 4‖ * ⟪F.N 3, F.N 4⟫ + ‖F.N 3‖ ^ 2 * ⟪F.N 4, F.N 4⟫ := by
        simp only [u34, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_comm (F.N 4) (F.N 3)]
        ring
      rw [hexp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, heq']
      ring
    exact hu34_ne (inner_self_eq_zero.1 h0)
  have hcs := real_inner_le_norm (-F.N 3) (F.N 4)
  rw [inner_neg_left, norm_neg] at hcs
  have d3 : 0 < ⟪F.N 3, u34⟫ := by
    have hle : 0 ≤ ⟪F.N 3, u34⟫ := by
      dsimp only [u34]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith [mul_le_mul_of_nonneg_left hcs h3p.le]
    refine lt_of_le_of_ne hle (fun heq => hne_anti ?_)
    dsimp only [u34] at heq
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at heq
    have h0' : ‖F.N 3‖ * (‖F.N 4‖ * ‖F.N 3‖ + ⟪F.N 3, F.N 4⟫) = 0 := by linarith
    have h0'' : ‖F.N 4‖ * ‖F.N 3‖ + ⟪F.N 3, F.N 4⟫ = 0 := (mul_eq_zero.1 h0').resolve_left h3p.ne'
    linarith
  have d4 : 0 < ⟪F.N 4, u34⟫ := by
    have hcomm : ⟪F.N 4, F.N 3⟫ = ⟪F.N 3, F.N 4⟫ := real_inner_comm _ _
    have hle : 0 ≤ ⟪F.N 4, u34⟫ := by
      dsimp only [u34]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hcomm]
      nlinarith [mul_le_mul_of_nonneg_left hcs h4p.le]
    refine lt_of_le_of_ne hle (fun heq => hne_anti ?_)
    dsimp only [u34] at heq
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hcomm] at heq
    have h0' : ‖F.N 4‖ * (⟪F.N 3, F.N 4⟫ + ‖F.N 3‖ * ‖F.N 4‖) = 0 := by linarith
    have h0'' : ⟪F.N 3, F.N 4⟫ + ‖F.N 3‖ * ‖F.N 4‖ = 0 := (mul_eq_zero.1 h0').resolve_left h4p.ne'
    linarith
  have hR' : RobUniLex (fun i : ZMod 5 =>
      lexZ F ![Lev.free, Lev.free, Lev.free] ![b, u34, 0] ((![2, 5, 3, 4, 6] : ZMod 5 → Fin 7) i)) := by
    intro B i1 i2 i3 hi1 hi2 hi3 hk
    rcases huni B i1 i2 i3 hi1 hi2 hi3 hk with h | h | h | h
    · simp [LexLt3] at h; exact Or.inl (Or.inl (by simpa [lexZ, Lev.vec, LexPos3] using h))
    · simp [LexLt3] at h; exact Or.inr (Or.inl (Or.inl (by simpa [lexZ, Lev.vec, LexPos3] using h)))
    · simp [LexLt3] at h; exact Or.inr (Or.inr (Or.inl (Or.inl (by simpa [lexZ, Lev.vec, LexPos3] using h))))
    · simp [LexLt3] at h; exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [lexZ, Lev.vec, LexPos3] using h))))
  refine lexAny_of_view_R F ![Lev.free, Lev.free, Lev.free] ![b, u34, 0]
    (k := 5) ![2, 5, 3, 4, 6] {0, 1, 2, 3, 4, 5} {6, 7, 8}
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (3, 0, .zero), (3, 1, .pos),
     (4, 0, .zero), (4, 1, .pos), (5, 0, .pos), (6, 0, .neg), (7, 0, .neg), (8, 0, .neg)]
    ?_ [] trivial (by decide) hR'
  simp only [FacFacts, AllP, SgnRel, Lev.vec]
  exact ⟨f0, f1, f2, f3, d3, f4, d4, f5, f6, f7, f8⟩

/-! ### Part 3: Narrowing `TailQ45K1bA1` and `TailQ45K1cA1` -/

/-- Remaining Q45 special-position loci and residuals after closing `S3` (`u_26`), `TieB1`
(`T246`), `TieC2` (`T246`), and `TieC1` (`T256`). -/
def Q45LocusRes2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  let kJ := det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6)
  let Ω := det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)
  (Q45S3Locus F ∧ ¬ RobUni5 x (x 2 - x 6) ![0, 1, 2, 3, 4] ∧ ¬ RobUni5 x (x 2 - x 6) ![0, 1, 6, 3, 5]) ∨
  (kJ * Ω < 0 ∧ s < 1 ∧ ¬ HlexB1 x ∧ Q45TieLocusB1 x ∧
    ¬ (0 < ⟪x 0 - x 2, -(x 5 - x 0)⟫ ∧ 0 < ⟪x 1 - x 2, -(x 5 - x 0)⟫ ∧
       ⟪x 3 - x 2, -(x 5 - x 0)⟫ < 0 ∧ ⟪x 5 - x 2, -(x 5 - x 0)⟫ < 0 ∧
       ∃ d : ℝ³, ⟪x 2, d⟫ < ⟪x 6, d⟫ ∧ ⟪x 6, d⟫ < ⟪x 4, d⟫ ∧
         (∀ t, ⟪F.N t, d⟫ ≠ 0) ∧ (0 < ⟪F.N 2, d⟫ ∨ ⟪F.N 3, d⟫ < 0))) ∨
  (kJ * Ω < 0 ∧ s < 1 ∧ ¬ HlexB1 x ∧ Q45S4LocusB1 F) ∨
  (kJ * Ω < 0 ∧ s < 1 ∧ ¬ HlexB1 x ∧ S2Pair26 x (x 5 - x 0) (x 4 - x 0)) ∨
  (0 < kJ * Ω ∧ t < 1 ∧ ¬ HlexC1 x ∧ Q45TieLocusC1 x ∧
    ¬ (⟪F.N 6, -(x 4 - x 0)⟫ < 0 ∧ ⟪F.N 7, -(x 4 - x 0)⟫ < 0 ∧
       RobUni5 x (-(x 4 - x 0)) ![2, 5, 3, 4, 6])) ∨
  (0 < kJ * Ω ∧ t < 1 ∧ ¬ HlexC1 x ∧ Q45S4LocusC1 F) ∨
  (0 < kJ * Ω ∧ t < 1 ∧ ¬ HlexC1 x ∧ S2Pair26 x (x 4 - x 0) (x 5 - x 0)) ∨
  (0 < kJ * Ω ∧ t = 1 ∧ Q45TieLocusCt1 x) ∨
  (0 < kJ * Ω ∧ t = 1 ∧ Q45S4LocusCt1 F) ∨
  (0 < kJ * Ω ∧ t = 1 ∧ S2Pair26 x (x 4 - x 0) (x 5 - x 0)) ∨
  (0 < kJ * Ω ∧ 1 < t ∧ ¬ HlexC2 x ∧ Q45TieLocusC2 x ∧
    ¬ (0 < ⟪x 0 - x 2, -(x 3 - x 5)⟫ ∧ 0 < ⟪x 1 - x 2, -(x 3 - x 5)⟫ ∧
       ⟪x 3 - x 2, -(x 3 - x 5)⟫ < 0 ∧ ⟪x 5 - x 2, -(x 3 - x 5)⟫ < 0 ∧
       ⟪F.N 7, -(x 3 - x 5)⟫ < 0)) ∨
  (0 < kJ * Ω ∧ 1 < t ∧ ¬ HlexC2 x ∧ Q45S4LocusC2 F) ∨
  (0 < kJ * Ω ∧ 1 < t ∧ ¬ HlexC2 x ∧ S2Pair26 x (x 3 - x 5) (x 4 - x 0)) ∨
  Q45S4LocusJ0 F ∨
  S2Pair26 x (x 5 - x 0) (x 4 - x 0) ∨
  (0 < kJ * Ω ∧ 1 < t ∧ S2Pair26 x (x 3 - x 5) (x 5 - x 0))

/-- Narrowed `(3a)` target: `TailQ45K1bA1` with `Q45LocusRes2 F s t`. -/
def TailQ45K1bA2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → Q45HalfPred F → ¬ CellK2 x →
      0 ≤ LamD (Yf x) → 0 ≤ Lam2 x → Yf x 4 0 ≤ Yf x 3 0 →
      s < 1 → 1 < Yf x 4 0 → 1 < Yf x 5 0 → 1 < Yf x 3 0 →
      Q45LocusRes2 F s t → IsRupert (univ.image x)

/-- Narrowed `(3b)` target: `TailQ45K1cA1` with `Q45LocusRes2 F s t`. -/
def TailQ45K1cA2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → Q45HalfPred F → ¬ CellK2 x →
      0 ≤ LamD (Yf x) → 0 ≤ Lam2 x → Yf x 3 0 < Yf x 4 0 → Yf x 3 2 < Yf x 4 2 →
      0 ≤ D0f (Yf x 3) (Yf x 4) (Yf x 5) s t →
      s < 1 → 1 < Yf x 4 0 → 1 < Yf x 5 0 → 1 < Yf x 3 0 →
      Q45LocusRes2 F s t → IsRupert (univ.image x)

private theorem q45LocusRes2_of_lt1 {s t : ℝ} (F : S0xFac 9 s0x_S24 x)
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hs1 : s < 1)
    (ha1 : 1 < Yf x 4 0) (hd1 : 1 < Yf x 5 0)
    (hsp : Q45SpecialLt1 F s t) (hnot : ¬ IsRupert (univ.image x)) :
    Q45LocusRes2 F s t := by
  have hLexRup : Gen.LexAny F → False := fun hL => hnot (T24.EM.isRupert_of_lexAny F hL)
  rcases hsp with hS3 | hTB1 | hS4B1 | hS2B1 | hTC1 | hS4C1 | hS2C1 | hTCt1 | hS4Ct1 | hS2Ct1 |
      hTC2 | hS4C2 | hS2C2 | hS4J0 | hS2J0e5 | hS2J0e35
  · by_cases huni : RobUni5 x (x 2 - x 6) ![0, 1, 2, 3, 4] ∨ RobUni5 x (x 2 - x 6) ![0, 1, 6, 3, 5]
    · exact False.elim (hLexRup (close_S3_u26 F hS3 huni))
    · push Not at huni; exact Or.inl ⟨hS3, huni.1, huni.2⟩
  · rcases hTB1 with ⟨hk, hs, hlex, htie⟩
    by_cases hc : 0 < ⟪x 0 - x 2, -(x 5 - x 0)⟫ ∧ 0 < ⟪x 1 - x 2, -(x 5 - x 0)⟫ ∧
        ⟪x 3 - x 2, -(x 5 - x 0)⟫ < 0 ∧ ⟪x 5 - x 2, -(x 5 - x 0)⟫ < 0 ∧
        ∃ d : ℝ³, ⟪x 2, d⟫ < ⟪x 6, d⟫ ∧ ⟪x 6, d⟫ < ⟪x 4, d⟫ ∧
          (∀ t, ⟪F.N t, d⟫ ≠ 0) ∧ (0 < ⟪F.N 2, d⟫ ∨ ⟪F.N 3, d⟫ < 0)
    · exact False.elim (hLexRup (close_TieB1 F hdom hT hs1 hd1 htie hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2))
    · exact Or.inr (Or.inl ⟨hk, hs, hlex, htie, hc⟩)
  · exact Or.inr (Or.inr (Or.inl hS4B1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hS2B1)))
  · rcases hTC1 with ⟨hk, ht, hlex, htie⟩
    by_cases hc : ⟪F.N 6, -(x 4 - x 0)⟫ < 0 ∧ ⟪F.N 7, -(x 4 - x 0)⟫ < 0 ∧
        RobUni5 x (-(x 4 - x 0)) ![2, 5, 3, 4, 6]
    · have C := tailCtx_of hdom hT
      exact False.elim (hLexRup (close_TieC1 F ha1 htie C.facts.hY0 hc.1 hc.2.1 hc.2.2))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, ht, hlex, htie, hc⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS4C1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS2C1))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hTCt1)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS4Ct1))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS2Ct1)))))))))
  · rcases hTC2 with ⟨hk, ht, hlex, htie⟩
    by_cases hc : 0 < ⟪x 0 - x 2, -(x 3 - x 5)⟫ ∧ 0 < ⟪x 1 - x 2, -(x 3 - x 5)⟫ ∧
        ⟪x 3 - x 2, -(x 3 - x 5)⟫ < 0 ∧ ⟪x 5 - x 2, -(x 3 - x 5)⟫ < 0 ∧
        ⟪F.N 7, -(x 3 - x 5)⟫ < 0
    · exact False.elim (hLexRup (close_TieC2 F hdom hT ht ha1 hd1 htie hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, ht, hlex, htie, hc⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS4C2)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS2C2))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS4J0)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS2J0e5))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hS2J0e35))))))))))))))

/-- Narrowing `TailQ45K1bA1` to `TailQ45K1bA2`. -/
theorem K1bA1_of_2 (h2 : TailQ45K1bA2) : TailQ45K1bA1 := by
  intro x F s t hdom hT hCl hq hK hLD hL2 hap hs1 ha1 hd1 hp1
  by_contra hnot
  have hsp := q45SpecialLt1_of_core F hdom hT hs1 hq hnot
  exact hnot (h2 x F s t hdom hT hCl hq hK hLD hL2 hap hs1 ha1 hd1 hp1
    (q45LocusRes2_of_lt1 F hdom hT hs1 ha1 hd1 hsp hnot))

/-- Narrowing `TailQ45K1cA1` to `TailQ45K1cA2`. -/
theorem K1cA1_of_2 (h2 : TailQ45K1cA2) : TailQ45K1cA1 := by
  intro x F s t hdom hT hCl hq hK hLD hL2 hpa hrc hD0 hs1 ha1 hd1 hp1
  by_contra hnot
  have hsp := q45SpecialLt1_of_core F hdom hT hs1 hq hnot
  exact hnot (h2 x F s t hdom hT hCl hq hK hLD hL2 hpa hrc hD0 hs1 ha1 hd1 hp1
    (q45LocusRes2_of_lt1 F hdom hT hs1 ha1 hd1 hsp hnot))

end Minimality.TailQ45Loci2
