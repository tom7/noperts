module

public import Minimality.Type24CorePieces11

/-!
# Type 24 Core Pieces 22 (Task HH)

Double ties at the `cell0164` end (`C164Dist2` failure):
For a pair `(p, q) ∈ {(0, 1), (1, 6), (6, 4)}` on the 4-rim `![0, 1, 6, 4]` of `cell0164`,
a double tie means `x p - x q` is orthogonal to both `v = x 4 - x 3` and `w = x 0 - x 3`
(the wall plane of `cell0164.t3_03_43`).

Main results:
- **Linear independence of `{x 0 - x 3, x 4 - x 3, x 6 - x 3}` (`det3_046_sub_3_ne_zero`):**
  from `F : S0xFac 9 s0x_S24 x` (`F.f 0, F.f 1, F.f 4`), `{x 0 - x 3, x 4 - x 3, x 6 - x 3}`
  has nonzero determinant, so any nonzero vector orthogonal to `x 4 - x 3` and `x 0 - x 3`
  is non-orthogonal to `x 6 - x 3` (`inner_63_ne_zero_of_doubleTie`).
- **`t8_43_63` tie-breaking closer for all three pairs
  (`not_wallE_c0164t8_of_doubleTie_01`, `not_wallE_c0164t8_of_doubleTie_16`,
   `not_wallE_c0164t8_of_doubleTie_64`):**
  under `CbarIn x`, the four `c0164` shape signs (`c3 < c4`, `b4 < b3`, `a3 < a4`,
  `0 < ⟪-F.N 2, x 4 - x 3⟫`), the other three adjacent `≠` conditions, `¬ Crown_06` at `x 4 - x 3`,
  and the double tie for `(p, q)`, `wall_cell0164_t8_43_63` breaks the tie along `x 6 - x 3`
  via `GermAtE0` and `not_wallE_c0164t8_of_interior_not_crown06`, yielding
  `¬ WallE_cell0164_t8_43_63 x F`. (For `(6, 4)`, `⟪x 6 - x 4, x 4 - x 3⟫ = 0` alone
  already gives `⟪x 6 - x 4, x 6 - x 3⟫ = ‖x 6 - x 4‖² > 0`.)
- **`t3_03_43` apex closer (`not_wallE_c0164t3_of_apex_E1`):**
  when an apex system `(a, m, σ)` holds at `x 4 - x 3`, `WallE_cell0164_t3_03_43 x F`
  also fails directly via `GermAtE1`. (Note: without an apex system, `WallE_cell0164_t3_03_43`
  cannot be ruled out on `[x 0 - x 3, x 4 - x 3]` alone under a double tie, because `rForm`
  vanishes identically on `[x 0 - x 3, x 4 - x 3]` and `hForm + dForm` can fail there.)
- **Joint rational satisfiability (`doubleTie_01_witness`, `doubleTie_16_witness`,
  `doubleTie_64_witness`):** explicit rational configurations satisfying `CbarIn x`,
  `S0xFac 9 s0x_S24 x`, all four `c0164` shape signs, the other three `≠` conditions,
  `¬ Crown_06`, and the double tie for each of `(0, 1)`, `(1, 6)`, and `(6, 4)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## Cross-product helpers & non-coplanarity of `{x 0, x 3, x 4, x 6}` -/

private lemma cross_eq_zero_smul (a u v : ℝ³) (h : cross u v = 0) :
    ⟪a, u⟫ • v = ⟪a, v⟫ • u := by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp [cross] at h0 h1 h2
  ext i
  fin_cases i <;>
    simp [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three]
  · linear_combination a.ofLp 2 * h1 - a.ofLp 1 * h2
  · linear_combination a.ofLp 0 * h2 - a.ofLp 2 * h0
  · linear_combination a.ofLp 1 * h0 - a.ofLp 0 * h1

private lemma cross_cross_eq (a u v : ℝ³) :
    cross a (cross u v) = ⟪a, v⟫ • u - ⟪a, u⟫ • v := by
  ext i
  fin_cases i <;>
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three] <;>
    ring

private lemma inner_cross_left_eq_det3 (u v w : ℝ³) :
    ⟪w, cross u v⟫ = Split.det3 w u v := by
  simp [Split.det3, cross, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- On any `S0xFac 9 s0x_S24 x`, the three vectors `x 0 - x 3`, `x 4 - x 3`, `x 6 - x 3`
have nonzero determinant (from facets `0`, `1`, `4`). -/
theorem det3_046_sub_3_ne_zero (F : S0xFac 9 s0x_S24 x) :
    Split.det3 (x 0 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 := by
  set u := x 4 - x 0
  set v := x 6 - x 0
  set e := x 3 - x 0
  have hdet_eq : Split.det3 (x 0 - x 3) (x 4 - x 3) (x 6 - x 3) = -⟪e, cross u v⟫ := by
    rw [inner_cross_left_eq_det3]
    simp only [Split.det3, u, v, e, PiLp.sub_apply]
    ring
  rw [hdet_eq, neg_ne_zero]
  have h1v : ⟪F.N 1, v⟫ = 0 := by
    rw [← F.hN 1 (x 6) (x 0), F.zero 1 6 (by decide), F.zero 1 0 (by decide), sub_self]
  have h1u : ⟪F.N 1, u⟫ < 0 := by
    rw [← F.hN 1 (x 4) (x 0), F.zero 1 0 (by decide), sub_zero]
    exact F.neg 1 4 (by decide)
  have h0v : ⟪F.N 0, v⟫ < 0 := by
    rw [← F.hN 0 (x 6) (x 0), F.zero 0 0 (by decide), sub_zero]
    exact F.neg 0 6 (by decide)
  have hcross_ne : cross u v ≠ 0 := by
    intro h0
    have hsm := cross_eq_zero_smul (F.N 1) u v h0
    rw [h1v, zero_smul] at hsm
    have hv0 : v = 0 := (smul_eq_zero.mp hsm).resolve_left h1u.ne
    rw [hv0, inner_zero_right] at h0v
    exact lt_irrefl 0 h0v
  have h4u : ⟪F.N 4, u⟫ = 0 := by
    rw [← F.hN 4 (x 4) (x 0), F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
  have h4v : ⟪F.N 4, v⟫ = 0 := by
    rw [← F.hN 4 (x 6) (x 0), F.zero 4 6 (by decide), F.zero 4 0 (by decide), sub_self]
  have h4e : ⟪F.N 4, e⟫ < 0 := by
    rw [← F.hN 4 (x 3) (x 0), F.zero 4 0 (by decide), sub_zero]
    exact F.neg 4 3 (by decide)
  have hcc : cross (F.N 4) (cross u v) = 0 := by
    rw [cross_cross_eq, h4v, h4u]; simp
  have hsm := cross_eq_zero_smul e (F.N 4) (cross u v) hcc
  intro he0
  rw [he0, zero_smul] at hsm
  rcases smul_eq_zero.mp hsm with h4e0 | hc0
  · rw [real_inner_comm] at h4e0; exact h4e.ne h4e0
  · exact hcross_ne hc0

private lemma cramer_det3_expand (e0 e2 e6 w : ℝ³) :
    Split.det3 e0 e2 e6 • w =
      Split.det3 w e2 e6 • e0 + Split.det3 e0 w e6 • e2 +
        Split.det3 e0 e2 w • e6 := by
  ext i
  fin_cases i <;>
    simp [Split.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    ring

/-- Any nonzero vector `u` orthogonal to both `x 4 - x 3` and `x 0 - x 3` cannot be
orthogonal to `x 6 - x 3`. -/
theorem inner_63_ne_zero_of_doubleTie (F : S0xFac 9 s0x_S24 x) {u : ℝ³} (hu : u ≠ 0)
    (h43 : ⟪u, x 4 - x 3⟫ = 0) (h03 : ⟪u, x 0 - x 3⟫ = 0) :
    ⟪u, x 6 - x 3⟫ ≠ 0 := by
  intro h63
  have hdet := det3_046_sub_3_ne_zero F
  have hcr := congrArg (fun z => ⟪u, z⟫)
    (cramer_det3_expand (x 0 - x 3) (x 4 - x 3) (x 6 - x 3) u)
  simp only [real_inner_smul_right, inner_add_right, h03, h43, h63, mul_zero, add_zero] at hcr
  rcases mul_eq_zero.mp hcr with h0 | huu
  · exact hdet h0
  · exact hu (inner_self_eq_zero.mp huu)

/-! ## Generic `t8_43_63` tie-breaking closer -/

private lemma inner_seg_eq (a b w0 w1 : ℝ³) (l : ℝ) :
    ⟪a - b, (1 - l) • w0 + l • w1⟫ =
      (1 - l) * ⟪a - b, w0⟫ + l * ⟪a - b, w1⟫ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

private lemma not_wallE_c0164t8_of_singleTie_at_E0 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫ ∨
           (⟪x 0, x 4 - x 3⟫ = ⟪x 1, x 4 - x 3⟫ ∧ ⟪x 0, x 6 - x 3⟫ ≠ ⟪x 1, x 6 - x 3⟫))
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫ ∨
           (⟪x 1, x 4 - x 3⟫ = ⟪x 6, x 4 - x 3⟫ ∧ ⟪x 1, x 6 - x 3⟫ ≠ ⟪x 6, x 6 - x 3⟫))
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫ ∨
           (⟪x 6, x 4 - x 3⟫ = ⟪x 4, x 4 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ ≠ ⟪x 4, x 6 - x 3⟫))
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫)) :
    ¬ WallE_cell0164_t8_43_63 x F := by
  set E0 := x 4 - x 3
  set E1 := x 6 - x 3
  have hiff := c0164t8_E0_facet_iff F
  -- Pick oriented normal for each of the 4 adjacent depth pairs
  have mk_pair : ∀ (a b : ℝ³),
      (⟪a, E0⟫ ≠ ⟪b, E0⟫ ∨ (⟪a, E0⟫ = ⟪b, E0⟫ ∧ ⟪a, E1⟫ ≠ ⟪b, E1⟫)) →
      ∃ n : ℝ³, (0 < ⟪n, E0⟫ ∨ (⟪n, E0⟫ = 0 ∧ 0 < ⟪n, E1⟫)) ∧ (n = a - b ∨ n = b - a) := by
    intro a b hab
    rcases hab with hne | ⟨heq, hne1⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨b - a, Or.inl (by rw [inner_sub_left]; linarith), Or.inr rfl⟩
      · exact ⟨a - b, Or.inl (by rw [inner_sub_left]; linarith), Or.inl rfl⟩
    · rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · exact ⟨b - a, Or.inr ⟨by rw [inner_sub_left, heq, sub_self], by rw [inner_sub_left]; linarith⟩,
          Or.inr rfl⟩
      · exact ⟨a - b, Or.inr ⟨by rw [inner_sub_left, heq, sub_self], by rw [inner_sub_left]; linarith⟩,
          Or.inl rfl⟩
  obtain ⟨n01, hn01, h01_eq⟩ := mk_pair (x 0) (x 1) h01
  obtain ⟨n16, hn16, h16_eq⟩ := mk_pair (x 1) (x 6) h16
  obtain ⟨n64, hn64, h64_eq⟩ := mk_pair (x 6) (x 4) h64
  obtain ⟨n40, hn40, h40_eq⟩ := mk_pair (x 4) (x 0) (Or.inl h40)
  -- Pick one positive difference breaking Crown_06 at E0
  have hc06_disj : ⟪x 0, E0⟫ < ⟪x 1, E0⟫ ∨ ⟪x 0, E0⟫ < ⟪x 4, E0⟫ ∨
                   ⟪x 6, E0⟫ < ⟪x 1, E0⟫ ∨ ⟪x 6, E0⟫ < ⟪x 4, E0⟫ := by
    by_contra h
    push Not at h
    apply hnc06
    exact le_min (max_le h.1 h.2.1) (max_le h.2.2.1 h.2.2.2)
  obtain ⟨nc06, hnc06_pos, hc06_eq⟩ : ∃ n : ℝ³, 0 < ⟪n, E0⟫ ∧
      (n = x 1 - x 0 ∨ n = x 4 - x 0 ∨ n = x 1 - x 6 ∨ n = x 4 - x 6) := by
    rcases hc06_disj with h | h | h | h
    · exact ⟨x 1 - x 0, by rw [inner_sub_left]; linarith, Or.inl rfl⟩
    · exact ⟨x 4 - x 0, by rw [inner_sub_left]; linarith, Or.inr (Or.inl rfl)⟩
    · exact ⟨x 1 - x 6, by rw [inner_sub_left]; linarith, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨x 4 - x 6, by rw [inner_sub_left]; linarith, Or.inr (Or.inr (Or.inr rfl))⟩
  -- Assemble 9 forms on [E0, E1] satisfying GermAtE0
  let g : Fin 9 → ℝ³ := ![-F.N 0, F.N 1, -F.N 2, -F.N 5, n01, n16, n64, n40, nc06]
  have hgerm : GermAtE0 g E0 E1 := by
    intro i; fin_cases i
    · exact Or.inl (hiff.1.mpr hc34)
    · exact Or.inl (hiff.2.1.mpr hb43)
    · exact Or.inl hf2
    · exact Or.inl (hiff.2.2.mpr ha34)
    · exact hn01
    · exact hn16
    · exact hn64
    · exact hn40
    · exact Or.inl hnc06_pos
  obtain ⟨l, hl0, hl1, hall⟩ := (segLet_iff g E0 E1).1 (segLet_of_germ_E0 g E0 E1 hgerm)
  set w0 := (1 - l) • E0 + l • E1
  have hfac : ∀ i, 0 < ⟪(wall_cell0164_t8_43_63 F).fac i, w0⟫ := by
    intro i; dsimp only [wall_cell0164_t8_43_63, cellWallOf]; fin_cases i
    · exact hall 0
    · exact hall 1
    · exact hall 2
    · exact hall 3
  have hne_of : ∀ {a b n : ℝ³}, 0 < ⟪n, w0⟫ → (n = a - b ∨ n = b - a) → ⟪a, w0⟫ ≠ ⟪b, w0⟫ := by
    intro a b n hn h_eq heq
    rcases h_eq with rfl | rfl <;> rw [inner_sub_left, heq, sub_self] at hn <;> exact lt_irrefl 0 hn
  have h01' := hne_of (hall 4) h01_eq
  have h16' := hne_of (hall 5) h16_eq
  have h64' := hne_of (hall 6) h64_eq
  have h40' := hne_of (hall 7) h40_eq
  have hnc06' : ¬ (max ⟪x 1, w0⟫ ⟪x 4, w0⟫ ≤ min ⟪x 0, w0⟫ ⟪x 6, w0⟫) := by
    have hpos : 0 < ⟪nc06, w0⟫ := hall 8
    intro hle
    rcases hc06_eq with rfl | rfl | rfl | rfl
    · have := le_trans (le_max_left _ _) (hle.trans (min_le_left _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_right _ _) (hle.trans (min_le_left _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_left _ _) (hle.trans (min_le_right _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_right _ _) (hle.trans (min_le_right _ _))
      rw [inner_sub_left] at hpos; linarith
  exact not_wallE_c0164t8_of_interior_not_crown06 F hC hl0 hl1 hfac h01' h16' h64' h40' hnc06'

/-! ## The three double-tie theorems for `cell0164.t8_43_63` -/

/-- **HH1 (pair `(0, 1)`):** under `CbarIn x`, the four `c0164` shape signs, the other three
adjacent `≠` conditions, `¬ Crown_06` at `x 4 - x 3`, and the double tie
`⟪x 0, x 4 - x 3⟫ = ⟪x 1, x 4 - x 3⟫ ∧ ⟪x 0, x 0 - x 3⟫ = ⟪x 1, x 0 - x 3⟫`,
`WallE_cell0164_t8_43_63 x F` fails by breaking the tie along `x 6 - x 3`. -/
theorem not_wallE_c0164t8_of_doubleTie_01 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫)
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (htie43 : ⟪x 0, x 4 - x 3⟫ = ⟪x 1, x 4 - x 3⟫)
    (htie03 : ⟪x 0, x 0 - x 3⟫ = ⟪x 1, x 0 - x 3⟫) :
    ¬ WallE_cell0164_t8_43_63 x F := by
  have hx01 : x 0 - x 1 ≠ 0 := by
    intro h0
    have h0' : x 0 = x 1 := sub_eq_zero.mp h0
    have hf := F.neg 2 1 (by decide)
    rw [← h0', F.zero 2 0 (by decide)] at hf
    exact lt_irrefl 0 hf
  have h63 := inner_63_ne_zero_of_doubleTie F hx01
    (by rw [inner_sub_left, htie43, sub_self])
    (by rw [inner_sub_left, htie03, sub_self])
  have h01' : ⟪x 0, x 6 - x 3⟫ ≠ ⟪x 1, x 6 - x 3⟫ := by
    intro h; apply h63; rw [inner_sub_left, h, sub_self]
  exact not_wallE_c0164t8_of_singleTie_at_E0 F hC hc34 hb43 ha34 hf2
    (Or.inr ⟨htie43, h01'⟩) (Or.inl h16) (Or.inl h64) h40 hnc06

/-- **HH2 (pair `(1, 6)`):** under `CbarIn x`, the four `c0164` shape signs, the other three
adjacent `≠` conditions, `¬ Crown_06` at `x 4 - x 3`, and the double tie
`⟪x 1, x 4 - x 3⟫ = ⟪x 6, x 4 - x 3⟫ ∧ ⟪x 1, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫`,
`WallE_cell0164_t8_43_63 x F` fails by breaking the tie along `x 6 - x 3`. -/
theorem not_wallE_c0164t8_of_doubleTie_16 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫)
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (htie43 : ⟪x 1, x 4 - x 3⟫ = ⟪x 6, x 4 - x 3⟫)
    (htie03 : ⟪x 1, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) :
    ¬ WallE_cell0164_t8_43_63 x F := by
  have hx16 : x 1 - x 6 ≠ 0 := by
    intro h0
    have h1' : x 1 = x 6 := sub_eq_zero.mp h0
    have hf := F.neg 0 6 (by decide)
    rw [← h1', F.zero 0 1 (by decide)] at hf
    exact lt_irrefl 0 hf
  have h63 := inner_63_ne_zero_of_doubleTie F hx16
    (by rw [inner_sub_left, htie43, sub_self])
    (by rw [inner_sub_left, htie03, sub_self])
  have h16' : ⟪x 1, x 6 - x 3⟫ ≠ ⟪x 6, x 6 - x 3⟫ := by
    intro h; apply h63; rw [inner_sub_left, h, sub_self]
  exact not_wallE_c0164t8_of_singleTie_at_E0 F hC hc34 hb43 ha34 hf2
    (Or.inl h01) (Or.inr ⟨htie43, h16'⟩) (Or.inl h64) h40 hnc06

/-- **HH3 (pair `(6, 4)`):** under `CbarIn x`, the four `c0164` shape signs, the other three
adjacent `≠` conditions, `¬ Crown_06` at `x 4 - x 3`, and the tie
`⟪x 6, x 4 - x 3⟫ = ⟪x 4, x 4 - x 3⟫` (with or without `htie03`),
`WallE_cell0164_t8_43_63 x F` fails because `⟪x 6 - x 4, x 6 - x 3⟫ = ‖x 6 - x 4‖² > 0`. -/
theorem not_wallE_c0164t8_of_doubleTie_64 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫)
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (htie43 : ⟪x 6, x 4 - x 3⟫ = ⟪x 4, x 4 - x 3⟫) :
    ¬ WallE_cell0164_t8_43_63 x F := by
  have hx64 : x 6 - x 4 ≠ 0 := by
    intro h0
    have h6' : x 6 = x 4 := sub_eq_zero.mp h0
    have hf := F.neg 1 4 (by decide)
    rw [← h6', F.zero 1 6 (by decide)] at hf
    exact lt_irrefl 0 hf
  have h64' : ⟪x 6, x 6 - x 3⟫ ≠ ⟪x 4, x 6 - x 3⟫ := by
    have hnorm : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx64)
    have h43' : ⟪x 6 - x 4, x 4 - x 3⟫ = 0 := by rw [inner_sub_left, htie43, sub_self]
    have hsplit : x 6 - x 3 = (x 6 - x 4) + (x 4 - x 3) := by abel
    intro heq
    have h63' : ⟪x 6 - x 4, x 6 - x 3⟫ = 0 := by rw [inner_sub_left, heq, sub_self]
    rw [hsplit, inner_add_right, h43', add_zero] at h63'
    linarith
  exact not_wallE_c0164t8_of_singleTie_at_E0 F hC hc34 hb43 ha34 hf2
    (Or.inl h01) (Or.inl h16) (Or.inr ⟨htie43, h64'⟩) h40 hnc06

/-! ## Direct `t3_03_43` apex closer at `E1 = x 4 - x 3` -/

/-- **HH4 (`cell0164.t3_03_43` apex closer at `E1 = x 4 - x 3`):** whenever an apex system
`(a, m, σ)` has positive `hForm` and `dForm` at `x 4 - x 3`, `WallE_cell0164_t3_03_43 x F`
fails via `GermAtE1`. -/
theorem not_wallE_c0164t3_of_apex_E1 (F : S0xFac 9 s0x_S24 x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (a m : ZMod 4) (σ : ℝ) (hma : m ≠ a) (hma1 : m ≠ a + 1) (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cell0164.r i)) (cellRimScalar cell0164 0 2 1 2 x) a m j,
      x 4 - x 3⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cell0164.r i)) a m σ j, x 4 - x 3⟫) :
    ¬ WallE_cell0164_t3_03_43 x F := by
  set W := wall_cell0164_t3_03_43 F
  have hiff := c0164t8_E0_facet_iff F
  have hfac : GermAtE1 W.fac W.E0 W.E1 := by
    intro i; fin_cases i
    · exact Or.inl (hiff.1.mpr hc34)
    · exact Or.inl (hiff.2.1.mpr hb43)
    · exact Or.inl hf2
    · exact Or.inl (hiff.2.2.mpr ha34)
  exact not_wallE_of_germ_E1 F cell0164 W _ hfac
    (Or.inr ⟨a, m, σ, hma, hma1, hσ, fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩)

/-! ## Joint rational satisfiability witnesses for `(0, 1)`, `(1, 6)`, `(6, 4)` -/

private noncomputable def ex22_01_x : Fin 7 → ℝ³ := ![
  !₂[0, 0, 1],
  !₂[0, 0, 0],
  !₂[-2/21, -2/3, 1/7],
  !₂[-1, 0, 1],
  !₂[-1, 1, 1],
  !₂[-2/3, -2/3, 1],
  !₂[-20/21, 4/3, 3/7]
]

private noncomputable def ex22_01_N : Fin 9 → ℝ³ := ![
  !₂[14, -2, 0],
  !₂[28, 20, 0],
  !₂[12, -12, 8],
  !₂[0, 0, 1],
  !₂[12, 12, 8],
  !₂[-10, -2, -16],
  !₂[-12, -6, -8],
  !₂[-32, -10, -26],
  !₂[-12, 0, -1]
]

private noncomputable def ex22_01_F : S0xFac 9 s0x_S24 ex22_01_x where
  f t p := ⟪ex22_01_N t, p⟫ + (![0, 0, -8, -1, -8, 0, -4, -6, -11] : Fin 9 → ℝ) t
  N := ex22_01_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex22_01_N, ex22_01_x, PiLp.inner_apply, Fin.sum_univ_three, PiLp.norm_sq_eq_of_L2]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex22_01_N, ex22_01_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

private lemma ex22_cbar_shape (y : Fin 7 → ℝ³)
    (ha3 : oblX0 y 3 = 3/8) (hb3 : oblX2 y 3 = 7/4) (hc3 : oblX6 y 3 = 7/8)
    (ha4 : oblX0 y 4 = 1/2) (hb4 : oblX2 y 4 = 1/2) (hc4 : oblX6 y 4 = 1)
    (ha5 : oblX0 y 5 = 1/2) (hb5 : oblX2 y 5 = 2) (hc5 : oblX6 y 5 = 1/2) :
    CbarIn y ∧ oblX6 y 3 < oblX6 y 4 ∧ oblX2 y 4 < oblX2 y 3 ∧ oblX0 y 3 < oblX0 y 4 := by
  have hw3 : omega3 y = 13/3 := by rw [omega3, ha3, hb3, hc3]; norm_num
  have hw4 : omega4 y = 1 := by rw [omega4, ha4, hb4, hc4]; norm_num
  have hw5 : omega5 y = 3 := by rw [omega5, ha5, hb5, hc5]; norm_num
  have hD : 0 ≤ Delta24 y := by rw [Delta24, hw3, hw4, hw5]; norm_num
  refine ⟨⟨?_, ?_, ?_, hD⟩, ?_, ?_, ?_⟩
  · rw [hw3]; norm_num
  · rw [hw4]; norm_num
  · rw [hw5]; norm_num
  · rw [hc3, hc4]; norm_num
  · rw [hb4, hb3]; norm_num
  · rw [ha3, ha4]; norm_num

/-- **Joint rational witness for `(0, 1)` double tie (`not_wallE_c0164t8_of_doubleTie_01`).** -/
theorem doubleTie_01_witness :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ oblX6 x 3 < oblX6 x 4 ∧ oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 3 < oblX0 x 4 ∧
      0 < ⟪-F.N 2, x 4 - x 3⟫ ∧
      ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫ ∧
      ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫ ∧
      ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫ ∧
      ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
         min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫) ∧
      ⟪x 0, x 4 - x 3⟫ = ⟪x 1, x 4 - x 3⟫ ∧
      ⟪x 0, x 0 - x 3⟫ = ⟪x 1, x 0 - x 3⟫ := by
  refine ⟨ex22_01_x, ex22_01_F, ?_⟩
  have hdet : det24 ex22_01_x = -16/21 := by
    simp [det24, vol3, ex22_01_x]; norm_num
  have hcs := ex22_cbar_shape ex22_01_x
    (by rw [oblX0, vol3, hdet]; simp [ex22_01_x]; norm_num)
    (by rw [oblX2, vol3, hdet]; simp [ex22_01_x]; norm_num)
    (by rw [oblX6, vol3, hdet]; simp [ex22_01_x]; norm_num)
    (by rw [oblX0, vol3, hdet]; simp [ex22_01_x]; norm_num)
    (by rw [oblX2, vol3, hdet]; simp [ex22_01_x]; norm_num)
    (by rw [oblX6, vol3, hdet]; simp [ex22_01_x]; norm_num)
    (by rw [oblX0, vol3, hdet]; simp [ex22_01_x]; norm_num)
    (by rw [oblX2, vol3, hdet]; simp [ex22_01_x]; norm_num)
    (by rw [oblX6, vol3, hdet]; simp [ex22_01_x]; norm_num)
  refine ⟨hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ex22_01_F, ex22_01_N, ex22_01_x, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [ex22_01_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [ex22_01_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [ex22_01_x, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [ex22_01_x, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [ex22_01_x, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [ex22_01_x, PiLp.inner_apply, Fin.sum_univ_three]

private noncomputable def ex22_16_x : Fin 7 → ℝ³ := ![
  !₂[20/9, -28/9, -7/3],
  !₂[0, 0, 0],
  !₂[2/9, -10/9, -1/3],
  !₂[11/9, -28/9, -7/3],
  !₂[11/9, -19/9, -7/3],
  !₂[14/9, -34/9, -7/3],
  !₂[0, 0, -1]
]

private noncomputable def ex22_16_N : Fin 9 → ℝ³ := ![
  !₂[14, -2, 16],
  !₂[28, 20, 0],
  !₂[12, -12, 24],
  !₂[0, 0, -3],
  !₂[12, 12, -8],
  !₂[-10, -2, 0],
  !₂[-12, -6, 0],
  !₂[-32, -10, -6],
  !₂[-12, 0, -11]
]

private noncomputable def ex22_16_F : S0xFac 9 s0x_S24 ex22_16_x where
  f t p := ⟪ex22_16_N t, p⟫ + (![0, 0, -8, -7, -8, 0, -4, -6, -11] : Fin 9 → ℝ) t
  N := ex22_16_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex22_16_N, ex22_16_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex22_16_N, ex22_16_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

/-- **Joint rational witness for `(1, 6)` double tie (`not_wallE_c0164t8_of_doubleTie_16`).** -/
theorem doubleTie_16_witness :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ oblX6 x 3 < oblX6 x 4 ∧ oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 3 < oblX0 x 4 ∧
      0 < ⟪-F.N 2, x 4 - x 3⟫ ∧
      ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫ ∧
      ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫ ∧
      ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫ ∧
      ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
         min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫) ∧
      ⟪x 1, x 4 - x 3⟫ = ⟪x 6, x 4 - x 3⟫ ∧
      ⟪x 1, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫ := by
  refine ⟨ex22_16_x, ex22_16_F, ?_⟩
  have hdet : det24 ex22_16_x = 16/9 := by
    simp [det24, vol3, ex22_16_x]; norm_num
  have hcs := ex22_cbar_shape ex22_16_x
    (by rw [oblX0, vol3, hdet]; simp [ex22_16_x]; norm_num)
    (by rw [oblX2, vol3, hdet]; simp [ex22_16_x]; norm_num)
    (by rw [oblX6, vol3, hdet]; simp [ex22_16_x]; norm_num)
    (by rw [oblX0, vol3, hdet]; simp [ex22_16_x]; norm_num)
    (by rw [oblX2, vol3, hdet]; simp [ex22_16_x]; norm_num)
    (by rw [oblX6, vol3, hdet]; simp [ex22_16_x]; norm_num)
    (by rw [oblX0, vol3, hdet]; simp [ex22_16_x]; norm_num)
    (by rw [oblX2, vol3, hdet]; simp [ex22_16_x]; norm_num)
    (by rw [oblX6, vol3, hdet]; simp [ex22_16_x]; norm_num)
  refine ⟨hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ex22_16_F, ex22_16_N, ex22_16_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [ex22_16_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [ex22_16_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [ex22_16_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [ex22_16_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [ex22_16_x, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [ex22_16_x, PiLp.inner_apply, Fin.sum_univ_three]

private noncomputable def ex22_64_x : Fin 7 → ℝ³ := ![
  !₂[1/12, 7/12, -7/4],
  !₂[0, 0, 0],
  !₂[-1/12, -7/12, -1/4],
  !₂[-11/12, 7/12, -7/4],
  !₂[-11/12, 19/12, -7/4],
  !₂[-7/12, -1/12, -7/4],
  !₂[-11/12, 19/12, -3/4]
]

private noncomputable def ex22_64_N : Fin 9 → ℝ³ := ![
  !₂[14, -2, 0],
  !₂[28, 20, 8],
  !₂[12, -12, -8],
  !₂[0, 0, -4],
  !₂[12, 12, 0],
  !₂[-10, -2, 8],
  !₂[-12, -6, 2],
  !₂[-32, -10, 10],
  !₂[-12, 0, 0]
]

private noncomputable def ex22_64_F : S0xFac 9 s0x_S24 ex22_64_x where
  f t p := ⟪ex22_64_N t, p⟫ + (![0, 0, -8, -7, -8, 0, -4, -6, -11] : Fin 9 → ℝ) t
  N := ex22_64_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex22_64_N, ex22_64_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex22_64_N, ex22_64_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

/-- **Joint rational witness for `(6, 4)` double tie (`not_wallE_c0164t8_of_doubleTie_64`).** -/
theorem doubleTie_64_witness :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ oblX6 x 3 < oblX6 x 4 ∧ oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 3 < oblX0 x 4 ∧
      0 < ⟪-F.N 2, x 4 - x 3⟫ ∧
      ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫ ∧
      ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫ ∧
      ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫ ∧
      ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
         min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫) ∧
      ⟪x 6, x 4 - x 3⟫ = ⟪x 4, x 4 - x 3⟫ ∧
      ⟪x 6, x 0 - x 3⟫ = ⟪x 4, x 0 - x 3⟫ := by
  refine ⟨ex22_64_x, ex22_64_F, ?_⟩
  have hdet : det24 ex22_64_x = 4/3 := by
    simp [det24, vol3, ex22_64_x]; norm_num
  have hcs := ex22_cbar_shape ex22_64_x
    (by rw [oblX0, vol3, hdet]; simp [ex22_64_x]; norm_num)
    (by rw [oblX2, vol3, hdet]; simp [ex22_64_x]; norm_num)
    (by rw [oblX6, vol3, hdet]; simp [ex22_64_x]; norm_num)
    (by rw [oblX0, vol3, hdet]; simp [ex22_64_x]; norm_num)
    (by rw [oblX2, vol3, hdet]; simp [ex22_64_x]; norm_num)
    (by rw [oblX6, vol3, hdet]; simp [ex22_64_x]; norm_num)
    (by rw [oblX0, vol3, hdet]; simp [ex22_64_x]; norm_num)
    (by rw [oblX2, vol3, hdet]; simp [ex22_64_x]; norm_num)
    (by rw [oblX6, vol3, hdet]; simp [ex22_64_x]; norm_num)
  refine ⟨hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ex22_64_F, ex22_64_N, ex22_64_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [ex22_64_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [ex22_64_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [ex22_64_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [ex22_64_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [ex22_64_x, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [ex22_64_x, PiLp.inner_apply, Fin.sum_univ_three]

end Minimality.T24.Cell
