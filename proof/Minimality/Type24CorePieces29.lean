module

public import Minimality.Type24CorePieces22
public import Minimality.Type24CorePieces26

/-!
# Type 24 Core Pieces 29 (Task HO)

Closure of the `cell0164` cross tie (`ho_CrossTie`), where one rim pair `(p, q) ∈ {(0, 1), (1, 6), (6, 4)}`
satisfies `ho_TieVW x p q` (orthogonal to `v = x 4 - x 3` and `w = x 0 - x 3`, hence parallel to `F.N 3`)
and another rim pair `(p', q') ∈ {(0, 1), (1, 6), (4, 0)}` satisfies `ho_TieVU x p' q'`
(orthogonal to `v = x 4 - x 3` and `u6 = x 6 - x 3`, hence parallel to `F.N 8`).

Main results:
**All 9 pair combinations are provably empty** under `F : S0xFac 9 s0x_S24 x`, `H24K.SAT.OB1 x`,
`oblX2 x 4 < oblX2 x 3` (`b4 < b3`), and `¬ (max ⟪x 1, v⟫ ⟪x 4, v⟫ ≤ min ⟪x 0, v⟫ ⟪x 6, v⟫)` (`¬ Crown_06` at `v`):
1. `(0, 1) & (0, 1)` (`ho_no_01_01`): `x 0 - x 1 ≠ 0` orthogonal to `0-3, 4-3, 6-3`, contradicting `det3_046_sub_3_ne_zero`.
2. `(1, 6) & (1, 6)` (`ho_no_16_16`): `x 1 - x 6 ≠ 0` orthogonal to `0-3, 4-3, 6-3`.
3. `(0, 1) & (1, 6)` (`ho_no_01_16`): `F.N 1` is orthogonal to `F.N 3` and `F.N 8`, hence parallel to `v`;
   `0 < ⟪F.N 1, v⟫` (`b4 < b3`) forces `⟪x 4, v⟫ < ⟪x 0, v⟫ = ⟪x 1, v⟫ = ⟪x 6, v⟫`, giving `Crown_06(v)`.
4. `(1, 6) & (0, 1)` (`ho_no_16_01`): same `F.N 1 ‖ v` contradiction.
5. `(6, 4) & (4, 0)` (`ho_no_64_40`): `F.N 4` is orthogonal to `F.N 3` and `F.N 8`, hence parallel to `v`;
   `0 < ⟪F.N 4, v⟫` forces `⟪x 1, v⟫ < ⟪x 0, v⟫ = ⟪x 4, v⟫ = ⟪x 6, v⟫`, giving `Crown_06(v)`.
6. `(0, 1) & (4, 0)` (`ho_no_01_40`): `⟪F.N 3, F.N 8⟫ = 0` and `F.N 1 ⊥ F.N 3` gives `F.N 1 = c_v v + c_8 F.N 8`
   with `c_8 < 0` (`F.f 1 (x 4) < 0`) and `c_v < 0` (`z6(v) < z0(v)` from `¬ Crown_06(v)`), contradicting `0 < ⟪F.N 1, v⟫`.
7. `(1, 6) & (4, 0)` (`ho_no_16_40`): `OB1` (`⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0`) forces `x 1 - x 6 = λ • F.N 3` with `λ > 0`;
   `F.N 4 = d_v v + d_3 F.N 3` with `d_v > 0` and `z4(v) < z6(v)` gives `d_3 > 0`, whence `0 < F.f 4 (x 1)`, contradicting `F.neg 4 1`.
8. `(6, 4) & (0, 1)` (`ho_no_64_01`): `F.N 1 = b_v v + b_3 F.N 3` with `b_v > 0` (`b4 < b3`) and `⟪F.N 3, x 0 - x 4⟫ = 0`
   together with `z0(v) < z4(v)` (`¬ Crown_06(v)`) gives `⟪F.N 1, x 0 - x 4⟫ < 0`, contradicting `-F.f 1 (x 4) > 0`.
9. `(6, 4) & (1, 6)` (`ho_no_64_16`): `F.N 1 = b_v v + b_3 F.N 3` with `b_v > 0` gives `z4(v) < z0(v)`,
   which with `z1(v) = z6(v) = z4(v)` gives `Crown_06(v)`.

Combined theorem: `ho_cross_close` (`¬ ho_CrossTie x`). Neither `CbarIn x` nor `c3 < c4`, `a3 < a4`, `P2b`,
or `0 < ⟪-F.N 2, v⟫` is needed. Non-vacuity of the hypotheses is witnessed by `ho_witness`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## Definitions -/

/-- Orthogonal to the plane of facet `3` (`{0, 3, 4, 5}`): tied at both `v = x 4 - x 3` and `w = x 0 - x 3`. -/
def ho_TieVW (x : Fin 7 → ℝ³) (p q : Fin 7) : Prop :=
  ⟪x p, x 4 - x 3⟫ = ⟪x q, x 4 - x 3⟫ ∧ ⟪x p, x 0 - x 3⟫ = ⟪x q, x 0 - x 3⟫

/-- Orthogonal to the plane of facet `8` (`{3, 4, 6}`): tied at both `v = x 4 - x 3` and `u6 = x 6 - x 3`. -/
def ho_TieVU (x : Fin 7 → ℝ³) (p q : Fin 7) : Prop :=
  ⟪x p, x 4 - x 3⟫ = ⟪x q, x 4 - x 3⟫ ∧ ⟪x p, x 6 - x 3⟫ = ⟪x q, x 6 - x 3⟫

/-- The `cell0164` cross tie: one pair ties in `VW` and another ties in `VU`. -/
def ho_CrossTie (x : Fin 7 → ℝ³) : Prop :=
  (ho_TieVW x 0 1 ∨ ho_TieVW x 1 6 ∨ ho_TieVW x 6 4) ∧
  (ho_TieVU x 0 1 ∨ ho_TieVU x 1 6 ∨ ho_TieVU x 4 0)

/-! ## Linear-algebra helpers on `{v, F.N 3, F.N 8}` -/

private lemma ho_cross_eq_zero_smul (a u v : ℝ³) (h : cross u v = 0) :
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

private lemma ho_cross_cross_eq (a u v : ℝ³) :
    cross a (cross u v) = ⟪a, v⟫ • u - ⟪a, u⟫ • v := by
  ext i
  fin_cases i <;>
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three] <;>
    ring

private lemma ho_inner_self_pos {u : ℝ³} (hu : u ≠ 0) : 0 < ⟪u, u⟫ :=
  lt_of_le_of_ne real_inner_self_nonneg (inner_self_ne_zero.mpr hu).symm

private lemma ho_ortho_046_eq_zero (F : S0xFac 9 s0x_S24 x) {u : ℝ³}
    (h43 : ⟪u, x 4 - x 3⟫ = 0) (h03 : ⟪u, x 0 - x 3⟫ = 0) (h63 : ⟪u, x 6 - x 3⟫ = 0) :
    u = 0 := by
  by_contra hu
  exact inner_63_ne_zero_of_doubleTie F hu h43 h03 h63

private lemma ho_vertex_sub_ne_zero (F : S0xFac 9 s0x_S24 x) {p q : Fin 7} {t : Fin 9}
    (hp : p ∈ s0x_S24 t) (hq : q ∉ s0x_S24 t) : x p - x q ≠ 0 := by
  intro h0
  have hpq : x p = x q := sub_eq_zero.mp h0
  have hneg := F.neg t q hq
  rw [← hpq, F.zero t p hp] at hneg
  exact lt_irrefl 0 hneg

private lemma ho_N3_ortho_43 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 4 - x 3⟫ = 0 := by
  rw [← F.hN 3 (x 4) (x 3), F.zero 3 4 (by decide), F.zero 3 3 (by decide), sub_self]

private lemma ho_N3_ortho_03 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 0 - x 3⟫ = 0 := by
  rw [← F.hN 3 (x 0) (x 3), F.zero 3 0 (by decide), F.zero 3 3 (by decide), sub_self]

private lemma ho_N3_63_neg (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 6 - x 3⟫ < 0 := by
  rw [← F.hN 3 (x 6) (x 3), F.zero 3 3 (by decide), sub_zero]
  exact F.neg 3 6 (by decide)

private lemma ho_N8_ortho_43 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, x 4 - x 3⟫ = 0 := by
  rw [← F.hN 8 (x 4) (x 3), F.zero 8 4 (by decide), F.zero 8 3 (by decide), sub_self]

private lemma ho_N8_ortho_63 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, x 6 - x 3⟫ = 0 := by
  rw [← F.hN 8 (x 6) (x 3), F.zero 8 6 (by decide), F.zero 8 3 (by decide), sub_self]

private lemma ho_N8_03_neg (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, x 0 - x 3⟫ < 0 := by
  rw [← F.hN 8 (x 0) (x 3), F.zero 8 3 (by decide), sub_zero]
  exact F.neg 8 0 (by decide)

private lemma ho_tieVW_smul (F : S0xFac 9 s0x_S24 x) {p q : Fin 7} (h : ho_TieVW x p q) :
    ∃ c : ℝ, x p - x q = c • F.N 3 := by
  have h43 : ⟪x p - x q, x 4 - x 3⟫ = 0 := by rw [inner_sub_left, h.1, sub_self]
  have h03 : ⟪x p - x q, x 0 - x 3⟫ = 0 := by rw [inner_sub_left, h.2, sub_self]
  have hN3_ne : ⟪F.N 3, x 6 - x 3⟫ ≠ 0 := (ho_N3_63_neg F).ne
  set c := ⟪x p - x q, x 6 - x 3⟫ / ⟪F.N 3, x 6 - x 3⟫
  refine ⟨c, sub_eq_zero.mp (ho_ortho_046_eq_zero F ?_ ?_ ?_)⟩
  · rw [inner_sub_left, real_inner_smul_left, h43, ho_N3_ortho_43 F, mul_zero, sub_self]
  · rw [inner_sub_left, real_inner_smul_left, h03, ho_N3_ortho_03 F, mul_zero, sub_self]
  · rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hN3_ne, sub_self]

private lemma ho_tieVU_smul (F : S0xFac 9 s0x_S24 x) {p q : Fin 7} (h : ho_TieVU x p q) :
    ∃ c : ℝ, x p - x q = c • F.N 8 := by
  have h43 : ⟪x p - x q, x 4 - x 3⟫ = 0 := by rw [inner_sub_left, h.1, sub_self]
  have h63 : ⟪x p - x q, x 6 - x 3⟫ = 0 := by rw [inner_sub_left, h.2, sub_self]
  have hN8_ne : ⟪F.N 8, x 0 - x 3⟫ ≠ 0 := (ho_N8_03_neg F).ne
  set c := ⟪x p - x q, x 0 - x 3⟫ / ⟪F.N 8, x 0 - x 3⟫
  refine ⟨c, sub_eq_zero.mp (ho_ortho_046_eq_zero F ?_ ?_ ?_)⟩
  · rw [inner_sub_left, real_inner_smul_left, h43, ho_N8_ortho_43 F, mul_zero, sub_self]
  · rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hN8_ne, sub_self]
  · rw [inner_sub_left, real_inner_smul_left, h63, ho_N8_ortho_63 F, mul_zero, sub_self]

private lemma ho_cross_N3_N8_ne_zero (F : S0xFac 9 s0x_S24 x) :
    cross (F.N 3) (F.N 8) ≠ 0 := by
  intro h0
  have hsm := ho_cross_eq_zero_smul (x 6 - x 3) (F.N 3) (F.N 8) h0
  have h1 : ⟪x 6 - x 3, F.N 3⟫ = ⟪F.N 3, x 6 - x 3⟫ := real_inner_comm _ _
  have h2 : ⟪x 6 - x 3, F.N 8⟫ = ⟪F.N 8, x 6 - x 3⟫ := real_inner_comm _ _
  rw [h1, h2, ho_N8_ortho_63 F, zero_smul] at hsm
  have hN8_0 : F.N 8 = 0 := (smul_eq_zero.mp hsm).resolve_left (ho_N3_63_neg F).ne
  have h03 := ho_N8_03_neg F
  rw [hN8_0, inner_zero_left] at h03
  exact lt_irrefl 0 h03

/-- Any vector orthogonal to `x 4 - x 3`, `F.N 3`, and `F.N 8` is `0`. -/
private lemma ho_ortho_v_N3_N8_eq_zero (F : S0xFac 9 s0x_S24 x) {r : ℝ³}
    (hv : ⟪r, x 4 - x 3⟫ = 0) (h3 : ⟪r, F.N 3⟫ = 0) (h8 : ⟪r, F.N 8⟫ = 0) : r = 0 := by
  set c := cross (F.N 3) (F.N 8)
  have hc_ne : c ≠ 0 := ho_cross_N3_N8_ne_zero F
  have hc_r : cross r c = 0 := by
    rw [ho_cross_cross_eq, h8, h3]; simp
  have hc_v : cross (x 4 - x 3) c = 0 := by
    have hv8 : ⟪x 4 - x 3, F.N 8⟫ = 0 := by rw [real_inner_comm]; exact ho_N8_ortho_43 F
    have hv3 : ⟪x 4 - x 3, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact ho_N3_ortho_43 F
    rw [ho_cross_cross_eq, hv8, hv3]; simp
  have hv_ne : x 4 - x 3 ≠ 0 := ho_vertex_sub_ne_zero F (t := 4) (p := 4) (q := 3)
    (by decide) (by decide)
  have hrc : ⟪r, c⟫ = 0 := by
    have hsm := ho_cross_eq_zero_smul r (x 4 - x 3) c hc_v
    rw [hv, zero_smul, eq_comm] at hsm
    exact (smul_eq_zero.mp hsm).resolve_right hv_ne
  have hcc := ho_cross_cross_eq c r c
  have hcr : ⟪c, r⟫ = 0 := by rw [real_inner_comm]; exact hrc
  have hcz : cross c (0 : ℝ³) = 0 := by ext i; fin_cases i <;> simp [cross]
  rw [hc_r, hcz, hcr, zero_smul, sub_zero] at hcc
  exact (smul_eq_zero.mp hcc.symm).resolve_left (inner_self_ne_zero.mpr hc_ne)

/-- If `⟪F.N 3, F.N 8⟫ = 0` and `⟪N, F.N 3⟫ = 0`, then `N` lies in `span(v, F.N 8)`. -/
private lemma ho_decomp_v_N8 (F : S0xFac 9 s0x_S24 x) (h38 : ⟪F.N 3, F.N 8⟫ = 0)
    {N : ℝ³} (hN3 : ⟪N, F.N 3⟫ = 0) :
    N = (⟪N, x 4 - x 3⟫ / ⟪x 4 - x 3, x 4 - x 3⟫) • (x 4 - x 3) +
        (⟪N, F.N 8⟫ / ⟪F.N 8, F.N 8⟫) • F.N 8 := by
  have hv_ne : x 4 - x 3 ≠ 0 := ho_vertex_sub_ne_zero F (t := 4) (p := 4) (q := 3)
    (by decide) (by decide)
  have hN8_ne : F.N 8 ≠ 0 := by
    intro h0; have h := ho_N8_03_neg F; rw [h0, inner_zero_left] at h; exact lt_irrefl 0 h
  have hv2 : ⟪x 4 - x 3, x 4 - x 3⟫ ≠ 0 := inner_self_ne_zero.mpr hv_ne
  have h82 : ⟪F.N 8, F.N 8⟫ ≠ 0 := inner_self_ne_zero.mpr hN8_ne
  have hv8 : ⟪F.N 8, x 4 - x 3⟫ = 0 := ho_N8_ortho_43 F
  have hv3 : ⟪x 4 - x 3, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact ho_N3_ortho_43 F
  have h83 : ⟪F.N 8, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact h38
  have hv8' : ⟪x 4 - x 3, F.N 8⟫ = 0 := by rw [real_inner_comm]; exact hv8
  refine sub_eq_zero.mp (ho_ortho_v_N3_N8_eq_zero F ?_ ?_ ?_)
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      div_mul_cancel₀ _ hv2, hv8, mul_zero, add_zero, sub_self]
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hN3, hv3, h83, mul_zero, mul_zero, add_zero, sub_self]
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hv8', mul_zero, zero_add, div_mul_cancel₀ _ h82, sub_self]

/-- If `⟪F.N 3, F.N 8⟫ = 0` and `⟪N, F.N 8⟫ = 0`, then `N` lies in `span(v, F.N 3)`. -/
private lemma ho_decomp_v_N3 (F : S0xFac 9 s0x_S24 x) (h38 : ⟪F.N 3, F.N 8⟫ = 0)
    {N : ℝ³} (hN8 : ⟪N, F.N 8⟫ = 0) :
    N = (⟪N, x 4 - x 3⟫ / ⟪x 4 - x 3, x 4 - x 3⟫) • (x 4 - x 3) +
        (⟪N, F.N 3⟫ / ⟪F.N 3, F.N 3⟫) • F.N 3 := by
  have hv_ne : x 4 - x 3 ≠ 0 := ho_vertex_sub_ne_zero F (t := 4) (p := 4) (q := 3)
    (by decide) (by decide)
  have hN3_ne : F.N 3 ≠ 0 := by
    intro h0; have h := ho_N3_63_neg F; rw [h0, inner_zero_left] at h; exact lt_irrefl 0 h
  have hv2 : ⟪x 4 - x 3, x 4 - x 3⟫ ≠ 0 := inner_self_ne_zero.mpr hv_ne
  have h32 : ⟪F.N 3, F.N 3⟫ ≠ 0 := inner_self_ne_zero.mpr hN3_ne
  have hv3 : ⟪F.N 3, x 4 - x 3⟫ = 0 := ho_N3_ortho_43 F
  have hv8 : ⟪x 4 - x 3, F.N 8⟫ = 0 := by rw [real_inner_comm]; exact ho_N8_ortho_43 F
  have hv3' : ⟪x 4 - x 3, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact hv3
  refine sub_eq_zero.mp (ho_ortho_v_N3_N8_eq_zero F ?_ ?_ ?_)
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      div_mul_cancel₀ _ hv2, hv3, mul_zero, add_zero, sub_self]
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hv3', mul_zero, zero_add, div_mul_cancel₀ _ h32, sub_self]
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hN8, hv8, h38, mul_zero, mul_zero, add_zero, sub_self]

/-! ## The 9 pair-impossibility theorems -/

/-- **HO1: `(0, 1) & (0, 1)` is impossible** (`x 0 - x 1 ≠ 0` orthogonal to `0-3, 4-3, 6-3`). -/
theorem ho_no_01_01 (F : S0xFac 9 s0x_S24 x)
    (hvw : ho_TieVW x 0 1) (hvu : ho_TieVU x 0 1) : False := by
  have hne := ho_vertex_sub_ne_zero F (t := 2) (p := 0) (q := 1) (by decide) (by decide)
  have h43 : ⟪x 0 - x 1, x 4 - x 3⟫ = 0 := by rw [inner_sub_left, hvw.1, sub_self]
  have h03 : ⟪x 0 - x 1, x 0 - x 3⟫ = 0 := by rw [inner_sub_left, hvw.2, sub_self]
  have h63 : ⟪x 0 - x 1, x 6 - x 3⟫ = 0 := by rw [inner_sub_left, hvu.2, sub_self]
  exact hne (ho_ortho_046_eq_zero F h43 h03 h63)

/-- **HO2: `(1, 6) & (1, 6)` is impossible** (`x 1 - x 6 ≠ 0` orthogonal to `0-3, 4-3, 6-3`). -/
theorem ho_no_16_16 (F : S0xFac 9 s0x_S24 x)
    (hvw : ho_TieVW x 1 6) (hvu : ho_TieVU x 1 6) : False := by
  have hne := ho_vertex_sub_ne_zero F (t := 0) (p := 1) (q := 6) (by decide) (by decide)
  have h43 : ⟪x 1 - x 6, x 4 - x 3⟫ = 0 := by rw [inner_sub_left, hvw.1, sub_self]
  have h03 : ⟪x 1 - x 6, x 0 - x 3⟫ = 0 := by rw [inner_sub_left, hvw.2, sub_self]
  have h63 : ⟪x 1 - x 6, x 6 - x 3⟫ = 0 := by rw [inner_sub_left, hvu.2, sub_self]
  exact hne (ho_ortho_046_eq_zero F h43 h03 h63)

/-- Shared helper for `(0, 1) & (1, 6)` and `(1, 6) & (0, 1)`: `F.N 1` orthogonal to `F.N 3` and
`F.N 8`, together with `0 < ⟪F.N 1, v⟫` and `z0(v) = z1(v) = z6(v)`, contradicts `¬ Crown_06(v)`. -/
private lemma ho_N1_parallel_v_contradiction (F : S0xFac 9 s0x_S24 x)
    (h13 : ⟪F.N 1, F.N 3⟫ = 0) (h18 : ⟪F.N 1, F.N 8⟫ = 0)
    (hb43 : oblX2 x 4 < oblX2 x 3)
    (hz01 : ⟪x 0, x 4 - x 3⟫ = ⟪x 1, x 4 - x 3⟫)
    (hz16 : ⟪x 1, x 4 - x 3⟫ = ⟪x 6, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫)) : False := by
  have hf1 : 0 < ⟪F.N 1, x 4 - x 3⟫ := (c0164t8_E0_facet_iff F).2.1.mpr hb43
  have hv_ne : x 4 - x 3 ≠ 0 := ho_vertex_sub_ne_zero F (t := 4) (p := 4) (q := 3)
    (by decide) (by decide)
  have hv2 : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := ho_inner_self_pos hv_ne
  set c := ⟪F.N 1, x 4 - x 3⟫ / ⟪x 4 - x 3, x 4 - x 3⟫
  have hc_pos : 0 < c := div_pos hf1 hv2
  have hN1_eq : F.N 1 = c • (x 4 - x 3) := by
    have hv3 : ⟪x 4 - x 3, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact ho_N3_ortho_43 F
    have hv8 : ⟪x 4 - x 3, F.N 8⟫ = 0 := by rw [real_inner_comm]; exact ho_N8_ortho_43 F
    refine sub_eq_zero.mp (ho_ortho_v_N3_N8_eq_zero F ?_ ?_ ?_)
    · rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hv2.ne', sub_self]
    · rw [inner_sub_left, real_inner_smul_left, h13, hv3, mul_zero, sub_self]
    · rw [inner_sub_left, real_inner_smul_left, h18, hv8, mul_zero, sub_self]
  have h40_neg : ⟪x 4 - x 0, x 4 - x 3⟫ < 0 := by
    have hf14 : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
      rw [← F.hN 1 (x 4) (x 0), F.zero 1 0 (by decide), sub_zero]
      exact F.neg 1 4 (by decide)
    rw [hN1_eq, real_inner_smul_left] at hf14
    have hneg := (mul_neg_iff.mp hf14).resolve_right (fun h => absurd hc_pos (not_lt.mpr h.1.le)) |>.2
    rw [real_inner_comm] at hneg
    exact hneg
  rw [inner_sub_left] at h40_neg
  apply hnc06
  exact le_min (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))

/-- **HO3: `(0, 1) & (1, 6)` is impossible.** -/
theorem ho_no_01_16 (F : S0xFac 9 s0x_S24 x) (hb43 : oblX2 x 4 < oblX2 x 3)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (hvw : ho_TieVW x 0 1) (hvu : ho_TieVU x 1 6) : False := by
  obtain ⟨c3, hc3⟩ := ho_tieVW_smul F hvw
  obtain ⟨c8, hc8⟩ := ho_tieVU_smul F hvu
  have hc3_ne : c3 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc3
    exact ho_vertex_sub_ne_zero F (t := 2) (p := 0) (q := 1) (by decide) (by decide) hc3
  have hc8_ne : c8 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc8
    exact ho_vertex_sub_ne_zero F (t := 0) (p := 1) (q := 6) (by decide) (by decide) hc8
  have h13 : ⟪F.N 1, F.N 3⟫ = 0 := by
    have h : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
      rw [← F.hN 1 (x 0) (x 1), F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self]
    rw [hc3, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hc3_ne
  have h18 : ⟪F.N 1, F.N 8⟫ = 0 := by
    have h : ⟪F.N 1, x 1 - x 6⟫ = 0 := by
      rw [← F.hN 1 (x 1) (x 6), F.zero 1 1 (by decide), F.zero 1 6 (by decide), sub_self]
    rw [hc8, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hc8_ne
  exact ho_N1_parallel_v_contradiction F h13 h18 hb43 hvw.1 hvu.1 hnc06

/-- **HO4: `(1, 6) & (0, 1)` is impossible.** -/
theorem ho_no_16_01 (F : S0xFac 9 s0x_S24 x) (hb43 : oblX2 x 4 < oblX2 x 3)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (hvw : ho_TieVW x 1 6) (hvu : ho_TieVU x 0 1) : False := by
  obtain ⟨c3, hc3⟩ := ho_tieVW_smul F hvw
  obtain ⟨c8, hc8⟩ := ho_tieVU_smul F hvu
  have hc3_ne : c3 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc3
    exact ho_vertex_sub_ne_zero F (t := 0) (p := 1) (q := 6) (by decide) (by decide) hc3
  have hc8_ne : c8 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc8
    exact ho_vertex_sub_ne_zero F (t := 2) (p := 0) (q := 1) (by decide) (by decide) hc8
  have h13 : ⟪F.N 1, F.N 3⟫ = 0 := by
    have h : ⟪F.N 1, x 1 - x 6⟫ = 0 := by
      rw [← F.hN 1 (x 1) (x 6), F.zero 1 1 (by decide), F.zero 1 6 (by decide), sub_self]
    rw [hc3, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hc3_ne
  have h18 : ⟪F.N 1, F.N 8⟫ = 0 := by
    have h : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
      rw [← F.hN 1 (x 0) (x 1), F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self]
    rw [hc8, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hc8_ne
  exact ho_N1_parallel_v_contradiction F h13 h18 hb43 hvu.1 hvw.1 hnc06

/-- **HO5: `(6, 4) & (4, 0)` is impossible** (`F.N 4 ‖ v` gives `Crown_06(v)`). -/
theorem ho_no_64_40 (F : S0xFac 9 s0x_S24 x)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (hvw : ho_TieVW x 6 4) (hvu : ho_TieVU x 4 0) : False := by
  obtain ⟨c3, hc3⟩ := ho_tieVW_smul F hvw
  obtain ⟨c8, hc8⟩ := ho_tieVU_smul F hvu
  have hc3_ne : c3 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc3
    exact ho_vertex_sub_ne_zero F (t := 3) (p := 4) (q := 6) (by decide) (by decide)
      (by rw [← neg_sub (x 6) (x 4), hc3, neg_zero])
  have hc8_ne : c8 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc8
    exact ho_vertex_sub_ne_zero F (t := 8) (p := 4) (q := 0) (by decide) (by decide) hc8
  have h43 : ⟪F.N 4, F.N 3⟫ = 0 := by
    have h : ⟪F.N 4, x 6 - x 4⟫ = 0 := by
      rw [← F.hN 4 (x 6) (x 4), F.zero 4 6 (by decide), F.zero 4 4 (by decide), sub_self]
    rw [hc3, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hc3_ne
  have h48 : ⟪F.N 4, F.N 8⟫ = 0 := by
    have h : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
      rw [← F.hN 4 (x 4) (x 0), F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
    rw [hc8, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hc8_ne
  have hf4v : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    rw [← F.hN 4 (x 4) (x 3), F.zero 4 4 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 4 3 (by decide))
  have hv_ne : x 4 - x 3 ≠ 0 := ho_vertex_sub_ne_zero F (t := 4) (p := 4) (q := 3)
    (by decide) (by decide)
  have hv2 : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := ho_inner_self_pos hv_ne
  set c := ⟪F.N 4, x 4 - x 3⟫ / ⟪x 4 - x 3, x 4 - x 3⟫
  have hc_pos : 0 < c := div_pos hf4v hv2
  have hN4_eq : F.N 4 = c • (x 4 - x 3) := by
    have hv3 : ⟪x 4 - x 3, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact ho_N3_ortho_43 F
    have hv8 : ⟪x 4 - x 3, F.N 8⟫ = 0 := by rw [real_inner_comm]; exact ho_N8_ortho_43 F
    refine sub_eq_zero.mp (ho_ortho_v_N3_N8_eq_zero F ?_ ?_ ?_)
    · rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hv2.ne', sub_self]
    · rw [inner_sub_left, real_inner_smul_left, h43, hv3, mul_zero, sub_self]
    · rw [inner_sub_left, real_inner_smul_left, h48, hv8, mul_zero, sub_self]
  have h10_neg : ⟪x 1 - x 0, x 4 - x 3⟫ < 0 := by
    have hf41 : ⟪F.N 4, x 1 - x 0⟫ < 0 := by
      rw [← F.hN 4 (x 1) (x 0), F.zero 4 0 (by decide), sub_zero]
      exact F.neg 4 1 (by decide)
    rw [hN4_eq, real_inner_smul_left] at hf41
    have hneg := (mul_neg_iff.mp hf41).resolve_right (fun h => absurd hc_pos (not_lt.mpr h.1.le)) |>.2
    rw [real_inner_comm] at hneg
    exact hneg
  rw [inner_sub_left] at h10_neg
  apply hnc06
  exact le_min (max_le (by linarith [hvw.1, hvu.1]) (by linarith [hvw.1, hvu.1]))
    (max_le (by linarith [hvw.1, hvu.1]) (by linarith [hvw.1, hvu.1]))

private lemma ho_N3_N8_ortho_of_40 (F : S0xFac 9 s0x_S24 x) (hvu : ho_TieVU x 4 0) :
    ⟪F.N 3, F.N 8⟫ = 0 := by
  obtain ⟨c8, hc8⟩ := ho_tieVU_smul F hvu
  have hc8_ne : c8 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc8
    exact ho_vertex_sub_ne_zero F (t := 8) (p := 4) (q := 0) (by decide) (by decide) hc8
  have h : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [← F.hN 3 (x 4) (x 0), F.zero 3 4 (by decide), F.zero 3 0 (by decide), sub_self]
  rw [hc8, real_inner_smul_right] at h
  exact (mul_eq_zero.mp h).resolve_left hc8_ne

private lemma ho_N3_N8_ortho_of_64 (F : S0xFac 9 s0x_S24 x) (hvw : ho_TieVW x 6 4) :
    ⟪F.N 3, F.N 8⟫ = 0 := by
  obtain ⟨c3, hc3⟩ := ho_tieVW_smul F hvw
  have hc3_ne : c3 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc3
    exact ho_vertex_sub_ne_zero F (t := 3) (p := 4) (q := 6) (by decide) (by decide)
      (by rw [← neg_sub (x 6) (x 4), hc3, neg_zero])
  have h : ⟪F.N 8, x 6 - x 4⟫ = 0 := by
    rw [← F.hN 8 (x 6) (x 4), F.zero 8 6 (by decide), F.zero 8 4 (by decide), sub_self]
  rw [hc3, real_inner_smul_right, real_inner_comm] at h
  exact (mul_eq_zero.mp h).resolve_left hc3_ne

/-- Shared helper for `(0, 1) & (4, 0)` and `(1, 6) & (4, 0)`: `⟪F.N 1, F.N 3⟫ = 0`,
`ho_TieVU x 4 0`, and `b4 < b3` force `z0(v) < z6(v)`. -/
private lemma ho_z0_lt_z6_of_N1_40 (F : S0xFac 9 s0x_S24 x) (hb43 : oblX2 x 4 < oblX2 x 3)
    (h13 : ⟪F.N 1, F.N 3⟫ = 0) (hvu : ho_TieVU x 4 0) :
    ⟪x 0, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ := by
  have h38 := ho_N3_N8_ortho_of_40 F hvu
  have hN1 := ho_decomp_v_N8 F h38 h13
  obtain ⟨c8, hc8⟩ := ho_tieVU_smul F hvu
  have hN8_ne : F.N 8 ≠ 0 := by
    intro h0; have h := ho_N8_03_neg F; rw [h0, inner_zero_left] at h; exact lt_irrefl 0 h
  have hc8_pos : 0 < c8 := by
    have hf8 : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
      rw [← F.hN 8 (x 4) (x 0), F.zero 8 4 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 8 0 (by decide))
    rw [hc8, real_inner_smul_right] at hf8
    exact (mul_pos_iff_of_pos_right (ho_inner_self_pos hN8_ne)).mp hf8
  have h18_neg : ⟪F.N 1, F.N 8⟫ < 0 := by
    have hf14 : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
      rw [← F.hN 1 (x 4) (x 0), F.zero 1 0 (by decide), sub_zero]
      exact F.neg 1 4 (by decide)
    rw [hc8, real_inner_smul_right] at hf14
    exact (mul_neg_iff.mp hf14).resolve_right (fun h => absurd hc8_pos (not_lt.mpr h.1.le)) |>.2
  have hv_ne : x 4 - x 3 ≠ 0 := ho_vertex_sub_ne_zero F (t := 4) (p := 4) (q := 3)
    (by decide) (by decide)
  have hv2 : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := ho_inner_self_pos hv_ne
  have h82 : 0 < ⟪F.N 8, F.N 8⟫ := ho_inner_self_pos hN8_ne
  have hf1 : 0 < ⟪F.N 1, x 4 - x 3⟫ := (c0164t8_E0_facet_iff F).2.1.mpr hb43
  have h160 : ⟪F.N 1, x 6 - x 0⟫ = 0 := by
    rw [← F.hN 1 (x 6) (x 0), F.zero 1 6 (by decide), F.zero 1 0 (by decide), sub_self]
  have h860 : 0 < ⟪F.N 8, x 6 - x 0⟫ := by
    rw [← F.hN 8 (x 6) (x 0), F.zero 8 6 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 8 0 (by decide))
  have hdot := congrArg (fun z => ⟪z, x 6 - x 0⟫) hN1
  have hcomm : ⟪x 4 - x 3, x 6 - x 0⟫ = ⟪x 6 - x 0, x 4 - x 3⟫ := real_inner_comm _ _
  have hsub60 : ⟪x 6 - x 0, x 4 - x 3⟫ = ⟪x 6, x 4 - x 3⟫ - ⟪x 0, x 4 - x 3⟫ :=
    inner_sub_left _ _ _
  rw [h160, inner_add_left, real_inner_smul_left, real_inner_smul_left, hcomm, hsub60] at hdot
  have hterm2 : (⟪F.N 1, F.N 8⟫ / ⟪F.N 8, F.N 8⟫) * ⟪F.N 8, x 6 - x 0⟫ < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h18_neg h82) h860
  have hterm1 : 0 < (⟪F.N 1, x 4 - x 3⟫ / ⟪x 4 - x 3, x 4 - x 3⟫) *
      (⟪x 6, x 4 - x 3⟫ - ⟪x 0, x 4 - x 3⟫) := by linarith
  have hsub : 0 < ⟪x 6, x 4 - x 3⟫ - ⟪x 0, x 4 - x 3⟫ :=
    (mul_pos_iff_of_pos_left (div_pos hf1 hv2)).mp hterm1
  linarith

/-- **HO6: `(0, 1) & (4, 0)` is impossible.** -/
theorem ho_no_01_40 (F : S0xFac 9 s0x_S24 x) (hb43 : oblX2 x 4 < oblX2 x 3)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (hvw : ho_TieVW x 0 1) (hvu : ho_TieVU x 4 0) : False := by
  obtain ⟨c3, hc3⟩ := ho_tieVW_smul F hvw
  have hc3_ne : c3 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc3
    exact ho_vertex_sub_ne_zero F (t := 2) (p := 0) (q := 1) (by decide) (by decide) hc3
  have h13 : ⟪F.N 1, F.N 3⟫ = 0 := by
    have h : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
      rw [← F.hN 1 (x 0) (x 1), F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self]
    rw [hc3, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hc3_ne
  have hz06 := ho_z0_lt_z6_of_N1_40 F hb43 h13 hvu
  apply hnc06
  exact le_min (max_le (by linarith [hvw.1, hvu.1]) (by linarith [hvw.1, hvu.1]))
    (max_le (by linarith [hvw.1, hvu.1]) (by linarith [hvw.1, hvu.1]))

/-- **HO7: `(1, 6) & (4, 0)` is impossible** (`b4 < b3` forces `z0(v) < z6(v)`, then
`OB1` forces `0 < F.f 4 (x 1)`). -/
theorem ho_no_16_40 (F : S0xFac 9 s0x_S24 x) (hOB1 : H24K.SAT.OB1 x)
    (hb43 : oblX2 x 4 < oblX2 x 3)
    (hvw : ho_TieVW x 1 6) (hvu : ho_TieVU x 4 0) : False := by
  have h38 := ho_N3_N8_ortho_of_40 F hvu
  obtain ⟨c3, hc3⟩ := ho_tieVW_smul F hvw
  have hc3_ne : c3 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc3
    exact ho_vertex_sub_ne_zero F (t := 0) (p := 1) (q := 6) (by decide) (by decide) hc3
  have h13 : ⟪F.N 1, F.N 3⟫ = 0 := by
    have h : ⟪F.N 1, x 1 - x 6⟫ = 0 := by
      rw [← F.hN 1 (x 1) (x 6), F.zero 1 1 (by decide), F.zero 1 6 (by decide), sub_self]
    rw [hc3, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hc3_ne
  have hz06 := ho_z0_lt_z6_of_N1_40 F hb43 h13 hvu
  have hz46 : ⟪x 4, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ := by linarith [hvu.1]
  have hN3_ne : F.N 3 ≠ 0 := by
    intro h0; have h := ho_N3_63_neg F; rw [h0, inner_zero_left] at h; exact lt_irrefl 0 h
  have h32 : 0 < ⟪F.N 3, F.N 3⟫ := ho_inner_self_pos hN3_ne
  -- From OB1: `⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0` forces `0 < c3`
  have hc3_pos : 0 < c3 := by
    have hob : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0 := hOB1.2.1
    have hx01 : x 0 - x 1 = (x 0 - x 6) - (x 1 - x 6) := by abel
    have hx61 : x 6 - x 1 = -(x 1 - x 6) := by abel
    rw [hx01, hx61, hc3, inner_neg_right, inner_sub_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right] at hob
    have h06_3 : ⟪x 0 - x 6, F.N 3⟫ = -F.f 3 (x 6) := by
      rw [real_inner_comm, ← F.hN 3 (x 0) (x 6), F.zero 3 0 (by decide), zero_sub]
    rw [h06_3] at hob
    have hf31 : F.f 3 (x 1) = F.f 3 (x 6) + c3 * ⟪F.N 3, F.N 3⟫ := by
      have h16 := F.hN 3 (x 1) (x 6)
      rw [hc3, real_inner_smul_right] at h16
      linarith
    have hmul : c3 * F.f 3 (x 1) ≤ 0 := by rw [hf31]; linarith [hob]
    have hf31_neg : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
    by_contra hle; push Not at hle
    have hc3_lt : c3 < 0 := lt_of_le_of_ne hle hc3_ne
    exact absurd (mul_pos_of_neg_of_neg hc3_lt hf31_neg) (not_lt.mpr hmul)
  -- Decompose `F.N 4` in `{v, F.N 3}` (since `F.N 4 ⊥ F.N 8`)
  obtain ⟨c8, hc8⟩ := ho_tieVU_smul F hvu
  have hc8_ne : c8 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc8
    exact ho_vertex_sub_ne_zero F (t := 8) (p := 4) (q := 0) (by decide) (by decide) hc8
  have h48 : ⟪F.N 4, F.N 8⟫ = 0 := by
    have h : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
      rw [← F.hN 4 (x 4) (x 0), F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
    rw [hc8, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hc8_ne
  have hN4 := ho_decomp_v_N3 F h38 h48
  have hf4v : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    rw [← F.hN 4 (x 4) (x 3), F.zero 4 4 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 4 3 (by decide))
  have hv_ne : x 4 - x 3 ≠ 0 := ho_vertex_sub_ne_zero F (t := 4) (p := 4) (q := 3)
    (by decide) (by decide)
  have hv2 : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := ho_inner_self_pos hv_ne
  have h464 : ⟪F.N 4, x 6 - x 4⟫ = 0 := by
    rw [← F.hN 4 (x 6) (x 4), F.zero 4 6 (by decide), F.zero 4 4 (by decide), sub_self]
  have h364 : ⟪F.N 3, x 6 - x 4⟫ < 0 := by
    rw [← F.hN 3 (x 6) (x 4), F.zero 3 4 (by decide), sub_zero]
    exact F.neg 3 6 (by decide)
  have hdot := congrArg (fun z => ⟪z, x 6 - x 4⟫) hN4
  have hcomm : ⟪x 4 - x 3, x 6 - x 4⟫ = ⟪x 6 - x 4, x 4 - x 3⟫ := real_inner_comm _ _
  have hsub64 : ⟪x 6 - x 4, x 4 - x 3⟫ = ⟪x 6, x 4 - x 3⟫ - ⟪x 4, x 4 - x 3⟫ :=
    inner_sub_left _ _ _
  rw [h464, inner_add_left, real_inner_smul_left, real_inner_smul_left, hcomm, hsub64] at hdot
  have hterm1 : 0 < (⟪F.N 4, x 4 - x 3⟫ / ⟪x 4 - x 3, x 4 - x 3⟫) *
      (⟪x 6, x 4 - x 3⟫ - ⟪x 4, x 4 - x 3⟫) :=
    mul_pos (div_pos hf4v hv2) (sub_pos.mpr hz46)
  have h43_pos : 0 < ⟪F.N 4, F.N 3⟫ := by
    by_contra hle; push Not at hle
    have hterm2 : 0 ≤ (⟪F.N 4, F.N 3⟫ / ⟪F.N 3, F.N 3⟫) * ⟪F.N 3, x 6 - x 4⟫ :=
      mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hle h32.le) h364.le
    linarith
  have hf41 : 0 < ⟪F.N 4, x 1 - x 6⟫ := by
    rw [hc3, real_inner_smul_right]
    exact mul_pos hc3_pos h43_pos
  rw [← F.hN 4 (x 1) (x 6), F.zero 4 6 (by decide), sub_zero] at hf41
  exact lt_irrefl 0 (lt_trans hf41 (F.neg 4 1 (by decide)))

/-- Shared helper for `(6, 4) & (0, 1)` and `(6, 4) & (1, 6)`: `F.N 1` orthogonal to `F.N 8` and
`⟪F.N 3, F.N 8⟫ = 0`, together with `b4 < b3`, forces `z4(v) < z0(v)`. -/
private lemma ho_z4_lt_z0_of_64_N1 (F : S0xFac 9 s0x_S24 x) (hb43 : oblX2 x 4 < oblX2 x 3)
    (hvw : ho_TieVW x 6 4) (h18 : ⟪F.N 1, F.N 8⟫ = 0) :
    ⟪x 4, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  have h38 := ho_N3_N8_ortho_of_64 F hvw
  have hN1 := ho_decomp_v_N3 F h38 h18
  have hf1 : 0 < ⟪F.N 1, x 4 - x 3⟫ := (c0164t8_E0_facet_iff F).2.1.mpr hb43
  have hv_ne : x 4 - x 3 ≠ 0 := ho_vertex_sub_ne_zero F (t := 4) (p := 4) (q := 3)
    (by decide) (by decide)
  have hv2 : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := ho_inner_self_pos hv_ne
  have h104 : 0 < ⟪F.N 1, x 0 - x 4⟫ := by
    rw [← F.hN 1 (x 0) (x 4), F.zero 1 0 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 1 4 (by decide))
  have h304 : ⟪F.N 3, x 0 - x 4⟫ = 0 := by
    rw [← F.hN 3 (x 0) (x 4), F.zero 3 0 (by decide), F.zero 3 4 (by decide), sub_self]
  have hdot := congrArg (fun z => ⟪z, x 0 - x 4⟫) hN1
  have hcomm : ⟪x 4 - x 3, x 0 - x 4⟫ = ⟪x 0 - x 4, x 4 - x 3⟫ := real_inner_comm _ _
  have hsub04 : ⟪x 0 - x 4, x 4 - x 3⟫ = ⟪x 0, x 4 - x 3⟫ - ⟪x 4, x 4 - x 3⟫ :=
    inner_sub_left _ _ _
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h304, mul_zero, add_zero,
    hcomm, hsub04] at hdot
  rw [hdot] at h104
  have hsub : 0 < ⟪x 0, x 4 - x 3⟫ - ⟪x 4, x 4 - x 3⟫ :=
    (mul_pos_iff_of_pos_left (div_pos hf1 hv2)).mp h104
  linarith

/-- **HO8: `(6, 4) & (0, 1)` is impossible** (`b4 < b3` forces `z4(v) < z0(v)`, while
`c3 < c4` forces `z0(v) < z4(v)`). -/
theorem ho_no_64_01 (F : S0xFac 9 s0x_S24 x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (hvw : ho_TieVW x 6 4) (hvu : ho_TieVU x 0 1) : False := by
  obtain ⟨c8, hc8⟩ := ho_tieVU_smul F hvu
  have hc8_ne : c8 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc8
    exact ho_vertex_sub_ne_zero F (t := 2) (p := 0) (q := 1) (by decide) (by decide) hc8
  have h18 : ⟪F.N 1, F.N 8⟫ = 0 := by
    have h : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
      rw [← F.hN 1 (x 0) (x 1), F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self]
    rw [hc8, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hc8_ne
  have h08 : ⟪F.N 0, F.N 8⟫ = 0 := by
    have h : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
      rw [← F.hN 0 (x 0) (x 1), F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_self]
    rw [hc8, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hc8_ne
  have hz40 := ho_z4_lt_z0_of_64_N1 F hb43 hvw h18
  have h38 := ho_N3_N8_ortho_of_64 F hvw
  have hN0 := ho_decomp_v_N3 F h38 h08
  have hf0_neg : ⟪F.N 0, x 4 - x 3⟫ < 0 := by
    have h := (c0164t8_E0_facet_iff F).1.mpr hc34
    rw [inner_neg_left] at h; linarith
  have hv_ne : x 4 - x 3 ≠ 0 := ho_vertex_sub_ne_zero F (t := 4) (p := 4) (q := 3)
    (by decide) (by decide)
  have hv2 : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := ho_inner_self_pos hv_ne
  have h004 : 0 < ⟪F.N 0, x 0 - x 4⟫ := by
    rw [← F.hN 0 (x 0) (x 4), F.zero 0 0 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 0 4 (by decide))
  have h304 : ⟪F.N 3, x 0 - x 4⟫ = 0 := by
    rw [← F.hN 3 (x 0) (x 4), F.zero 3 0 (by decide), F.zero 3 4 (by decide), sub_self]
  have hdot := congrArg (fun z => ⟪z, x 0 - x 4⟫) hN0
  have hcomm : ⟪x 4 - x 3, x 0 - x 4⟫ = ⟪x 0 - x 4, x 4 - x 3⟫ := real_inner_comm _ _
  have hsub04 : ⟪x 0 - x 4, x 4 - x 3⟫ = ⟪x 0, x 4 - x 3⟫ - ⟪x 4, x 4 - x 3⟫ :=
    inner_sub_left _ _ _
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h304, mul_zero, add_zero,
    hcomm, hsub04] at hdot
  rw [hdot] at h004
  have hcoeff_neg : ⟪F.N 0, x 4 - x 3⟫ / ⟪x 4 - x 3, x 4 - x 3⟫ < 0 :=
    div_neg_of_neg_of_pos hf0_neg hv2
  have hprod : ⟪F.N 0, x 4 - x 3⟫ / ⟪x 4 - x 3, x 4 - x 3⟫ *
      (⟪x 0, x 4 - x 3⟫ - ⟪x 4, x 4 - x 3⟫) < 0 :=
    mul_neg_of_neg_of_pos hcoeff_neg (sub_pos.mpr hz40)
  linarith

/-- **HO9: `(6, 4) & (1, 6)` is impossible.** -/
theorem ho_no_64_16 (F : S0xFac 9 s0x_S24 x) (hb43 : oblX2 x 4 < oblX2 x 3)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (hvw : ho_TieVW x 6 4) (hvu : ho_TieVU x 1 6) : False := by
  obtain ⟨c8, hc8⟩ := ho_tieVU_smul F hvu
  have hc8_ne : c8 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc8
    exact ho_vertex_sub_ne_zero F (t := 0) (p := 1) (q := 6) (by decide) (by decide) hc8
  have h18 : ⟪F.N 1, F.N 8⟫ = 0 := by
    have h : ⟪F.N 1, x 1 - x 6⟫ = 0 := by
      rw [← F.hN 1 (x 1) (x 6), F.zero 1 1 (by decide), F.zero 1 6 (by decide), sub_self]
    rw [hc8, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hc8_ne
  have hz40 := ho_z4_lt_z0_of_64_N1 F hb43 hvw h18
  apply hnc06
  exact le_min (max_le (by linarith [hvw.1, hvu.1]) (by linarith [hvw.1, hvu.1]))
    (max_le (by linarith [hvw.1, hvu.1]) (by linarith [hvw.1, hvu.1]))

/-! ## Combined theorem (`ho_cross_close`) -/

/-- **Combined cross-tie closure (`ho_cross_close`):** under `S0xFac 9 s0x_S24 x`, `OB1 x`,
`oblX2 x 4 < oblX2 x 3` (`b4 < b3`), and `¬ Crown_06(x 4 - x 3)`, `ho_CrossTie x` is impossible
(all 9 pair combinations are empty). -/
theorem ho_cross_close (F : S0xFac 9 s0x_S24 x) (hOB1 : H24K.SAT.OB1 x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫)) :
    ¬ ho_CrossTie x := by
  rintro ⟨hvw | hvw | hvw, hvu | hvu | hvu⟩
  · exact ho_no_01_01 F hvw hvu
  · exact ho_no_01_16 F hb43 hnc06 hvw hvu
  · exact ho_no_01_40 F hb43 hnc06 hvw hvu
  · exact ho_no_16_01 F hb43 hnc06 hvw hvu
  · exact ho_no_16_16 F hvw hvu
  · exact ho_no_16_40 F hOB1 hb43 hvw hvu
  · exact ho_no_64_01 F hc34 hb43 hvw hvu
  · exact ho_no_64_16 F hb43 hnc06 hvw hvu
  · exact ho_no_64_40 F hnc06 hvw hvu

/-! ## Non-vacuity rational witness (`ho_witness`) -/

private noncomputable def ho_ex_x : Fin 7 → ℝ³ := ![
  !₂[1, 0, 0],
  !₂[0, 0, 0],
  !₂[0, 1, 0],
  !₂[1/8, 3/4, 1],
  !₂[1/4, 1/4, 5/4],
  !₂[1/2, 3/4, 1/4],
  !₂[0, 0, 1]
]

private noncomputable def ho_ex_N : Fin 9 → ℝ³ := ![
  !₂[0, 0, -1],
  !₂[0, -1, 0],
  !₂[1, 1, -1],
  !₂[2, 1, 1],
  !₂[1, -2, 1],
  !₂[-1, 0, 0],
  !₂[2, 5, 1],
  !₂[-6, 1, 1],
  !₂[-6, 1, 5]
]

private noncomputable def ho_ex_F : S0xFac 9 s0x_S24 ho_ex_x where
  f t p := ⟪ho_ex_N t, p⟫ + (![0, 0, -1, -2, -1, 0, -5, -1, -5] : Fin 9 → ℝ) t
  N := ho_ex_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ho_ex_N, ho_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ho_ex_N, ho_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

/-- **Joint rational witness for `ho_cross_close`:** `ho_ex_x` and `ho_ex_F` satisfy
`S0xFac 9 s0x_S24 ho_ex_x`, `OB1 ho_ex_x`, `oblX2 ho_ex_x 4 < oblX2 ho_ex_x 3`,
`¬ Crown_06(x 4 - x 3)` (as well as `oblX6 ho_ex_x 3 < oblX6 ho_ex_x 4` and
`oblX0 ho_ex_x 3 < oblX0 ho_ex_x 4`). -/
theorem ho_witness :
    ∃ (x : Fin 7 → ℝ³) (_ : S0xFac 9 s0x_S24 x),
      H24K.SAT.OB1 x ∧ oblX2 x 4 < oblX2 x 3 ∧
      oblX6 x 3 < oblX6 x 4 ∧ oblX0 x 3 < oblX0 x 4 ∧
      ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
         min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫) := by
  refine ⟨ho_ex_x, ho_ex_F, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
      · simp [ho_ex_x, PiLp.inner_apply, Fin.sum_univ_three]
  · have hdet : det24 ho_ex_x = 1 := by simp [det24, vol3, ho_ex_x]
    rw [oblX2, oblX2, vol3, vol3, hdet]
    simp [ho_ex_x]; norm_num
  · have hdet : det24 ho_ex_x = 1 := by simp [det24, vol3, ho_ex_x]
    rw [oblX6, oblX6, vol3, vol3, hdet]
    simp [ho_ex_x]; norm_num
  · have hdet : det24 ho_ex_x = 1 := by simp [det24, vol3, ho_ex_x]
    rw [oblX0, oblX0, vol3, vol3, hdet]
    simp [ho_ex_x]; norm_num
  · simp [ho_ex_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

end Minimality.T24.Cell
