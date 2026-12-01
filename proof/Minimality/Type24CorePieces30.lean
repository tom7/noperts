module

public import Minimality.Type24CorePieces20
public import Minimality.Type24CorePieces26
public import Minimality.Type24FaceV3

/-!
# Type 24 Core Pieces 30 (Task HP)

Analysis of the persistent `w₄` ties (`hp_PersistTie`) and the triple point (`hp_TriplePt`) on the
`⟪F.N 4, x 3 - x 2⟫ < 0` U residue branch (`CbarIn x`, `H24K.SAT.OB1 x`, `1 < b3`, `0 < ⟪F.N 3, a2u x⟫`,
`c3 < c4`, `a3 < a4`, `b4 < b3`, `⟪F.N 4, x 3 - x 2⟫ < 0`, `C164K x ≤ 0`):

Main results:
1. **`PersistTie (6, 3)` is impossible (`hp_no_persistTie_63`):**
   `3, 6 ∈ F.t 7 = {2, 3, 6}` gives `x 6 - x 3 ≠ 0`, and `⟪x 6 - x 3, a2w4⟫ = 0 ∧ ⟪x 6 - x 3, x 6 - x 2⟫ = 0`
   together with `faceV3L4 F < 1` (from `⟪F.N 4, x 3 - x 2⟫ < 0`) forces `‖x 6 - x 3‖² = 0`, contradiction.
2. **`PersistTie (0, 6)` is a COUNTEREXAMPLE (`hp_persistTie_06_counterexample`):**
   explicit rational configuration `(hp_ex06_x, hp_ex06_F)` satisfying all Task HP hypotheses and
   `⟪x 0, a2w4 x F⟫ = ⟪x 6, a2w4 x F⟫ ∧ ⟪x 0, hp_E1 x⟫ = ⟪x 6, hp_E1 x⟫`, yet **BOTH**
   `WallE_cell0536_t7_32_62 x F` holds (`rForm` fails identically from `z0 = z6` on `[E0, E1]`, and all
   16 apex systems `(a, m, σ)` fail on `(m4, mU)`) **AND** `Crown_06(x 4 - x 3)` holds!
3. **`PersistTie (5, 0)` is a COUNTEREXAMPLE (`hp_persistTie_50_counterexample`):**
   explicit rational configuration `(hp_ex50_x, hp_ex50_F)` satisfying all Task HP hypotheses and
   `⟪x 5, a2w4 x F⟫ = ⟪x 0, a2w4 x F⟫ ∧ ⟪x 5, hp_E1 x⟫ = ⟪x 0, hp_E1 x⟫`, yet **BOTH**
   `WallE_cell0536_t7_32_62 x F` holds **AND** `Crown_06(x 4 - x 3)` holds!
4. **Combined theorem (`hp_tieWR_close_false`):**
   the conjectured `hp_tieWR_close` implication (`hp_PersistTie x F ∨ hp_TriplePt x F →
   ¬ WallE_cell0536_t7_32_62 x F ∨ ¬ Crown_06(v)`) is **FALSE**.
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

/-- `E1 := x 6 - x 2` on the `236` edge. -/
def hp_E1 (x : Fin 7 → ℝ³) : ℝ³ := x 6 - x 2

/-- Persistent `w₄` tie: a rim pair of `cell0536` tied at both `a2w4` and `E1 = x 6 - x 2`. -/
def hp_PersistTie (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪x 0, a2w4 x F⟫ = ⟪x 6, a2w4 x F⟫ ∧ ⟪x 0, hp_E1 x⟫ = ⟪x 6, hp_E1 x⟫) ∨
  (⟪x 6, a2w4 x F⟫ = ⟪x 3, a2w4 x F⟫ ∧ ⟪x 6, hp_E1 x⟫ = ⟪x 3, hp_E1 x⟫) ∨
  (⟪x 3, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫ ∧ ⟪x 3, hp_E1 x⟫ = ⟪x 5, hp_E1 x⟫) ∨
  (⟪x 5, a2w4 x F⟫ = ⟪x 0, a2w4 x F⟫ ∧ ⟪x 5, hp_E1 x⟫ = ⟪x 0, hp_E1 x⟫)

/-- Triple point: `z3 = z5 = z0` at `a2w4` together with `z4 = z0 = z6` at `v = x 4 - x 3`. -/
def hp_TriplePt (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 3, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫ ∧ ⟪x 0, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫ ∧
  ⟪x 4, x 4 - x 3⟫ = ⟪x 0, x 4 - x 3⟫ ∧ ⟪x 4, x 4 - x 3⟫ = ⟪x 6, x 4 - x 3⟫

/-! ## `(6, 3)` persistent tie is impossible -/

/-- **HP1:** `PersistTie (6, 3)` is impossible whenever `⟪F.N 4, x 3 - x 2⟫ < 0`
(since `faceV3L4 F < 1` and `x 6 - x 3 ≠ 0`). -/
theorem hp_no_persistTie_63 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) :
    ¬ (⟪x 6, a2w4 x F⟫ = ⟪x 3, a2w4 x F⟫ ∧ ⟪x 6, hp_E1 x⟫ = ⟪x 3, hp_E1 x⟫) := by
  rintro ⟨hw4, hE1⟩
  dsimp only [hp_E1] at hE1
  have h41 : 0 < ⟪F.N 4, x 6 - x 2⟫ := a236_N4_E1 F
  have hd : ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 6 - x 2⟫ < 0 := by linarith
  have hm1 : faceV3L4 F < 1 := (div_lt_one_of_neg hd).2 (by linarith)
  have h63_w4 : ⟪x 6 - x 3, a2w4 x F⟫ = 0 := by rw [inner_sub_left, hw4, sub_self]
  have h63_E1 : ⟪x 6 - x 3, x 6 - x 2⟫ = 0 := by rw [inner_sub_left, hE1, sub_self]
  rw [a2w4, inner_a236Seg, h63_E1, mul_zero, add_zero] at h63_w4
  have h63_E0 : ⟪x 6 - x 3, x 3 - x 2⟫ = 0 :=
    (mul_eq_zero.mp h63_w4).resolve_left (sub_ne_zero.mpr hm1.ne')
  have hnorm : ⟪x 6 - x 3, x 6 - x 3⟫ = 0 := by
    have : x 6 - x 3 = (x 6 - x 2) - (x 3 - x 2) := by abel
    nth_rw 2 [this]
    rw [inner_sub_right, h63_E1, h63_E0, sub_zero]
  have h63_eq : x 6 = x 3 := sub_eq_zero.mp (inner_self_eq_zero.mp hnorm)
  have hneg := F.neg 1 3 (by decide)
  rw [← h63_eq, F.zero 1 6 (by decide)] at hneg
  exact lt_irrefl 0 hneg

/-! ## Shared `WallE_cell0536_t7_32_62` helper on `[faceV3L4 F, lU x]` -/

private lemma hp_nonpos_on_m4_mU (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) {l : ℝ}
    (hl4 : 0 < ⟪F.N 4, a236Seg x l⟫) (hl1 : 0 < ⟪-F.N 1, a236Seg x l⟫)
    {g : ℝ³} (hw4 : ⟪g, a2w4 x F⟫ ≤ 0) (hu : ⟪g, a2u x⟫ ≤ 0) :
    ⟪g, a236Seg x l⟫ ≤ 0 := by
  have h41 : 0 < ⟪F.N 4, x 6 - x 2⟫ := a236_N4_E1 F
  have hd4 : ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 6 - x 2⟫ < 0 := by linarith
  have hm4_lt : faceV3L4 F < l := by
    rw [inner_a236Seg] at hl4
    have hm4_eq : faceV3L4 F * (⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 6 - x 2⟫) = ⟪F.N 4, x 3 - x 2⟫ := by
      rw [faceV3L4]; field_simp [hd4.ne]
    nlinarith
  have hmU_gt : l < lU x := by
    have h10 : ⟪F.N 1, x 3 - x 2⟫ < 0 := by
      have := neg_N1_E0_pos F hb3; rw [inner_neg_left] at this; linarith
    have h11 : 0 < ⟪F.N 1, x 6 - x 2⟫ := a236_N1_E1 F
    have hd1 : ⟪F.N 1, x 3 - x 2⟫ - ⟪F.N 1, x 6 - x 2⟫ < 0 := by linarith
    rw [inner_neg_left, inner_a236Seg] at hl1
    have hmU_eq : lU x * (⟪F.N 1, x 3 - x 2⟫ - ⟪F.N 1, x 6 - x 2⟫) = ⟪F.N 1, x 3 - x 2⟫ := by
      have hu0 : ⟪F.N 1, a236Seg x (lU x)⟫ = 0 := by
        have hp := a236Seg_lU F hb3
        rw [hp, real_inner_smul_right, a2u_N1 F, mul_zero]
      rw [inner_a236Seg] at hu0
      linarith
    nlinarith
  have hu_seg : ⟪g, a236Seg x (lU x)⟫ ≤ 0 := by
    have hc : 0 ≤ oblX0 x 3 / oblX2 x 3 :=
      div_nonneg ((M4.type24OfFac F).X0_pos (by decide)).le (by linarith)
    rw [a236Seg_lU F hb3, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hc hu
  have hdiff : 0 < lU x - faceV3L4 F := by linarith
  set t := (l - faceV3L4 F) / (lU x - faceV3L4 F)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hdiff.le
  have ht1 : 0 ≤ 1 - t := by rw [sub_nonneg, div_le_one hdiff]; linarith
  have hl_eq : a236Seg x l = (1 - t) • a2w4 x F + t • a236Seg x (lU x) := by
    rw [a2w4, a236Seg, a236Seg, a236Seg]
    have h1 : (1 - t) * (1 - faceV3L4 F) + t * (1 - lU x) = 1 - l := by
      simp only [t]; field_simp [hdiff.ne']; ring
    have h2 : (1 - t) * faceV3L4 F + t * lU x = l := by
      simp only [t]; field_simp [hdiff.ne']; ring
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      add_add_add_comm, ← add_smul, ← add_smul, h1, h2]
  rw [hl_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht1 hw4) (mul_nonpos_of_nonneg_of_nonpos ht0 hu_seg)

private lemma hp_wallE_0536_of_tie_and_apex (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0)
    (hrim_tie : ∃ j : ZMod cell0536.k,
      ⟪x (cell0536.r (j + 1)) - x (cell0536.r j), x 3 - x 2⟫ = 0 ∧
      ⟪x (cell0536.r (j + 1)) - x (cell0536.r j), x 6 - x 2⟫ = 0)
    (hap : ∀ (a m : ZMod cell0536.k) (σ : ℝ), m ≠ a → m ≠ a + 1 → (σ = 1 ∨ σ = -1) →
      (∃ j : {j : ZMod cell0536.k // j ≠ a ∧ j ≠ a + 1 ∧ j ≠ m},
        ⟪hForm (fun i => x (cell0536.r i)) (cellRimScalar cell0536 2 0 3 1 x) a m j, a2w4 x F⟫ ≤ 0 ∧
        ⟪hForm (fun i => x (cell0536.r i)) (cellRimScalar cell0536 2 0 3 1 x) a m j, a2u x⟫ ≤ 0) ∨
      (∃ j : {j : ZMod cell0536.k // j ≠ m},
        ⟪dForm (fun i => x (cell0536.r i)) a m σ j, a2w4 x F⟫ ≤ 0 ∧
        ⟪dForm (fun i => x (cell0536.r i)) a m σ j, a2u x⟫ ≤ 0)) :
    WallE_cell0536_t7_32_62 x F := by
  refine ⟨?_, ?_⟩
  · intro i0 L hseg
    obtain ⟨l, _, _, hall⟩ := (segLet_iff _ _ _).1 hseg
    obtain ⟨j, hE0, hE1⟩ := hrim_tie
    have hj := hall (Sum.inr j)
    change 0 < ⟪rForm (fun i => x (cell0536.r i)) i0 L j, a236Seg x l⟫ at hj
    rw [rForm] at hj
    split_ifs at hj
    · rw [a236Seg, inner_add_right, real_inner_smul_right, real_inner_smul_right, hE0, hE1,
        mul_zero, mul_zero, add_zero] at hj
      exact lt_irrefl 0 hj
    · have hE0' : ⟪x (cell0536.r j) - x (cell0536.r (j + 1)), x 3 - x 2⟫ = 0 := by
        rw [← neg_sub (x (cell0536.r (j + 1))), inner_neg_left, hE0, neg_zero]
      have hE1' : ⟪x (cell0536.r j) - x (cell0536.r (j + 1)), x 6 - x 2⟫ = 0 := by
        rw [← neg_sub (x (cell0536.r (j + 1))), inner_neg_left, hE1, neg_zero]
      rw [a236Seg, inner_add_right, real_inner_smul_right, real_inner_smul_right, hE0', hE1',
        mul_zero, mul_zero, add_zero] at hj
      exact lt_irrefl 0 hj
  · intro a m σ hma hma1 hσ hseg
    obtain ⟨l, _, _, hall⟩ := (segLet_iff _ _ _).1 hseg
    have hl1 : 0 < ⟪-F.N 1, a236Seg x l⟫ := hall (Sum.inl ⟨0, by dsimp [wall_cell0536_t7_32_62, cellWallOf]; omega⟩)
    have hl4 : 0 < ⟪F.N 4, a236Seg x l⟫ := hall (Sum.inl ⟨2, by dsimp [wall_cell0536_t7_32_62, cellWallOf]; omega⟩)
    rcases hap a m σ hma hma1 hσ with ⟨j, hw4, hu⟩ | ⟨j, hw4, hu⟩
    · exact absurd (hall (Sum.inr (Sum.inl j)))
        (not_lt.mpr (hp_nonpos_on_m4_mU F hb3 h4 hl4 hl1 hw4 hu))
    · exact absurd (hall (Sum.inr (Sum.inr j)))
        (not_lt.mpr (hp_nonpos_on_m4_mU F hb3 h4 hl4 hl1 hw4 hu))

private lemma hp_z23 : (2 : ZMod cell0536.k) + 1 = 3 := by change (2 : ZMod 4) + 1 = 3; decide
private lemma hp_c0536_0 : Cell0234.c0536 (0 + 1) = 6 := by decide
private lemma hp_c0536_1 : Cell0234.c0536 (1 + 1) = 3 := by decide
private lemma hp_c0536_2 : Cell0234.c0536 (2 + 1) = 5 := by decide
private lemma hp_c0536_3 : Cell0234.c0536 (3 + 1) = 0 := by decide

/-! ## Counterexample 1: `PersistTie (0, 6)` (`hp_persistTie_06_counterexample`) -/

noncomputable def hp_ex06_x : Fin 7 → ℝ³ := ![
  !₂[-3170951/2097152, -506497/2097152, 614457/524288],
  !₂[-91/128, 35/32, -35/128],
  !₂[-7/16, 33/32, -9/32],
  !₂[173/128, 77/128, 55/128],
  !₂[-75/128, 155/128, 21/32],
  !₂[69/64, 13/32, 30610792705/58041599616],
  !₂[-21/32, 43/32, -3/128]
]

noncomputable def hp_ex06_N : Fin 9 → ℝ³ := ![
  !₂[-27050401/268435456, -104414373/268435456, -111449051/268435456],
  !₂[-5831525/8388608, 18744775/67108864, -34158425/268435456],
  !₂[14721554994459925/121722056717893632, -5934370310676165/1932096138379264, -349048825/134217728],
  !₂[172697109/268435456, 211907477/268435456, 453449997/134217728],
  !₂[-246616755/268435456, 178701285/268435456, 472115/2097152],
  !₂[7/512, 1127/16384, -147/2048],
  !₂[65426489575/675393159168, -2742907057675/7429324750848, -3825/8192],
  !₂[5455/16384, 10105/16384, -1905/4096],
  !₂[7279/16384, 21837/16384, 1757/8192]
]

noncomputable def hp_ex06_F : S0xFac 9 s0x_S24 hp_ex06_x where
  f t p := ⟪hp_ex06_N t, p⟫ +
    (![515981809/2147483648, -28674019675/34359738368, 1384955178590617505/556443687853228032,
       -12009121907/4294967296, -6408892035/4294967296, -44639/524288,
       6306507273125/21612581093376, -325675/524288, -1566993/1048576] : Fin 9 → ℝ) t
  N := hp_ex06_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [hp_ex06_N, hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [hp_ex06_N, hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

set_option maxHeartbeats 800000 in
/-- **HP2 (`PersistTie (0, 6)` counterexample):** `hp_ex06_x, hp_ex06_F` satisfy all Task HP
hypotheses and `PersistTie (0, 6)`, yet `WallE_cell0536_t7_32_62` AND `Crown_06(x 4 - x 3)` both hold. -/
theorem hp_persistTie_06_counterexample :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ 1 < oblX2 x 3 ∧ 0 < ⟪F.N 3, a2u x⟫ ∧
      oblX6 x 3 < oblX6 x 4 ∧ oblX0 x 3 < oblX0 x 4 ∧ oblX2 x 4 < oblX2 x 3 ∧
      ⟪F.N 4, x 3 - x 2⟫ < 0 ∧ C164K x ≤ 0 ∧
      (⟪x 0, a2w4 x F⟫ = ⟪x 6, a2w4 x F⟫ ∧ ⟪x 0, hp_E1 x⟫ = ⟪x 6, hp_E1 x⟫) ∧
      WallE_cell0536_t7_32_62 x F ∧
      (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤ min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫) := by
  have hdet : det24 hp_ex06_x ≠ 0 := by simp [det24, vol3, hp_ex06_x]; norm_num
  have hdet_eq : det24 hp_ex06_x = vol3 (hp_ex06_x 0 - hp_ex06_x 1)
      (hp_ex06_x 2 - hp_ex06_x 1) (hp_ex06_x 6 - hp_ex06_x 1) := rfl
  have hom3 : 0 < omega3 hp_ex06_x := by
    simp [omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex06_x]; norm_num
  have hom4 : 0 < omega4 hp_ex06_x := by
    simp [omega4, oblX0, oblX2, oblX6, vol3, det24, hp_ex06_x]; norm_num
  have hom5 : 0 < omega5 hp_ex06_x := by
    simp [omega5, oblX0, oblX2, oblX6, vol3, det24, hp_ex06_x]; norm_num
  have hΔ : 0 ≤ Delta24 hp_ex06_x := by
    rw [Delta24]
    have e3 : omega3 hp_ex06_x = 865132819 / 27549696 := by
      simp [omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex06_x]; norm_num
    have e4 : omega4 hp_ex06_x = 175799 / 102925 := by
      simp [omega4, oblX0, oblX2, oblX6, vol3, det24, hp_ex06_x]; norm_num
    have e5 : omega5 hp_ex06_x = 628294735282987279 / 109220841105288331 := by
      simp [omega5, oblX0, oblX2, oblX6, vol3, det24, hp_ex06_x]; norm_num
    rw [e3, e4, e5]; norm_num
  have hb3 : 1 < oblX2 hp_ex06_x 3 := by
    simp [oblX2, vol3, det24, hp_ex06_x]; norm_num
  have h4 : ⟪hp_ex06_F.N 4, hp_ex06_x 3 - hp_ex06_x 2⟫ < 0 := by
    simp [hp_ex06_F, hp_ex06_N, hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  refine ⟨hp_ex06_x, hp_ex06_F, ⟨hom3, hom4, hom5, hΔ⟩, ?_, hb3, ?_, ?_, ?_, ?_, h4, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
      · simp [hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex06_F, hp_ex06_N, hp_ex06_x,
      PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [oblX6, vol3, det24, hp_ex06_x]; norm_num
  · simp [oblX0, vol3, det24, hp_ex06_x]; norm_num
  · simp [oblX2, vol3, det24, hp_ex06_x]; norm_num
  · simp [C164K, Fibre236.h236, omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex06_x,
      PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · refine ⟨?_, ?_⟩
    · simp [a2w4, faceV3L4, a236Seg, hp_ex06_F, hp_ex06_N, hp_ex06_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · simp [hp_E1, hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · refine hp_wallE_0536_of_tie_and_apex hp_ex06_F hb3 h4 ⟨0, ?_, ?_⟩ ?_
    · have hr0 : cell0536.r 0 = 0 := rfl
      have hr1 : cell0536.r (0 + 1) = 6 := rfl
      rw [hr0, hr1]
      simp [hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · have hr0 : cell0536.r 0 = 0 := rfl
      have hr1 : cell0536.r (0 + 1) = 6 := rfl
      rw [hr0, hr1]
      simp [hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · intro a m σ hma hma1 hσ
      have hm4_val : faceV3L4 hp_ex06_F = 528047 / 667409 := by
        simp [faceV3L4, hp_ex06_F, hp_ex06_N, hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]
        norm_num
      have hom3_val : omega3 hp_ex06_x = 865132819 / 27549696 := by
        simp [omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex06_x]; norm_num
      have hs_val : cellRimScalar cell0536 2 0 3 1 hp_ex06_x =
          -279129437143504875 / 865579069993910272 := by
        rw [cellRimScalar, hp_z23]
        simp [cell0536, Cell0234.c0536, Cell0234.U0536, Split.det3, hp_ex06_x]; norm_num
      rw [a2w4, hm4_val, a2u, hom3_val]
      simp only [hs_val]
      dsimp only [cell0536] at a m hma hma1 ⊢
      rcases (show ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 from by decide) a with rfl | rfl | rfl | rfl <;>
        rcases (show ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 from by decide) m with rfl | rfl | rfl | rfl <;>
        rcases hσ with rfl | rfl <;>
        (try (exfalso; exact hma (by decide))) <;> (try (exfalso; exact hma1 (by decide)))
      · right; refine ⟨⟨0, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, cell0536, Cell0234.c0536, a236Seg, hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · right; refine ⟨⟨1, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, cell0536, Cell0234.c0536, a236Seg, hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · left; refine ⟨⟨2, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); (try rw [hp_c0536_2]); (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      · left; refine ⟨⟨2, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); (try rw [hp_c0536_2]); (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      · right; refine ⟨⟨1, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, cell0536, Cell0234.c0536, a236Seg, hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · right; refine ⟨⟨1, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, cell0536, Cell0234.c0536, a236Seg, hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · left; refine ⟨⟨0, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); (try rw [hp_c0536_2]); (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      · left; refine ⟨⟨0, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); (try rw [hp_c0536_2]); (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      · left; refine ⟨⟨1, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); (try rw [hp_c0536_2]); (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      · left; refine ⟨⟨1, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); (try rw [hp_c0536_2]); (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      · right; refine ⟨⟨0, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, cell0536, Cell0234.c0536, a236Seg, hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · right; refine ⟨⟨0, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, cell0536, Cell0234.c0536, a236Seg, hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · right; refine ⟨⟨0, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, cell0536, Cell0234.c0536, a236Seg, hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · right; refine ⟨⟨0, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, cell0536, Cell0234.c0536, a236Seg, hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · left; refine ⟨⟨1, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); (try rw [hp_c0536_2]); (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      · left; refine ⟨⟨1, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); (try rw [hp_c0536_2]); (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · simp [hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-! ## Counterexample 2: `PersistTie (5, 0)` (`hp_persistTie_50_counterexample`) -/

noncomputable def hp_ex50_x : Fin 7 → ℝ³ := ![
  !₂[167/64, 71/64, 63/64],
  !₂[-93/64, 65/64, -21/32],
  !₂[-109/64, 3/4, -17/64],
  !₂[-15/32, -31/32, -5/64],
  !₂[-5/64, -43/64, -1581899/1940544],
  !₂[-6721/32768, -55671/65536, 102037/65536],
  !₂[-109/64, 29/64, -41/32]
]

noncomputable def hp_ex50_N : Fin 9 → ℝ³ := ![
  !₂[-1935/4096, 2045/1024, 1081/1024],
  !₂[885/1024, 545/256, -579/256],
  !₂[-11133075/4194304, 6278225/1048576, 15594575/2097152],
  !₂[114701917/62097408, -166656809/62097408, -209/2048],
  !₂[59089501/20699136, 17301661/10349568, -1515/256],
  !₂[-395/1024, 65/256, -19/256],
  !₂[-5940537/2097152, -8258067/4194304, 2518123/4194304],
  !₂[-3689/2048, -5135/4096, 1501/4096],
  !₂[-85797131/124194816, -171361151/124194816, -59/64]
]

noncomputable def hp_ex50_F : S0xFac 9 s0x_S24 hp_ex50_x where
  f t p := ⟪hp_ex50_N t, p⟫ +
    (![-530047/262144, -156667/65536, -1888708825/268435456,
       -6923350093/3974234112, -511942401/147193856, -56827/65536,
       -855841759/268435456, -532205/262144, -3442691443/1987117056] : Fin 9 → ℝ) t
  N := hp_ex50_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [hp_ex50_N, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [hp_ex50_N, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

set_option maxHeartbeats 800000 in
/-- **HP3 (`PersistTie (5, 0)` counterexample):** `hp_ex50_x, hp_ex50_F` satisfy all Task HP
hypotheses and `PersistTie (5, 0)`, yet `WallE_cell0536_t7_32_62` AND `Crown_06(x 4 - x 3)` both hold. -/
theorem hp_persistTie_50_counterexample :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ 1 < oblX2 x 3 ∧ 0 < ⟪F.N 3, a2u x⟫ ∧
      oblX6 x 3 < oblX6 x 4 ∧ oblX0 x 3 < oblX0 x 4 ∧ oblX2 x 4 < oblX2 x 3 ∧
      ⟪F.N 4, x 3 - x 2⟫ < 0 ∧ C164K x ≤ 0 ∧
      (⟪x 5, a2w4 x F⟫ = ⟪x 0, a2w4 x F⟫ ∧ ⟪x 5, hp_E1 x⟫ = ⟪x 0, hp_E1 x⟫) ∧
      WallE_cell0536_t7_32_62 x F ∧
      (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤ min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫) := by
  have hom3 : 0 < omega3 hp_ex50_x := by
    simp [omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex50_x]; norm_num
  have hom4 : 0 < omega4 hp_ex50_x := by
    simp [omega4, oblX0, oblX2, oblX6, vol3, det24, hp_ex50_x]; norm_num
  have hom5 : 0 < omega5 hp_ex50_x := by
    simp [omega5, oblX0, oblX2, oblX6, vol3, det24, hp_ex50_x]; norm_num
  have hΔ : 0 ≤ Delta24 hp_ex50_x := by
    rw [Delta24]
    have e3 : omega3 hp_ex50_x = 1791485 / 242868 := by
      simp [omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex50_x]; norm_num
    have e4 : omega4 hp_ex50_x = 2298054745 / 1354360996 := by
      simp [omega4, oblX0, oblX2, oblX6, vol3, det24, hp_ex50_x]; norm_num
    have e5 : omega5 hp_ex50_x = 3588184 / 965343 := by
      simp [omega5, oblX0, oblX2, oblX6, vol3, det24, hp_ex50_x]; norm_num
    -- verify numerically via simp on oblX directly:
    rw [e3, e4, e5]; norm_num
  have hb3 : 1 < oblX2 hp_ex50_x 3 := by
    simp [oblX2, vol3, det24, hp_ex50_x]; norm_num
  have h4 : ⟪hp_ex50_F.N 4, hp_ex50_x 3 - hp_ex50_x 2⟫ < 0 := by
    simp [hp_ex50_F, hp_ex50_N, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  refine ⟨hp_ex50_x, hp_ex50_F, ⟨hom3, hom4, hom5, hΔ⟩, ?_, hb3, ?_, ?_, ?_, ?_, h4, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
      · simp [hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex50_F, hp_ex50_N, hp_ex50_x,
      PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [oblX6, vol3, det24, hp_ex50_x]; norm_num
  · simp [oblX0, vol3, det24, hp_ex50_x]; norm_num
  · simp [oblX2, vol3, det24, hp_ex50_x]; norm_num
  · simp [C164K, Fibre236.h236, omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex50_x,
      PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · refine ⟨?_, ?_⟩
    · simp [a2w4, faceV3L4, a236Seg, hp_ex50_F, hp_ex50_N, hp_ex50_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · simp [hp_E1, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · refine hp_wallE_0536_of_tie_and_apex hp_ex50_F hb3 h4 ⟨3, ?_, ?_⟩ ?_
    · have hr3 : cell0536.r 3 = 5 := rfl
      have hr0 : cell0536.r (3 + 1) = 0 := rfl
      rw [hr3, hr0]
      simp [hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · have hr3 : cell0536.r 3 = 5 := rfl
      have hr0 : cell0536.r (3 + 1) = 0 := rfl
      rw [hr3, hr0]
      simp [hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · intro a m σ hma hma1 hσ
      have hm4_val : faceV3L4 hp_ex50_F = 5905407 / 76826101 := by
        simp [faceV3L4, hp_ex50_F, hp_ex50_N, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]
        norm_num
      have hom3_val : omega3 hp_ex50_x = 1791485 / 242868 := by
        simp [omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex50_x]; norm_num
      have hs_val : cellRimScalar cell0536 2 0 3 1 hp_ex50_x =
          -3368081725 / 268435456 := by
        rw [cellRimScalar, hp_z23]
        simp [cell0536, Cell0234.c0536, Cell0234.U0536, Split.det3, hp_ex50_x]; norm_num
      rw [a2w4, hm4_val, a2u, hom3_val]
      simp only [hs_val]
      dsimp only [cell0536] at a m hma hma1 ⊢
      rcases (show ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 from by decide) a with rfl | rfl | rfl | rfl <;>
        rcases (show ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 from by decide) m with rfl | rfl | rfl | rfl <;>
        rcases hσ with rfl | rfl <;>
        (try (exfalso; exact hma (by decide))) <;> (try (exfalso; exact hma1 (by decide)))
      · left; refine ⟨⟨3, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); (try rw [hp_c0536_2]); (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex50_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      · left; refine ⟨⟨3, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); (try rw [hp_c0536_2]); (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex50_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      · right; refine ⟨⟨0, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, cell0536, Cell0234.c0536, a236Seg, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · right; refine ⟨⟨0, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, cell0536, Cell0234.c0536, a236Seg, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · right; refine ⟨⟨1, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, Cell0234.c0536, a236Seg, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · right; refine ⟨⟨3, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, Cell0234.c0536, a236Seg, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · left; refine ⟨⟨0, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); (try rw [hp_c0536_2]); (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex50_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      · left; refine ⟨⟨0, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); (try rw [hp_c0536_2]); (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex50_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      · right; refine ⟨⟨1, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, Cell0234.c0536, a236Seg, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · right; refine ⟨⟨3, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, Cell0234.c0536, a236Seg, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · left; refine ⟨⟨0, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); rw [hp_c0536_2]; (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex50_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      · left; refine ⟨⟨0, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); rw [hp_c0536_2]; (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex50_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      · right; refine ⟨⟨0, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, Cell0234.c0536, a236Seg, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · right; refine ⟨⟨2, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp [dForm, cell0536, Cell0234.c0536, a236Seg, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; (try rw [ite_eq_left (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); (try rw [ite_eq_right (by dsimp [cell0536, Cell0234.c0536, ZMod]; decide)]); norm_num)
      · left; refine ⟨⟨1, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); (try rw [hp_c0536_2]); (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex50_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      · left; refine ⟨⟨1, by dsimp [cell0536, Cell0234.c0536, ZMod]; decide⟩, ?_, ?_⟩ <;>
          (simp only [hForm]; (try rw [hp_c0536_0]); (try rw [hp_c0536_1]); (try rw [hp_c0536_2]); (try rw [hp_c0536_3]); simp [Cell0234.c0536, a236Seg, hp_ex50_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · simp [hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-! ## Refutation of `hp_tieWR_close` -/

/-- **Combined Task HP result (`hp_tieWR_close_false`):** the conjectured closure
`hp_PersistTie x F ∨ hp_TriplePt x F → ¬ WallE_cell0536_t7_32_62 x F ∨ ¬ Crown_06(x 4 - x 3)`
is **FALSE** under the stated hypotheses. -/
theorem hp_tieWR_close_false :
    ¬ (∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
        CbarIn x → H24K.SAT.OB1 x → 1 < oblX2 x 3 → 0 < ⟪F.N 3, a2u x⟫ →
        oblX6 x 3 < oblX6 x 4 → oblX0 x 3 < oblX0 x 4 → oblX2 x 4 < oblX2 x 3 →
        ⟪F.N 4, x 3 - x 2⟫ < 0 → C164K x ≤ 0 →
        hp_PersistTie x F ∨ hp_TriplePt x F →
        ¬ WallE_cell0536_t7_32_62 x F ∨
          ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
             min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫)) := by
  intro h
  obtain ⟨x, F, hC, hOB1, hb3, hN3, hc34, ha34, hb43, h4, hK, h06, hW, hc06⟩ :=
    hp_persistTie_06_counterexample
  rcases h x F hC hOB1 hb3 hN3 hc34 ha34 hb43 h4 hK
      (Or.inl (Or.inl h06)) with hNW | hNC
  · exact hNW hW
  · exact hNC hc06

end Minimality.T24.Cell
