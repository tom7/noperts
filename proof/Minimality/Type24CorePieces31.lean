module

public import Minimality.Type24CorePieces30

/-!
# Type 24 Core Pieces 31 (Task HQ)

Analysis of the persistent `w₄` ties (`hp_PersistTie`) and `hp_TriplePt` on the Task HQ
residue (`CbarIn x`, `H24K.SAT.OB1 x`, `1 < b3`, `0 < ⟪F.N 3, a2u x⟫`, `c3 < c4`, `a3 < a4`,
`b4 < b3`, `⟪F.N 4, x 3 - x 2⟫ < 0`, `C164K x ≤ 0`, **`A236E x F`**, **`FaceUCrownE0W x F`**).

Main results:
1. **Part (1) on Task HP counterexamples (`hp_ex06` and `hp_ex50`):**
   - `hq_ex06_not_a236E`: `¬ A236E hp_ex06_x hp_ex06_F` (`A236Piece ![x 5 - x 0, x 3 - x 0]` holds
     at `l = 439/500`).
   - `hq_ex06_not_faceUCrownE0W`: `¬ FaceUCrownE0W hp_ex06_x hp_ex06_F` (`FaceUHigh` fails at
     `⟪x 1 - x 0, a2u x⟫ > 0`).
   - `hq_ex50_not_a236E`: `¬ A236E hp_ex50_x hp_ex50_F` (`A236Piece ![x 1 - x 0]` holds at `l = 4/5`).
   - `hq_ex50_faceUCrownE0W`: `FaceUCrownE0W hp_ex50_x hp_ex50_F` holds (`z₀ = z₅` at `a2u`,
     `a2w4`, and `E₀` breaks `CpDepthOK` and `Rim5OK`).
2. **Part (2) (`hp_TriplePt` and `PersistTie (0, 6)` gap):**
   - `hq_triplePt_not_crown`: `hp_TriplePt x F → ¬ Crown_06 (x 4 - x 3)` (since `z₄ = z₀` at
     `x 4 - x 3`).
   - `hq_persistTie_06_gap`: exact rational configuration `(hq_ex06_x, hq_ex06_F)` satisfying ALL
     Task HQ hypotheses (including `A236E` and `FaceUCrownE0W`), `hp_PersistTie`, `Crown_06 (x 4 - x 3)`,
     `WallE_cell0536_t7_32_62`, `WallE_cellA0_t2_20_50`, AND `WallE_cellB0_t2_20_50`, while
     `WallE_cell0536_t4_40_46` (in `OB1CloseWalls`) fails there.
   - `hq_tieWR_close_false`: the conjectured closure implication `hq_tieWR_close` under Task HQ
     hypotheses is **FALSE**.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Split

variable {x : Fin 7 → ℝ³}

/-! ## Part (1): `A236E` and `FaceUCrownE0W` on `hp_ex06` and `hp_ex50` -/

/-- `A236E` fails on `hp_ex06`: `A236Piece ![hp_ex06_x 5 - hp_ex06_x 0, hp_ex06_x 3 - hp_ex06_x 0]`
holds at interior point `l = 439 / 500` on `[E₀, E₁]`. -/
theorem hq_ex06_not_a236E : ¬ A236E hp_ex06_x hp_ex06_F := by
  intro hE
  apply hE.2.2.1
  rw [A236Piece, segLet_iff]
  refine ⟨439 / 500, by norm_num, by norm_num, fun i => ?_⟩
  rcases i with i | i
  · fin_cases i <;>
      (simp [a236Fac, hp_ex06_F, hp_ex06_N, hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · fin_cases i <;>
      (simp [hp_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)

/-- `FaceUCrownE0W` fails on `hp_ex06` because both `⟪x 5 - x 0, a2u x⟫ > 0` and
`⟪x 3 - x 0, a2u x⟫ > 0`, violating `FaceUHigh`. -/
theorem hq_ex06_not_faceUCrownE0W : ¬ FaceUCrownE0W hp_ex06_x hp_ex06_F := by
  intro hW
  rcases hW.1.1.1.2.1 with h5 | h3
  · have hpos : 0 < ⟪hp_ex06_x 5 - hp_ex06_x 0, a2u hp_ex06_x⟫ := by
      simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex06_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    linarith
  · have hpos : 0 < ⟪hp_ex06_x 3 - hp_ex06_x 0, a2u hp_ex06_x⟫ := by
      simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex06_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    linarith

/-- `A236E` fails on `hp_ex50`: `A236Piece ![hp_ex50_x 1 - hp_ex50_x 0]` holds at `l = 4 / 5`. -/
theorem hq_ex50_not_a236E : ¬ A236E hp_ex50_x hp_ex50_F := by
  intro hE
  apply hE.1
  rw [A236Piece, segLet_iff]
  refine ⟨4 / 5, by norm_num, by norm_num, fun i => ?_⟩
  rcases i with i | i
  · fin_cases i <;>
      (simp [a236Fac, hp_ex50_F, hp_ex50_N, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · fin_cases i
    simp [hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

set_option maxHeartbeats 600000 in
/-- `FaceUCrownE0W` holds on `hp_ex50`: `FaceUHigh` holds (with `b₃ ≤ b₅`) and `z₀ = z₅` at
`a2u`, `a2w4`, and `E₀`. -/
theorem hq_ex50_faceUCrownE0W : FaceUCrownE0W hp_ex50_x hp_ex50_F := by
  have hz05_u : ⟪hp_ex50_x 0, a2u hp_ex50_x⟫ = ⟪hp_ex50_x 5, a2u hp_ex50_x⟫ := by
    simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex50_x,
      PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hz05_w4 : ⟪hp_ex50_x 0, a2w4 hp_ex50_x hp_ex50_F⟫ =
      ⟪hp_ex50_x 5, a2w4 hp_ex50_x hp_ex50_F⟫ := by
    simp [a2w4, faceV3L4, a236Seg, hp_ex50_F, hp_ex50_N, hp_ex50_x,
      PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hz05_E0 : ⟪hp_ex50_x 0, hp_ex50_x 3 - hp_ex50_x 2⟫ =
      ⟪hp_ex50_x 5, hp_ex50_x 3 - hp_ex50_x 2⟫ := by
    simp [hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have h4 : ⟪hp_ex50_F.N 4, hp_ex50_x 3 - hp_ex50_x 2⟫ < 0 := by
    simp [hp_ex50_F, hp_ex50_N, hp_ex50_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex50_x,
      PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · left; rw [inner_sub_left, hz05_u, sub_self]
  · left; rw [inner_sub_left, hz05_u, sub_self]
  · left; simp [oblX2, vol3, det24, hp_ex50_x]; norm_num
  · right; simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex50_x,
      PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · left; simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hp_ex50_x,
      PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · intro hc; exact hc.2.2.2.1 hz05_u
  · rintro ⟨h04, _⟩; linarith
  · rintro ⟨_, h04, _⟩; linarith
  · rintro ⟨_, hc⟩; exact hc.2.2.2.1 hz05_w4
  · rintro ⟨_, hr⟩; exact hr.2.2.2.2.1 hz05_E0

/-! ## Part (2): `hp_TriplePt` closes via `¬ Crown_06`, while `PersistTie (0, 6)` is a genuine gap -/

/-- Under `hp_TriplePt x F`, `Crown_06 (x 4 - x 3)` is impossible because `⟪x 4, x 4 - x 3⟫ = ⟪x 0, x 4 - x 3⟫`. -/
theorem hq_triplePt_not_crown (F : S0xFac 9 s0x_S24 x) (hT : hp_TriplePt x F) :
    ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ < min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫) := by
  intro hc
  have h1 : ⟪x 4, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hc (min_le_left _ _))
  linarith [hT.2.2.1]

/-- Exact rational `PersistTie (0, 6)` gap configuration satisfying all Task HQ hypotheses. -/
noncomputable def hq_ex06_x : Fin 7 → ℝ³ := ![
  !₂[-12423/8192, -325/4096, 9145/8192],
  !₂[-23/32, 35/32, -7/32],
  !₂[-1/4, 31/32, -7/32],
  !₂[21/16, 19/32, 15/32],
  !₂[-19/32, 37/32, 1608581/2419152],
  !₂[5/4, 3/8, 17/32],
  !₂[-21/32, 43/32, -1/16]
]

noncomputable def hq_ex06_N : Fin 9 → ℝ³ := ![
  !₂[-10937/65536, -164055/262144, -85145/131072],
  !₂[-67773/131072, 54549/262144, -8265/65536],
  !₂[-1739/262144, -96747/32768, -609253/262144],
  !₂[204913843/412868608, 70130815/103217152, 23547/8192],
  !₂[-5378387879/6605897728, 4620421665/6605897728, 32799/131072],
  !₂[5/256, 75/1024, -1/8],
  !₂[65/512, -9/64, -187/512],
  !₂[81/256, 67/128, -111/256],
  !₂[11507875/25804288, 36098555/25804288, 165/512]
]

noncomputable def hq_ex06_F : S0xFac 9 s0x_S24 hq_ex06_x where
  f t p := ⟪hq_ex06_N t, p⟫ +
    (![3543691/8388608, -5258193/8388608, 19714573/8388608, -31737502141/13211795456,
       -77079550863/52847181824, -3061/32768, 1443/16384, -4283/8192,
       -323485205/206434304] : Fin 9 → ℝ) t
  N := hq_ex06_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

private lemma hq_c0536_0 : Cell0234.c0536 (0 + 1) = 6 := by decide
private lemma hq_c0536_1 : Cell0234.c0536 (1 + 1) = 3 := by decide
private lemma hq_c0536_2 : Cell0234.c0536 (2 + 1) = 5 := by decide
private lemma hq_c0536_3 : Cell0234.c0536 (3 + 1) = 0 := by decide

private lemma hq_neg_segLet_of_single {ι : Type*} [Fintype ι] {n : ι → ℝ³} {E0 E1 : ℝ³}
    (i : ι) (h0 : ⟪n i, E0⟫ ≤ 0) (h1 : ⟪n i, E1⟫ ≤ 0) : ¬ SegLet n E0 E1 := by
  intro h
  rcases h.1 i with ha | hb <;> linarith

private lemma hq_neg_segLet_of_pair {ι : Type*} [Fintype ι] {n : ι → ℝ³} {E0 E1 : ℝ³}
    (i j : ι) (hi0 : ⟪n i, E0⟫ ≤ 0) (hj1 : ⟪n j, E1⟫ ≤ 0)
    (hi1 : 0 < ⟪n i, E1⟫) (hj0 : 0 < ⟪n j, E0⟫)
    (hc : 0 ≤ ⟪n i, E0⟫ * ⟪n j, E1⟫ - ⟪n i, E1⟫ * ⟪n j, E0⟫) : ¬ SegLet n E0 E1 := by
  intro h
  have := h.2 i j hi0 hj1 hi1 hj0
  linarith

private lemma hq_ex06_A236E : A236E hq_ex06_x hq_ex06_F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hq_neg_segLet_of_single (Sum.inr 0)
      (by simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      (by simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · exact hq_neg_segLet_of_single (Sum.inr 1)
      (by simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      (by simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · exact hq_neg_segLet_of_pair (Sum.inl 0) (Sum.inr 0)
      (by simp [a236Fac, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      (by simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      (by simp [a236Fac, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      (by simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      (by simp [a236Fac, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · exact hq_neg_segLet_of_pair (Sum.inl 0) (Sum.inr 1)
      (by simp [a236Fac, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      (by simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      (by simp [a236Fac, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      (by simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      (by simp [a236Fac, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · exact hq_neg_segLet_of_single (Sum.inr 1)
      (by simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      (by simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · exact hq_neg_segLet_of_single (Sum.inr 2)
      (by simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      (by simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)

private lemma hq_ex06_tie06 :
    ⟪hq_ex06_x 0, a2w4 hq_ex06_x hq_ex06_F⟫ = ⟪hq_ex06_x 6, a2w4 hq_ex06_x hq_ex06_F⟫ ∧
    ⟪hq_ex06_x 0, hp_E1 hq_ex06_x⟫ = ⟪hq_ex06_x 6, hp_E1 hq_ex06_x⟫ := by
  constructor
  · simp [a2w4, faceV3L4, a236Seg, hq_ex06_F, hq_ex06_N, hq_ex06_x,
      PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hp_E1, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

set_option maxHeartbeats 800000 in
private lemma hq_ex06_w0536 : WallE_cell0536_t7_32_62 hq_ex06_x hq_ex06_F := by
  have hz06_E0 : ⟪hq_ex06_x 0, hq_ex06_x 3 - hq_ex06_x 2⟫ =
      ⟪hq_ex06_x 6, hq_ex06_x 3 - hq_ex06_x 2⟫ := by
    simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hz06_E1 : ⟪hq_ex06_x 0, hq_ex06_x 6 - hq_ex06_x 2⟫ =
      ⟪hq_ex06_x 6, hq_ex06_x 6 - hq_ex06_x 2⟫ := hq_ex06_tie06.2
  have hs_val : cellRimScalar cell0536 2 0 3 1 hq_ex06_x = -4451449 / 8388608 := by
    rw [cellRimScalar, if_pos (by decide), show (2 + 1 : ZMod cell0536.k) = 3 by decide]
    simp [cell0536, Cell0234.c0536, Split.det3, hq_ex06_x]; norm_num
  constructor
  · intro i0 L
    simp only [wall_cell0536_t7_32_62, cellWallOf]
    dsimp only [cell0536] at i0 ⊢
    exact hq_neg_segLet_of_single (Sum.inr (0 : ZMod 4))
      (by simp only [Sum.elim_inr, rForm, hq_c0536_0]; split_ifs <;>
            (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num))
      (by simp only [Sum.elim_inr, rForm, hq_c0536_0]; split_ifs <;>
            (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num))
  · intro a m σ hma hma1 hσ
    have hcr : cell0536.r = Cell0234.c0536 := rfl
    simp only [wall_cell0536_t7_32_62, cellWallOf, hs_val, hcr]
    dsimp only [cell0536] at a m hma hma1 ⊢
    rcases (show ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 from by decide) a with rfl | rfl | rfl | rfl <;>
      rcases (show ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 from by decide) m with rfl | rfl | rfl | rfl <;>
      rcases hσ with rfl | rfl <;>
      (try (exfalso; exact hma (by decide))) <;> (try (exfalso; exact hma1 (by decide)))
    · exact hq_neg_segLet_of_pair (Sum.inl ⟨2, by decide⟩) (Sum.inr (Sum.inr ⟨3, by decide⟩))
        (by dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
        (by dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))
        (by dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
        (by dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))
        (by dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc1 hc2 <;> first | (simp [Cell0234.c0536, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; first | (revert hc1; dsimp [ZMod]; decide) | (revert hc2; dsimp [ZMod]; decide)))
    · exact hq_neg_segLet_of_pair (Sum.inr (Sum.inr ⟨1, by decide⟩)) (Sum.inl ⟨0, by decide⟩)
        (by dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))
        (by dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
        (by dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))
        (by dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
        (by dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc1 hc2 <;> first | (simp [Cell0234.c0536, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; first | (revert hc1; dsimp [ZMod]; decide) | (revert hc2; dsimp [ZMod]; decide)))
    · exact hq_neg_segLet_of_pair (Sum.inl ⟨2, by decide⟩) (Sum.inr (Sum.inr ⟨2, by decide⟩))
        (by dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
        (by dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))
        (by dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
        (by dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))
        (by dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc1 hc2 <;> first | (simp [Cell0234.c0536, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; first | (revert hc1; dsimp [ZMod]; decide) | (revert hc2; dsimp [ZMod]; decide)))
    · exact hq_neg_segLet_of_pair (Sum.inr (Sum.inr ⟨1, by decide⟩)) (Sum.inr (Sum.inr ⟨0, by decide⟩))
        (by dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))
        (by dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))
        (by dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))
        (by dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))
        (by dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))
    all_goals first
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inr ⟨0, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inr ⟨1, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))); done)
      | ((have hm : _ ≠ _ := by decide
          refine hq_neg_segLet_of_single (Sum.inr (Sum.inr ⟨2, hm⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))); done)
      | ((have hm : _ ≠ _ := by decide
          refine hq_neg_segLet_of_single (Sum.inr (Sum.inr ⟨3, hm⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp only [Sum.elim_inr, Sum.elim_inl, dForm]; split_ifs with hc <;> first | (simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inl ⟨0, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hForm, Cell0234.c0536, hq_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inl ⟨1, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hForm, Cell0234.c0536, hq_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inl ⟨2, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hForm, Cell0234.c0536, hq_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inl ⟨3, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hForm, Cell0234.c0536, hq_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)
      | ((refine hq_neg_segLet_of_single (Sum.inl ⟨0, by decide⟩) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)
      | ((refine hq_neg_segLet_of_single (Sum.inl ⟨1, by decide⟩) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)
      | ((refine hq_neg_segLet_of_single (Sum.inl ⟨2, by decide⟩) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)

private lemma hq_ex06_wA0 : WallE_cellA0_t2_20_50 hq_ex06_x hq_ex06_F := by
  have hf20 : ⟪-hq_ex06_F.N 8, hq_ex06_x 2 - hq_ex06_x 0⟫ ≤ 0 := by
    simp [hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hf21 : ⟪-hq_ex06_F.N 8, hq_ex06_x 5 - hq_ex06_x 0⟫ ≤ 0 := by
    simp [hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  refine ⟨fun i0 L => ?_, fun a m σ _ _ _ => ?_⟩
  · simp only [wall_cellA0_t2_20_50, cellWallOf]
    exact hq_neg_segLet_of_single (Sum.inl ⟨2, by decide⟩) hf20 hf21
  · simp only [wall_cellA0_t2_20_50, cellWallOf]
    exact hq_neg_segLet_of_single (Sum.inl ⟨2, by decide⟩) hf20 hf21

set_option maxHeartbeats 1200000 in
private lemma hq_ex06_wB0 : WallE_cellB0_t2_20_50 hq_ex06_x hq_ex06_F := by
  have hs_val : cellRimScalar cellB0 0 5 5 0 hq_ex06_x = -1125693 / 4194304 := by
    rw [cellRimScalar, if_pos (by decide), show (0 + 1 : ZMod cellB0.k) = 1 by decide]
    simp [cellB0, SF.cB, Split.det3, hq_ex06_x]; norm_num
  constructor
  · intro i0 L
    simp only [wall_cellB0_t2_20_50, cellWallOf]
    dsimp only [cellB0] at i0 ⊢
    by_cases hL : L < 6
    · rcases (show ∀ x : ZMod 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 from by decide) i0 with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        interval_cases L <;>
        first
        | ((refine hq_neg_segLet_of_single (Sum.inr 0) ?_ ?_ <;>
            (simp [rForm, SF.cB, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; first | (split_ifs with hc <;> first | (norm_num; done) | (exfalso; revert hc; decide)) | (norm_num; done))); done)
        | ((refine hq_neg_segLet_of_single (Sum.inr 1) ?_ ?_ <;>
            (simp [rForm, SF.cB, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; first | (split_ifs with hc <;> first | (norm_num; done) | (exfalso; revert hc; decide)) | (norm_num; done))); done)
        | ((refine hq_neg_segLet_of_single (Sum.inr 2) ?_ ?_ <;>
            (simp [rForm, SF.cB, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; first | (split_ifs with hc <;> first | (norm_num; done) | (exfalso; revert hc; decide)) | (norm_num; done))); done)
        | ((refine hq_neg_segLet_of_single (Sum.inr 3) ?_ ?_ <;>
            (simp [rForm, SF.cB, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; first | (split_ifs with hc <;> first | (norm_num; done) | (exfalso; revert hc; decide)) | (norm_num; done))); done)
        | ((refine hq_neg_segLet_of_single (Sum.inr 4) ?_ ?_ <;>
            (simp [rForm, SF.cB, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; first | (split_ifs with hc <;> first | (norm_num; done) | (exfalso; revert hc; decide)) | (norm_num; done))); done)
        | ((refine hq_neg_segLet_of_single (Sum.inr 5) ?_ ?_ <;>
            (simp [rForm, SF.cB, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; first | (split_ifs with hc <;> first | (norm_num; done) | (exfalso; revert hc; decide)) | (norm_num; done))); done)
    · push_neg at hL
      have hj5 : ((5 - i0 : ZMod 6).val) < L :=
        lt_of_lt_of_le (ZMod.val_lt (5 - i0)) hL
      refine hq_neg_segLet_of_single (Sum.inr (5 : ZMod 6)) ?_ ?_ <;>
        (simp only [Sum.elim_inr, rForm, if_pos hj5];
         rw [show (5 + 1 : ZMod 6) = 0 by decide];
         simp [SF.cB, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · intro a m σ hma hma1 hσ
    have hBr : cellB0.r = SF.cB := rfl
    simp only [wall_cellB0_t2_20_50, cellWallOf, hs_val, hBr]
    dsimp only [cellB0] at a m hma hma1 ⊢
    rcases (show ∀ x : ZMod 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 from by decide) a with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (show ∀ x : ZMod 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 from by decide) m with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hσ with rfl | rfl <;>
      (try (exfalso; exact hma (by decide))) <;> (try (exfalso; exact hma1 (by decide))) <;>
      first
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inr ⟨0, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, dForm, SF.cB, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; split_ifs with hc <;> first | (norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inr ⟨1, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, dForm, SF.cB, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; split_ifs with hc <;> first | (norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inr ⟨2, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, dForm, SF.cB, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; split_ifs with hc <;> first | (norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inr ⟨3, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, dForm, SF.cB, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; split_ifs with hc <;> first | (norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inr ⟨4, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, dForm, SF.cB, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; split_ifs with hc <;> first | (norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inr ⟨5, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, dForm, SF.cB, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; split_ifs with hc <;> first | (norm_num; done) | (exfalso; revert hc; dsimp [ZMod]; decide))); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inl ⟨0, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hForm, SF.cB, hq_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inl ⟨1, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hForm, SF.cB, hq_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inl ⟨2, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hForm, SF.cB, hq_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inl ⟨3, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hForm, SF.cB, hq_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inl ⟨4, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hForm, SF.cB, hq_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)
      | ((refine hq_neg_segLet_of_single (Sum.inr (Sum.inl ⟨5, by decide⟩)) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inr, Sum.elim_inl, hForm, SF.cB, hq_ex06_x, cross, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)
      | ((refine hq_neg_segLet_of_single (Sum.inl ⟨0, by decide⟩) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inl, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)
      | ((refine hq_neg_segLet_of_single (Sum.inl ⟨1, by decide⟩) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inl, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)
      | ((refine hq_neg_segLet_of_single (Sum.inl ⟨2, by decide⟩) ?_ ?_ <;>
          (dsimp only [Sum.elim]; simp [Sum.elim_inl, hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)); done)

set_option maxHeartbeats 800000 in
/-- **Task HQ Gap (`PersistTie (0, 6)`):** `(hq_ex06_x, hq_ex06_F)` satisfies ALL Task HQ
hypotheses (`CbarIn`, `OB1`, `b3 > 1`, `0 < ⟪F.N 3, a2u⟫`, `c3 < c4`, `a3 < a4`, `b4 < b3`,
`⟪F.N 4, x 3 - x 2⟫ < 0`, `C164K ≤ 0`, `A236E`, `FaceUCrownE0W`), `hp_PersistTie`,
`WallE_cell0536_t7_32_62`, `WallE_cellA0_t2_20_50`, `WallE_cellB0_t2_20_50`, and
`Crown_06 (x 4 - x 3)`, while `WallE_cell0536_t4_40_46` fails. -/
theorem hq_persistTie_06_gap :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ 1 < oblX2 x 3 ∧ 0 < ⟪F.N 3, a2u x⟫ ∧
      oblX6 x 3 < oblX6 x 4 ∧ oblX0 x 3 < oblX0 x 4 ∧ oblX2 x 4 < oblX2 x 3 ∧
      ⟪F.N 4, x 3 - x 2⟫ < 0 ∧ C164K x ≤ 0 ∧
      A236E x F ∧ FaceUCrownE0W x F ∧
      hp_PersistTie x F ∧
      WallE_cell0536_t7_32_62 x F ∧
      WallE_cellA0_t2_20_50 x F ∧
      WallE_cellB0_t2_20_50 x F ∧
      max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ < min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫ ∧
      ¬ WallE_cell0536_t4_40_46 x F := by
  have hdet : det24 hq_ex06_x ≠ 0 := by simp [det24, vol3, hq_ex06_x]; norm_num
  have hdet_eq : det24 hq_ex06_x = vol3 (hq_ex06_x 0 - hq_ex06_x 1)
      (hq_ex06_x 2 - hq_ex06_x 1) (hq_ex06_x 6 - hq_ex06_x 1) := rfl
  have hom3 : 0 < omega3 hq_ex06_x := by
    simp [omega3, oblX0, oblX2, oblX6, vol3, det24, hq_ex06_x]; norm_num
  have hom4 : 0 < omega4 hq_ex06_x := by
    simp [omega4, oblX0, oblX2, oblX6, vol3, det24, hq_ex06_x]; norm_num
  have hom5 : 0 < omega5 hq_ex06_x := by
    simp [omega5, oblX0, oblX2, oblX6, vol3, det24, hq_ex06_x]; norm_num
  have hΔ : 0 ≤ Delta24 hq_ex06_x := by
    rw [Delta24]
    have e3 : omega3 hq_ex06_x = 1515541 / 86912 := by
      simp [omega3, oblX0, oblX2, oblX6, vol3, det24, hq_ex06_x]; norm_num
    have e4 : omega4 hq_ex06_x = 3419224305 / 1188682123 := by
      simp [omega4, oblX0, oblX2, oblX6, vol3, det24, hq_ex06_x]; norm_num
    have e5 : omega5 hq_ex06_x = 1026839 / 341091 := by
      simp [omega5, oblX0, oblX2, oblX6, vol3, det24, hq_ex06_x]; norm_num
    rw [e3, e4, e5]; norm_num
  have hb3 : 1 < oblX2 hq_ex06_x 3 := by
    simp [oblX2, vol3, det24, hq_ex06_x]; norm_num
  have h4 : ⟪hq_ex06_F.N 4, hq_ex06_x 3 - hq_ex06_x 2⟫ < 0 := by
    simp [hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have htie := hq_ex06_tie06
  have hz06_u : ⟪hq_ex06_x 0, a2u hq_ex06_x⟫ = ⟪hq_ex06_x 6, a2u hq_ex06_x⟫ := by
    simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hq_ex06_x,
      PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hz06_E0 : ⟪hq_ex06_x 0, hq_ex06_x 3 - hq_ex06_x 2⟫ =
      ⟪hq_ex06_x 6, hq_ex06_x 3 - hq_ex06_x 2⟫ := by
    simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  refine ⟨hq_ex06_x, hq_ex06_F, ⟨hom3, hom4, hom5, hΔ⟩, ?_, hb3, ?_, ?_, ?_, ?_, h4, ?_,
    hq_ex06_A236E, ?_, Or.inl htie, hq_ex06_w0536, hq_ex06_wA0, hq_ex06_wB0, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
      · simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hq_ex06_F, hq_ex06_N, hq_ex06_x,
      PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [oblX6, vol3, det24, hq_ex06_x]; norm_num
  · simp [oblX0, vol3, det24, hq_ex06_x]; norm_num
  · simp [oblX2, vol3, det24, hq_ex06_x]; norm_num
  · simp [C164K, Fibre236.h236, omega3, oblX0, oblX2, oblX6, vol3, det24, hq_ex06_x,
      PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hq_ex06_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · left; simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hq_ex06_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · left; simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hq_ex06_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · left; simp [oblX2, vol3, det24, hq_ex06_x]; norm_num
    · right; simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hq_ex06_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · left; simp [a2u, omega3, oblX0, oblX2, oblX6, vol3, det24, hq_ex06_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · intro hc; exact hc.1 hz06_u.symm
    · rintro ⟨h04, _⟩; linarith
    · rintro ⟨_, h04, _⟩; linarith
    · rintro ⟨_, hc⟩; exact hc.1 htie.1.symm
    · rintro ⟨_, hr⟩
      apply hr.2.2.2.2.2.1
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      (simp [hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · intro hW
    have hs := hW.1 1 1
    apply hs
    rw [segLet_iff]
    refine ⟨3 / 4, by norm_num, by norm_num, fun i => ?_⟩
    have hcr : cell0536.r = Cell0234.c0536 := rfl
    simp only [wall_cell0536_t4_40_46, cellWallOf, hcr]
    dsimp only [cell0536] at i ⊢
    rcases i with i | i
    · fin_cases i <;>
        (dsimp only [Sum.elim]; simp [hq_ex06_F, hq_ex06_N, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
    · rcases (show ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 from by decide) i with
        rfl | rfl | rfl | rfl <;>
        (dsimp only [Sum.elim];
         simp only [rForm];
         split_ifs with hc <;>
         first
         | ((try rw [show (0 + 1 : ZMod 4) = 1 by decide]);
            (try rw [show (1 + 1 : ZMod 4) = 2 by decide]);
            (try rw [show (2 + 1 : ZMod 4) = 3 by decide]);
            (try rw [show (3 + 1 : ZMod 4) = 0 by decide]);
            simp [Cell0234.c0536, hq_ex06_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num; done)
         | (exfalso; revert hc; dsimp [ZMod]; decide))

/-- **Combined Task HQ conclusion (`hq_tieWR_close_false`):** even after adding `A236E x F`
and `FaceUCrownE0W x F` to the Task HP hypotheses, the closure implication
`hp_PersistTie x F ∨ hp_TriplePt x F → ¬ WallE_cell0536_t7_32_62 x F ∨ ¬ WallE_cellA0_t2_20_50 x F ∨ ¬ WallE_cellB0_t2_20_50 x F ∨ ¬ Crown_06 (x 4 - x 3)`
is **FALSE** (refuted by `hq_persistTie_06_gap`). -/
theorem hq_tieWR_close_false :
    ¬ (∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
        CbarIn x → H24K.SAT.OB1 x → 1 < oblX2 x 3 → 0 < ⟪F.N 3, a2u x⟫ →
        oblX6 x 3 < oblX6 x 4 → oblX0 x 3 < oblX0 x 4 → oblX2 x 4 < oblX2 x 3 →
        ⟪F.N 4, x 3 - x 2⟫ < 0 → C164K x ≤ 0 →
        A236E x F → FaceUCrownE0W x F →
        hp_PersistTie x F ∨ hp_TriplePt x F →
        ¬ WallE_cell0536_t7_32_62 x F ∨ ¬ WallE_cellA0_t2_20_50 x F ∨
          ¬ WallE_cellB0_t2_20_50 x F ∨
          ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ < min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫)) := by
  intro h
  rcases hq_persistTie_06_gap with
    ⟨x, F, hC, hO, hb3, hN3, hc, ha, hb, h4, h164, hA, hW, hTie, hw05, hwA, hwB, hCr, _⟩
  rcases h x F hC hO hb3 hN3 hc ha hb h4 h164 hA hW (Or.inl hTie) with h1 | h2 | h3 | h4'
  · exact h1 hw05
  · exact h2 hwA
  · exact h3 hwB
  · exact h4' hCr

end Minimality.T24.Cell
