module

public import Minimality.Type24CorePieces13
public import Minimality.Type24A236S2

/-!
# Type 24 Core Pieces 14 (Task GX)

Carbon A95's `P7-S2` shape lemma and the `(2, 6)` level-chord criterion on `WallE_cellP_t7_32_36`:

- **GX1 (`Theorem P7-S2` via `rim5_pluecker`):**
  - `Q2P x w := (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 2) w`.
  - `cellRimScalar_cellP_eq`: `cellRimScalar cellP 0 2 4 1 x = oblX2 x 4 * (-det24 x)`.
  - `cellP_rimSign`: at every open `cellP` view `w`, the rim sign `ρ ∈ {1, -1}` satisfies
    `0 < ρ * (-det24 x)`.
  - `p7_S2`: at every open `cellP` view `w`, `0 ≤ Q2P x w` forces all four Pluecker
    consequences, in particular both remaining `hForm` letters
    (`0 < (-det24 x) * det3 (x 0 - x 6) (x 5 - x 2) w` for `(3, 2, -1)` and
    `0 < (-det24 x) * det3 (x 0 - x 2) (x 6 - x 4) w` for `(1, 3, +1)`).
  - `p7_S2_hForm`: at every open `cellP` view `w`, `0 < Q2P x w` (strict) is necessary and
    sufficient for both `hForm (3, 2)` and `hForm (1, 3)` to hold; `p7_S2_zero_not_strict`
    records that `Q2P x w = 0` falsifies both `hForm`s.
- **GX2 (Level-chord criterion `not_wallE_P_t7_of_levelChord26`):**
  - `p7_S2_window`: on the open `P.t7_32_36` window `pt7W x l`, `0 < Q2P x (pt7W x l)`
    forces both `hForm (3, 2)` and `hForm (1, 3)` strictly positive (via `W.v` into `CellAt`
    and `g63 = -Y + Q`, `g36 = -Z + Q`).
  - `not_wallE_P_t7_of_levelChord26`: at an interior `(2, 6)` level chord `l_star` in the
    open window, `z_2 = z_6 < min(z_0, z_4, z_5)` and `0 < Q2P x (pt7W x l_star)` close
    `WallE_cellP_t7_32_36 x F` via `not_wallE_P_t7_of_crown_crossing_32`.
  - `levelChord26_counterexample_check`: on the Task GW counterexample, `l_star = 65/72`
    lies outside `(2/3, 3/4)` (`⟪-F.N 2, pt7W x (65/72)⟫ < 0`) and fails `z_6 < z_0`
    (`z_0 = -29/144 < 5/32 = z_6`).
  - Joint rational satisfiability example for `not_wallE_P_t7_of_levelChord26` at
    `l_star = 63/68 ∈ (4/5, 1)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## GX1: `Theorem P7-S2` via `rim5_pluecker` -/

/-- Shared shape determinant `Q_2(w) := (-det24 x) * det3 (x 4 - x 6) (x 5 - x 2) w`
of the `(3, 2, -1)` and `(1, 3, +1)` apex systems on `cellP`. -/
noncomputable def Q2P (x : Fin 7 → ℝ³) (w : ℝ³) : ℝ :=
  (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 2) w

/-- `cellRimScalar cellP 0 2 4 1 x` equals `oblX2 x 4 * (-det24 x)`. -/
theorem cellRimScalar_cellP_eq (F : S0xFac 9 s0x_S24 x) :
    cellRimScalar cellP 0 2 4 1 x = oblX2 x 4 * (-det24 x) := by
  have h4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1) := by
    have h := (type24OfFac F).rep 4
    rw [sub_eq_iff_eq_add, h]; abel
  have h10 : x 1 - x 0 = -(x 0 - x 1) := by abel
  have h60 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have h40 : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1) := by
    calc x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
      _ = _ := by rw [h4]; ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring
  have hdet : Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
    simp only [det24, vol3, Split.det3, PiLp.sub_apply]; ring
  rw [cellRimScalar]
  split_ifs with hmem
  · exact absurd hmem (by decide)
  · have hr0 : cellP.r 0 = 0 := rfl
    have hr1 : cellP.r (0 + 1) = 4 := rfl
    have hr2 : cellP.r 2 = 6 := rfl
    rw [hr0, hr1, hr2, h40, h60, h10, ← hdet]
    simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    ring

/-- **Rim sign of the open cell `P`:** at every open `cellP` view `w`, the rim sign `ρ ∈ {1, -1}`
satisfies `0 < ρ * (-det24 x)`. -/
theorem cellP_rimSign (F : S0xFac 9 s0x_S24 x) {w : ℝ³}
    (hcell : CellAt F cellP.U (univ \ cellP.U) w) :
    ∃ ρ : ℝ, (ρ = 1 ∨ ρ = -1) ∧ 0 < ρ * (-det24 x) ∧
      ∀ i j : ZMod cellP.k, j ≠ i → j ≠ i + 1 →
        0 < ρ * Split.det3 (x (cellP.r (i + 1)) - x (cellP.r i))
          (x (cellP.r j) - x (cellP.r i)) w := by
  obtain ⟨ρ, hρ, hrim⟩ := rimSign_of_cell F cellP hcell
  refine ⟨ρ, hρ, ?_, hrim⟩
  have hs : 0 < ρ * cellRimScalar cellP 0 2 4 1 x :=
    cellRhoOf F cellP 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hcell hrim
  rw [cellRimScalar_cellP_eq F] at hs
  have hb4 : 0 < oblX2 x 4 := (type24OfFac F).X2_pos (v := 4) (by decide)
  have hmul : 0 < oblX2 x 4 * (ρ * (-det24 x)) := by linarith [hs]
  exact pos_of_mul_pos_right hmul hb4.le

/-- **GX1 (`Theorem P7-S2` on open `cellP` views):** at every open `cellP` view `w`,
`0 ≤ Q2P x w` (`0 ≤ (-det24 x) * det3 (x 4 - x 6) (x 5 - x 2) w`) forces all four Pluecker
consequences, in particular both remaining `hForm` letters
`0 < (-det24 x) * det3 (x 0 - x 6) (x 5 - x 2) w` and
`0 < (-det24 x) * det3 (x 0 - x 2) (x 6 - x 4) w`. -/
theorem p7_S2 (F : S0xFac 9 s0x_S24 x) {w : ℝ³}
    (hcell : CellAt F cellP.U (univ \ cellP.U) w) (hQ : 0 ≤ Q2P x w) :
    (-det24 x) * Split.det3 (x 4 - x 0) (x 5 - x 2) w < 0 ∧
      (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 0) w < 0 ∧
      0 < (-det24 x) * Split.det3 (x 0 - x 6) (x 5 - x 2) w ∧
      0 < (-det24 x) * Split.det3 (x 0 - x 2) (x 6 - x 4) w := by
  obtain ⟨ρ, hρ, hρd, hrim⟩ := cellP_rimSign F hcell
  have l1 : 0 < ρ * Split.det3 (x 6 - x 4) (x 0 - x 4) w := hrim 1 0 (by decide) (by decide)
  have l2 : 0 < ρ * Split.det3 (x 4 - x 0) (x 5 - x 0) w := hrim 0 4 (by decide) (by decide)
  have l3 : 0 < ρ * Split.det3 (x 0 - x 5) (x 2 - x 5) w := hrim 4 3 (by decide) (by decide)
  have l4 : 0 < ρ * Split.det3 (x 6 - x 4) (x 2 - x 4) w := hrim 1 3 (by decide) (by decide)
  have l5 : 0 < ρ * Split.det3 (x 4 - x 0) (x 2 - x 0) w := hrim 0 3 (by decide) (by decide)
  have l6 : 0 < ρ * Split.det3 (x 5 - x 2) (x 4 - x 2) w := hrim 3 1 (by decide) (by decide)
  have hQ' : 0 ≤ ρ * Split.det3 (x 4 - x 6) (x 5 - x 2) w := by
    have hmul : 0 ≤ (ρ * (-det24 x)) * (ρ * Split.det3 (x 4 - x 6) (x 5 - x 2) w) := by
      have hρ2 : ρ * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
      calc (ρ * (-det24 x)) * (ρ * Split.det3 (x 4 - x 6) (x 5 - x 2) w)
          = (ρ * ρ) * ((-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 2) w) := by ring
        _ = Q2P x w := by rw [hρ2, one_mul]; rfl
        _ ≥ 0 := hQ
    exact nonneg_of_mul_nonneg_right hmul hρd
  have obtain_pl :
      ρ * Split.det3 (x 0 - x 4) (x 2 - x 5) w < 0 ∧
      ρ * Split.det3 (x 4 - x 6) (x 5 - x 0) w < 0 ∧
      0 < ρ * Split.det3 (x 0 - x 6) (x 5 - x 2) w ∧
      0 < ρ * Split.det3 (x 0 - x 2) (x 6 - x 4) w := by
    rcases hρ with rfl | rfl
    · simp only [one_mul] at l1 l2 l3 l4 l5 l6 hQ' ⊢
      exact rim5_pluecker (x 0) (x 4) (x 6) (x 2) (x 5) w l1 l2 l3 l4 l5 l6 hQ'
    · simp only [neg_one_mul, ← det3_neg_view] at l1 l2 l3 l4 l5 l6 hQ' ⊢
      exact rim5_pluecker (x 0) (x 4) (x 6) (x 2) (x 5) (-w) l1 l2 l3 l4 l5 l6 hQ'
  have hswap1 : Split.det3 (x 4 - x 0) (x 5 - x 2) w = Split.det3 (x 0 - x 4) (x 2 - x 5) w := by
    simp only [Split.det3, PiLp.sub_apply]; ring
  rw [← hswap1] at obtain_pl
  have hρ2 : ρ * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
  have rescale_neg : ∀ A : ℝ, ρ * A < 0 → (-det24 x) * A < 0 := fun A hA => by
    have hmul : (ρ * (-det24 x)) * (ρ * A) < 0 := mul_neg_of_pos_of_neg hρd hA
    have heq : (ρ * (-det24 x)) * (ρ * A) = (-det24 x) * A := by
      calc (ρ * (-det24 x)) * (ρ * A) = (ρ * ρ) * ((-det24 x) * A) := by ring
        _ = (-det24 x) * A := by rw [hρ2, one_mul]
    rwa [heq] at hmul
  have rescale_pos : ∀ A : ℝ, 0 < ρ * A → 0 < (-det24 x) * A := fun A hA => by
    have hmul : 0 < (ρ * (-det24 x)) * (ρ * A) := mul_pos hρd hA
    have heq : (ρ * (-det24 x)) * (ρ * A) = (-det24 x) * A := by
      calc (ρ * (-det24 x)) * (ρ * A) = (ρ * ρ) * ((-det24 x) * A) := by ring
        _ = (-det24 x) * A := by rw [hρ2, one_mul]
    rwa [heq] at hmul
  exact ⟨rescale_neg _ obtain_pl.1, rescale_neg _ obtain_pl.2.1,
    rescale_pos _ obtain_pl.2.2.1, rescale_pos _ obtain_pl.2.2.2⟩

/-- **GX1 (`hForm` equivalence on open `cellP` views):** at every open `cellP` view `w`:
1. `0 ≤ Q2P x w` already forces the remaining `hForm` letters (`j = 0` for `(3, 2)` and
   `j = 0` for `(1, 3)`) strictly positive;
2. `0 < Q2P x w` (strict) is equivalent to BOTH `hForm (3, 2)` and `hForm (1, 3)` holding at `w`. -/
theorem p7_S2_hForm (F : S0xFac 9 s0x_S24 x) {w : ℝ³}
    (hcell : CellAt F cellP.U (univ \ cellP.U) w) :
    (0 ≤ Q2P x w →
      0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 3 2 ⟨0, by decide⟩, w⟫ ∧
      0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 1 3 ⟨0, by decide⟩, w⟫) ∧
    (0 < Q2P x w ↔
      (∀ j : {j : ZMod cellP.k // j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 2},
        0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 3 2 j, w⟫) ∧
      (∀ j : {j : ZMod cellP.k // j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3},
        0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 1 3 j, w⟫)) := by
  have hb4 : 0 < oblX2 x 4 := (type24OfFac F).X2_pos (v := 4) (by decide)
  have hs_eq : cellRimScalar cellP 0 2 4 1 x = oblX2 x 4 * (-det24 x) :=
    cellRimScalar_cellP_eq F
  have hswap : Split.det3 (x 5 - x 2) (x 6 - x 4) w = Split.det3 (x 4 - x 6) (x 5 - x 2) w := by
    simp only [Split.det3, PiLp.sub_apply]; ring
  refine ⟨?_, ?_⟩
  · intro hQ
    have hS2 := p7_S2 F hcell hQ
    simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner]
    rw [hs_eq, show cellP.r 0 = 0 from rfl, show cellP.r 2 = 6 from rfl,
      show cellP.r 3 = 2 from rfl, show cellP.r (3 + 1) = 5 from rfl,
      show cellP.r 1 = 4 from rfl, show cellP.r (1 + 1) = 6 from rfl]
    constructor
    · rw [show oblX2 x 4 * (-det24 x) * Split.det3 (x 0 - x 6) (x 5 - x 2) w =
          oblX2 x 4 * ((-det24 x) * Split.det3 (x 0 - x 6) (x 5 - x 2) w) by ring]
      exact mul_pos hb4 hS2.2.2.1
    · rw [show oblX2 x 4 * (-det24 x) * Split.det3 (x 0 - x 2) (x 6 - x 4) w =
          oblX2 x 4 * ((-det24 x) * Split.det3 (x 0 - x 2) (x 6 - x 4) w) by ring]
      exact mul_pos hb4 hS2.2.2.2
  · rw [hForm_P_3_2_iff, hForm_P_1_3_iff, hs_eq, hswap]
    constructor
    · intro hQ
      have hS2 := p7_S2 F hcell hQ.le
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [show oblX2 x 4 * (-det24 x) * Split.det3 (x 0 - x 6) (x 5 - x 2) w =
            oblX2 x 4 * ((-det24 x) * Split.det3 (x 0 - x 6) (x 5 - x 2) w) by ring]
        exact mul_pos hb4 hS2.2.2.1
      · rw [show oblX2 x 4 * (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 2) w =
            oblX2 x 4 * Q2P x w by simp only [Q2P]; ring]
        exact mul_pos hb4 hQ
      · rw [show oblX2 x 4 * (-det24 x) * Split.det3 (x 0 - x 2) (x 6 - x 4) w =
            oblX2 x 4 * ((-det24 x) * Split.det3 (x 0 - x 2) (x 6 - x 4) w) by ring]
        exact mul_pos hb4 hS2.2.2.2
      · rw [show oblX2 x 4 * (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 2) w =
            oblX2 x 4 * Q2P x w by simp only [Q2P]; ring]
        exact mul_pos hb4 hQ
    · rintro ⟨⟨_, hQ1⟩, _⟩
      have hmul : 0 < oblX2 x 4 * Q2P x w := by
        simpa [Q2P, mul_assoc] using hQ1
      exact pos_of_mul_pos_right hmul hb4.le

/-- **GX1 boundary check:** when `Q2P x w = 0`, the shared `hForm` letter vanishes, so
neither `(3, 2, -1)` nor `(1, 3, +1)` has all `hForm` letters strictly positive at `w`. -/
theorem p7_S2_zero_not_strict (F : S0xFac 9 s0x_S24 x) {w : ℝ³} (hQ : Q2P x w = 0) :
    ¬ (∀ j : {j : ZMod cellP.k // j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 2},
        0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 3 2 j, w⟫) ∧
    ¬ (∀ j : {j : ZMod cellP.k // j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3},
        0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 1 3 j, w⟫) := by
  have hs_eq : cellRimScalar cellP 0 2 4 1 x = oblX2 x 4 * (-det24 x) :=
    cellRimScalar_cellP_eq F
  have hswap : Split.det3 (x 5 - x 2) (x 6 - x 4) w = Split.det3 (x 4 - x 6) (x 5 - x 2) w := by
    simp only [Split.det3, PiLp.sub_apply]; ring
  rw [hForm_P_3_2_iff, hForm_P_1_3_iff, hs_eq, hswap]
  have hzero : oblX2 x 4 * (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 2) w = 0 := by
    calc oblX2 x 4 * (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 2) w
        = oblX2 x 4 * Q2P x w := by simp only [Q2P]; ring
      _ = 0 := by rw [hQ, mul_zero]
  exact ⟨fun h => by linarith [h.2], fun h => by linarith [h.2]⟩

/-! ## GX2: Level-chord criterion `not_wallE_P_t7_of_levelChord26` -/

/-- **GX2 (`P7-S2` on the `P.t7_32_36` window):** at any interior window point `pt7W x l`
(`0 < l < 1` with all four facet forms of `wall_cellP_t7_32_36` positive), `0 < Q2P x (pt7W x l)`
forces both `hForm (3, 2)` and `hForm (1, 3)` strictly positive at `pt7W x l`. -/
theorem p7_S2_window (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (ht1 : 1 - oblX2 x 3 < l) (hl4 : pt7L4 F < l) (hlc : l < oblX6 x 3)
    (hl2 : l < (-F.f 2 (x 3)) / (-F.f 2 (x 6)))
    (hQ : 0 < Q2P x (pt7W x l)) :
    (∀ j : {j : ZMod cellP.k // j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 2},
      0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 3 2 j, pt7W x l⟫) ∧
    (∀ j : {j : ZMod cellP.k // j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3},
      0 < ⟪hForm (fun i => x (cellP.r i)) (cellRimScalar cellP 0 2 4 1 x) 1 3 j, pt7W x l⟫) := by
  set W := wall_cellP_t7_32_36 F
  set w := pt7W x l
  have hfac : ∀ i, 0 < ⟪W.fac i, w⟫ := pt7_window_facets F hC ht1 hl4 hlc hl2
  have hface := W.face l hl0 hl1 hfac
  change (∀ t ∈ cellP.U, 0 < ⟪F.N t, w⟫ ∨ ⟪F.N t, w⟫ = 0 ∧ 0 < ⟪F.N t, W.v⟫) ∧
      (∀ t ∉ cellP.U, ⟪F.N t, w⟫ < 0 ∨ ⟪F.N t, w⟫ = 0 ∧ ⟪F.N t, W.v⟫ < 0) at hface
  have hc_pert : Continuous (fun ε : ℝ => w + ε • W.v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h_ev_in : ∀ t ∈ cellP.U, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ⟪F.N t, w + ε • W.v⟫ := by
    intro t ht
    have c_t : Continuous (fun ε : ℝ => ⟪F.N t, w + ε • W.v⟫) :=
      continuous_const.inner hc_pert
    rcases hface.1 t ht with hpos | ⟨hzero, hv⟩
    · exact nhdsWithin_le_nhds (continuousAt_const.eventually_lt c_t.continuousAt (by simpa using hpos))
    · refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards with ε hε
      rw [inner_add_right, real_inner_smul_right, hzero, zero_add]
      exact mul_pos hε hv
  have h_ev_out : ∀ t ∉ cellP.U, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ⟪F.N t, w + ε • W.v⟫ < 0 := by
    intro t ht
    have c_t : Continuous (fun ε : ℝ => ⟪F.N t, w + ε • W.v⟫) :=
      continuous_const.inner hc_pert
    rcases hface.2 t ht with hneg | ⟨hzero, hv⟩
    · exact nhdsWithin_le_nhds (c_t.continuousAt.eventually_lt continuousAt_const (by simpa using hneg))
    · refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards with ε hε
      rw [inner_add_right, real_inner_smul_right, hzero, zero_add]
      exact mul_neg_of_pos_of_neg hε hv
  have h_ev_Q : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < Q2P x (w + ε • W.v) := by
    have cQ : Continuous (fun ε : ℝ => Q2P x (w + ε • W.v)) := by
      simp only [Q2P, Split.det3_eq_inner]
      exact continuous_const.mul (continuous_const.inner hc_pert)
    exact nhdsWithin_le_nhds (continuousAt_const.eventually_lt cQ.continuousAt (by simpa using hQ))
  have h_ev_cell : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      CellAt F cellP.U (univ \ cellP.U) (w + ε • W.v) ∧ 0 < Q2P x (w + ε • W.v) := by
    have hall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∀ t : Fin 9, t ∈ cellP.U → 0 < ⟪F.N t, w + ε • W.v⟫) ∧
        (∀ t : Fin 9, t ∉ cellP.U → ⟪F.N t, w + ε • W.v⟫ < 0) := by
      rw [Filter.eventually_and, Filter.eventually_all, Filter.eventually_all]
      refine ⟨fun t => ?_, fun t => ?_⟩
      · by_cases ht : t ∈ cellP.U
        · filter_upwards [h_ev_in t ht] with ε hε _; exact hε
        · exact .of_forall fun _ h => absurd h ht
      · by_cases ht : t ∈ cellP.U
        · exact .of_forall fun _ h => absurd ht h
        · filter_upwards [h_ev_out t ht] with ε hε _; exact hε
    filter_upwards [hall, h_ev_Q] with ε ⟨hin, hout⟩ hQε
    exact ⟨⟨hin, fun t ht => hout t (mem_sdiff.mp ht).2⟩, hQε⟩
  have hY_le : (-det24 x) * Split.det3 (x 4 - x 0) (x 5 - x 2) w ≤ 0 := by
    have h_ev_Y : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (-det24 x) * Split.det3 (x 4 - x 0) (x 5 - x 2) (w + ε • W.v) ≤ 0 := by
      filter_upwards [h_ev_cell] with ε ⟨hcellε, hQε⟩
      exact (p7_S2 F hcellε hQε.le).1.le
    have cY : Filter.Tendsto (fun ε : ℝ => (-det24 x) * Split.det3 (x 4 - x 0) (x 5 - x 2) (w + ε • W.v))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((-det24 x) * Split.det3 (x 4 - x 0) (x 5 - x 2) w)) := by
      have cY0 : Continuous (fun ε : ℝ => (-det24 x) * Split.det3 (x 4 - x 0) (x 5 - x 2) (w + ε • W.v)) := by
        simp only [Split.det3_eq_inner]
        exact continuous_const.mul (continuous_const.inner hc_pert)
      simpa using (cY0.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto cY h_ev_Y
  have hZ_le : (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 0) w ≤ 0 := by
    have h_ev_Z : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 0) (w + ε • W.v) ≤ 0 := by
      filter_upwards [h_ev_cell] with ε ⟨hcellε, hQε⟩
      exact (p7_S2 F hcellε hQε.le).2.1.le
    have cZ : Filter.Tendsto (fun ε : ℝ => (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 0) (w + ε • W.v))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 0) w)) := by
      have cZ0 : Continuous (fun ε : ℝ => (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 0) (w + ε • W.v)) := by
        simp only [Split.det3_eq_inner]
        exact continuous_const.mul (continuous_const.inner hc_pert)
      simpa using (cZ0.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto cZ h_ev_Z
  have hg63_eq : Split.det3 (x 0 - x 6) (x 5 - x 2) w =
      -Split.det3 (x 4 - x 0) (x 5 - x 2) w + Split.det3 (x 4 - x 6) (x 5 - x 2) w := by
    simp only [Split.det3, PiLp.sub_apply]; ring
  have hg36_eq : Split.det3 (x 0 - x 2) (x 6 - x 4) w =
      -Split.det3 (x 4 - x 6) (x 5 - x 0) w + Split.det3 (x 4 - x 6) (x 5 - x 2) w := by
    simp only [Split.det3, PiLp.sub_apply]; ring
  have hg63_pos : 0 < (-det24 x) * Split.det3 (x 0 - x 6) (x 5 - x 2) w := by
    rw [hg63_eq, mul_add, mul_neg]
    linarith [show 0 < (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 2) w from hQ]
  have hg36_pos : 0 < (-det24 x) * Split.det3 (x 0 - x 2) (x 6 - x 4) w := by
    rw [hg36_eq, mul_add, mul_neg]
    linarith [show 0 < (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 2) w from hQ]
  have hb4 : 0 < oblX2 x 4 := (type24OfFac F).X2_pos (v := 4) (by decide)
  have hs_eq : cellRimScalar cellP 0 2 4 1 x = oblX2 x 4 * (-det24 x) :=
    cellRimScalar_cellP_eq F
  have hswap : Split.det3 (x 5 - x 2) (x 6 - x 4) w = Split.det3 (x 4 - x 6) (x 5 - x 2) w := by
    simp only [Split.det3, PiLp.sub_apply]; ring
  rw [hForm_P_3_2_iff, hForm_P_1_3_iff, hs_eq, hswap]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [show oblX2 x 4 * (-det24 x) * Split.det3 (x 0 - x 6) (x 5 - x 2) w =
        oblX2 x 4 * ((-det24 x) * Split.det3 (x 0 - x 6) (x 5 - x 2) w) by ring]
    exact mul_pos hb4 hg63_pos
  · rw [show oblX2 x 4 * (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 2) w =
        oblX2 x 4 * Q2P x w by simp only [Q2P]; ring]
    exact mul_pos hb4 hQ
  · rw [show oblX2 x 4 * (-det24 x) * Split.det3 (x 0 - x 2) (x 6 - x 4) w =
        oblX2 x 4 * ((-det24 x) * Split.det3 (x 0 - x 2) (x 6 - x 4) w) by ring]
    exact mul_pos hb4 hg36_pos
  · rw [show oblX2 x 4 * (-det24 x) * Split.det3 (x 4 - x 6) (x 5 - x 2) w =
        oblX2 x 4 * Q2P x w by simp only [Q2P]; ring]
    exact mul_pos hb4 hQ

/-- **GX2 (`(2, 6)` level-chord criterion on `P.t7_32_36`):** at an interior window point
`l_star` (`0 < l_star < 1` in `(l_4, l_K)`), if `z_2 = z_6 < min(z_0, z_4, z_5)` at `pt7W x l_star`
and `0 < Q2P x (pt7W x l_star)`, then `WallE_cellP_t7_32_36 x F` fails (by `(3, 2, -1)` just to
the left of `l_star` and `(1, 3, +1)` just to the right). -/
theorem not_wallE_P_t7_of_levelChord26 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {l_star : ℝ}
    (hl0 : 0 < l_star) (hl1 : l_star < 1)
    (ht1 : 1 - oblX2 x 3 < l_star) (hl4 : pt7L4 F < l_star) (hlc : l_star < oblX6 x 3)
    (hl2 : l_star < (-F.f 2 (x 3)) / (-F.f 2 (x 6)))
    (h26 : ⟪x 2, pt7W x l_star⟫ = ⟪x 6, pt7W x l_star⟫)
    (h60 : ⟪x 6, pt7W x l_star⟫ < ⟪x 0, pt7W x l_star⟫)
    (h64 : ⟪x 6, pt7W x l_star⟫ < ⟪x 4, pt7W x l_star⟫)
    (h65 : ⟪x 6, pt7W x l_star⟫ < ⟪x 5, pt7W x l_star⟫)
    (hQ : 0 < Q2P x (pt7W x l_star)) :
    ¬ WallE_cellP_t7_32_36 x F := by
  have hne : x 2 ≠ x 6 := fun h => by
    have h02 := F.zero 0 2 (by decide)
    have h06 := F.neg 0 6 (by decide)
    rw [← h, h02] at h06
    exact lt_irrefl 0 h06
  have hh := (p7_S2_window F hC hl0 hl1 ht1 hl4 hlc hl2 hQ).1
  rw [hForm_P_3_2_iff] at hh
  exact not_wallE_P_t7_of_crown_crossing_32 F hC hne hl0 hl1 ht1 hl4 hlc hl2 h26
    h60 h64 h65 hh.1 hh.2

/-! ## Counterexample check and joint rational satisfiability -/

private lemma pt7_fac_apply14 (F : S0xFac 9 s0x_S24 x) (w : ℝ³) :
    (∀ i, 0 < ⟪(wall_cellP_t7_32_36 F).fac i, w⟫) ↔
      0 < ⟪-F.N 0, w⟫ ∧ 0 < ⟪-F.N 1, w⟫ ∧ 0 < ⟪-F.N 2, w⟫ ∧ 0 < ⟪-F.N 4, w⟫ := by
  constructor
  · intro h
    have hn : (wall_cellP_t7_32_36 F).n = 4 := rfl
    exact ⟨h ⟨0, by rw [hn]; decide⟩, h ⟨1, by rw [hn]; decide⟩,
      h ⟨2, by rw [hn]; decide⟩, h ⟨3, by rw [hn]; decide⟩⟩
  · rintro ⟨h0, h1, h2, h4⟩ i; fin_cases i <;> assumption

/-- **GX2 check against the Task GW counterexample:** on the rational counterexample from
`crownE0_not_sufficient_P_t7`, the unique `(2, 6)` level chord is `l_star = 65/72`, which
lies outside the `(2/3, 3/4)` window (`⟪-F.N 2, pt7W x (65/72)⟫ < 0`) and also fails
`z_6 < z_0` (`z_0 = -29/144 < 5/32 = z_6`). -/
theorem levelChord26_counterexample_check :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ oblX2 x 3 ≤ 1 ∧
      ⟪x 2, pt7W x (65/72)⟫ = ⟪x 6, pt7W x (65/72)⟫ ∧
      ⟪-F.N 2, pt7W x (65/72)⟫ < 0 ∧
      ⟪x 0, pt7W x (65/72)⟫ < ⟪x 6, pt7W x (65/72)⟫ := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[-1/2, 1, 0]
  let e6 : ℝ³ := !₂[0, -1, 1/2]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/4 : ℝ) • e0 + e2 + (7/4 : ℝ) • e6,
    (1/2 : ℝ) • e0 + (1/2 : ℝ) • e2 + (3/2 : ℝ) • e6,
    (15/16 : ℝ) • e0 + (1/8 : ℝ) • e2 + (1/16 : ℝ) • e6,
    e6]
  let N : Fin 9 → ℝ³ := ![
    !₂[0, 0, -64], !₂[0, -32, -64], !₂[2, 3, 2], !₂[20, 18, 44], !₂[16, -24, -16],
    !₂[-32, -16, -32], !₂[98, 153, 278], !₂[-56, -20, -24], !₂[-4, -10, 4]]
  have hF : ∀ F' : S0xFac 9 s0x_S24 x, F'.N = N →
      ⟪-F'.N 2, pt7W x (65/72)⟫ < 0 := by
    intro F' hFN
    rw [hFN]
    simp [pt7W, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  let v0 : Fin 9 → Fin 7 := ![0, 0, 0, 0, 0, 1, 2, 2, 3]
  let F : S0xFac 9 s0x_S24 x :=
    { f := fun t y => ⟪N t, y - x (v0 t)⟫
      N := N
      hN := fun t y z => by rw [← inner_sub_right]; congr 1; abel
      zero := by
        intro t i hi
        fin_cases t <;> fin_cases i <;>
          (try (exfalso; revert hi; decide)) <;>
          (simp [v0, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
      neg := by
        intro t i hi
        fin_cases t <;> fin_cases i <;>
          (try (exfalso; revert hi; decide)) <;>
          (simp [v0, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num) }
  refine ⟨x, F, ?_⟩
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hsub3 : x 3 - x 1 = (1/4 : ℝ) • e0 + e2 + (7/4 : ℝ) • e6 := by simp [x]
  have hsub4 : x 4 - x 1 = (1/2 : ℝ) • e0 + (1/2 : ℝ) • e2 + (3/2 : ℝ) • e6 := by simp [x]
  have hsub5 : x 5 - x 1 = (15/16 : ℝ) • e0 + (1/8 : ℝ) • e2 + (1/16 : ℝ) • e6 := by simp [x]
  have h3a : oblX0 x 3 = 1/4 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]; norm_num
  have h3b : oblX2 x 3 = 1 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]; norm_num
  have h3c : oblX6 x 3 = 7/4 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]
  have h4a : oblX0 x 4 = 1/2 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]; norm_num
  have h4b : oblX2 x 4 = 1/2 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]; norm_num
  have h4c : oblX6 x 4 = 3/2 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have h5a : oblX0 x 5 = 15/16 := by simp [oblX0, det24, vol3, hsub5, hx0, hx2, hx6, e0, e2, e6]; norm_num
  have h5b : oblX2 x 5 = 1/8 := by simp [oblX2, det24, vol3, hx0, hsub5, hx2, hx6, e0, e2, e6]; norm_num
  have h5c : oblX6 x 5 = 1/16 := by simp [oblX6, det24, vol3, hx0, hx2, hsub5, hx6, e0, e2, e6]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, hF F rfl, ?_⟩
  · simp [omega3, h3a, h3b, h3c]
  · simp [omega4, h4a, h4b, h4c]; norm_num
  · simp [omega5, h5a, h5b, h5c]; norm_num
  · simp [Delta24, omega3, omega4, omega5, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c]; norm_num
  · simp [hx0, hx2, e0, e2, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hx0, hx6, e0, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [hx2, hx6, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · rw [h3b]
  · simp [pt7W, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [pt7W, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- **GX2 joint rational satisfiability for `not_wallE_P_t7_of_levelChord26`:**
on the Task GW Point A at `l_star = 63/68 ∈ (4/5, 1)`, all hypotheses of
`not_wallE_P_t7_of_levelChord26` (together with `CbarIn x`, `H24K.SAT.OB1 x`,
`oblX2 x 3 ≤ 1`, and crown `+-+--` at `E0`) hold jointly. -/
example :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ oblX2 x 3 ≤ 1 ∧
      (∀ i, 0 < ⟪(wall_cellP_t7_32_36 F).fac i, pt7W x (63/68)⟫) ∧
      ⟪x 2, pt7W x (63/68)⟫ = ⟪x 6, pt7W x (63/68)⟫ ∧
      ⟪x 6, pt7W x (63/68)⟫ < ⟪x 0, pt7W x (63/68)⟫ ∧
      ⟪x 6, pt7W x (63/68)⟫ < ⟪x 4, pt7W x (63/68)⟫ ∧
      ⟪x 6, pt7W x (63/68)⟫ < ⟪x 5, pt7W x (63/68)⟫ ∧
      0 < Q2P x (pt7W x (63/68)) := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1, 0]
  let e6 : ℝ³ := !₂[0, -1, 1/2]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/4 : ℝ) • e0 + e2 + (7/4 : ℝ) • e6,
    (1/4 : ℝ) • e0 + (1/2 : ℝ) • e2 + (3/2 : ℝ) • e6,
    e0 + (1/8 : ℝ) • e2 + (1/16 : ℝ) • e6,
    e6]
  let N : Fin 9 → ℝ³ := ![
    !₂[0, 0, -64], !₂[0, -32, -64], !₂[2, 2, -4], !₂[20, -6, 12], !₂[16, -24, -16],
    !₂[-32, 0, 0], !₂[98, 111, 194], !₂[-56, 8, 32], !₂[-4, -2, 4]]
  have hF : ∀ F' : S0xFac 9 s0x_S24 x, F'.N = N →
      ∀ i, 0 < ⟪(wall_cellP_t7_32_36 F').fac i, pt7W x (63/68)⟫ := by
    intro F' hFN
    rw [pt7_fac_apply14, hFN]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp [pt7W, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  have hw63 : pt7W x (63/68) = !₂[1/4, 7/68, 7/17] := by
    ext i; fin_cases i <;> simp [pt7W, x, e0, e2, e6] <;> norm_num
  have hx46 : x 4 - x 6 = !₂[1/4, 0, 1/4] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  have hx52 : x 5 - x 2 = !₂[1, -15/16, 1/32] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  let v0 : Fin 9 → Fin 7 := ![0, 0, 0, 0, 0, 1, 2, 2, 3]
  let F : S0xFac 9 s0x_S24 x :=
    { f := fun t y => ⟪N t, y - x (v0 t)⟫
      N := N
      hN := fun t y z => by rw [← inner_sub_right]; congr 1; abel
      zero := by
        intro t i hi
        fin_cases t <;> fin_cases i <;>
          (try (exfalso; revert hi; decide)) <;>
          (simp [v0, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
      neg := by
        intro t i hi
        fin_cases t <;> fin_cases i <;>
          (try (exfalso; revert hi; decide)) <;>
          (simp [v0, N, x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num) }
  refine ⟨x, F, ?_⟩
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hsub3 : x 3 - x 1 = (1/4 : ℝ) • e0 + e2 + (7/4 : ℝ) • e6 := by simp [x]
  have hsub4 : x 4 - x 1 = (1/4 : ℝ) • e0 + (1/2 : ℝ) • e2 + (3/2 : ℝ) • e6 := by simp [x]
  have hsub5 : x 5 - x 1 = e0 + (1/8 : ℝ) • e2 + (1/16 : ℝ) • e6 := by simp [x]
  have h3a : oblX0 x 3 = 1/4 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]
  have h3b : oblX2 x 3 = 1 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]; norm_num
  have h3c : oblX6 x 3 = 7/4 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]
  have h4a : oblX0 x 4 = 1/4 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]
  have h4b : oblX2 x 4 = 1/2 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]; norm_num
  have h4c : oblX6 x 4 = 3/2 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have h5a : oblX0 x 5 = 1 := by simp [oblX0, det24, vol3, hsub5, hx0, hx2, hx6, e0, e2, e6]
  have h5b : oblX2 x 5 = 1/8 := by simp [oblX2, det24, vol3, hx0, hsub5, hx2, hx6, e0, e2, e6]; norm_num
  have h5c : oblX6 x 5 = 1/16 := by simp [oblX6, det24, vol3, hx0, hx2, hsub5, hx6, e0, e2, e6]
  have hdet24 : det24 x = 1/2 := by
    simp [det24, vol3, hx0, hx2, hx6, e0, e2, e6]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, hF F rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [omega3, h3a, h3b, h3c]
  · simp [omega4, h4a, h4b, h4c]; norm_num
  · simp [omega5, h5a, h5b, h5c]
  · simp [Delta24, omega3, omega4, omega5, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c]; norm_num
  · simp [hx0, hx2, e0, e2, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [hx0, hx6, e0, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [hx2, hx6, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · rw [h3b]
  · rw [hw63]; simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · rw [hw63]; simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · rw [hw63]; simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · rw [hw63]; simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · rw [Q2P, hdet24, hw63, hx46, hx52]
    simp [Split.det3]; norm_num

end Minimality.T24.Cell
