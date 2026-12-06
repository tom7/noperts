module

public import Minimality.Type24CoverCell
public import Minimality.Type24P126Geom
public import Minimality.Type24Chamber

/-!
# Type24FacetCollar

Facet-wall collar lemmas for the open facet walls `b4 = (x 4) 1 → 0` (wall 016) and its
mirror `c5 = (x 5) 2 → 0` (wall 012) (`OB1-FACET-WALLS.md` sections 2–4):
1. Generic positive-scalar scaling for `pairG`, `LexPosL` (whole vector and per-level),
   `DualOK`, and `ClosedOK`.
2. Frame identities on wall 016 (`P126Frame`): `n016 = e₂`, `n046 = (b4, -(a4 + c4 - 1), b4)`,
   `n016 × n046 = -b4 • (x 6 - x 0)`, and the `{0, 1, 4, 6}` orientation determinants `± b4`.
3. `CbarIn` collar identity and threshold equivalence on wall 016 and its mirror wall 012:
   `b4 * Delta24 x = (a4 + c4 - 1) * (omega3 x * omega5 x - 1) - b4 * (2 + omega3 x + omega5 x)`,
   and `c5 * Delta24 x = (a5 + b5 - 1) * (omega3 x * omega4 x - 1) - c5 * (2 + omega3 x + omega4 x)`.
4. Exact rational in-locus satisfiability with `0 < (x 4) 1 < 1 / 100`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.P126
  Minimality.CoverOB1 Minimality.CoverCell

namespace Minimality.T24.FacetCollar

/-! ### 1. Generic leaf and dual-cone scaling -/

/-- Scaling the right argument of `pairG` factors out the scalar. -/
theorem pairG_smul_right (G M : Fin 3 → Fin 3 → ℝ) (c : ℝ) :
    pairG G (fun a b => c * M a b) = c * pairG G M := by
  simp only [pairG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Positive scaling preserves strict positivity of `pairG`. -/
theorem pairG_smul_pos_iff (G M : Fin 3 → Fin 3 → ℝ) {c : ℝ} (hc : 0 < c) :
    0 < pairG G (fun a b => c * M a b) ↔ 0 < pairG G M := by
  rw [pairG_smul_right]
  exact mul_pos_iff_of_pos_left hc

/-- Positive uniform scaling preserves `LexPosL`. -/
theorem lexPosL_smul {L : ℕ} {r : Fin L → ℝ} {c : ℝ} (hc : 0 < c) :
    LexPosL (fun l => c * r l) ↔ LexPosL r := by
  constructor
  · rintro ⟨l, hl0, hlpos⟩
    refine ⟨l, fun l' hl' => ?_, ?_⟩
    · exact (mul_eq_zero.mp (hl0 l' hl')).resolve_left hc.ne'
    · exact (mul_pos_iff_of_pos_left hc).mp hlpos
  · rintro ⟨l, hl0, hlpos⟩
    refine ⟨l, fun l' hl' => ?_, mul_pos hc hlpos⟩
    dsimp; rw [hl0 l' hl', mul_zero]

/-- Positive per-level scaling preserves `LexPosL`. -/
theorem lexPosL_smul_levels {L : ℕ} {r c : Fin L → ℝ} (hc : ∀ l, 0 < c l) :
    LexPosL (fun l => c l * r l) ↔ LexPosL r := by
  constructor
  · rintro ⟨l, hl0, hlpos⟩
    refine ⟨l, fun l' hl' => ?_, ?_⟩
    · exact (mul_eq_zero.mp (hl0 l' hl')).resolve_left (hc l').ne'
    · exact (mul_pos_iff_of_pos_left (hc l)).mp hlpos
  · rintro ⟨l, hl0, hlpos⟩
    refine ⟨l, fun l' hl' => ?_, mul_pos (hc l) hlpos⟩
    dsimp; rw [hl0 l' hl', mul_zero]

/-- Positive uniform scaling of matrix levels preserves `LexPosL` of `pairG`. -/
theorem lexPosL_pairG_smul {L : ℕ} (G : Fin 3 → Fin 3 → ℝ) (M : Fin L → Fin 3 → Fin 3 → ℝ)
    {c : ℝ} (hc : 0 < c) :
    LexPosL (fun l => pairG G (fun a b => c * M l a b)) ↔
      LexPosL (fun l => pairG G (M l)) := by
  simp_rw [pairG_smul_right]
  exact lexPosL_smul hc

/-- Positive per-level scaling of matrix levels preserves `LexPosL` of `pairG`. -/
theorem lexPosL_pairG_smul_levels {L : ℕ} (G : Fin 3 → Fin 3 → ℝ) (M : Fin L → Fin 3 → Fin 3 → ℝ)
    {c : Fin L → ℝ} (hc : ∀ l, 0 < c l) :
    LexPosL (fun l => pairG G (fun a b => c l * M l a b)) ↔
      LexPosL (fun l => pairG G (M l)) := by
  simp_rw [pairG_smul_right]
  exact lexPosL_smul_levels hc

/-- Positive scaling preserves `DualOK`. -/
theorem dualOK_smul {S : Fin 3 → Fin 3 → ℝ} (hS : DualOK S) {c : ℝ} (hc : 0 < c) :
    DualOK (fun a b => c * S a b) := by
  rcases hS with ⟨h1, ⟨a0, ha0⟩, h3⟩
  refine ⟨fun a => mul_nonneg hc.le (h1 a), ⟨a0, mul_pos hc ha0⟩, fun a b hab => ?_⟩
  have hsq : Real.sqrt ((c * S a a) * (c * S b b)) = c * Real.sqrt (S a a * S b b) := by
    calc Real.sqrt ((c * S a a) * (c * S b b))
        = Real.sqrt (c ^ 2 * (S a a * S b b)) := by ring_nf
      _ = Real.sqrt (c ^ 2) * Real.sqrt (S a a * S b b) :=
          Real.sqrt_mul (sq_nonneg c) _
      _ = c * Real.sqrt (S a a * S b b) := by rw [Real.sqrt_sq hc.le]
  rw [hsq]
  exact mul_le_mul_of_nonneg_left (h3 a b hab) hc.le

/-- Positive scaling preserves `ClosedOK`. -/
theorem closedOK_smul {S : Fin 3 → Fin 3 → ℝ} (hS : ClosedOK S) {c : ℝ} (hc : 0 < c) :
    ClosedOK (fun a b => c * S a b) := by
  rcases hS with ⟨h1, h2⟩
  refine ⟨fun a => mul_nonneg hc.le (h1 a), fun a b hab => ?_⟩
  have hsq : Real.sqrt ((c * S a a) * (c * S b b)) = c * Real.sqrt (S a a * S b b) := by
    calc Real.sqrt ((c * S a a) * (c * S b b))
        = Real.sqrt (c ^ 2 * (S a a * S b b)) := by ring_nf
      _ = Real.sqrt (c ^ 2) * Real.sqrt (S a a * S b b) :=
          Real.sqrt_mul (sq_nonneg c) _
      _ = c * Real.sqrt (S a a * S b b) := by rw [Real.sqrt_sq hc.le]
  have havg : (c * S a b + c * S b a) / 2 = c * ((S a b + S b a) / 2) := by ring
  rw [hsq, havg]
  exact mul_le_mul_of_nonneg_left (h2 a b hab) hc.le

/-! ### 2. Wall 016 identities in `P126Frame` -/

/-- Normal to facet `016` in `P126Frame`: `(x 1 - x 0) × (x 6 - x 0) = e₂`. -/
theorem n016_eq {x : Fin 7 → ℝ³} (hfr : P126Frame x) :
    cross3 (x 1 - x 0) (x 6 - x 0) = !₂[0, 1, 0] := by
  rcases hfr with ⟨hx1, hx0, _, hx6⟩
  ext i
  fin_cases i <;>
    simp [cross3, PiLp.sub_apply, hx1, hx0, hx6]

/-- Normal to facet `046` in `P126Frame`:
`(x 4 - x 0) × (x 6 - x 0) = (b4, -(a4 + c4 - 1), b4)`. -/
theorem n046_eq {x : Fin 7 → ℝ³} (hfr : P126Frame x) :
    cross3 (x 4 - x 0) (x 6 - x 0) =
      !₂[(x 4) 1, -((x 4) 0 + (x 4) 2 - 1), (x 4) 1] := by
  rcases hfr with ⟨_, hx0, _, hx6⟩
  ext i
  fin_cases i
  · simp [cross3, PiLp.sub_apply, hx0, hx6]
  · simp [cross3, PiLp.sub_apply, hx0, hx6]; ring
  · simp [cross3, PiLp.sub_apply, hx0, hx6]

/-- Cross product of the merging normals at wall `016`:
`n016 × n046 = -b4 • (x 6 - x 0)`. -/
theorem n016_cross_n046 {x : Fin 7 → ℝ³} (hfr : P126Frame x) :
    cross3 (cross3 (x 1 - x 0) (x 6 - x 0)) (cross3 (x 4 - x 0) (x 6 - x 0)) =
      -((x 4) 1) • (x 6 - x 0) := by
  rw [n016_eq hfr, n046_eq hfr]
  rcases hfr with ⟨_, hx0, _, hx6⟩
  ext i
  fin_cases i <;>
    simp [cross3, PiLp.smul_apply, PiLp.sub_apply, hx0, hx6]

/-- Orientation determinants of `{0, 1, 4, 6}` in `P126Frame`: each equals `± b4`. -/
theorem det_0164_eq {x : Fin 7 → ℝ³} (hfr : P126Frame x) :
    det3 (x 1 - x 0) (x 6 - x 0) (x 4 - x 0) = (x 4) 1 := by
  rcases hfr with ⟨hx1, hx0, _, hx6⟩
  simp [det3_expand, PiLp.sub_apply, hx1, hx0, hx6]

theorem det_0461_eq {x : Fin 7 → ℝ³} (hfr : P126Frame x) :
    det3 (x 4 - x 0) (x 6 - x 0) (x 1 - x 0) = -((x 4) 1) := by
  rcases hfr with ⟨hx1, hx0, _, hx6⟩
  simp [det3_expand, PiLp.sub_apply, hx1, hx0, hx6]

theorem det_1064_eq {x : Fin 7 → ℝ³} (hfr : P126Frame x) :
    det3 (x 0 - x 1) (x 6 - x 1) (x 4 - x 1) = -((x 4) 1) := by
  rcases hfr with ⟨hx1, hx0, _, hx6⟩
  simp [det3_expand, hx1, hx0, hx6]

theorem det_1046_eq {x : Fin 7 → ℝ³} (hfr : P126Frame x) :
    det3 (x 0 - x 1) (x 4 - x 1) (x 6 - x 1) = (x 4) 1 := by
  rcases hfr with ⟨hx1, hx0, _, hx6⟩
  simp [det3_expand, hx1, hx0, hx6]

theorem det_1460_eq {x : Fin 7 → ℝ³} (hfr : P126Frame x) :
    det3 (x 4 - x 1) (x 6 - x 1) (x 0 - x 1) = (x 4) 1 := by
  rcases hfr with ⟨hx1, hx0, _, hx6⟩
  simp [det3_expand, hx1, hx0, hx6]

/-! ### 3. `CbarIn` collar identities on wall `016` (`b4`) and mirror wall `012` (`c5`) -/

theorem det24_frame {x : Fin 7 → ℝ³} (hfr : P126Frame x) : det24 x = 1 := by
  rcases hfr with ⟨hx1, hx0, hx2, hx6⟩
  simp [det24, vol3, hx1, hx0, hx2, hx6]

theorem oblX0_frame {x : Fin 7 → ℝ³} (hfr : P126Frame x) (v : Fin 7) :
    oblX0 x v = (x v) 0 := by
  have hd := det24_frame hfr
  rcases hfr with ⟨hx1, _, hx2, hx6⟩
  simp [oblX0, hd, vol3, hx1, hx2, hx6]

theorem oblX2_frame {x : Fin 7 → ℝ³} (hfr : P126Frame x) (v : Fin 7) :
    oblX2 x v = (x v) 1 := by
  have hd := det24_frame hfr
  rcases hfr with ⟨hx1, hx0, _, hx6⟩
  simp [oblX2, hd, vol3, hx1, hx0, hx6]

theorem oblX6_frame {x : Fin 7 → ℝ³} (hfr : P126Frame x) (v : Fin 7) :
    oblX6 x v = (x v) 2 := by
  have hd := det24_frame hfr
  rcases hfr with ⟨hx1, hx0, hx2, _⟩
  simp [oblX6, hd, vol3, hx1, hx0, hx2]

theorem omega4_frame {x : Fin 7 → ℝ³} (hfr : P126Frame x) :
    omega4 x = ((x 4) 0 + (x 4) 2 - 1) / (x 4) 1 := by
  simp only [omega4, oblX0_frame hfr, oblX2_frame hfr, oblX6_frame hfr]

theorem omega5_frame {x : Fin 7 → ℝ³} (hfr : P126Frame x) :
    omega5 x = ((x 5) 0 + (x 5) 1 - 1) / (x 5) 2 := by
  simp only [omega5, oblX0_frame hfr, oblX2_frame hfr, oblX6_frame hfr]

/-- Exact `CbarIn` collar identity on wall `016` (`b4 = (x 4) 1`, `K = (x 4) 0 + (x 4) 2 - 1`):
`b4 * Delta24 x = K * (omega3 x * omega5 x - 1) - b4 * (2 + omega3 x + omega5 x)`. -/
theorem collar016_delta_eq {x : Fin 7 → ℝ³} (hfr : P126Frame x) (hb4 : (x 4) 1 ≠ 0) :
    (x 4) 1 * Delta24 x =
      ((x 4) 0 + (x 4) 2 - 1) * (omega3 x * omega5 x - 1) -
        (x 4) 1 * (2 + omega3 x + omega5 x) := by
  rw [Delta24, omega4_frame hfr]
  field_simp
  ring

/-- `CbarIn` threshold equivalence on wall `016`:
for `0 < b4`, `0 < omega3 x`, `0 < omega5 x`, `0 ≤ Delta24 x` iff
`b4 * (2 + omega3 x + omega5 x) ≤ K * (omega3 x * omega5 x - 1)`. -/
theorem collar016_delta_nonneg_iff {x : Fin 7 → ℝ³} (hfr : P126Frame x)
    (hb4 : 0 < (x 4) 1) (_h3 : 0 < omega3 x) (_h5 : 0 < omega5 x) :
    0 ≤ Delta24 x ↔
      (x 4) 1 * (2 + omega3 x + omega5 x) ≤
        ((x 4) 0 + (x 4) 2 - 1) * (omega3 x * omega5 x - 1) := by
  have hmul : 0 ≤ Delta24 x ↔ 0 ≤ (x 4) 1 * Delta24 x :=
    (mul_nonneg_iff_of_pos_left hb4).symm
  rw [hmul, collar016_delta_eq hfr hb4.ne']
  exact sub_nonneg

/-- Mirror `CbarIn` collar identity on wall `012` (`c5 = (x 5) 2`, `K' = (x 5) 0 + (x 5) 1 - 1`):
`c5 * Delta24 x = K' * (omega3 x * omega4 x - 1) - c5 * (2 + omega3 x + omega4 x)`. -/
theorem collar012_delta_eq {x : Fin 7 → ℝ³} (hfr : P126Frame x) (hc5 : (x 5) 2 ≠ 0) :
    (x 5) 2 * Delta24 x =
      ((x 5) 0 + (x 5) 1 - 1) * (omega3 x * omega4 x - 1) -
        (x 5) 2 * (2 + omega3 x + omega4 x) := by
  rw [Delta24, omega5_frame hfr]
  field_simp
  ring

/-- Mirror `CbarIn` threshold equivalence on wall `012`:
for `0 < c5`, `0 < omega3 x`, `0 < omega4 x`, `0 ≤ Delta24 x` iff
`c5 * (2 + omega3 x + omega4 x) ≤ K' * (omega3 x * omega4 x - 1)`. -/
theorem collar012_delta_nonneg_iff {x : Fin 7 → ℝ³} (hfr : P126Frame x)
    (hc5 : 0 < (x 5) 2) (_h3 : 0 < omega3 x) (_h4 : 0 < omega4 x) :
    0 ≤ Delta24 x ↔
      (x 5) 2 * (2 + omega3 x + omega4 x) ≤
        ((x 5) 0 + (x 5) 1 - 1) * (omega3 x * omega4 x - 1) := by
  have hmul : 0 ≤ Delta24 x ↔ 0 ≤ (x 5) 2 * Delta24 x :=
    (mul_nonneg_iff_of_pos_left hc5).symm
  rw [hmul, collar012_delta_eq hfr hc5.ne']
  exact sub_nonneg

/-! ### 4. Exact rational in-locus satisfiability with `0 < b4 < 1 / 100` -/

private theorem ip3_collar (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

/-- Exact rational collar witness with `b4 = 1 / 200 < 1 / 100`:
`x 4 = (4/5, 1/200, 4/5)`, `x 5 = (4/5, 4/5, 1/2)`, `s = 9/10`, `t = 9/10`,
`x 3 = (16/25, 1449/2000, 117/100)`. -/
noncomputable def collarWitX : Fin 7 → ℝ³ :=
  ![ !₂[1, 0, 0]
   , !₂[0, 0, 0]
   , !₂[0, 1, 0]
   , !₂[16 / 25, 1449 / 2000, 117 / 100]
   , !₂[4 / 5, 1 / 200, 4 / 5]
   , !₂[4 / 5, 4 / 5, 1 / 2]
   , !₂[0, 0, 1] ]

noncomputable def collarWitN : Fin 9 → ℝ³ :=
  ![ !₂[0, 0, -1]
   , !₂[0, -1, 0]
   , !₂[1 / 2, 1 / 2, -3 / 5]
   , !₂[459 / 800, 27 / 500, 1431 / 10000]
   , !₂[1 / 200, -3 / 5, 1 / 200]
   , !₂[-1, 0, 0]
   , !₂[77 / 800, 77 / 125, 231 / 2500]
   , !₂[-1789 / 2000, 16 / 25, 16 / 25]
   , !₂[583 / 4000, -33 / 125, 1441 / 2500] ]

theorem collarWit_frame : P126Frame collarWitX :=
  ⟨by ext i; fin_cases i <;> rfl, rfl, rfl, rfl⟩

theorem collarWit_b4 : 0 < (collarWitX 4) 1 ∧ (collarWitX 4) 1 < 1 / 100 := by
  simp [collarWitX]; norm_num

/-- `collarWitX` realises `S0xFac 9 s0x_S24`. -/
noncomputable def collarWitF : S0xFac 9 s0x_S24 collarWitX where
  f t y := ⟪collarWitN t, y - collarWitX (![0, 0, 0, 0, 0, 1, 2, 2, 3] t)⟫
  N := collarWitN
  hN t y z := by simp only [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;>
      first
      | (exfalso; revert hi; decide)
      | simp [collarWitN, collarWitX, ip3_collar]
    all_goals norm_num
  neg t i hi := by
    fin_cases t <;> fin_cases i <;>
      first
      | (exfalso; apply hi; decide)
      | simp [collarWitN, collarWitX, ip3_collar]
    all_goals norm_num

/-- `collarWitX` lies in `CbarIn` and satisfies the collar threshold of `collar016_delta_nonneg_iff`. -/
theorem collarWit_cbar : CbarIn collarWitX := by
  have hfr := collarWit_frame
  have h0 : ∀ v, oblX0 collarWitX v = (collarWitX v) 0 := oblX0_frame hfr
  have h2 : ∀ v, oblX2 collarWitX v = (collarWitX v) 1 := oblX2_frame hfr
  have h6 : ∀ v, oblX6 collarWitX v = (collarWitX v) 2 := oblX6_frame hfr
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [omega3, h0, h2, h6]; simp [collarWitX]; norm_num
  · simp only [omega4, h0, h2, h6]; simp [collarWitX]; norm_num
  · simp only [omega5, h0, h2, h6]; simp [collarWitX]; norm_num
  · simp only [Delta24, omega3, omega4, omega5, h0, h2, h6]; simp [collarWitX]; norm_num

end Minimality.T24.FacetCollar
