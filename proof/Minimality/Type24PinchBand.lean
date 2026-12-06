module

public import Minimality.Type24CoverCell
public import Minimality.Type24P126Geom
public import Minimality.Sym24Transport

/-!
# Type24PinchBand

Region theorem on the parallel-facet stratum `P126 = {a3 = a4 = a5 = 1}`: the PIV "pinch band"
(`OB1-CARBON-A163.md` Theorem 1A, item 1(a)):
1. `sigma4 := ![0, -b4, -c4]` lies in `closure (convSet cyc01234)` on all of `P126 + S0xFac`.
2. `rho1 := ![0, 1, -1]` lies in `closure (cellSet Y cyc01234)` via the resolving direction
   `d1 := ![1, -1, 0]` (`rho1 + δ • d1 ∈ cellSet Y cyc01234` for small `δ > 0`).
3. Wall-016 pinch-band theorem: under `S0xFac 9 s0x_S24 x` and `P126` frame coordinates
   `y = frameY x 1 0 2 6`, if `c4 * (G 2 2 - G 1 2) < b4 * (G 1 1 - G 1 2)` then
   `IsRupert (univ.image x)`.
   Mirror (wall 012 via `pi24`): if `b5 * (G 1 1 - G 1 2) < c5 * (G 2 2 - G 1 2)` then
   `IsRupert (univ.image x)`.
   Contrapositive: if `¬ IsRupert (univ.image x)` then
   `c5 * (G 2 2 - G 1 2) ≤ b5 * (G 1 1 - G 1 2) ∧ b4 * (G 1 1 - G 1 2) ≤ c4 * (G 2 2 - G 1 2)`.
4. Explicit rational satisfiability at `p126WitX` scaled by `diag(1, 2, 1/2)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.Frame Minimality.CornerEQ
  Minimality.CoverOB1 Minimality.T24.SAT Minimality.T24.P126 Minimality.T24.Sym

namespace Minimality.T24.PinchBand

/-- `P126` frame-coordinate predicate: `y := frameY x 1 0 2 6` is the standard corner frame
with `a3 = a4 = a5 = 1`. -/
def P126Coords (y : Fin 7 → Fin 3 → ℝ) : Prop :=
  y 1 = 0 ∧ y 0 = ![1, 0, 0] ∧ y 2 = ![0, 1, 0] ∧ y 6 = ![0, 0, 1] ∧
    y 3 0 = 1 ∧ y 4 0 = 1 ∧ y 5 0 = 1

/-- Cycle `0 → 1 → 2 → 3 → 4` in `Fin 3 → ℝ`. -/
def cyc01234 (y : Fin 7 → Fin 3 → ℝ) : ZMod 5 → Fin 3 → ℝ :=
  y ∘ ![0, 1, 2, 3, 4]

theorem cyc01234_inj {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) :
    Function.Injective (cyc01234 (frameY x 1 0 2 6)) := by
  have hY : Function.Injective (frameY x 1 0 2 6) := by
    intro i j hij
    apply EdgeViewLink.inj_of_fac24 F
    have hmul := congr_arg (Matrix.mulVec (frameE x 1 0 2 6)) hij
    simp only [frameY, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE), Matrix.one_mulVec] at hmul
    ext c
    have hc := congr_fun hmul c
    simp only [PiLp.sub_apply] at hc
    linarith
  have hc : Function.Injective (![0, 1, 2, 3, 4] : ZMod 5 → Fin 7) := by decide
  exact hY.comp hc

/-! ### Helper: `S0xFac` affine sign transfer to `frameY` coordinates -/

private theorem aff_frameY {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) = F.f t (x 1) +
      frameY x 1 0 2 6 i 0 * (F.f t (x 0) - F.f t (x 1)) +
      frameY x 1 0 2 6 i 1 * (F.f t (x 2) - F.f t (x 1)) +
      frameY x 1 0 2 6 i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hmul : Matrix.mulVec (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) = (x i - x 1).ofLp := by
    simp only [frameY, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE), Matrix.one_mulVec]
  have hx : x i - x 1 =
      frameY x 1 0 2 6 i 0 • (x 0 - x 1) +
      frameY x 1 0 2 6 i 1 • (x 2 - x 1) +
      frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
    ext c
    have hc := congr_fun hmul c
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hfn := F.hN t (x i) (x 1)
  have h0 := F.hN t (x 0) (x 1)
  have h2 := F.hN t (x 2) (x 1)
  have h6 := F.hN t (x 6) (x 1)
  rw [hx, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right] at hfn
  rw [← h0, ← h2, ← h6] at hfn
  linarith

private theorem det3_of (u v w : Fin 3 → ℝ) :
    (Matrix.of ![u, v, w]).det =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := by
  simp [Matrix.det_fin_three]; ring

private theorem omega_of (q u v : Fin 3 → ℝ) :
    omega q u v =
      u 0 * (v 1 * q 2 - v 2 * q 1) - u 1 * (v 0 * q 2 - v 2 * q 0) +
        u 2 * (v 0 * q 1 - v 1 * q 0) := by
  simp [omega, Matrix.det_fin_three]; ring

private theorem pos_coords_of_fac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) {y : Fin 7 → Fin 3 → ℝ}
    (hY : frameY x 1 0 2 6 = y) (hc : P126Coords y) :
    (0 < y 3 1 ∧ 0 < y 3 2 ∧ 0 < y 4 1 ∧ 0 < y 4 2 ∧ 0 < y 5 1 ∧ 0 < y 5 2) ∧
    (0 < y 3 1 * y 4 2 - y 3 2 * y 4 1) ∧
    (y 4 1 * y 5 2 - y 4 2 * y 5 1 < 0) ∧
    (0 < y 5 1 * y 3 2 - y 5 2 * y 3 1) ∧
    (0 < (y 4 1 - y 3 1) * (y 5 2 - y 3 2) - (y 4 2 - y 3 2) * (y 5 1 - y 3 1)) ∧
    (y 4 1 + y 4 2 < y 3 1 + y 3 2 ∧ y 5 1 + y 5 2 < y 3 1 + y 3 2) := by
  have hb_pos : ∀ i : Fin 7, i ∉ s0x_S24 1 → 0 < y i 1 := by
    intro i hi
    have h0 := aff_frameY F hE 1 i
    have z0 := F.zero 1 0 (by decide)
    have z1 := F.zero 1 1 (by decide)
    have z6 := F.zero 1 6 (by decide)
    have n2 := F.neg 1 2 (by decide)
    have ni := F.neg 1 i hi
    rw [hY, z0, z1, z6] at h0
    nlinarith
  have hc_pos : ∀ i : Fin 7, i ∉ s0x_S24 0 → 0 < y i 2 := by
    intro i hi
    have h0 := aff_frameY F hE 0 i
    have z0 := F.zero 0 0 (by decide)
    have z1 := F.zero 0 1 (by decide)
    have z2 := F.zero 0 2 (by decide)
    have n6 := F.neg 0 6 (by decide)
    have ni := F.neg 0 i hi
    rw [hY, z0, z1, z2] at h0
    nlinarith
  have hb3 : 0 < y 3 1 := hb_pos 3 (by decide)
  have hb4 : 0 < y 4 1 := hb_pos 4 (by decide)
  have hb5 : 0 < y 5 1 := hb_pos 5 (by decide)
  have hc3 : 0 < y 3 2 := hc_pos 3 (by decide)
  have hc4 : 0 < y 4 2 := hc_pos 4 (by decide)
  have hc5 : 0 < y 5 2 := hc_pos 5 (by decide)
  have hf4 : ∀ i : Fin 7, i ∉ s0x_S24 4 → y i 0 = 1 → y i 2 * y 4 1 < y i 1 * y 4 2 := by
    intro i hi hi0
    have a4 := aff_frameY F hE 4 4
    have ai := aff_frameY F hE 4 i
    have z0 := F.zero 4 0 (by decide)
    have z4 := F.zero 4 4 (by decide)
    have z6 := F.zero 4 6 (by decide)
    have n1 := F.neg 4 1 (by decide)
    have ni := F.neg 4 i hi
    rw [hY, z0, z4, z6, hc.2.2.2.2.2.1] at a4
    rw [hY, z0, z6, hi0] at ai
    have h4 : y 4 1 * F.f 4 (x 2) = (y 4 1 + y 4 2) * F.f 4 (x 1) := by linarith
    have hi' : y 4 1 * F.f 4 (x i) = (y i 1 * y 4 2 - y i 2 * y 4 1) * F.f 4 (x 1) := by
      calc y 4 1 * F.f 4 (x i)
          = y i 1 * (y 4 1 * F.f 4 (x 2)) - y 4 1 * (y i 1 + y i 2) * F.f 4 (x 1) := by
              rw [ai]; ring
        _ = (y i 1 * y 4 2 - y i 2 * y 4 1) * F.f 4 (x 1) := by rw [h4]; ring
    nlinarith
  have h34 : 0 < y 3 1 * y 4 2 - y 3 2 * y 4 1 := by
    linarith [hf4 3 (by decide) hc.2.2.2.2.1]
  have h45 : y 4 1 * y 5 2 - y 4 2 * y 5 1 < 0 := by
    linarith [hf4 5 (by decide) hc.2.2.2.2.2.2]
  have h53 : 0 < y 5 1 * y 3 2 - y 5 2 * y 3 1 := by
    have a5 := aff_frameY F hE 2 5
    have a3 := aff_frameY F hE 2 3
    have z0 := F.zero 2 0 (by decide)
    have z2 := F.zero 2 2 (by decide)
    have z5 := F.zero 2 5 (by decide)
    have n1 := F.neg 2 1 (by decide)
    have n3 := F.neg 2 3 (by decide)
    rw [hY, z0, z2, z5, hc.2.2.2.2.2.2] at a5
    rw [hY, z0, z2, hc.2.2.2.2.1] at a3
    have h5 : y 5 2 * F.f 2 (x 6) = (y 5 1 + y 5 2) * F.f 2 (x 1) := by linarith
    have h3' : y 5 2 * F.f 2 (x 3) = (y 3 2 * y 5 1 - y 3 1 * y 5 2) * F.f 2 (x 1) := by
      calc y 5 2 * F.f 2 (x 3)
          = y 3 2 * (y 5 2 * F.f 2 (x 6)) - y 5 2 * (y 3 1 + y 3 2) * F.f 2 (x 1) := by
              rw [a3]; ring
        _ = (y 3 2 * y 5 1 - y 3 1 * y 5 2) * F.f 2 (x 1) := by rw [h5]; ring
    nlinarith
  have h345 : 0 < (y 4 1 - y 3 1) * (y 5 2 - y 3 2) - (y 4 2 - y 3 2) * (y 5 1 - y 3 1) := by
    let D : ℝ := y 4 1 * y 5 2 - y 4 2 * y 5 1
    let s : ℝ := (y 3 1 * y 5 2 - y 3 2 * y 5 1) / D
    let t : ℝ := (y 4 1 * y 3 2 - y 4 2 * y 3 1) / D
    have hD : D < 0 := h45
    have hDne : D ≠ 0 := hD.ne
    have hs : 0 < s := div_pos_of_neg_of_neg (by linarith) hD
    have ht : 0 < t := div_pos_of_neg_of_neg (by linarith) hD
    have hb_eq : s * y 4 1 + t * y 5 1 = y 3 1 := by
      dsimp only [s, t]; field_simp [hDne]; dsimp only [D]; ring
    have hc_eq : s * y 4 2 + t * y 5 2 = y 3 2 := by
      dsimp only [s, t]; field_simp [hDne]; dsimp only [D]; ring
    have a3 := aff_frameY F hE 8 3
    have a4 := aff_frameY F hE 8 4
    have a5 := aff_frameY F hE 8 5
    have a0 := aff_frameY F hE 8 0
    have z3 := F.zero 8 3 (by decide)
    have z4 := F.zero 8 4 (by decide)
    have z6 := F.zero 8 6 (by decide)
    have n0 := F.neg 8 0 (by decide)
    have n5 := F.neg 8 5 (by decide)
    rw [hY, z3, z6, hc.2.2.2.2.1] at a3
    rw [hY, z4, z6, hc.2.2.2.2.2.1] at a4
    rw [hY, z6, hc.2.2.2.2.2.2] at a5
    rw [hY, hc.2.1, z6] at a0
    have h0' : F.f 8 (x 0) = F.f 8 (x 1) + (F.f 8 (x 0) - F.f 8 (x 1)) := by ring
    have hlin : (1 - s - t) * F.f 8 (x 0) + s * 0 + t * F.f 8 (x 5) = 0 := by
      calc (1 - s - t) * F.f 8 (x 0) + s * 0 + t * F.f 8 (x 5)
          = (1 - s - t) * F.f 8 (x 0) + s * (F.f 8 (x 1) + 1 * (F.f 8 (x 0) - F.f 8 (x 1)) +
              y 4 1 * (F.f 8 (x 2) - F.f 8 (x 1)) + y 4 2 * (0 - F.f 8 (x 1))) +
              t * (F.f 8 (x 1) + 1 * (F.f 8 (x 0) - F.f 8 (x 1)) +
              y 5 1 * (F.f 8 (x 2) - F.f 8 (x 1)) + y 5 2 * (0 - F.f 8 (x 1))) := by
              rw [← a4, ← a5]
        _ = F.f 8 (x 1) + 1 * (F.f 8 (x 0) - F.f 8 (x 1)) +
              (s * y 4 1 + t * y 5 1) * (F.f 8 (x 2) - F.f 8 (x 1)) +
              (s * y 4 2 + t * y 5 2) * (0 - F.f 8 (x 1)) := by ring
        _ = 0 := by rw [hb_eq, hc_eq, ← a3]
    have hst : 1 < s + t := by nlinarith
    have hid : (y 4 1 - y 3 1) * (y 5 2 - y 3 2) - (y 4 2 - y 3 2) * (y 5 1 - y 3 1) =
        (1 - s - t) * D := by
      rw [← hb_eq, ← hc_eq]; dsimp only [D]; ring
    rw [hid]
    exact mul_pos_of_neg_of_neg (by linarith) hD
  have hf7 : ∀ i : Fin 7, i ∉ s0x_S24 7 → y i 0 = 1 → y i 1 + y i 2 < y 3 1 + y 3 2 := by
    intro i hi hi0
    have a3 := aff_frameY F hE 7 3
    have ai := aff_frameY F hE 7 i
    have z2 := F.zero 7 2 (by decide)
    have z3 := F.zero 7 3 (by decide)
    have z6 := F.zero 7 6 (by decide)
    have n1 := F.neg 7 1 (by decide)
    have ni := F.neg 7 i hi
    rw [hY, z2, z3, z6, hc.2.2.2.2.1] at a3
    rw [hY, z2, z6, hi0] at ai
    have h0 : F.f 7 (x 0) = (y 3 1 + y 3 2) * F.f 7 (x 1) := by linarith
    have hi' : F.f 7 (x i) = ((y 3 1 + y 3 2) - (y i 1 + y i 2)) * F.f 7 (x 1) := by
      calc F.f 7 (x i)
          = F.f 7 (x 0) - (y i 1 + y i 2) * F.f 7 (x 1) := by linarith
        _ = ((y 3 1 + y 3 2) - (y i 1 + y i 2)) * F.f 7 (x 1) := by rw [h0]; ring
    nlinarith
  have hsum34 : y 4 1 + y 4 2 < y 3 1 + y 3 2 := hf7 4 (by decide) hc.2.2.2.2.2.1
  have hsum35 : y 5 1 + y 5 2 < y 3 1 + y 3 2 := hf7 5 (by decide) hc.2.2.2.2.2.2
  exact ⟨⟨hb3, hc3, hb4, hc4, hb5, hc5⟩, h34, h45, h53, h345, ⟨hsum34, hsum35⟩⟩

private theorem mem_closure_of_dir {S : Set (Fin 3 → ℝ)} (ρ d : Fin 3 → ℝ)
    (h : ∃ b : ℝ, 0 < b ∧ ∀ δ : ℝ, 0 < δ → δ < b → ρ + δ • d ∈ S) :
    ρ ∈ closure S := by
  obtain ⟨b, hb, hmem⟩ := h
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (b / 2) (ε / (2 * (‖d‖ + 1)))
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδb : δ < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨ρ + δ • d, hmem δ hδpos hδb, ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδpos.le]
  have h1 : δ ≤ ε / (2 * (‖d‖ + 1)) := min_le_right _ _
  have h2 : δ * ‖d‖ ≤ (ε / (2 * (‖d‖ + 1))) * ‖d‖ :=
    mul_le_mul_of_nonneg_right h1 (norm_nonneg d)
  have h3 : (ε / (2 * (‖d‖ + 1))) * ‖d‖ < ε / 2 := by
    have : ‖d‖ / (‖d‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc (ε / (2 * (‖d‖ + 1))) * ‖d‖ = (ε / 2) * (‖d‖ / (‖d‖ + 1)) := by field_simp
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left this (by positivity)
      _ = ε / 2 := mul_one _
  linarith

private theorem pos_add_smul_of_lex {r0 r1 : ℝ} (h : 0 < r0 ∨ (r0 = 0 ∧ 0 < r1)) :
    ∃ b : ℝ, 0 < b ∧ ∀ δ : ℝ, 0 < δ → δ < b → 0 < r0 + δ * r1 := by
  rcases h with h0 | ⟨rfl, h1⟩
  · refine ⟨r0 / (|r1| + 1), by positivity, fun δ hδ0 hδb => ?_⟩
    have : δ * |r1| < r0 := by
      calc δ * |r1| ≤ δ * (|r1| + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
        _ < (r0 / (|r1| + 1)) * (|r1| + 1) := mul_lt_mul_of_pos_right hδb (by positivity)
        _ = r0 := by field_simp
    linarith [neg_abs_le r1, mul_le_mul_of_nonneg_left (neg_abs_le r1) hδ0.le]
  · refine ⟨1, zero_lt_one, fun δ hδ0 _ => ?_⟩
    rw [zero_add]
    exact mul_pos hδ0 h1

private theorem cyc01234_at (y : Fin 7 → Fin 3 → ℝ) (i : ZMod 5) :
    cyc01234 y i = y (![0, 1, 2, 3, 4] i) := rfl

private theorem cyc01234_succ (y : Fin 7 → Fin 3 → ℝ) (i : ZMod 5) :
    cyc01234 y (i + 1) = y (![1, 2, 3, 4, 0] i) := by
  fin_cases i <;> rfl

private theorem cyc01234_succ2 (y : Fin 7 → Fin 3 → ℝ) (i : ZMod 5) :
    cyc01234 y (i + 2) = y (![2, 3, 4, 0, 1] i) := by
  fin_cases i <;> rfl

/-! ### 1. `sigma_4` in `closure (convSet cyc01234)` on all of `P126` -/

/-- `sigma4 := ![0, -b4, -c4]` lies in `closure (convSet (cyc01234 y))` on `P126`. -/
theorem sigma4_mem_closure_convSet {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) {y : Fin 7 → Fin 3 → ℝ}
    (hY : frameY x 1 0 2 6 = y) (hc : P126Coords y) :
    ![0, -y 4 1, -y 4 2] ∈ closure (convSet (cyc01234 y)) := by
  have ⟨⟨_, hc3, _, hc4, _, _⟩, h34, _, _, _, _⟩ := pos_coords_of_fac F hE hY hc
  let σ : Fin 3 → ℝ := ![0, -y 4 1, -y 4 2]
  let d : Fin 3 → ℝ := ![1, 1, 0]
  have hlex : ∀ i : ZMod 5,
      0 < omega σ (cyc01234 y (i + 1) - cyc01234 y i) (cyc01234 y (i + 2) - cyc01234 y i) ∨
      (omega σ (cyc01234 y (i + 1) - cyc01234 y i) (cyc01234 y (i + 2) - cyc01234 y i) = 0 ∧
       0 < omega d (cyc01234 y (i + 1) - cyc01234 y i) (cyc01234 y (i + 2) - cyc01234 y i)) := by
    intro i
    rw [cyc01234_succ, cyc01234_succ2, cyc01234_at]
    rcases hc with ⟨hy1, hy0, hy2, hy6, ha3, ha4, ha5⟩
    fin_cases i <;> dsimp
    · left; simp only [omega_of, hy0, hy1, hy2, σ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [omega_of, hy1, hy2, ha3, σ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [omega_of, hy2, ha3, ha4, σ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · right
      refine ⟨?_, ?_⟩
      · simp only [omega_of, hy0, ha3, ha4, σ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · simp only [omega_of, hy0, ha3, ha4, d, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · right
      refine ⟨?_, ?_⟩
      · simp only [omega_of, hy0, hy1, ha4, σ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · simp only [omega_of, hy0, hy1, ha4, d, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  have hbound : ∀ i : ZMod 5, ∃ b : ℝ, 0 < b ∧ ∀ δ : ℝ, 0 < δ → δ < b →
      0 < omega (σ + δ • d) (cyc01234 y (i + 1) - cyc01234 y i)
        (cyc01234 y (i + 2) - cyc01234 y i) := by
    intro i
    obtain ⟨b, hb, hpos⟩ := pos_add_smul_of_lex (hlex i)
    refine ⟨b, hb, fun δ hδ0 hδb => ?_⟩
    have hsplit : omega (σ + δ • d) (cyc01234 y (i + 1) - cyc01234 y i)
        (cyc01234 y (i + 2) - cyc01234 y i) =
        omega σ (cyc01234 y (i + 1) - cyc01234 y i) (cyc01234 y (i + 2) - cyc01234 y i) +
        δ * omega d (cyc01234 y (i + 1) - cyc01234 y i) (cyc01234 y (i + 2) - cyc01234 y i) := by
      simp only [omega, Matrix.det_fin_three, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hsplit]
    exact hpos δ hδ0 hδb
  choose bf hbf_pos hbf using hbound
  let B : ℝ := (Finset.univ : Finset (ZMod 5)).inf' Finset.univ_nonempty bf
  have hB : 0 < B := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hbf_pos i
  refine mem_closure_of_dir σ d ⟨B, hB, fun δ hδ0 hδB i => ?_⟩
  exact hbf i δ hδ0 (lt_of_lt_of_le hδB (Finset.inf'_le bf (Finset.mem_univ i)))

/-! ### 2. `rho_1` in `closure (cellSet Y cyc01234)` on `P126` via `d_1 = y 0 - y 2` -/

/-- `rho1 := ![0, 1, -1]` lies in `closure (cellSet (univ.image y) (cyc01234 y))` on `P126`,
resolved by `d1 := ![1, -1, 0]` (`rho1 + δ • d1 ∈ cellSet` for small `δ > 0`). -/
theorem rho1_mem_closure_cellSet {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) {y : Fin 7 → Fin 3 → ℝ}
    (hY : frameY x 1 0 2 6 = y) (hc : P126Coords y) :
    ![0, 1, -1] ∈ closure (cellSet (univ.image y) (cyc01234 y)) := by
  have ⟨⟨hb3, hc3, hb4, hc4, hb5, hc5⟩, h34, h45, h53, h345, ⟨hsum34, hsum35⟩⟩ :=
    pos_coords_of_fac F hE hY hc
  let ρ : Fin 3 → ℝ := ![0, 1, -1]
  let d : Fin 3 → ℝ := ![1, -1, 0]
  have hpair : ∀ (i : ZMod 5) (w : Fin 7),
      cyc01234 y i ≠ y w → cyc01234 y (i + 1) ≠ y w →
      0 < (Matrix.of ![cyc01234 y (i + 1) - cyc01234 y i, y w - cyc01234 y i, ρ]).det ∨
      ((Matrix.of ![cyc01234 y (i + 1) - cyc01234 y i, y w - cyc01234 y i, ρ]).det = 0 ∧
       0 < (Matrix.of ![cyc01234 y (i + 1) - cyc01234 y i, y w - cyc01234 y i, d]).det) := by
    intro i w h1 h2
    rw [cyc01234_succ] at h2 ⊢
    rw [cyc01234_at] at h1 ⊢
    rcases hc with ⟨hy1, hy0, hy2, hy6, ha3, ha4, ha5⟩
    fin_cases i <;> fin_cases w <;> dsimp at h1 h2 ⊢ <;>
      (try exact absurd rfl h1) <;> (try exact absurd rfl h2)
    -- i = 0 (0 -> 1)
    · left; simp only [det3_of, hy0, hy1, hy2, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · left; simp only [det3_of, hy0, hy1, ha3, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, hy0, hy1, ha4, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, hy0, hy1, ha5, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, hy0, hy1, hy6, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    -- i = 1 (1 -> 2)
    · left; simp only [det3_of, hy1, hy2, hy0, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · left; simp only [det3_of, hy1, hy2, ha3, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · left; simp only [det3_of, hy1, hy2, ha4, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · left; simp only [det3_of, hy1, hy2, ha5, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · right; refine ⟨?_, ?_⟩
      · simp only [det3_of, hy1, hy2, hy6, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
      · simp only [det3_of, hy1, hy2, hy6, d, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    -- i = 2 (2 -> 3)
    · left; simp only [det3_of, hy2, ha3, hy0, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, hy2, ha3, hy1, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · left; simp only [det3_of, hy2, ha3, ha4, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, hy2, ha3, ha5, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · right; refine ⟨?_, ?_⟩
      · simp only [det3_of, hy2, ha3, hy6, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · simp only [det3_of, hy2, ha3, hy6, d, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    -- i = 3 (3 -> 4)
    · right; refine ⟨?_, ?_⟩
      · simp only [det3_of, ha3, ha4, hy0, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · simp only [det3_of, ha3, ha4, hy0, d, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, ha3, ha4, hy1, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, ha3, ha4, hy2, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · right; refine ⟨?_, ?_⟩
      · simp only [det3_of, ha3, ha4, ha5, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · simp only [det3_of, ha3, ha4, ha5, d, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, ha3, ha4, hy6, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    -- i = 4 (4 -> 0)
    · left; simp only [det3_of, ha4, hy0, hy1, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, ha4, hy0, hy2, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · right; refine ⟨?_, ?_⟩
      · simp only [det3_of, ha4, hy0, ha3, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · simp only [det3_of, ha4, hy0, ha3, d, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · right; refine ⟨?_, ?_⟩
      · simp only [det3_of, ha4, hy0, ha5, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · simp only [det3_of, ha4, hy0, ha5, d, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, ha4, hy0, hy6, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  have hdet_add : ∀ (u v q1 q2 : Fin 3 → ℝ) (δ : ℝ),
      (Matrix.of ![u, v, q1 + δ • q2]).det =
        (Matrix.of ![u, v, q1]).det + δ * (Matrix.of ![u, v, q2]).det := by
    intro u v q1 q2 δ
    simp only [Matrix.det_fin_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hbound : ∀ p : ZMod 5 × Fin 7, ∃ b : ℝ, 0 < b ∧ ∀ δ : ℝ, 0 < δ → δ < b →
      (cyc01234 y p.1 ≠ y p.2 → cyc01234 y (p.1 + 1) ≠ y p.2 →
        0 < (Matrix.of ![cyc01234 y (p.1 + 1) - cyc01234 y p.1,
          y p.2 - cyc01234 y p.1, ρ + δ • d]).det) := by
    intro ⟨i, w⟩
    by_cases hne1 : cyc01234 y i = y w
    · exact ⟨1, zero_lt_one, fun _ _ _ h1 => absurd hne1 h1⟩
    by_cases hne2 : cyc01234 y (i + 1) = y w
    · exact ⟨1, zero_lt_one, fun _ _ _ _ h2 => absurd hne2 h2⟩
    obtain ⟨b, hb, hpos⟩ := pos_add_smul_of_lex (hpair i w hne1 hne2)
    refine ⟨b, hb, fun δ hδ0 hδb _ _ => ?_⟩
    rw [hdet_add]
    exact hpos δ hδ0 hδb
  choose bf hbf_pos hbf using hbound
  let B : ℝ := (Finset.univ : Finset (ZMod 5 × Fin 7)).inf' Finset.univ_nonempty bf
  have hB : 0 < B := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ => hbf_pos p
  refine mem_closure_of_dir ρ d ⟨B, hB, fun δ hδ0 hδB i v hv h1 h2 => ?_⟩
  obtain ⟨w, -, rfl⟩ := mem_image.1 hv
  exact hbf (i, w) δ hδ0 (lt_of_lt_of_le hδB (Finset.inf'_le bf (Finset.mem_univ (i, w))))
    (Ne.symm h1) (Ne.symm h2)

/-! ### 3. Pinch-band theorems (wall 016, mirror wall 012, and contrapositive) -/

/-- **Pinch-band theorem (wall 016 side):**
For any `S0xFac 9 s0x_S24` solid `x` whose frame coordinates `y = frameY x 1 0 2 6` lie on `P126`
(`a3 = a4 = a5 = 1`), if the Gram matrix `G = frameGram x 1 0 2 6` satisfies
`c4 * (G 2 2 - G 1 2) < b4 * (G 1 1 - G 1 2)`, then `x` is Rupert. -/
theorem pinchBand_016 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) {y : Fin 7 → Fin 3 → ℝ}
    (hY : frameY x 1 0 2 6 = y) (hc : P126Coords y)
    (hband : y 4 2 * (frameGram x 1 0 2 6 2 2 - frameGram x 1 0 2 6 1 2) <
      y 4 1 * (frameGram x 1 0 2 6 1 1 - frameGram x 1 0 2 6 1 2)) :
    IsRupert (univ.image x) := by
  let ρ : Fin 3 → ℝ := ![0, 1, -1]
  let σ : Fin 3 → ℝ := ![0, -y 4 1, -y 4 2]
  have hρ : ρ ∈ closure (cellSet (univ.image (frameY x 1 0 2 6)) (cyc01234 (frameY x 1 0 2 6))) := by
    rw [hY]; exact rho1_mem_closure_cellSet F hE hY hc
  have hσ : σ ∈ closure (convSet (cyc01234 (frameY x 1 0 2 6))) := by
    rw [hY]; exact sigma4_mem_closure_convSet F hE hY hc
  have hpos : 0 < pairG (frameGram x 1 0 2 6) (pivC ρ σ) := by
    have hs21 := frameGram_symm x 1 0 2 6 2 1
    simp only [pairG, pivC, ρ, σ, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hs21]
    linarith
  exact pivLeaf_frame x 1 0 2 6 hE (by norm_num) (cyc01234 (frameY x 1 0 2 6))
    (cyc01234_inj F hE) (fun i => mem_image.2 ⟨![0, 1, 2, 3, 4] i, mem_univ _, rfl⟩)
    hρ hσ hpos

/-- **Pinch-band mirror theorem (wall 012 side, via `pi24`):**
Under the same `P126` hypotheses, if `b5 * (G 1 1 - G 1 2) < c5 * (G 2 2 - G 1 2)`,
then `x` is Rupert. -/
theorem pinchBand_012 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) {y : Fin 7 → Fin 3 → ℝ}
    (hY : frameY x 1 0 2 6 = y) (hc : P126Coords y)
    (hband : y 5 1 * (frameGram x 1 0 2 6 1 1 - frameGram x 1 0 2 6 1 2) <
      y 5 2 * (frameGram x 1 0 2 6 2 2 - frameGram x 1 0 2 6 1 2)) :
    IsRupert (univ.image x) := by
  let x' : Fin 7 → ℝ³ := x ∘ pi24
  let F' : S0xFac 9 s0x_S24 x' := sym24 F
  let swap : Fin 3 → Fin 3 := ![0, 2, 1]
  have hE' : frameE x' 1 0 2 6 = (frameE x 1 0 2 6).submatrix id swap := by
    ext i j
    fin_cases j <;> simp [frameE, x', pi24, swap]
  have hdet' : (frameE x' 1 0 2 6).det ≠ 0 := by
    have hdet_eq : (frameE x' 1 0 2 6).det = -(frameE x 1 0 2 6).det := by
      rw [hE']
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, swap,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hdet_eq]
    exact neg_ne_zero.mpr hE
  let y' : Fin 7 → Fin 3 → ℝ := fun i a => y (pi24 i) (swap a)
  have hY' : frameY x' 1 0 2 6 = y' := by
    have hEinv : ∀ i, Matrix.mulVec (frameE x' 1 0 2 6) (y' i) = (x' i - x' 1).ofLp := by
      intro i
      have hi : Matrix.mulVec (frameE x 1 0 2 6) (y (pi24 i)) = (x (pi24 i) - x 1).ofLp := by
        have hfy : frameY x 1 0 2 6 (pi24 i) =
            Matrix.mulVec (frameE x 1 0 2 6)⁻¹ (x (pi24 i) - x 1).ofLp := rfl
        rw [← hY, hfy, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE), Matrix.one_mulVec]
      ext r
      have hr := congr_fun hi r
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hr ⊢
      rw [hE']
      simp only [x', y', swap, Function.comp_apply, Matrix.submatrix_apply, id_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply] at hr ⊢
      rw [show pi24 1 = 1 from rfl]
      linarith
    ext i a
    have hmul := congr_arg (Matrix.mulVec (frameE x' 1 0 2 6)⁻¹) (hEinv i)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet'),
      Matrix.one_mulVec] at hmul
    have hfy : frameY x' 1 0 2 6 i = Matrix.mulVec (frameE x' 1 0 2 6)⁻¹ (x' i - x' 1).ofLp := rfl
    rw [hfy, ← hmul]
  have hc' : P126Coords y' := by
    rcases hc with ⟨hy1, hy0, hy2, hy6, ha3, ha4, ha5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext a; fin_cases a <;> simp [y', pi24, hy1]
    · ext a; fin_cases a <;> simp [y', pi24, swap, hy0]
    · ext a; fin_cases a <;> simp [y', pi24, swap, hy6]
    · ext a; fin_cases a <;> simp [y', pi24, swap, hy2]
    · simpa [y', pi24, swap] using ha3
    · simpa [y', pi24, swap] using ha5
    · simpa [y', pi24, swap] using ha4
  have hG' : ∀ a b, frameGram x' 1 0 2 6 a b = frameGram x 1 0 2 6 (swap a) (swap b) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [frameGram, x', pi24, swap]
  have hband' : y' 4 2 * (frameGram x' 1 0 2 6 2 2 - frameGram x' 1 0 2 6 1 2) <
      y' 4 1 * (frameGram x' 1 0 2 6 1 1 - frameGram x' 1 0 2 6 1 2) := by
    rw [hG', hG', hG']
    have hs12 := frameGram_symm x 1 0 2 6 1 2
    simpa [y', pi24, swap, hs12] using hband
  exact isRupert_of_comp_pi24 (pinchBand_016 F' hdet' hY' hc' hband')

/-- **Contrapositive pinch-band corollary (without division):**
If a `P126` solid `x` is not Rupert, its Gram matrix `G = frameGram x 1 0 2 6` is trapped in
the pinch band `c5 / b5 ≤ (G 1 1 - G 1 2) / (G 2 2 - G 1 2) ≤ c4 / b4`, stated without division. -/
theorem not_rupert_pinchBand {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) {y : Fin 7 → Fin 3 → ℝ}
    (hY : frameY x 1 0 2 6 = y) (hc : P126Coords y)
    (hnot : ¬ IsRupert (univ.image x)) :
    y 5 2 * (frameGram x 1 0 2 6 2 2 - frameGram x 1 0 2 6 1 2) ≤
      y 5 1 * (frameGram x 1 0 2 6 1 1 - frameGram x 1 0 2 6 1 2) ∧
    y 4 1 * (frameGram x 1 0 2 6 1 1 - frameGram x 1 0 2 6 1 2) ≤
      y 4 2 * (frameGram x 1 0 2 6 2 2 - frameGram x 1 0 2 6 1 2) :=
  ⟨not_lt.mp fun h => hnot (pinchBand_012 F hE hY hc h),
   not_lt.mp fun h => hnot (pinchBand_016 F hE hY hc h)⟩

/-! ### 4. Explicit rational satisfiability -/

/-- Scaled `p126WitX` by `E = diag(1, 2, 1/2)`, so `frameGram = diag(1, 4, 1/4)` satisfies
`c4 * (G 2 2 - G 1 2) = 9/40 < 4/5 = b4 * (G 1 1 - G 1 2)`. -/
noncomputable def pbWitX : Fin 7 → ℝ³ :=
  fun i => !₂[(p126WitX i) 0, 2 * (p126WitX i) 1, (1 / 2 : ℝ) * (p126WitX i) 2]

noncomputable def pbScaleInv (z : ℝ³) : ℝ³ :=
  !₂[z 0, (1 / 2 : ℝ) * z 1, 2 * z 2]

noncomputable def pbWitF : S0xFac 9 s0x_S24 pbWitX where
  f t z := p126WitF.f t (pbScaleInv z)
  N t := pbScaleInv (p126WitF.N t)
  hN t y z := by
    have h0 := p126WitF.hN t (pbScaleInv y) (pbScaleInv z)
    rw [h0]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      pbScaleInv, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  zero t i hi := by
    have heq : pbScaleInv (pbWitX i) = p126WitX i := by
      ext c; fin_cases c <;> simp [pbScaleInv, pbWitX]
    rw [heq]; exact p126WitF.zero t i hi
  neg t i hi := by
    have heq : pbScaleInv (pbWitX i) = p126WitX i := by
      ext c; fin_cases c <;> simp [pbScaleInv, pbWitX]
    rw [heq]; exact p126WitF.neg t i hi

theorem pbWit_frameE : frameE pbWitX 1 0 2 6 = Matrix.diagonal ![1, 2, (1 / 2 : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frameE, pbWitX, p126WitX, Matrix.diagonal]

theorem pbWit_det_ne : (frameE pbWitX 1 0 2 6).det ≠ 0 := by
  rw [pbWit_frameE, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

theorem pbWit_frameY : frameY pbWitX 1 0 2 6 = fun i => (p126WitX i).ofLp := by
  ext i c
  have hE : (frameE pbWitX 1 0 2 6)⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℝ), 2] := by
    rw [pbWit_frameE]
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal, Matrix.mul_apply]
  simp only [frameY, hE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases c <;> simp [pbWitX, p126WitX, Matrix.diagonal]

theorem pbWit_p126 : P126Coords (fun i => (p126WitX i).ofLp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext c; fin_cases c <;> simp [p126WitX]
  · ext c; fin_cases c <;> simp [p126WitX]
  · ext c; fin_cases c <;> simp [p126WitX]
  · ext c; fin_cases c <;> simp [p126WitX]
  · simp [p126WitX]
  · simp [p126WitX]
  · simp [p126WitX]

theorem pbWit_band :
    (p126WitX 4).ofLp 2 * (frameGram pbWitX 1 0 2 6 2 2 - frameGram pbWitX 1 0 2 6 1 2) <
      (p126WitX 4).ofLp 1 * (frameGram pbWitX 1 0 2 6 1 1 - frameGram pbWitX 1 0 2 6 1 2) := by
  simp [frameGram, pbWitX, p126WitX, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem pbWit_rupert : IsRupert (univ.image pbWitX) :=
  pinchBand_016 pbWitF pbWit_det_ne pbWit_frameY pbWit_p126 pbWit_band

end Minimality.T24.PinchBand
