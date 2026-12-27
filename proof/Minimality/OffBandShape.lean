module

public import MathlibSubset
public import Minimality.TailClassALits
public import Minimality.TailK2Closed
public import Minimality.OffBandWlog

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandShape

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly Minimality.T24
  Minimality.Frame Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.TailFlipFacet
  Minimality.T24.Corner Minimality.T24.Stmt Minimality.TailWire Minimality.TailSplit
  Minimality.TailK2Wire Minimality.TailK2Close Minimality.T24.Sym Minimality.TailMirror
    Minimality.HeadMirrorMid
  Minimality.T24.ChamberAssembly Minimality.T24.M4 Minimality.OffBandWlog


/-! ### Vector algebra -/

private theorem det3_c (A B C : ℝ³) (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    Minimality.det3 (a1 • A + a2 • B + a3 • C) (b1 • A + b2 • B + b3 • C)
      (c1 • A + c2 • B + c3 • C) =
    (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) *
      Minimality.det3 A B C := by
  simp only [Minimality.det3, cross, PiLp.inner_apply, Fin.sum_univ_three, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  simp
  ring

private theorem det3_mul (A B C D E G : ℝ³) :
    Minimality.det3 A B C * Minimality.det3 D E G =
      ⟪A, D⟫ * (⟪B, E⟫ * ⟪C, G⟫ - ⟪B, G⟫ * ⟪C, E⟫)
      - ⟪A, E⟫ * (⟪B, D⟫ * ⟪C, G⟫ - ⟪B, G⟫ * ⟪C, D⟫)
      + ⟪A, G⟫ * (⟪B, D⟫ * ⟪C, E⟫ - ⟪B, E⟫ * ⟪C, D⟫) := by
  simp only [Minimality.det3, cross, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial]
  simp
  ring

private theorem cramerV558 (A B C w : ℝ³) :
    Minimality.det3 A B C • w = Minimality.det3 w B C • A + Minimality.det3 A w C • B
      + Minimality.det3 A B w • C := by
  ext i
  fin_cases i <;>
  · simp only [Minimality.det3, cross, PiLp.inner_apply, Fin.sum_univ_three, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    simp
    ring


/-! ### Facet values and the barycentric data -/

section vals
variable {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)

private theorem val3 (τ : Fin 9) {i j l m : Fin 7} {p q r : ℝ}
    (hx : x i - x 0 = p • (x j - x 0) + q • (x l - x 0) + r • (x m - x 0)) :
    F.f τ (x i) - F.f τ (x 0) = p * (F.f τ (x j) - F.f τ (x 0)) + q * (F.f τ (x l) - F.f τ (x 0))
      + r * (F.f τ (x m) - F.f τ (x 0)) := by
  have := congrArg (fun v => ⟪F.N τ, v⟫) hx
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at this
  exact this

include F in
theorem delta_ne : Minimality.det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := by
  intro h
  have key := det3_mul (F.N 2) (F.N 3) (F.N 4) (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)
  rw [h, mul_zero] at key
  simp only [F.inner_sub] at key
  have z2 := F.zero 2 0 (by decide)
  have z5 := F.zero 2 5 (by decide)
  have z30 := F.zero 3 0 (by decide)
  have z34 := F.zero 3 4 (by decide)
  have z35 := F.zero 3 5 (by decide)
  have z40 := F.zero 4 0 (by decide)
  have z44 := F.zero 4 4 (by decide)
  have z46 := F.zero 4 6 (by decide)
  have n24 := F.neg 2 4 (by decide)
  have n36 := F.neg 3 6 (by decide)
  have n45 := F.neg 4 5 (by decide)
  rw [z2, z5, z30, z34, z35, z40, z44, z46] at key
  have : F.f 2 (x 4) * F.f 3 (x 6) * F.f 4 (x 5) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg n24 n36) n45
  linarith

private theorem exists_abg (hΔ : Minimality.det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0) :
    ∃ a b g : ℝ, x 2 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + g • (x 6 - x 0) := by
  have h := cramerV558 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) (x 2 - x 0)
  refine ⟨Minimality.det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0) / Minimality.det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0),
    Minimality.det3 (x 4 - x 0) (x 2 - x 0) (x 6 - x 0) / Minimality.det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0),
    Minimality.det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 0) / Minimality.det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0), ?_⟩
  set D := Minimality.det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)
  calc x 2 - x 0 = D⁻¹ • (D • (x 2 - x 0)) := by
        rw [smul_smul, inv_mul_cancel₀ hΔ, one_smul]
    _ = _ := by
        rw [h]
        simp only [smul_add, smul_smul, div_eq_inv_mul]

/-- The data: real relations among the facet values. -/
structure Rel (s t a b g : ℝ) : Prop where
  hk : 0 < s + t - 1
  hg : 0 < g
  hb : 0 < b
  e83 : (s + t - 1) * F.f 8 (x 0) = t * F.f 8 (x 5)
  e63 : (s + t - 1) * F.f 6 (x 0) = s * F.f 6 (x 4)
  e82 : F.f 8 (x 2) = (1 - a - b - g) * F.f 8 (x 0) + b * F.f 8 (x 5)
  e62 : 0 = (1 - a - b - g) * F.f 6 (x 0) + a * F.f 6 (x 4) + g * F.f 6 (x 6)
  e22 : 0 = a * F.f 2 (x 4) + g * F.f 2 (x 6)
  e23 : F.f 2 (x 3) = s * F.f 2 (x 4)
  e43 : F.f 4 (x 3) = t * F.f 4 (x 5)
  e42 : F.f 4 (x 2) = b * F.f 4 (x 5)

theorem rel_of {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ∃ a b g : ℝ, x 2 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + g • (x 6 - x 0) ∧
      Rel F s t a b g := by
  obtain ⟨a, b, g, hx2⟩ := exists_abg (delta_ne F)
  refine ⟨a, b, g, hx2, ?_⟩
  have hx3' : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0:ℝ) • (x 6 - x 0) := by
    rw [hx3]; simp
  have z8_3 := F.zero 8 3 (by decide)
  have z8_4 := F.zero 8 4 (by decide)
  have z8_6 := F.zero 8 6 (by decide)
  have z6_2 := F.zero 6 2 (by decide)
  have z6_3 := F.zero 6 3 (by decide)
  have z6_5 := F.zero 6 5 (by decide)
  have z2_0 := F.zero 2 0 (by decide)
  have z2_2 := F.zero 2 2 (by decide)
  have z2_5 := F.zero 2 5 (by decide)
  have z4_0 := F.zero 4 0 (by decide)
  have z4_4 := F.zero 4 4 (by decide)
  have z4_6 := F.zero 4 6 (by decide)
  have z3_0 := F.zero 3 0 (by decide)
  have z3_4 := F.zero 3 4 (by decide)
  have z3_5 := F.zero 3 5 (by decide)
  have v83 := val3 F 8 hx3'
  have v63 := val3 F 6 hx3'
  have v43 := val3 F 4 hx3'
  have v23 := val3 F 2 hx3'
  have v82 := val3 F 8 hx2
  have v62 := val3 F 6 hx2
  have v22 := val3 F 2 hx2
  have v32 := val3 F 3 hx2
  have v42 := val3 F 4 hx2
  have n80 := F.neg 8 0 (by decide)
  have n85 := F.neg 8 5 (by decide)
  have n36 := F.neg 3 6 (by decide)
  have n32 := F.neg 3 2 (by decide)
  have n45 := F.neg 4 5 (by decide)
  have n42 := F.neg 4 2 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (s + t - 1) * F.f 8 (x 0) = t * F.f 8 (x 5) := by
      rw [z8_3, z8_4, z8_6] at v83; linear_combination v83
    by_contra h
    push Not at h
    linarith only [this, mul_neg_of_pos_of_neg ht n85, mul_nonneg_of_nonpos_of_nonpos h n80.le]
  · rw [z3_0, z3_4, z3_5] at v32
    by_contra h
    push Not at h
    linarith only [v32, n32, mul_nonneg_of_nonpos_of_nonpos h n36.le]
  · rw [z4_0, z4_4, z4_6] at v42
    by_contra h
    push Not at h
    linarith only [v42, n42, mul_nonneg_of_nonpos_of_nonpos h n45.le]
  · rw [z8_3, z8_4] at v83; linarith only [v83]
  · rw [z6_3, z6_5] at v63; linarith only [v63]
  · rw [z8_4, z8_6] at v82; linarith only [v82]
  · rw [z6_2, z6_5] at v62; linarith only [v62]
  · rw [z2_0, z2_2, z2_5] at v22; linarith only [v22]
  · rw [z2_0, z2_5] at v23; linarith only [v23]
  · rw [z4_0, z4_4, z4_6] at v43; linarith only [v43]
  · rw [z4_0, z4_4, z4_6] at v42; linarith only [v42]


/-! ### Algebra -/

variable {s t a b g : ℝ}

private theorem alg_d2c (R : Rel F s t a b g) :
    (s + t - 1) * g * F.f 6 (x 6) = F.f 6 (x 4) * (a * (1 - t) - s + b * s + g * s) := by
  linear_combination (-(s + t - 1)) * R.e62 + (-(1 - a - b - g)) * R.e63

theorem alg_D2 (R : Rel F s t a b g) :
    F.f 8 (x 5) * (t * (1 - a - g) + (s - 1) * b) = (s + t - 1) * F.f 8 (x 2) := by
  linear_combination (-(s + t - 1)) * R.e82 + (-(1 - a - b - g)) * R.e83

theorem d2c_pos (R : Rel F s t a b g) : 0 < a * (1 - t) - s + b * s + g * s := by
  have h := alg_d2c F R
  have n64 := F.neg 6 4 (by decide)
  have n66 := F.neg 6 6 (by decide)
  have hk := R.hk
  have hg := R.hg
  by_contra hn
  push Not at hn
  have : F.f 6 (x 4) * (a * (1 - t) - s + b * s + g * s) ≥ 0 :=
    mul_nonneg_of_nonpos_of_nonpos n64.le hn
  linarith [mul_pos hk hg, mul_neg_of_pos_of_neg (mul_pos hk hg) n66]

private theorem apgs_nonneg (R : Rel F s t a b g) (hC : 0 ≤ ⟪F.N 2, x 6 - x 3⟫) : 0 ≤ a + g * s := by
  rw [F.inner_sub] at hC
  have e22 := R.e22
  have e23 := R.e23
  have n24 := F.neg 2 4 (by decide)
  have hg := R.hg
  by_contra hn
  push Not at hn
  have : (a + g * s) * F.f 2 (x 4) > 0 := mul_pos_of_neg_of_neg hn n24
  nlinarith [mul_nonneg hg.le hC]

/-! ### Determinants in the basis `x4 - x0, x5 - x0, x6 - x0` -/

def cf (s t a b g : ℝ) : Fin 7 → ℝ × ℝ × ℝ :=
  ![(0, 0, 0), (0, 0, 0), (a, b, g), (s, t, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]

private theorem xdiff {x : Fin 7 → ℝ³} {s t a b g : ℝ}
    (hx2 : x 2 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + g • (x 6 - x 0))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (i j : Fin 7) (hi : i ≠ 1) (hj : j ≠ 1) :
    x i - x j = ((cf s t a b g i).1 - (cf s t a b g j).1) • (x 4 - x 0)
      + ((cf s t a b g i).2.1 - (cf s t a b g j).2.1) • (x 5 - x 0)
      + ((cf s t a b g i).2.2 - (cf s t a b g j).2.2) • (x 6 - x 0) := by
  have key : ∀ i : Fin 7, i ≠ 1 → x i - x 0 = (cf s t a b g i).1 • (x 4 - x 0)
      + (cf s t a b g i).2.1 • (x 5 - x 0) + (cf s t a b g i).2.2 • (x 6 - x 0) := by
    intro i hi
    fin_cases i
    · simp [cf]
    · exact absurd rfl hi
    · simpa [cf] using hx2
    · simpa [cf] using hx3
    · simp [cf]
    · simp [cf]
    · simp [cf]
  have e : x i - x j = (x i - x 0) - (x j - x 0) := by abel
  rw [e, key i hi, key j hj]
  module

theorem det3_pts {x : Fin 7 → ℝ³} {s t a b g : ℝ}
    (hx2 : x 2 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + g • (x 6 - x 0))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (i1 j1 i2 j2 i3 j3 : Fin 7)
    (hne : (1 : Fin 7) ∉ ({i1, j1, i2, j2, i3, j3} : Finset (Fin 7))) :
    Minimality.det3 (x i1 - x j1) (x i2 - x j2) (x i3 - x j3) =
      (((cf s t a b g i1).1 - (cf s t a b g j1).1) *
          (((cf s t a b g i2).2.1 - (cf s t a b g j2).2.1) * ((cf s t a b g i3).2.2 - (cf s t a b g j3).2.2)
            - ((cf s t a b g i2).2.2 - (cf s t a b g j2).2.2) * ((cf s t a b g i3).2.1 - (cf s t a b g j3).2.1))
        - ((cf s t a b g i1).2.1 - (cf s t a b g j1).2.1) *
          (((cf s t a b g i2).1 - (cf s t a b g j2).1) * ((cf s t a b g i3).2.2 - (cf s t a b g j3).2.2)
            - ((cf s t a b g i2).2.2 - (cf s t a b g j2).2.2) * ((cf s t a b g i3).1 - (cf s t a b g j3).1))
        + ((cf s t a b g i1).2.2 - (cf s t a b g j1).2.2) *
          (((cf s t a b g i2).1 - (cf s t a b g j2).1) * ((cf s t a b g i3).2.1 - (cf s t a b g j3).2.1)
            - ((cf s t a b g i2).2.1 - (cf s t a b g j2).2.1) * ((cf s t a b g i3).1 - (cf s t a b g j3).1))) *
      Minimality.det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  rw [xdiff hx2 hx3 i1 j1 (Ne.symm h1) (Ne.symm h2), xdiff hx2 hx3 i2 j2 (Ne.symm h3) (Ne.symm h4),
    xdiff hx2 hx3 i3 j3 (Ne.symm h5) (Ne.symm h6), det3_c]


private theorem prod_lt {c d D : ℝ} (hcd : c * d < 0) (hD : D ≠ 0) : (c * D) * (d * D) < 0 := by
  have : (c * D) * (d * D) = (c * d) * D ^ 2 := by ring
  rw [this]
  exact mul_neg_of_neg_of_pos hcd (by positivity)

/-! ### The facet cell `3` when `sigma, tau > 0` -/

theorem exists_eps (p q m n : ℝ) (hp : p < 0) (hq : q < 0) :
    ∃ ε : ℝ, 0 < ε ∧ p + ε * m < 0 ∧ q + ε * n < 0 := by
  set μ := min (-p) (-q) with hμ
  have hμ0 : 0 < μ := lt_min (by linarith) (by linarith)
  have hden : 0 < 1 + |m| + |n| := by positivity
  refine ⟨μ / (1 + |m| + |n|), div_pos hμ0 hden, ?_, ?_⟩
  · have h1 : μ / (1 + |m| + |n|) * |m| < μ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [abs_nonneg m, abs_nonneg n]
    have h2 : μ / (1 + |m| + |n|) * m ≤ μ / (1 + |m| + |n|) * |m| :=
      mul_le_mul_of_nonneg_left (le_abs_self m) (div_pos hμ0 hden).le
    have := min_le_left (-p) (-q)
    linarith
  · have h1 : μ / (1 + |m| + |n|) * |n| < μ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [abs_nonneg m, abs_nonneg n]
    have h2 : μ / (1 + |m| + |n|) * n ≤ μ / (1 + |m| + |n|) * |n| :=
      mul_le_mul_of_nonneg_left (le_abs_self n) (div_pos hμ0 hden).le
    have := min_le_right (-p) (-q)
    linarith

/-- **(1)** `g' = gdet (x ∘ π24) < 0` gives the strict off-band sign `0 < ⟪N2, x 6 - x 3⟫`. -/
theorem n2u_pos (h : gdet (x ∘ pi24) < 0) : 0 < ⟪F.N 2, x 6 - x 3⟫ := by
  have hE := frameE_det_ne_of_fac F
  have h0 := frameY_0 hE
  have h2 := frameY_2 hE
  have h6 := frameY_6 hE
  have h3 := frameY_eq_obl hE 3
  have h5 := frameY_eq_obl hE 5
  have hdet : (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det =
      (oblX0 x 5 + oblX2 x 5 - 1) * (oblX6 x 3 - 1) -
        oblX6 x 5 * (oblX0 x 3 + oblX2 x 3) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h0, h2, h6, h3, h5]
    simp; ring
  have ev3 := fac_eval F 2 3
  have ev5 := fac_eval F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev3 ev5
  rw [F.zero 2 5 (by decide)] at ev5
  have hid : oblX6 x 5 * ⟪F.N 2, x 6 - x 3⟫ = (-F.f 2 (x 1)) *
      (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det := by
    rw [hdet, F.inner_sub]
    linear_combination (oblX6 x 3 - 1) * ev5 - oblX6 x 5 * ev3
  have hc5 : 0 < oblX6 x 5 := (type24OfFac F).X6_pos (v := 5) (by decide)
  have hf1 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have hD : 0 < (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det := by
    have h' := h
    rw [gdet_comp_pi24 hE] at h'
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply] at h' ⊢
    linarith
  by_contra hneg
  push Not at hneg
  have h1 := mul_pos hf1 hD
  have h2' := mul_nonpos_of_nonneg_of_nonpos hc5.le hneg
  linarith

end vals

/-! ### The two remaining named propositions and the reduction -/

end Minimality.OffBandShape
