module

public import Minimality.FootView012c

namespace Minimality.FootView012d

open scoped RealInnerProductSpace
open Finset Matrix Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym
open Minimality.TailK2Close Minimality.MidAssembly
open Minimality.HeadCE1Proof Minimality.LexCell Minimality.GenQuad
open Minimality.RimCell Minimality.CoverOB1 Minimality.TailR0Cells Minimality.Frame
open Minimality.FootView012 Minimality.FootView012b Minimality.FootView012c Minimality.HeadDiagW
open Minimality.T24.TailCerts

/-! ### 1. Named unfolding & remaining sub-obligations -/

/-- Unfolding `FootView012.V012` (opaque across modules without `@[expose]`). -/
@[expose] public def V012EqProp : Prop :=
  ∀ x : Fin 7 → ℝ³,
    V012 x = (Gm x 1 1 - Gm x 0 1) • (x 0 - x 1) + (Gm x 0 0 - Gm x 0 1) • (x 2 - x 1)

/-- Unfolding `FootView012.h012` (opaque across modules without `@[expose]`). -/
@[expose] public def H012EqProp : Prop :=
  ∀ (x : Fin 7 → ℝ³) (i : Fin 7), h012 x i = ⟪x i - x 1, V012 x⟫ / M22_012 x

/-! ### 2. Full proof of `V012Lemma1Facing` from `V012EqProp` -/

/-- `V012Lemma1Facing` without the unused `t ≤ s` hypothesis (so it works for both `x` and `x ∘ pi24`). -/
public theorem v012Lemma1Facing_no_hts (hV : V012EqProp)
    {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hO : OB1 x) (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : b3 x ≤ 1) (hb24 : b3 (x ∘ pi24) ≤ 1)
    (hc : 1 ≤ Yf x 4 2) (he : 1 ≤ Yf x 5 1)
    (h7 : 0 < ⟪F.N 7, V012 x⟫) : 0 ≤ ⟪F.N 8, V012 x⟫ := by
  have H : Minimality.T24.ResidueRows.Facts (Yf x) s t :=
    Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3
  have hst : 1 < s + t := sub_pos.mp H.hst
  have hq1 : Yf x 3 1 ≤ 1 := by simpa [b3_eq_yf31] using hb
  have hr1 : Yf x 3 2 ≤ 1 := by rwa [← b3_pi24_eq_yf32 F]
  obtain ⟨_hs1, _ht1, _hb1, _hf1, hDcls, _hn62⟩ := head_ce_bounds H hs ht hst hq1 hr1 hc he
  obtain ⟨hA, hB, _hM22, _⟩ := v012_pos_of_ob1 F hO
  set A := Gm x 1 1 - Gm x 0 1
  set B := Gm x 0 0 - Gm x 0 1
  have hVeq : V012 x = A • (x 0 - x 1) + B • (x 2 - x 1) := hV x
  have hinner : ∀ k : Fin 9,
      ⟪F.N k, V012 x⟫ = A * (F.f k (x 0) - F.f k (x 1)) + B * (F.f k (x 2) - F.f k (x 1)) := by
    intro k
    rw [hVeq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub k 0 1, F.inner_sub k 2 1]
  -- Facet 4 (046): `0 < q*(a + c - 1) - b*(p + r - 1)`
  have h4_ineq : 0 < Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) := by
    have ev4 := fac_eval_Yf F 4 4
    have ev3 := fac_eval_Yf F 4 3
    have z40 := F.zero 4 0 (by decide)
    have z44 := F.zero 4 4 (by decide)
    have z46 := F.zero 4 6 (by decide)
    have n41 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
    have n43 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    rw [z44, z40, z46] at ev4
    rw [z40, z46] at ev3
    have hb_pos : 0 < Yf x 4 1 := H.p41
    have hmul : 0 < (-F.f 4 (x 1)) * (Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) -
        Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1)) := by
      have heq : (-F.f 4 (x 1)) * (Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) -
          Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1)) = Yf x 4 1 * (-F.f 4 (x 3)) := by
        linear_combination -Yf x 3 1 * ev4 + Yf x 4 1 * ev3
      rw [heq]
      exact mul_pos hb_pos (by linarith)
    exact pos_of_mul_pos_right hmul (by linarith)
  -- Facet 7 (236): `b + c ≤ 1 + o3 * a` and `o3 * A < B`
  let o3 := (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0
  have ho3 : o3 * Yf x 3 0 - Yf x 3 1 = Yf x 3 2 - 1 := by
    dsimp [o3]; field_simp [H.p30.ne']; ring
  have hbc : Yf x 4 1 + Yf x 4 2 ≤ 1 + o3 * Yf x 4 0 := by
    have ev3 := fac_eval_Yf F 7 3
    have ev4 := fac_eval_Yf F 7 4
    have z72 := F.zero 7 2 (by decide)
    have z73 := F.zero 7 3 (by decide)
    have z76 := F.zero 7 6 (by decide)
    have n71 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    have n74 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
    rw [z73, z72, z76] at ev3
    rw [z72, z76] at ev4
    have hmul : 0 < (-F.f 7 (x 1)) * (1 + o3 * Yf x 4 0 - Yf x 4 1 - Yf x 4 2) := by
      have heq : Yf x 3 0 * ((-F.f 7 (x 1)) * (1 + o3 * Yf x 4 0 - Yf x 4 1 - Yf x 4 2)) =
          Yf x 3 0 * (-F.f 7 (x 4)) := by
        linear_combination Yf x 3 0 * ev4 - Yf x 4 0 * ev3 + (-F.f 7 (x 1)) * Yf x 4 0 * ho3
      have heq' : (-F.f 7 (x 1)) * (1 + o3 * Yf x 4 0 - Yf x 4 1 - Yf x 4 2) = -F.f 7 (x 4) :=
        mul_left_cancel₀ H.p30.ne' heq
      rw [heq']; linarith
    have hpos : 0 < 1 + o3 * Yf x 4 0 - Yf x 4 1 - Yf x 4 2 :=
      pos_of_mul_pos_right hmul (by linarith)
    linarith
  have ho3AB : o3 * A < B := by
    have ev3 := fac_eval_Yf F 7 3
    have z72 := F.zero 7 2 (by decide)
    have z73 := F.zero 7 3 (by decide)
    have z76 := F.zero 7 6 (by decide)
    have n71 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    rw [z73, z72, z76] at ev3
    have h7eq := hinner 7
    have hf72 : F.f 7 (x 2) - F.f 7 (x 1) = -F.f 7 (x 1) := by rw [z72]; ring
    rw [hf72] at h7eq
    have hmul : 0 < (-F.f 7 (x 1)) * (B - o3 * A) := by
      have heq : Yf x 3 0 * ((-F.f 7 (x 1)) * (B - o3 * A)) = Yf x 3 0 * ⟪F.N 7, V012 x⟫ := by
        linear_combination -Yf x 3 0 * h7eq + A * ev3 - A * (-F.f 7 (x 1)) * ho3
      have heq' : (-F.f 7 (x 1)) * (B - o3 * A) = ⟪F.N 7, V012 x⟫ :=
        mul_left_cancel₀ H.p30.ne' heq
      rw [heq']; exact h7
    have hpos : 0 < B - o3 * A := pos_of_mul_pos_right hmul (by linarith)
    linarith
  -- Facet 8 (346): `0 < a*q - b*p` and `lemma1_346_nonneg`
  have ev83 := fac_eval_Yf F 8 3
  have ev84 := fac_eval_Yf F 8 4
  have z83 := F.zero 8 3 (by decide)
  have z84 := F.zero 8 4 (by decide)
  have z86 := F.zero 8 6 (by decide)
  have n81 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have n80 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  rw [z83, z86] at ev83
  rw [z84, z86] at ev84
  set D := Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0
  have hD_pos : 0 < D := by
    have hmul : 0 < D * (-F.f 8 (x 0)) := by
      have heq : D * (-F.f 8 (x 0)) =
          (-F.f 8 (x 1)) * (Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) -
            Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1)) := by
        linear_combination -Yf x 4 1 * ev83 + Yf x 3 1 * ev84
      rw [heq]
      exact mul_pos (by linarith) h4_ineq
    exact pos_of_mul_pos_left hmul (by linarith)
  have hnum_nonneg : 0 ≤ (Yf x 4 0 * (1 - Yf x 3 2) + Yf x 3 0 * (Yf x 4 2 - 1)) * B -
      (Yf x 3 1 * (Yf x 4 2 - 1) + Yf x 4 1 * (1 - Yf x 3 2)) * A := by
    have hl1 := lemma1_346_nonneg o3 (Yf x 3 0) (Yf x 3 1) (Yf x 3 2)
      (Yf x 4 0) (Yf x 4 1) (Yf x 4 2) ho3 hr1 hbc
    nlinarith [mul_nonneg hDcls (sub_pos.mpr ho3AB).le, mul_nonneg hl1 hA.le]
  have h8eq := hinner 8
  have hD8 : D * ⟪F.N 8, V012 x⟫ =
      (-F.f 8 (x 1)) * ((Yf x 4 0 * (1 - Yf x 3 2) + Yf x 3 0 * (Yf x 4 2 - 1)) * B -
        (Yf x 3 1 * (Yf x 4 2 - 1) + Yf x 4 1 * (1 - Yf x 3 2)) * A) := by
    linear_combination D * h8eq -
      (B * Yf x 4 0 - A * Yf x 4 1) * ev83 - (A * Yf x 3 1 - B * Yf x 3 0) * ev84
  have hmul_nonneg : 0 ≤ D * ⟪F.N 8, V012 x⟫ := by
    rw [hD8]; exact mul_nonneg (by linarith) hnum_nonneg
  exact nonneg_of_mul_nonneg_right hmul_nonneg hD_pos

/-! ### 3. Generic cycle & height unimodality helpers for the 32-pattern split -/

private theorem not_facetCell_of_v012 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hfc : ¬ Minimality.T24.Z0.FacetCellF F) (t : Fin 9) (u : ℝ³)
    (ht : 0 < ⟪F.N t, u⟫) (hnb : ∀ s ∈ Minimality.T24.Z0.nb t, ⟪F.N s, u⟫ < 0) : False :=
  hfc ⟨t, u, ht, hnb⟩

private theorem m0_contra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hfc : ¬ Minimality.T24.Z0.FacetCellF F)
    (h2 : 0 < ⟪F.N 2, V012 x⟫) (h3 : ⟪F.N 3, V012 x⟫ < 0) (h6 : ⟪F.N 6, V012 x⟫ < 0)
    (h0V : ⟪F.N 0, V012 x⟫ = 0) : False := by
  have hN0 : F.N 0 ≠ 0 := by
    intro h0
    have hsub := F.inner_sub 0 6 0
    rw [h0, inner_zero_left] at hsub
    linarith [F.neg 0 6 (by decide), F.zero 0 0 (by decide)]
  have hN0pos : 0 < ⟪F.N 0, F.N 0⟫ := real_inner_self_pos.mpr hN0
  -- Choose ε > 0 small enough that signs of N 2, N 3, N 6 are preserved and N 0 becomes < 0
  let m := min (⟪F.N 2, V012 x⟫ / (|⟪F.N 2, F.N 0⟫| + 1))
    (min ((-⟪F.N 3, V012 x⟫) / (|⟪F.N 3, F.N 0⟫| + 1))
         ((-⟪F.N 6, V012 x⟫) / (|⟪F.N 6, F.N 0⟫| + 1)))
  have hm : 0 < m := lt_min (div_pos h2 (by positivity))
    (lt_min (div_pos (by linarith) (by positivity)) (div_pos (by linarith) (by positivity)))
  let ε := m / 2
  have hε : 0 < ε := half_pos hm
  let u := V012 x - ε • F.N 0
  have hu2 : 0 < ⟪F.N 2, u⟫ := by
    rw [inner_sub_right, real_inner_smul_right]
    have hle : ε * ⟪F.N 2, F.N 0⟫ ≤ ε * (|⟪F.N 2, F.N 0⟫| + 1) :=
      mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (by linarith)) hε.le
    have hlt : ε * (|⟪F.N 2, F.N 0⟫| + 1) < ⟪F.N 2, V012 x⟫ := by
      have : ε < ⟪F.N 2, V012 x⟫ / (|⟪F.N 2, F.N 0⟫| + 1) :=
        lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)
      exact (lt_div_iff₀ (by positivity)).mp this
    linarith
  have hu3 : ⟪F.N 3, u⟫ < 0 := by
    rw [inner_sub_right, real_inner_smul_right]
    have hle : ε * (-⟪F.N 3, F.N 0⟫) ≤ ε * (|⟪F.N 3, F.N 0⟫| + 1) :=
      mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) (by linarith)) hε.le
    have hlt : ε * (|⟪F.N 3, F.N 0⟫| + 1) < -⟪F.N 3, V012 x⟫ := by
      have : ε < (-⟪F.N 3, V012 x⟫) / (|⟪F.N 3, F.N 0⟫| + 1) :=
        lt_of_lt_of_le (half_lt_self hm) (le_trans (min_le_right _ _) (min_le_left _ _))
      exact (lt_div_iff₀ (by positivity)).mp this
    linarith
  have hu6 : ⟪F.N 6, u⟫ < 0 := by
    rw [inner_sub_right, real_inner_smul_right]
    have hle : ε * (-⟪F.N 6, F.N 0⟫) ≤ ε * (|⟪F.N 6, F.N 0⟫| + 1) :=
      mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) (by linarith)) hε.le
    have hlt : ε * (|⟪F.N 6, F.N 0⟫| + 1) < -⟪F.N 6, V012 x⟫ := by
      have : ε < (-⟪F.N 6, V012 x⟫) / (|⟪F.N 6, F.N 0⟫| + 1) :=
        lt_of_lt_of_le (half_lt_self hm) (le_trans (min_le_right _ _) (min_le_right _ _))
      exact (lt_div_iff₀ (by positivity)).mp this
    linarith
  have hu0 : ⟪F.N 0, u⟫ < 0 := by
    rw [inner_sub_right, real_inner_smul_right, h0V, zero_sub]
    exact neg_lt_zero.mpr (mul_pos hε hN0pos)
  apply not_facetCell_of_v012 F hfc 2 u hu2
  intro s hs
  fin_cases s <;> simp_all [Minimality.T24.Z0.nb]

private theorem lexLt3_02_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (_hV0 : ⟪F.N 0, V012 x⟫ = 0) (h02 : ⟪x 0 - x 1, V012 x⟫ = ⟪x 2 - x 1, V012 x⟫) :
    LexLt3 (⟪x 0, V012 x⟫, ⟪x 0, -F.N 0⟫, ⟪x 0, x 2 - x 0⟫)
           (⟪x 2, V012 x⟫, ⟪x 2, -F.N 0⟫, ⟪x 2, x 2 - x 0⟫) := by
  have h1 : ⟪x 0, V012 x⟫ = ⟪x 2, V012 x⟫ := by
    rw [inner_sub_left, inner_sub_left] at h02; linarith
  have h2 : ⟪x 0, -F.N 0⟫ = ⟪x 2, -F.N 0⟫ := by
    have hs := F.inner_sub 0 0 2
    rw [F.zero 0 0 (by decide), F.zero 0 2 (by decide), sub_self] at hs
    have h02' : ⟪F.N 0, x 0⟫ = ⟪F.N 0, x 2⟫ := sub_eq_zero.mp (by rw [← inner_sub_right]; exact hs)
    rw [inner_neg_right, inner_neg_right]; congr 1; rw [real_inner_comm, h02', real_inner_comm]
  have hx02 : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide))
  have h3 : ⟪x 0, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ := by
    rw [← sub_pos, ← inner_sub_left]
    exact real_inner_self_pos.mpr hx02
  exact Or.inr ⟨sub_eq_zero.mpr h1.symm, Or.inr ⟨sub_eq_zero.mpr h2.symm, sub_pos.mpr h3⟩⟩

private theorem lexLt3_20_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h02 : ⟪x 0 - x 1, V012 x⟫ = ⟪x 2 - x 1, V012 x⟫) :
    LexLt3 (⟪x 2, V012 x⟫, ⟪x 2, -F.N 0⟫, ⟪x 2, x 0 - x 2⟫)
           (⟪x 0, V012 x⟫, ⟪x 0, -F.N 0⟫, ⟪x 0, x 0 - x 2⟫) := by
  have h1 : ⟪x 2, V012 x⟫ = ⟪x 0, V012 x⟫ := by
    rw [inner_sub_left, inner_sub_left] at h02; linarith
  have h2 : ⟪x 2, -F.N 0⟫ = ⟪x 0, -F.N 0⟫ := by
    have hs := F.inner_sub 0 0 2
    rw [F.zero 0 0 (by decide), F.zero 0 2 (by decide), sub_self] at hs
    have h02' : ⟪F.N 0, x 0⟫ = ⟪F.N 0, x 2⟫ := sub_eq_zero.mp (by rw [← inner_sub_right]; exact hs)
    rw [inner_neg_right, inner_neg_right]; congr 1; rw [real_inner_comm, ← h02', real_inner_comm]
  have hx02 : x 0 - x 2 ≠ 0 := sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide))
  have h3 : ⟪x 2, x 0 - x 2⟫ < ⟪x 0, x 0 - x 2⟫ := by
    rw [← sub_pos, ← inner_sub_left]
    exact real_inner_self_pos.mpr hx02
  exact Or.inr ⟨sub_eq_zero.mpr h1.symm, Or.inr ⟨sub_eq_zero.mpr h2.symm, sub_pos.mpr h3⟩⟩

private theorem lex_of_h_lt {x : Fin 7 → ℝ³} (hH : H012EqProp) (hM : 0 < M22_012 x)
    {i j : Fin 7} (hij : h012 x i < h012 x j) (d1 d2 : ℝ³) :
    LexLt3 (⟪x i, V012 x⟫, ⟪x i, d1⟫, ⟪x i, d2⟫)
           (⟪x j, V012 x⟫, ⟪x j, d1⟫, ⟪x j, d2⟫) := by
  rw [hH x i, hH x j, div_lt_div_iff_of_pos_right hM] at hij
  have hij' : ⟪x i, V012 x⟫ < ⟪x j, V012 x⟫ := by
    rw [inner_sub_left, inner_sub_left] at hij; linarith
  exact Or.inl (sub_pos.mpr hij')

private theorem h012_0_eq_2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : M22_012 x ≠ 0) :
    h012 x 0 = h012 x 2 := by
  obtain ⟨h0, h2, _⟩ := h012_026 F hM
  rw [h0, h2]

private theorem inner_02_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hH : H012EqProp) (hM : 0 < M22_012 x) :
    ⟪x 0 - x 1, V012 x⟫ = ⟪x 2 - x 1, V012 x⟫ := by
  have h02 := h012_0_eq_2 F hM.ne'
  rw [hH x 0, hH x 2] at h02
  simpa [div_eq_mul_inv, hM.ne'] using h02

private theorem lexAny_len4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hH : H012EqProp) (hM : 0 < M22_012 x)
    {c : ZMod 4 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 2)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V012 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 0 → ⟪F.N t, V012 x⟫ < 0)
    (h0V : ⟪F.N 0, V012 x⟫ = 0)
    (hne2 : h012 x (c 2) ≠ h012 x (c 3))
    (hne02 : h012 x (c 2) ≠ 1) (hne03 : h012 x (c 3) ≠ 1) :
    Gen.LexAny F := by
  have hN0 : F.N 0 ≠ 0 := by
    intro h0
    have hsub := F.inner_sub 0 6 0
    rw [h0, inner_zero_left] at hsub
    linarith [F.neg 0 6 (by decide), F.zero 0 0 (by decide)]
  have hN0pos : 0 < ⟪F.N 0, F.N 0⟫ := real_inner_self_pos.mpr hN0
  have h02 := inner_02_eq F hH hM
  obtain ⟨h0eq, h2eq, _⟩ := h012_026 F hM.ne'
  have hU_lex : ∀ d2 : ℝ³, ∀ t ∈ U, LexPos3 ⟪F.N t, V012 x⟫ ⟪F.N t, -F.N 0⟫ ⟪F.N t, d2⟫ :=
    fun d2 t ht => Or.inl (hU t ht)
  have hD_lex : ∀ d2 : ℝ³, ∀ t ∈ Dn, LexPos3 (-⟪F.N t, V012 x⟫) (-⟪F.N t, -F.N 0⟫) (-⟪F.N t, d2⟫) := by
    intro d2 t ht
    by_cases ht0 : t = 0
    · subst ht0
      refine Or.inr ⟨by rw [h0V, neg_zero], Or.inl ?_⟩
      simp only [inner_neg_right, neg_neg]
      exact hN0pos
    · exact Or.inl (by linarith [hD t ht ht0])
  by_cases h23 : h012 x (c 2) < h012 x (c 3)
  · -- Case `h(c 2) < h(c 3)`: use `d2 = x 0 - x 2` (`2 < 0`)
    refine lexAny_of_clauses F (by norm_num) hc hcyc (V012 x) (-F.N 0) (x 0 - x 2)
      (hU_lex (x 0 - x 2)) (hD_lex (x 0 - x 2)) ?_
    intro B b' c' d' hb' hc' hd' hk'
    have h1 : b' = 1 ∧ c' = 2 ∧ d' = 3 := by omega
    rcases h1 with ⟨rfl, rfl, rfl⟩
    have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 := by
      fin_cases B
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hB with rfl | rfl | rfl | rfl <;>
      (simp only [Nat.cast_one, Nat.cast_ofNat, zero_add,
        show (1 : ZMod 4) + 1 = 2 from rfl, show (1 : ZMod 4) + 2 = 3 from rfl,
        show (1 : ZMod 4) + 3 = 0 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
        show (2 : ZMod 4) + 2 = 0 from rfl, show (2 : ZMod 4) + 3 = 1 from rfl,
        show (3 : ZMod 4) + 1 = 0 from rfl, show (3 : ZMod 4) + 2 = 1 from rfl,
        show (3 : ZMod 4) + 3 = 2 from rfl])
    · -- B = 0: (p, q, r, s) = (c 1, c 3, c 0, c 2) = (2, c3, 0, c2)
      rw [hc0, hc1]
      rcases lt_or_gt_of_ne hne02 with h2lt | h2gt
      · exact Or.inr (Or.inl (lex_of_h_lt hH hM (by rw [h2eq]; exact h2lt) _ _))
      · exact Or.inr (Or.inr (Or.inr (lex_of_h_lt hH hM h23 _ _)))
    · -- B = 1: (p, q, r, s) = (c 2, c 0, c 1, c 3) = (c2, 0, 2, c3)
      rw [hc0, hc1]
      exact Or.inr (Or.inr (Or.inl (lexLt3_20_pos F h02)))
    · -- B = 2: (p, q, r, s) = (c 3, c 1, c 2, c 0) = (c3, 2, c2, 0)
      rw [hc0, hc1]
      exact Or.inl (lex_of_h_lt hH hM h23 _ _)
    · -- B = 3: (p, q, r, s) = (c 0, c 2, c 3, c 1) = (0, c2, c3, 2)
      rw [hc0, hc1]
      exact Or.inr (Or.inl (lexLt3_20_pos F h02))
  · -- Case `h(c 3) < h(c 2)`: use `d2 = x 2 - x 0` (`0 < 2`)
    have h32 : h012 x (c 3) < h012 x (c 2) := lt_of_le_of_ne (not_lt.mp h23) hne2.symm
    refine lexAny_of_clauses F (by norm_num) hc hcyc (V012 x) (-F.N 0) (x 2 - x 0)
      (hU_lex (x 2 - x 0)) (hD_lex (x 2 - x 0)) ?_
    intro B b' c' d' hb' hc' hd' hk'
    have h1 : b' = 1 ∧ c' = 2 ∧ d' = 3 := by omega
    rcases h1 with ⟨rfl, rfl, rfl⟩
    have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 := by
      fin_cases B
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hB with rfl | rfl | rfl | rfl <;>
      (simp only [Nat.cast_one, Nat.cast_ofNat, zero_add,
        show (1 : ZMod 4) + 1 = 2 from rfl, show (1 : ZMod 4) + 2 = 3 from rfl,
        show (1 : ZMod 4) + 3 = 0 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
        show (2 : ZMod 4) + 2 = 0 from rfl, show (2 : ZMod 4) + 3 = 1 from rfl,
        show (3 : ZMod 4) + 1 = 0 from rfl, show (3 : ZMod 4) + 2 = 1 from rfl,
        show (3 : ZMod 4) + 3 = 2 from rfl])
    · rw [hc0, hc1]; exact Or.inl (lexLt3_02_pos F h0V h02)
    · rw [hc0, hc1]; exact Or.inr (Or.inl (lex_of_h_lt hH hM h32 _ _))
    · rw [hc0, hc1]; exact Or.inr (Or.inr (Or.inr (lexLt3_02_pos F h0V h02)))
    · rw [hc0, hc1]
      rcases lt_or_gt_of_ne hne03 with h3lt | h3gt
      · exact Or.inl (lex_of_h_lt hH hM (by rw [h0eq]; exact h3lt) _ _)
      · exact Or.inr (Or.inr (Or.inr (lex_of_h_lt hH hM (by rw [h2eq]; exact lt_trans h3gt h32) _ _)))

private def AltQuad (a b c d : ℝ) : Prop :=
  (a < b ∧ c < b ∧ c < d ∧ a < d) ∨ (b < a ∧ b < c ∧ d < c ∧ d < a)

private theorem lexClause_of_alt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hH : H012EqProp) (hM : 0 < M22_012 x)
    (h0V : ⟪F.N 0, V012 x⟫ = 0) (h02 : ⟪x 0 - x 1, V012 x⟫ = ⟪x 2 - x 1, V012 x⟫)
    {p q r s : Fin 7} {d2 : ℝ³}
    (h : h012 x r < h012 x p ∨ h012 x s < h012 x p ∨ h012 x r < h012 x q ∨ h012 x s < h012 x q ∨
         (r = 0 ∧ p = 2 ∧ d2 = x 2 - x 0) ∨ (q = 0 ∧ r = 2 ∧ d2 = x 0 - x 2) ∨
         (p = 0 ∧ s = 2 ∧ d2 = x 0 - x 2) ∨ (s = 0 ∧ q = 2 ∧ d2 = x 2 - x 0)) :
    LexClause (x p) (x q) (x r) (x s) (V012 x) (-F.N 0) d2 := by
  rcases h with h | h | h | h | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl (lex_of_h_lt hH hM h _ _)
  · exact Or.inr (Or.inl (lex_of_h_lt hH hM h _ _))
  · exact Or.inr (Or.inr (Or.inl (lex_of_h_lt hH hM h _ _)))
  · exact Or.inr (Or.inr (Or.inr (lex_of_h_lt hH hM h _ _)))
  · exact Or.inl (lexLt3_02_pos F h0V h02)
  · exact Or.inr (Or.inr (Or.inl (lexLt3_20_pos F h02)))
  · exact Or.inr (Or.inl (lexLt3_20_pos F h02))
  · exact Or.inr (Or.inr (Or.inr (lexLt3_02_pos F h0V h02)))

private theorem altQuad_rot {a b c d : ℝ} (h : AltQuad a b c d) : AltQuad b c d a := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨h2, h3, h4, h1⟩
  · exact Or.inl ⟨h2, h3, h4, h1⟩

private theorem altQuad_rev {a b c d : ℝ} (h : AltQuad a b c d) : AltQuad d c b a := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨h3, h2, h1, h4⟩
  · exact Or.inl ⟨h3, h2, h1, h4⟩

private theorem clause_of_not_altQuad {r p s q : ℝ}
    (hrp : r ≠ p) (hsp : s ≠ p) (hrq : r ≠ q) (hsq : s ≠ q)
    (hno : ¬ AltQuad r p s q) :
    r < p ∨ s < p ∨ r < q ∨ s < q := by
  by_contra h
  simp only [not_or, not_lt] at h
  exact hno (Or.inr ⟨lt_of_le_of_ne h.1 hrp.symm, lt_of_le_of_ne h.2.1 hsp.symm,
    lt_of_le_of_ne h.2.2.2 hsq.symm, lt_of_le_of_ne h.2.2.1 hrq.symm⟩)

set_option maxHeartbeats 400000 in
private theorem lexAny_len5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hH : H012EqProp) (hM : 0 < M22_012 x)
    {c : ZMod 5 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hc0 : c 0 = 0) (hc1 : c 1 = 2)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, V012 x⟫)
    (hD : ∀ t ∈ Dn, t ≠ 0 → ⟪F.N t, V012 x⟫ < 0)
    (h0V : ⟪F.N 0, V012 x⟫ = 0)
    (hinj : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → h012 x (c i) ≠ h012 x (c j))
    (hno : ¬ AltQuad (h012 x (c 1)) (h012 x (c 2)) (h012 x (c 3)) (h012 x (c 4))) :
    Gen.LexAny F := by
  have hN0 : F.N 0 ≠ 0 := by
    intro h0
    have hsub := F.inner_sub 0 6 0
    rw [h0, inner_zero_left] at hsub
    linarith [F.neg 0 6 (by decide), F.zero 0 0 (by decide)]
  have hN0pos : 0 < ⟪F.N 0, F.N 0⟫ := real_inner_self_pos.mpr hN0
  have h02 := inner_02_eq F hH hM
  obtain ⟨h0eq, h2eq, _⟩ := h012_026 F hM.ne'
  have hU_lex : ∀ d2 : ℝ³, ∀ t ∈ U, LexPos3 ⟪F.N t, V012 x⟫ ⟪F.N t, -F.N 0⟫ ⟪F.N t, d2⟫ :=
    fun d2 t ht => Or.inl (hU t ht)
  have hD_lex : ∀ d2 : ℝ³, ∀ t ∈ Dn, LexPos3 (-⟪F.N t, V012 x⟫) (-⟪F.N t, -F.N 0⟫) (-⟪F.N t, d2⟫) := by
    intro d2 t ht
    by_cases ht0 : t = 0
    · subst ht0
      refine Or.inr ⟨by rw [h0V, neg_zero], Or.inl ?_⟩
      simp only [inner_neg_right, neg_neg]
      exact hN0pos
    · exact Or.inl (by linarith [hD t ht ht0])
  have hne : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → h012 x (c i) ≠ h012 x (c j) := hinj
  have hno1 : ¬ AltQuad (h012 x (c 1)) (h012 x (c 2)) (h012 x (c 3)) (h012 x (c 4)) := hno
  have hno2 : ¬ AltQuad (h012 x (c 2)) (h012 x (c 3)) (h012 x (c 4)) (h012 x (c 1)) :=
    fun h => hno1 (altQuad_rot (altQuad_rot (altQuad_rot h)))
  have hno3 : ¬ AltQuad (h012 x (c 3)) (h012 x (c 4)) (h012 x (c 1)) (h012 x (c 2)) :=
    fun h => hno2 (altQuad_rot (altQuad_rot (altQuad_rot h)))
  have hno4 : ¬ AltQuad (h012 x (c 4)) (h012 x (c 1)) (h012 x (c 2)) (h012 x (c 3)) :=
    fun h => hno3 (altQuad_rot (altQuad_rot (altQuad_rot h)))
  have h01eq : h012 x (c 0) = h012 x (c 1) := by rw [hc0, hc1, h0eq, h2eq]
  by_cases h4lt : h012 x (c 4) < 1
  · refine lexAny_of_clauses F (by norm_num) hc hcyc (V012 x) (-F.N 0) (x 2 - x 0)
      (hU_lex (x 2 - x 0)) (hD_lex (x 2 - x 0)) ?_
    intro B b' c' d' hb' hc' hd' hk'
    apply lexClause_of_alt F hH hM h0V h02
    have htri : (b' = 1 ∧ c' = 2 ∧ d' = 3) ∨ (b' = 1 ∧ c' = 2 ∧ d' = 4) ∨
        (b' = 1 ∧ c' = 3 ∧ d' = 4) ∨ (b' = 2 ∧ c' = 3 ∧ d' = 4) := by omega
    have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by
      fin_cases B
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hB with rfl | rfl | rfl | rfl | rfl <;>
      rcases htri with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (simp only [Nat.cast_one, Nat.cast_ofNat, zero_add,
        show (1 : ZMod 5) + 1 = 2 from rfl, show (1 : ZMod 5) + 2 = 3 from rfl,
        show (1 : ZMod 5) + 3 = 4 from rfl, show (1 : ZMod 5) + 4 = 0 from rfl,
        show (2 : ZMod 5) + 1 = 3 from rfl, show (2 : ZMod 5) + 2 = 4 from rfl,
        show (2 : ZMod 5) + 3 = 0 from rfl, show (2 : ZMod 5) + 4 = 1 from rfl,
        show (3 : ZMod 5) + 1 = 4 from rfl, show (3 : ZMod 5) + 2 = 0 from rfl,
        show (3 : ZMod 5) + 3 = 1 from rfl, show (3 : ZMod 5) + 4 = 2 from rfl,
        show (4 : ZMod 5) + 1 = 0 from rfl, show (4 : ZMod 5) + 2 = 1 from rfl,
        show (4 : ZMod 5) + 3 = 2 from rfl, show (4 : ZMod 5) + 4 = 3 from rfl] at *)
    · rw [hc0, hc1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, trivial⟩)))) -- B=0, (1,2,3)
    · rw [hc0, hc1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, trivial⟩)))) -- B=0, (1,2,4)
    · rw [hc0, hc1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, trivial⟩)))) -- B=0, (1,3,4)
    · -- B=0, (2,3,4): (r,p,s,q) = (c0, c2, c3, c4)
      have h' := clause_of_not_altQuad (hne 1 2 (by decide) (by decide) (by decide))
        (hne 3 2 (by decide) (by decide) (by decide)) (hne 1 4 (by decide) (by decide) (by decide))
        (hne 3 4 (by decide) (by decide) (by decide)) hno1
      rw [hc0, h0eq, ← h2eq, ← hc1]; rcases h' with h' | h' | h' | h' <;> tauto
    · -- B=1, (1,2,3): (r,p,s,q) = (c1, c2, c3, c4)
      have h' := clause_of_not_altQuad (hne 1 2 (by decide) (by decide) (by decide))
        (hne 3 2 (by decide) (by decide) (by decide)) (hne 1 4 (by decide) (by decide) (by decide))
        (hne 3 4 (by decide) (by decide) (by decide)) hno1
      rcases h' with h' | h' | h' | h' <;> tauto
    · -- B=1, (1,2,4): (r,p,s,q) = (c1, c2, c3, c0)
      by_contra hbad; simp only [not_or, not_lt] at hbad
      exact hno1 (Or.inr ⟨lt_of_le_of_ne hbad.1 (hne 1 2 (by decide) (by decide) (by decide)).symm,
        lt_of_le_of_ne hbad.2.1 (hne 3 2 (by decide) (by decide) (by decide)).symm,
        lt_of_lt_of_le h4lt (by rw [hc0, h0eq] at hbad; exact hbad.2.2.2.1),
        by rw [hc1, h2eq]; exact h4lt⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hc0, h0eq]; exact h4lt)))) -- B=1, (1,3,4)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hc0, h0eq]; exact h4lt)))) -- B=1, (2,3,4)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hc0, h0eq]; exact h4lt)))) -- B=2, (1,2,3)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hc1, h2eq]; exact h4lt)))) -- B=2, (1,2,4)
    · rw [hc0, hc1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, trivial⟩)))))) -- B=2, (1,3,4)
    · rw [hc0, hc1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, trivial⟩)))))) -- B=2, (2,3,4)
    · rw [hc0, hc1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, trivial⟩)))))) -- B=3, (1,2,3)
    · -- B=3, (1,2,4): (r,p,s,q) = (c3, c4, c0, c2)
      have h' := clause_of_not_altQuad (hne 3 4 (by decide) (by decide) (by decide))
        (hne 1 4 (by decide) (by decide) (by decide)) (hne 3 2 (by decide) (by decide) (by decide))
        (hne 1 2 (by decide) (by decide) (by decide)) hno3
      rw [hc0, h0eq, ← h2eq, ← hc1]; rcases h' with h' | h' | h' | h' <;> tauto
    · -- B=3, (1,3,4): (r,p,s,q) = (c3, c4, c1, c2)
      have h' := clause_of_not_altQuad (hne 3 4 (by decide) (by decide) (by decide))
        (hne 1 4 (by decide) (by decide) (by decide)) (hne 3 2 (by decide) (by decide) (by decide))
        (hne 1 2 (by decide) (by decide) (by decide)) hno3
      rcases h' with h' | h' | h' | h' <;> tauto
    · -- B=3, (2,3,4): (r,p,s,q) = (c3, c0, c1, c2)
      by_contra hbad; simp only [not_or, not_lt] at hbad
      exact hno1 (Or.inr ⟨lt_of_le_of_ne hbad.2.2.2.1 (hne 1 2 (by decide) (by decide) (by decide)).symm,
        lt_of_le_of_ne hbad.2.2.1 (hne 3 2 (by decide) (by decide) (by decide)).symm,
        lt_of_lt_of_le h4lt (by rw [hc0, h0eq] at hbad; exact hbad.1),
        by rw [hc1, h2eq]; exact h4lt⟩)
    · exact Or.inl (by rw [hc0, h0eq]; exact h4lt) -- B=4, (1,2,3)
    · exact Or.inl (by rw [hc0, h0eq]; exact h4lt) -- B=4, (1,2,4)
    · exact Or.inl (by rw [hc0, h0eq]; exact h4lt) -- B=4, (1,3,4)
    · exact Or.inl (by rw [hc1, h2eq]; exact h4lt) -- B=4, (2,3,4)
  · have h4gt : 1 < h012 x (c 4) := lt_of_le_of_ne (not_lt.mp h4lt) (by rw [← h2eq, ← hc1]; exact hne 1 4 (by decide) (by decide) (by decide))
    refine lexAny_of_clauses F (by norm_num) hc hcyc (V012 x) (-F.N 0) (x 0 - x 2)
      (hU_lex (x 0 - x 2)) (hD_lex (x 0 - x 2)) ?_
    intro B b' c' d' hb' hc' hd' hk'
    apply lexClause_of_alt F hH hM h0V h02
    have htri : (b' = 1 ∧ c' = 2 ∧ d' = 3) ∨ (b' = 1 ∧ c' = 2 ∧ d' = 4) ∨
        (b' = 1 ∧ c' = 3 ∧ d' = 4) ∨ (b' = 2 ∧ c' = 3 ∧ d' = 4) := by omega
    have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by
      fin_cases B
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hB with rfl | rfl | rfl | rfl | rfl <;>
      rcases htri with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (simp only [Nat.cast_one, Nat.cast_ofNat, zero_add,
        show (1 : ZMod 5) + 1 = 2 from rfl, show (1 : ZMod 5) + 2 = 3 from rfl,
        show (1 : ZMod 5) + 3 = 4 from rfl, show (1 : ZMod 5) + 4 = 0 from rfl,
        show (2 : ZMod 5) + 1 = 3 from rfl, show (2 : ZMod 5) + 2 = 4 from rfl,
        show (2 : ZMod 5) + 3 = 0 from rfl, show (2 : ZMod 5) + 4 = 1 from rfl,
        show (3 : ZMod 5) + 1 = 4 from rfl, show (3 : ZMod 5) + 2 = 0 from rfl,
        show (3 : ZMod 5) + 3 = 1 from rfl, show (3 : ZMod 5) + 4 = 2 from rfl,
        show (4 : ZMod 5) + 1 = 0 from rfl, show (4 : ZMod 5) + 2 = 1 from rfl,
        show (4 : ZMod 5) + 3 = 2 from rfl, show (4 : ZMod 5) + 4 = 3 from rfl] at *)
    · -- B=0, (1,2,3): (r,p,s,q) = (c0, c1, c2, c3)
      by_contra hbad; simp only [not_or, not_lt] at hbad
      exact hno1 (Or.inl ⟨lt_of_le_of_ne hbad.2.1 (hne 1 2 (by decide) (by decide) (by decide)),
        lt_of_le_of_ne hbad.2.2.2.1 (hne 3 2 (by decide) (by decide) (by decide)),
        lt_of_le_of_lt (by rw [hc0, h0eq] at hbad; exact hbad.2.2.1) h4gt,
        by rw [hc1, h2eq]; exact h4gt⟩)
    · exact Or.inr (Or.inr (Or.inl (by rw [hc0, h0eq]; exact h4gt))) -- B=0, (1,2,4)
    · exact Or.inr (Or.inr (Or.inl (by rw [hc0, h0eq]; exact h4gt))) -- B=0, (1,3,4)
    · exact Or.inr (Or.inr (Or.inl (by rw [hc0, h0eq]; exact h4gt))) -- B=0, (2,3,4)
    · -- B=1, (1,2,3): (r,p,s,q) = (c1, c2, c3, c4)
      have h' := clause_of_not_altQuad (hne 1 2 (by decide) (by decide) (by decide))
        (hne 3 2 (by decide) (by decide) (by decide)) (hne 1 4 (by decide) (by decide) (by decide))
        (hne 3 4 (by decide) (by decide) (by decide)) hno1
      rcases h' with h' | h' | h' | h' <;> tauto
    · rw [hc0, hc1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, trivial⟩))))) -- B=1, (1,2,4)
    · rw [hc0, hc1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, trivial⟩))))) -- B=1, (1,3,4)
    · rw [hc0, hc1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, trivial⟩))))) -- B=1, (2,3,4)
    · -- B=2, (1,2,3): (r,p,s,q) = (c2, c3, c4, c0)
      have h' := clause_of_not_altQuad (hne 2 3 (by decide) (by decide) (by decide))
        (hne 4 3 (by decide) (by decide) (by decide)) (hne 2 1 (by decide) (by decide) (by decide))
        (hne 4 1 (by decide) (by decide) (by decide)) hno2
      rw [hc0, h0eq, ← h2eq, ← hc1]; rcases h' with h' | h' | h' | h' <;> tauto
    · -- B=2, (1,2,4): (r,p,s,q) = (c2, c3, c4, c1)
      have h' := clause_of_not_altQuad (hne 2 3 (by decide) (by decide) (by decide))
        (hne 4 3 (by decide) (by decide) (by decide)) (hne 2 1 (by decide) (by decide) (by decide))
        (hne 4 1 (by decide) (by decide) (by decide)) hno2
      rcases h' with h' | h' | h' | h' <;> tauto
    · -- B=2, (1,3,4): (r,p,s,q) = (c2, c3, c0, c1)
      by_contra hbad; simp only [not_or, not_lt] at hbad
      exact hno1 (Or.inl ⟨lt_of_le_of_ne hbad.2.2.1 (hne 1 2 (by decide) (by decide) (by decide)),
        lt_of_le_of_ne hbad.1 (hne 3 2 (by decide) (by decide) (by decide)),
        by rw [hc0, h0eq] at hbad; exact lt_of_le_of_lt hbad.2.1 h4gt,
        by rw [hc1, h2eq]; exact h4gt⟩)
    · exact Or.inr (Or.inl (by rw [hc0, h0eq]; exact h4gt)) -- B=2, (2,3,4)
    · exact Or.inr (Or.inl (by rw [hc0, h0eq]; exact h4gt)) -- B=3, (1,2,3)
    · exact Or.inr (Or.inl (by rw [hc0, h0eq]; exact h4gt)) -- B=3, (1,2,4)
    · exact Or.inr (Or.inl (by rw [hc1, h2eq]; exact h4gt)) -- B=3, (1,3,4)
    · rw [hc0, hc1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, trivial⟩)))))) -- B=3, (2,3,4)
    · rw [hc0, hc1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, trivial⟩)))))) -- B=4, (1,2,3)
    · rw [hc0, hc1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, trivial⟩)))))) -- B=4, (1,2,4)
    · -- B=4, (1,3,4): (r,p,s,q) = (c4, c0, c2, c3)
      by_contra hbad; simp only [not_or, not_lt] at hbad
      exact hno1 (Or.inl ⟨by rw [hc0, h0eq, ← h2eq, ← hc1] at hbad; exact lt_of_le_of_ne hbad.2.1 (hne 1 2 (by decide) (by decide) (by decide)),
        lt_of_le_of_ne hbad.2.2.2.1 (hne 3 2 (by decide) (by decide) (by decide)),
        lt_of_le_of_ne hbad.2.2.1 (hne 3 4 (by decide) (by decide) (by decide)),
        by rw [hc1, h2eq]; exact h4gt⟩)
    · -- B=4, (2,3,4): (r,p,s,q) = (c4, c1, c2, c3)
      by_contra hbad; simp only [not_or, not_lt] at hbad
      exact hno1 (Or.inl ⟨lt_of_le_of_ne hbad.2.1 (hne 1 2 (by decide) (by decide) (by decide)),
        lt_of_le_of_ne hbad.2.2.2.1 (hne 3 2 (by decide) (by decide) (by decide)),
        lt_of_le_of_ne hbad.2.2.1 (hne 3 4 (by decide) (by decide) (by decide)),
        by rw [hc1, h2eq]; exact h4gt⟩)

private theorem altQuad_2534_contra {h2 h3 h4 h5 s t : ℝ}
    (h2eq : h2 = 1) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hL : h3 - h2 = s * (h4 - h2) + t * (h5 - h2)) :
    ¬ AltQuad h2 h5 h3 h4 := by
  subst h2eq
  rintro (⟨h51, h35, h34, h41⟩ | ⟨h51, h53, h43, h41⟩)
  · nlinarith [mul_pos hs (sub_pos.mpr h41), mul_pos ht (sub_pos.mpr h51),
      mul_le_mul_of_nonneg_left (le_of_lt h34) hs.le, mul_le_mul_of_nonneg_left (le_of_lt h35) ht.le]
  · nlinarith [mul_neg_of_pos_of_neg hs (sub_neg.mpr h41), mul_neg_of_pos_of_neg ht (sub_neg.mpr h51),
      mul_le_mul_of_nonneg_left (le_of_lt h43) hs.le, mul_le_mul_of_nonneg_left (le_of_lt h53) ht.le]

private theorem altQuad_2564_imp_2364 {h2 h3 h4 h5 h6 s t : ℝ}
    (h2eq : h2 = 1) (h6le : h6 ≤ 0) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hL : h3 - h2 = s * (h4 - h2) + t * (h5 - h2))
    (h : AltQuad h2 h5 h6 h4) : AltQuad h2 h3 h6 h4 := by
  subst h2eq
  rcases h with ⟨h51, h65, h64, h41⟩ | ⟨h51, h56, h46, h41⟩
  · have h31 : 1 < h3 := by nlinarith
    exact Or.inl ⟨h31, lt_of_le_of_lt h6le (by linarith : 0 < h3), h64, h41⟩
  · have h36 : h3 < h6 := by
      have hm1 : max (h4 - 1) (h5 - 1) < h6 - 1 := max_lt (by linarith) (by linarith)
      have hst0 : 0 < s + t - 1 := sub_pos.mpr hst
      have hm1_neg : max (h4 - 1) (h5 - 1) < 0 := lt_of_lt_of_le hm1 (by linarith)
      nlinarith [le_max_left (h4 - 1) (h5 - 1), le_max_right (h4 - 1) (h5 - 1),
        mul_pos hst0 (neg_pos.mpr hm1_neg)]
    exact Or.inr ⟨lt_of_lt_of_le h36 (by linarith), h36, h46, h41⟩

private def c0234'   : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
private def c0235'   : ZMod 4 → Fin 7 := ![0, 2, 3, 5]
private def c0236'   : ZMod 4 → Fin 7 := ![0, 2, 3, 6]
private def c0264'   : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
private def c02346'  : ZMod 5 → Fin 7 := ![0, 2, 3, 4, 6]
private def c02364'  : ZMod 5 → Fin 7 := ![0, 2, 3, 6, 4]
private def c02534'  : ZMod 5 → Fin 7 := ![0, 2, 5, 3, 4]
private def c02536'  : ZMod 5 → Fin 7 := ![0, 2, 5, 3, 6]
private def c02634'  : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 4]
private def c02635'  : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 5]
private def c025346' : ZMod 6 → Fin 7 := ![0, 2, 5, 3, 4, 6]
private def c025364' : ZMod 6 → Fin 7 := ![0, 2, 5, 3, 6, 4]
private def c026435' : ZMod 6 → Fin 7 := ![0, 2, 6, 4, 3, 5]

private theorem inj_c0234'   : Function.Injective c0234'   := by decide
private theorem inj_c0235'   : Function.Injective c0235'   := by decide
private theorem inj_c0236'   : Function.Injective c0236'   := by decide
private theorem inj_c0264'   : Function.Injective c0264'   := by decide
private theorem inj_c02346'  : Function.Injective c02346'  := by decide
private theorem inj_c02364'  : Function.Injective c02364'  := by decide
private theorem inj_c02534'  : Function.Injective c02534'  := by decide
private theorem inj_c02536'  : Function.Injective c02536'  := by decide
private theorem inj_c02634'  : Function.Injective c02634'  := by decide
private theorem inj_c02635'  : Function.Injective c02635'  := by decide
private theorem inj_c025346' : Function.Injective c025346' := by decide
private theorem inj_c025364' : Function.Injective c025364' := by decide
private theorem inj_c026435' : Function.Injective c026435' := by decide

private theorem cyc_m1'  : S0xCycUD s0x_S24 c02534'  {2, 3}       {0, 1, 4, 5, 6, 7, 8} := by decide
private theorem cyc_m3'  : S0xCycUD s0x_S24 c025346' {2, 3, 4}    {0, 1, 5, 6, 7, 8}    := by decide
private theorem cyc_m7'  : S0xCycUD s0x_S24 c02346'  {2, 3, 4, 6} {0, 1, 5, 7, 8}       := by decide
private theorem cyc_m12' : S0xCycUD s0x_S24 c02635'  {2, 6, 7}    {0, 1, 3, 4, 5, 8}    := by decide
private theorem cyc_m13' : S0xCycUD s0x_S24 c02634'  {2, 3, 6, 7} {0, 1, 4, 5, 8}       := by decide
private theorem cyc_m17' : S0xCycUD s0x_S24 c025364' {2, 3, 8}    {0, 1, 4, 5, 6, 7}    := by decide
private theorem cyc_m19' : S0xCycUD s0x_S24 c02536'  {2, 3, 4, 8} {0, 1, 5, 6, 7}       := by decide
private theorem cyc_m21' : S0xCycUD s0x_S24 c02364'  {2, 3, 6, 8} {0, 1, 4, 5, 7}       := by decide
private theorem cyc_m28' : S0xCycUD s0x_S24 c026435' {2, 6, 7, 8} {0, 1, 3, 4, 5}       := by decide
private theorem cyc_m5'  : S0xCycUD s0x_S24 c0234'   {2, 3, 6}    {0, 1, 4, 5, 7, 8}    := by decide
private theorem cyc_m4'  : S0xCycUD s0x_S24 c0235'   {2, 6}       {0, 1, 3, 4, 5, 7, 8} := by decide
private theorem cyc_m23' : S0xCycUD s0x_S24 c0236'   {2, 3, 4, 6, 8} {0, 1, 5, 7}       := by decide
private theorem cyc_m25' : S0xCycUD s0x_S24 c0264'   {2, 3, 7, 8} {0, 1, 4, 5, 6}       := by decide

/-! ### 4. Mirror bridge and `headSelf2_of_5'` -/

private theorem yf_pi24_42 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf (x ∘ pi24) 4 2 = Yf x 5 1 := by
  have hE := frameE_det_ne_of_fac F
  have hE' := frameE_det_ne_of_fac (sym24 F)
  have h4 := frame_eq (x ∘ pi24) 1 0 2 6 hE' 4
  have h5 := frame_eq x 1 0 2 6 hE 5
  have hp0 : pi24 0 = 0 := rfl
  have hp1 : pi24 1 = 1 := rfl
  have hp2 : pi24 2 = 6 := rfl
  have hp4 : pi24 4 = 5 := rfl
  have hp6 : pi24 6 = 2 := rfl
  have hemb : emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 4) =
      emb (frameE x 1 0 2 6) (Yf x 5) := by
    rw [← sub_eq_iff_eq_add'.mpr h4, ← sub_eq_iff_eq_add'.mpr h5]
    simp only [Function.comp_apply, hp4, hp1]
  have hcol : emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 4) =
      emb (frameE x 1 0 2 6) ![Yf (x ∘ pi24) 4 0, Yf (x ∘ pi24) 4 2, Yf (x ∘ pi24) 4 1] := by
    ext j
    simp only [emb_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE,
      Matrix.of_apply, Function.comp_apply]
    change (x (pi24 0) - x (pi24 1)).ofLp j * Yf (x ∘ pi24) 4 0 +
        (x (pi24 2) - x (pi24 1)).ofLp j * Yf (x ∘ pi24) 4 1 +
        (x (pi24 6) - x (pi24 1)).ofLp j * Yf (x ∘ pi24) 4 2 =
      (x 0 - x 1).ofLp j * Yf (x ∘ pi24) 4 0 +
        (x 2 - x 1).ofLp j * Yf (x ∘ pi24) 4 2 +
        (x 6 - x 1).ofLp j * Yf (x ∘ pi24) 4 1
    rw [hp0, hp1, hp2, hp6]
    ring
  rw [hcol] at hemb
  have h1 := congrFun (emb_injective hE hemb) 1
  simpa [Yf, Matrix.cons_val] using h1

private theorem yf_pi24_51 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf (x ∘ pi24) 5 1 = Yf x 4 2 := by
  have h := yf_pi24_42 (sym24 F)
  have hcc : (x ∘ pi24) ∘ pi24 = x := by
    funext i; simp [Function.comp_apply, pi24_pi24]
  rw [hcc] at h
  exact h.symm

private theorem head_lc012Fail_imp_exc2_no_hts (hV : V012EqProp)
    {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hO : OB1 x) (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : b3 x ≤ 1) (hb24 : b3 (x ∘ pi24) ≤ 1)
    (hc : 1 ≤ Yf x 4 2) (he : 1 ≤ Yf x 5 1)
    (hFail : LC012Fail x F) : HeadCE1Exc2 x F := by
  have H : Minimality.T24.ResidueRows.Facts (Yf x) s t :=
    Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3
  have hst : 1 < s + t := sub_pos.mp H.hst
  have hq1 : Yf x 3 1 ≤ 1 := by simpa [b3_eq_yf31] using hb
  have hr1 : Yf x 3 2 ≤ 1 := by rwa [← b3_pi24_eq_yf32 F]
  obtain ⟨hs1, ht1, _hb1, hf1, _hDcls, _hn62⟩ := head_ce_bounds H hs ht hst hq1 hr1 hc he
  obtain ⟨_hA, _hB, hM22, hmu_nn⟩ := v012_pos_of_ob1 F hO
  have hMne : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM22.ne'
  have hmu : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu_nn
  obtain ⟨_h0eq, h2eq, h6eq⟩ := h012_026 F hMne
  have hL : h012 x 3 - h012 x 2 = s * (h012 x 4 - h012 x 2) + t * (h012 x 5 - h012 x 2) :=
    h012_L F hMne hx3
  have hr_eq : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
    have h := congr_fun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val] at h
    linarith
  have hrf : Yf x 5 2 < Yf x 3 2 := by
    have hsc : s ≤ s * Yf x 4 2 := le_mul_of_one_le_right hs.le hc
    have htf : Yf x 5 2 * (1 - t) < 1 - t := mul_lt_of_lt_one_left (by linarith) hf1
    linarith
  have hcf : Yf x 5 2 < Yf x 4 2 := lt_of_lt_of_le hrf (le_trans hr1 hc)
  have hrc : Yf x 3 2 ≤ Yf x 4 2 := le_trans hr1 hc
  have hde_pos : 0 < Yf x 5 0 + Yf x 5 1 := add_pos H.p50 H.p51
  have hpq_pos : 0 < Yf x 3 0 + Yf x 3 1 := add_pos H.p30 H.p31
  obtain ⟨h65', h63'⟩ := lemma2_H1 hf1 hr1 hmu hde_pos hpq_pos
  have h62 : h012 x 6 < h012 x 2 := by rw [h6eq, h2eq]; linarith
  have h63 : h012 x 6 < h012 x 3 := by rw [h6eq, h012_eq F hMne 3]; exact h63'
  have h65 : h012 x 6 < h012 x 5 := by rw [h6eq, h012_eq F hMne 5]; exact h65'
  let o5 := (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2
  have ho5 : Yf x 5 0 + Yf x 5 1 - 1 = o5 * Yf x 5 2 := by
    dsimp [o5]; field_simp [H.p52.ne']
  have hfg : F.f 2 (x 6) - F.f 2 (x 1) = -(o5 * (-F.f 2 (x 1))) := by
    have ev5 := fac_eval_Yf F 2 5
    have z20 := F.zero 2 0 (by decide)
    have z22 := F.zero 2 2 (by decide)
    have z25 := F.zero 2 5 (by decide)
    rw [z25, z20, z22] at ev5
    apply mul_left_cancel₀ H.p52.ne'
    linear_combination -ev5 - (-F.f 2 (x 1)) * ho5
  have hl025_3 : Yf x 3 0 + Yf x 3 1 - 1 < o5 * Yf x 3 2 := by
    have ev3 := fac_eval_Yf F 2 3
    have z20 := F.zero 2 0 (by decide)
    have z22 := F.zero 2 2 (by decide)
    have n21 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have n23 : F.f 2 (x 3) < 0 := F.neg 2 3 (by decide)
    rw [z20, z22, hfg] at ev3
    have heq : (-F.f 2 (x 1)) * (Yf x 3 0 + Yf x 3 1 - 1) - (-F.f 2 (x 1)) * (o5 * Yf x 3 2) =
        F.f 2 (x 3) := by
      linear_combination -ev3
    have hmul : (-F.f 2 (x 1)) * (Yf x 3 0 + Yf x 3 1 - 1) < (-F.f 2 (x 1)) * (o5 * Yf x 3 2) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul (by linarith)
  have hl025_4 : Yf x 4 0 + Yf x 4 1 - 1 < o5 * Yf x 4 2 := by
    have ev4 := fac_eval_Yf F 2 4
    have z20 := F.zero 2 0 (by decide)
    have z22 := F.zero 2 2 (by decide)
    have n21 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have n24 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    rw [z20, z22, hfg] at ev4
    have heq : (-F.f 2 (x 1)) * (Yf x 4 0 + Yf x 4 1 - 1) - (-F.f 2 (x 1)) * (o5 * Yf x 4 2) =
        F.f 2 (x 4) := by
      linear_combination -ev4
    have hmul : (-F.f 2 (x 1)) * (Yf x 4 0 + Yf x 4 1 - 1) < (-F.f 2 (x 1)) * (o5 * Yf x 4 2) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul (by linarith)
  have hLo5 : (Yf x 3 0 + Yf x 3 1 - Yf x 3 2 * o5) - 1 =
      s * (Yf x 4 0 + Yf x 4 1 - Yf x 4 2 * o5 - 1) := by
    have hx0 : Yf x 3 0 = 1 + s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) := by
      have h := congr_fun H.hx3 0
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
        Matrix.cons_val_zero] at h
      linarith
    have hx1 : Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := by
      have h := congr_fun H.hx3 1
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
        Matrix.cons_val_one, Matrix.cons_val_zero] at h
      linarith
    rw [hx0, hx1, hr_eq]
    have : Yf x 5 0 + Yf x 5 1 - Yf x 5 2 * o5 - 1 = 0 := by linarith
    linear_combination t * this
  have hH2 : h012 x 5 ≤ h012 x 2 →
      h012 x 4 < h012 x 3 ∧ h012 x 3 < h012 x 5 ∧ h012 x 5 ≤ 1 := by
    intro h52
    rw [h2eq, h012_eq F hMne 5] at h52
    rw [h012_eq F hMne 4, h012_eq F hMne 3, h012_eq F hMne 5]
    exact lemma2_H2 h52 ho5 H.p52 hl025_3 hl025_4 hrf hcf hrc hs1 hLo5
  have hL1 : 0 < ⟪F.N 7, V012 x⟫ → 0 ≤ ⟪F.N 8, V012 x⟫ :=
    v012Lemma1Facing_no_hts hV hO hs ht hx3 hb hb24 hc he
  exact headCE1_exc2_of_fail hs hs1 ht hst hL h62 h63 h65
    (fun h => (hH2 h).2.1) (fun h => lt_trans (hH2 h).1 (hH2 h).2.1) (fun h => (hH2 h).1)
    hL1 hFail

end Minimality.FootView012d
