module

public import MathlibSubset
public import Minimality.Type24OffOB1B1TX2
public import Minimality.Type24OffOB1Spine4

/-!
# Type 24 off-`OB1`: the B1T X2 cut without the letter Z1 (job B1TX2-LEAN2)

nopert229 notes/B1TX2-SPEC.md, section 7.  The letter Z1 of `B1TX2Let` is false on some locus points; the proof needs only
`Z1w` (`b1tx2_Z1w`: vertex 1 is not a local depth maximum along `x6 - x2`, or `z6 > z3`), derived from the facet signs,
`s < 1`, `¬HlexB1`, the tie and `f3(x2) ≤ f3(x6)` (`b1tx2_Z1w_core` splits on the sign of one cross product).
* `B1TX2Let'` = `B1TX2Let` without Z1 (only special-position letters remain);
* `b1tx2_faceChordView'`, `B1TX2Cut'`, `b1tx2Cut_of_hole'` with the X2 hypothesis weakened to `≤` (covers S3).
-/

@[expose] public section

/-! B1TX2 (job B1TX2-LEAN2): `Z1w` derived, `Z1` dropped, `X2` weakened to `≤`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT
  Minimality.T24.Q45 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- Pure real core of `Z1w` (spec 7.2): in the shadow coordinates, `x1 = a e2 + b e6 + d e4`,
`z - z0 = w1 X + w2 Y`. -/
private theorem b1tx2_Z1w_core {a b d m2 m4 s w1 w2 : ℝ} (ha : 0 < a) (hd : d < 0) (hw0 : 0 < 1 - a - b - d)
    (hm2 : 0 < m2) (hm2' : m2 ≤ 1) (hm4 : 0 < m4) (hm24 : 1 < m2 + m4) (hs : 0 < s) (hs1 : s < 1)
    (hr : 0 < b * m4 + d) (hτ : w1 * (1 - m2) - w2 * m4 < 0) :
    (a + b * m2) * w1 + (b * m4 + d) * w2 < 0 ∨
    (a + b * m2) * w1 + (b * m4 + d) * w2 < m2 * w1 + m4 * w2 ∨ s * w2 < m2 * w1 + m4 * w2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have h1m : 0 ≤ 1 - m2 := by linarith
  have cAB : 0 < a * m4 - d * m2 := by linarith only [mul_pos ha hm4, mul_pos_of_neg_of_neg hd (neg_neg_of_pos hm2), ha, hm4, hd, hm2]
  have hp' : 0 < a + b * m2 := by nlinarith only [ha, hm4, hd, hm2, hr]
  have cTB : 0 < (1 - m2) * (b * m4 + d) + m4 * (a + b * m2) := by
    linarith only [mul_nonneg h1m hr.le, mul_pos hm4 hp', hr, cAB]
  have cTD : 0 < m4 - s * (1 - m2) := by linarith only [mul_nonneg (sub_nonneg.mpr hs1.le) h1m, hm24, hs1, h1m]
  have cAD : a * (s * (1 - m2) - m4) - (1 - a - b - d) * m2 * s + m2 * d * (1 - s) < 0 := by
    have t1 : a * (s * (1 - m2) - m4) < 0 := mul_neg_of_pos_of_neg ha (by linarith)
    have t2 : 0 < (1 - a - b - d) * m2 * s := mul_pos (mul_pos hw0 hm2) hs
    have t3 : m2 * d * (1 - s) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm2 hd) (by linarith)
    linarith
  rcases le_total 0 (-((a + b * m2 - m2) * m4) - (b * m4 + d - m4) * (1 - m2)) with hK | hK
  · linarith only [mul_pos cAB (neg_pos.mpr hτ), mul_nonneg cTB.le (sub_nonneg.mpr h2), mul_nonneg hK h1, cAB, hτ, cTB, h2, hK, h1]
  · linarith only [mul_pos (neg_pos.mpr cAD) (neg_pos.mpr hτ), mul_nonneg cTD.le (sub_nonneg.mpr h2), mul_nonneg (neg_nonneg.mpr hK) (sub_nonneg.mpr h3), cAD, hτ, cTD, h2, hK, h3]

/-- `x2 - x0, x6 - x0, x4 - x0` span (they are independent: facets 4, 1, 5). -/
theorem b1tx2_span (F : S0xFac 9 s0x_S24 x) (w : ℝ³) :
    ∃ a b d : ℝ, w = a • (x 2 - x 0) + b • (x 6 - x 0) + d • (x 4 - x 0) := by
  have hli : LinearIndependent ℝ ![x 2 - x 0, x 6 - x 0, x 4 - x 0] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg
    have e4 := congrArg (fun v => ⟪F.N 4, v⟫) hg
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, F.inner_sub,
      F.zero 4 0 (by decide), F.zero 4 6 (by decide), F.zero 4 4 (by decide), sub_zero, mul_zero,
      add_zero] at e4
    have e1 := congrArg (fun v => ⟪F.N 1, v⟫) hg
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, F.inner_sub,
      F.zero 1 0 (by decide), F.zero 1 6 (by decide), sub_zero, mul_zero, add_zero] at e1
    have e5 := congrArg (fun v => ⟪F.N 5, v⟫) hg
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, F.inner_sub,
      F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5
    have n42 := F.neg 4 2 (by decide)
    have n14 := F.neg 1 4 (by decide)
    have n50 := F.neg 5 0 (by decide)
    have g0 : g 0 = 0 := by
      have : g 0 * F.f 4 (x 2) = 0 := e4
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h n42.ne
    have g2 : g 2 = 0 := by
      have e1' : g 0 * F.f 1 (x 2) + g 2 * F.f 1 (x 4) = 0 := by linarith [e1]
      rw [g0] at e1'
      have : g 2 * F.f 1 (x 4) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h n14.ne
    have g1 : g 1 = 0 := by
      rw [g0, g2] at e5
      have : g 1 * F.f 5 (x 0) = 0 := by linarith [e5]
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h n50.ne
    intro i
    fin_cases i <;> simp [g0, g1, g2]
  have hsp := hli.span_eq_top_of_card_eq_finrank (by simp)
  have hw : w ∈ Submodule.span ℝ (Set.range ![x 2 - x 0, x 6 - x 0, x 4 - x 0]) := by
    rw [hsp]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  refine ⟨c 0, c 1, c 2, ?_⟩
  rw [← hc]
  simp [Fin.sum_univ_three]

/-- `e5 = x5 - x0` in the basis `e2, e6, e4`: coefficients `-b6 m2, b6, -b6 m4`, `b6 < 0`. -/
theorem b1tx2_e5dec (F : S0xFac 9 s0x_S24 x) :
    ∃ b6 : ℝ, b6 < 0 ∧ x 5 - x 0 = (-b6 * (F.f 3 (x 6) / F.f 3 (x 2))) • (x 2 - x 0) +
      b6 • (x 6 - x 0) + (-b6 * (F.f 2 (x 6) / F.f 2 (x 4))) • (x 4 - x 0) := by
  obtain ⟨b2, b6, b4, h⟩ := b1tx2_span F (x 5 - x 0)
  have n32 := F.neg 3 2 (by decide)
  have n36 := F.neg 3 6 (by decide)
  have n24 := F.neg 2 4 (by decide)
  have n26 := F.neg 2 6 (by decide)
  have n42 := F.neg 4 2 (by decide)
  have n45 := F.neg 4 5 (by decide)
  have hm2 : F.f 3 (x 6) = (F.f 3 (x 6) / F.f 3 (x 2)) * F.f 3 (x 2) :=
    (div_mul_cancel₀ _ n32.ne).symm
  have hm4 : F.f 2 (x 6) = (F.f 2 (x 6) / F.f 2 (x 4)) * F.f 2 (x 4) :=
    (div_mul_cancel₀ _ n24.ne).symm
  have pm2 : 0 < F.f 3 (x 6) / F.f 3 (x 2) := div_pos_of_neg_of_neg n36 n32
  set m2 := F.f 3 (x 6) / F.f 3 (x 2)
  set m4 := F.f 2 (x 6) / F.f 2 (x 4)
  have e4 := congrArg (fun v => ⟪F.N 4, v⟫) h
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 4 0 (by decide), F.zero 4 6 (by decide), F.zero 4 4 (by decide), sub_zero, mul_zero,
    add_zero] at e4
  have e3 := congrArg (fun v => ⟪F.N 3, v⟫) h
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 3 0 (by decide), F.zero 3 5 (by decide), F.zero 3 4 (by decide), sub_zero, mul_zero,
    add_zero, sub_self] at e3
  have e2 := congrArg (fun v => ⟪F.N 2, v⟫) h
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 2 0 (by decide), F.zero 2 5 (by decide), F.zero 2 2 (by decide), sub_zero, mul_zero,
    zero_add, sub_self] at e2
  have hb2 : 0 < b2 := by
    by_contra hc
    push Not at hc
    linarith only [mul_nonneg_of_nonpos_of_nonpos hc n42.le, n45, e4, hc, n42]
  have hb2e : b2 = -b6 * m2 := by
    have : (b2 + b6 * m2) * F.f 3 (x 2) = 0 := by rw [hm2] at e3; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact absurd h' n32.ne
  have hb4e : b4 = -b6 * m4 := by
    have : (b6 * m4 + b4) * F.f 2 (x 4) = 0 := by rw [hm4] at e2; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact absurd h' n24.ne
  have hb6 : b6 < 0 := by
    by_contra hc
    push Not at hc
    linarith only [mul_nonneg hc pm2.le, hb2, hb2e, hc, pm2]
  refine ⟨b6, hb6, ?_⟩
  rw [h, hb2e, hb4e]

/-- Shadow of `x6` along `u0 = x6 - x2` (spec 7.2). -/
private theorem b1tx2_shadow (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusB1 x) :
    ⟪x 6 - x 0, x 6 - x 2⟫ = (F.f 3 (x 6) / F.f 3 (x 2)) * ⟪x 2 - x 0, x 6 - x 2⟫ +
      (F.f 2 (x 6) / F.f 2 (x 4)) * ⟪x 4 - x 0, x 6 - x 2⟫ := by
  obtain ⟨b6, hb6, h⟩ := b1tx2_e5dec F
  have h0 := b1tx2_e5 hT
  rw [h] at h0
  simp only [inner_add_left, real_inner_smul_left] at h0
  have : b6 * (⟪x 6 - x 0, x 6 - x 2⟫ - (F.f 3 (x 6) / F.f 3 (x 2)) * ⟪x 2 - x 0, x 6 - x 2⟫ -
      (F.f 2 (x 6) / F.f 2 (x 4)) * ⟪x 4 - x 0, x 6 - x 2⟫) = 0 := by linarith only [h0]
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hb6.ne
  · linarith only [h']

/-- `m2 + m4 > 1` (spec 7.2). -/
private theorem b1tx2_m24 (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x) :
    1 < F.f 3 (x 6) / F.f 3 (x 2) + F.f 2 (x 6) / F.f 2 (x 4) := by
  obtain ⟨b6, hb6, h⟩ := b1tx2_e5dec F
  have hc := sp4_c_pos F hnH
  have hP := sp4_P_pos F
  have hx6 := (sp4_x6x4 hnH hT).1
  have hT1 := hT.1
  have i2 : ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by
    simp only [inner_sub_left]; linarith
  have i6 : ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by
    simp only [inner_sub_left] at hx6 ⊢; linarith
  set m2 := F.f 3 (x 6) / F.f 3 (x 2)
  set m4 := F.f 2 (x 6) / F.f 2 (x 4)
  set c := ⟪x 4 - x 0, x 5 - x 0⟫
  have hq : ⟪x 5 - x 0, x 5 - x 0⟫ = b6 * c * (1 - m2 - m4) := by
    have h' := congrArg (fun v => ⟪v, x 5 - x 0⟫) h
    simp only [inner_add_left, real_inner_smul_left] at h'
    rw [h', i2, i6]; ring
  by_contra hcon
  push Not at hcon
  have : b6 * c * (1 - m2 - m4) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hb6.le hc.le) (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- **`Z1w`**: vertex 1 is not a strict local depth maximum along `u0 = x6 - x2` in the sense needed
(`z1 < z0` or `z1 < z6` or `z3 < z6`).  Replaces the false letter `Z1`. -/
theorem b1tx2_Z1w (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hX2 : F.f 3 (x 2) ≤ F.f 3 (x 6)) :
    ⟪x 1 - x 0, x 6 - x 2⟫ < 0 ∨ ⟪x 1 - x 6, x 6 - x 2⟫ < 0 ∨ ⟪x 3 - x 6, x 6 - x 2⟫ < 0 := by
  have hs := sp4_s_pos F hd
  have hm24 := b1tx2_m24 F hnH hT
  have hsh := b1tx2_shadow F hT
  obtain ⟨a, b, d, h1⟩ := b1tx2_span F (x 1 - x 0)
  have n32 := F.neg 3 2 (by decide)
  have n36 := F.neg 3 6 (by decide)
  have n24 := F.neg 2 4 (by decide)
  have n26 := F.neg 2 6 (by decide)
  have n31 := F.neg 3 1 (by decide)
  have n21 := F.neg 2 1 (by decide)
  have n41 := F.neg 4 1 (by decide)
  have n42 := F.neg 4 2 (by decide)
  have n12 := F.neg 1 2 (by decide)
  have n14 := F.neg 1 4 (by decide)
  have n50 := F.neg 5 0 (by decide)
  have n54 := F.neg 5 4 (by decide)
  have hm2 : F.f 3 (x 6) = (F.f 3 (x 6) / F.f 3 (x 2)) * F.f 3 (x 2) :=
    (div_mul_cancel₀ _ n32.ne).symm
  have hm4 : F.f 2 (x 6) = (F.f 2 (x 6) / F.f 2 (x 4)) * F.f 2 (x 4) :=
    (div_mul_cancel₀ _ n24.ne).symm
  have pm2 : 0 < F.f 3 (x 6) / F.f 3 (x 2) := div_pos_of_neg_of_neg n36 n32
  have pm4 : 0 < F.f 2 (x 6) / F.f 2 (x 4) := div_pos_of_neg_of_neg n26 n24
  have pm2' : F.f 3 (x 6) / F.f 3 (x 2) ≤ 1 := by
    rw [div_le_one_of_neg n32]; exact hX2
  set m2 := F.f 3 (x 6) / F.f 3 (x 2)
  set m4 := F.f 2 (x 6) / F.f 2 (x 4)
  have e4 := congrArg (fun v => ⟪F.N 4, v⟫) h1
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 4 0 (by decide), F.zero 4 6 (by decide), F.zero 4 4 (by decide), sub_zero, mul_zero,
    add_zero] at e4
  have e1 := congrArg (fun v => ⟪F.N 1, v⟫) h1
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 1 0 (by decide), F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_zero, mul_zero,
    add_zero] at e1
  have e5 := congrArg (fun v => ⟪F.N 5, v⟫) h1
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5
  have e3 := congrArg (fun v => ⟪F.N 3, v⟫) h1
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 3 0 (by decide), F.zero 3 4 (by decide), sub_zero, mul_zero, add_zero] at e3
  have e2 := congrArg (fun v => ⟪F.N 2, v⟫) h1
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 2 0 (by decide), F.zero 2 2 (by decide), sub_zero, mul_zero] at e2
  have ha : 0 < a := by
    by_contra hc
    push Not at hc
    linarith only [mul_nonneg_of_nonpos_of_nonpos hc n42.le, n41, e4, hc, n42]
  have hd' : d < 0 := by
    by_contra hc
    push Not at hc
    linarith only [mul_pos_of_neg_of_neg n12 (neg_neg_of_pos ha),
      mul_nonneg hc (neg_nonneg.mpr n14.le), e1, n12, ha, hc, n14]
  have hw0 : 0 < 1 - a - b - d := by
    have h5 : -(F.f 5 (x 0)) * (1 - a - b - d) = d * F.f 5 (x 4) := by linarith
    have : 0 < d * F.f 5 (x 4) := mul_pos_of_neg_of_neg hd' n54
    by_contra hc
    push Not at hc
    linarith only [mul_nonneg (neg_nonneg.mpr n50.le) (neg_nonneg.mpr hc), e5, this, n50, hc]
  have hr : 0 < b * m4 + d := by
    have : (b * m4 + d) * F.f 2 (x 4) = F.f 2 (x 1) := by rw [hm4] at e2; linarith
    by_contra hc
    push Not at hc
    linarith only [mul_nonneg_of_nonpos_of_nonpos hc n24.le, n21, this, hc, n24]
  have hne : x 6 - x 2 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have hu := real_inner_self_pos.mpr hne
  have hτ : ⟪x 2 - x 0, x 6 - x 2⟫ * (1 - m2) - ⟪x 4 - x 0, x 6 - x 2⟫ * m4 < 0 := by
    have : ⟪x 2 - x 0, x 6 - x 2⟫ - ⟪x 6 - x 0, x 6 - x 2⟫ = -⟪x 6 - x 2, x 6 - x 2⟫ := by
      rw [← inner_sub_left, ← inner_neg_left]; congr 1; abel
    rw [hsh] at this
    linarith
  have hz1 : ⟪x 1 - x 0, x 6 - x 2⟫ = (a + b * m2) * ⟪x 2 - x 0, x 6 - x 2⟫ +
      (b * m4 + d) * ⟪x 4 - x 0, x 6 - x 2⟫ := by
    rw [h1]
    simp only [inner_add_left, real_inner_smul_left]
    rw [hsh]; ring
  have hz3 : ⟪x 3 - x 0, x 6 - x 2⟫ = s * ⟪x 4 - x 0, x 6 - x 2⟫ := by
    rw [hd]
    simp only [inner_add_left, real_inner_smul_left]
    rw [b1tx2_e5 hT]; ring
  have key := b1tx2_Z1w_core ha hd' hw0 pm2 pm2' pm4 hm24 hs hs1 hr hτ
  rw [← hz1, ← hsh] at key
  have s16 : ⟪x 1 - x 6, x 6 - x 2⟫ = ⟪x 1 - x 0, x 6 - x 2⟫ - ⟪x 6 - x 0, x 6 - x 2⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have s36 : ⟪x 3 - x 6, x 6 - x 2⟫ = ⟪x 3 - x 0, x 6 - x 2⟫ - ⟪x 6 - x 0, x 6 - x 2⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  rw [s16, s36]
  rw [hz3] at *
  rcases key with k | k | k
  · exact Or.inl k
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem b1tx2_facets' (F : S0xFac 9 s0x_S24 x) (hX2 : F.f 3 (x 2) ≤ F.f 3 (x 6)) :
    ⟪F.N 0, x 6 - x 2⟫ < 0 ∧ 0 < ⟪F.N 1, x 6 - x 2⟫ ∧ ⟪F.N 2, x 6 - x 2⟫ < 0 ∧
    0 ≤ ⟪F.N 3, x 6 - x 2⟫ ∧ 0 < ⟪F.N 3, x 3 - x 6⟫ ∧ 0 < ⟪F.N 4, x 6 - x 2⟫ ∧ ⟪F.N 5, x 6 - x 2⟫ = 0 ∧
    ⟪F.N 5, x 3 - x 6⟫ < 0 ∧ ⟪F.N 6, x 6 - x 2⟫ < 0 ∧ ⟪F.N 7, x 6 - x 2⟫ = 0 ∧
    ⟪F.N 7, x 3 - x 6⟫ = 0 ∧ 0 < ⟪F.N 8, x 6 - x 2⟫ := by
  simp only [F.inner_sub]
  have a0 := F.neg 0 6 (by decide)
  have a1 := F.neg 1 2 (by decide)
  have a2 := F.neg 2 6 (by decide)
  have a4 := F.neg 4 2 (by decide)
  have a5 := F.neg 5 3 (by decide)
  have a6 := F.neg 6 6 (by decide)
  have a8 := F.neg 8 2 (by decide)
  have z0 := F.zero 0 2 (by decide)
  have z1 := F.zero 1 6 (by decide)
  have z2 := F.zero 2 2 (by decide)
  have z4 := F.zero 4 6 (by decide)
  have z5a := F.zero 5 6 (by decide)
  have z5b := F.zero 5 2 (by decide)
  have z6 := F.zero 6 2 (by decide)
  have z7a := F.zero 7 6 (by decide)
  have z7b := F.zero 7 2 (by decide)
  have z7c := F.zero 7 3 (by decide)
  have z8 := F.zero 8 6 (by decide)
  have a3 := F.neg 3 6 (by decide)
  have z3 := F.zero 3 3 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [a0, z0, a1, z1, a2, z2, hX2, a3, z3, a4, z4, z5a, z5b, a5, a6, z6, z7a, z7b, z7c, a8, z8]

theorem b1tx2_ev_pos_w {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < A + μ * B := by
  rcases hA.lt_or_eq with h | h
  · exact eventually_pos_affine (Or.inl h)
  · exact eventually_pos_affine (Or.inr ⟨h.symm, hB⟩)

end Minimality.T24.OSpec
