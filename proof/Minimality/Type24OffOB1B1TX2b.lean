module

public import Minimality.Type24OffOB1B1TX2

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
theorem b1tx2_Z1w_core {a b d m2 m4 s w1 w2 : ℝ} (ha : 0 < a) (hd : d < 0) (hw0 : 0 < 1 - a - b - d)
    (hm2 : 0 < m2) (hm2' : m2 ≤ 1) (hm4 : 0 < m4) (hm24 : 1 < m2 + m4) (hs : 0 < s) (hs1 : s < 1)
    (hr : 0 < b * m4 + d) (hτ : w1 * (1 - m2) - w2 * m4 < 0) :
    (a + b * m2) * w1 + (b * m4 + d) * w2 < 0 ∨
    (a + b * m2) * w1 + (b * m4 + d) * w2 < m2 * w1 + m4 * w2 ∨ s * w2 < m2 * w1 + m4 * w2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have h1m : 0 ≤ 1 - m2 := by linarith
  have cAB : 0 < a * m4 - d * m2 := by nlinarith [mul_pos ha hm4, mul_pos_of_neg_of_neg hd (neg_neg_of_pos hm2)]
  have hp' : 0 < a + b * m2 := by nlinarith
  have cTB : 0 < (1 - m2) * (b * m4 + d) + m4 * (a + b * m2) := by
    nlinarith [mul_nonneg h1m hr.le, mul_pos hm4 hp']
  have cTD : 0 < m4 - s * (1 - m2) := by nlinarith [mul_nonneg (sub_nonneg.mpr hs1.le) h1m]
  have cAD : a * (s * (1 - m2) - m4) - (1 - a - b - d) * m2 * s + m2 * d * (1 - s) < 0 := by
    have t1 : a * (s * (1 - m2) - m4) < 0 := mul_neg_of_pos_of_neg ha (by linarith)
    have t2 : 0 < (1 - a - b - d) * m2 * s := mul_pos (mul_pos hw0 hm2) hs
    have t3 : m2 * d * (1 - s) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm2 hd) (by linarith)
    linarith
  rcases le_total 0 (-((a + b * m2 - m2) * m4) - (b * m4 + d - m4) * (1 - m2)) with hK | hK
  · nlinarith [mul_pos cAB (neg_pos.mpr hτ), mul_nonneg cTB.le (sub_nonneg.mpr h2),
      mul_nonneg hK h1]
  · nlinarith [mul_pos (neg_pos.mpr cAD) (neg_pos.mpr hτ), mul_nonneg cTD.le (sub_nonneg.mpr h2),
      mul_nonneg (neg_nonneg.mpr hK) (sub_nonneg.mpr h3)]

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
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hc n42.le]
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
    nlinarith [mul_nonneg hc pm2.le]
  refine ⟨b6, hb6, ?_⟩
  rw [h, hb2e, hb4e]

/-- Shadow of `x6` along `u0 = x6 - x2` (spec 7.2). -/
theorem b1tx2_shadow (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusB1 x) :
    ⟪x 6 - x 0, x 6 - x 2⟫ = (F.f 3 (x 6) / F.f 3 (x 2)) * ⟪x 2 - x 0, x 6 - x 2⟫ +
      (F.f 2 (x 6) / F.f 2 (x 4)) * ⟪x 4 - x 0, x 6 - x 2⟫ := by
  obtain ⟨b6, hb6, h⟩ := b1tx2_e5dec F
  have h0 := b1tx2_e5 hT
  rw [h] at h0
  simp only [inner_add_left, real_inner_smul_left] at h0
  have : b6 * (⟪x 6 - x 0, x 6 - x 2⟫ - (F.f 3 (x 6) / F.f 3 (x 2)) * ⟪x 2 - x 0, x 6 - x 2⟫ -
      (F.f 2 (x 6) / F.f 2 (x 4)) * ⟪x 4 - x 0, x 6 - x 2⟫) = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hb6.ne
  · linarith

/-- `m2 + m4 > 1` (spec 7.2). -/
theorem b1tx2_m24 (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x) :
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
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hc n42.le]
  have hd' : d < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos_of_neg_of_neg n12 (neg_neg_of_pos ha) , mul_nonneg hc (neg_nonneg.mpr n14.le)]
  have hw0 : 0 < 1 - a - b - d := by
    have h5 : -(F.f 5 (x 0)) * (1 - a - b - d) = d * F.f 5 (x 4) := by linarith
    have : 0 < d * F.f 5 (x 4) := mul_pos_of_neg_of_neg hd' n54
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.mpr n50.le) (neg_nonneg.mpr hc)]
  have hr : 0 < b * m4 + d := by
    have : (b * m4 + d) * F.f 2 (x 4) = F.f 2 (x 1) := by rw [hm4] at e2; linarith
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hc n24.le]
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

/-- Strict unimodality of the rim `6 3 5 0 1` from `z0 < z5 < z3`, `Z1w` and the adjacent/`1`-ties. -/
theorem b1tx2_su5w (z : ZMod 5 → ℝ) (hdc : z 3 < z 2) (hcb : z 2 < z 1) (hab : z 0 ≠ z 1)
    (hae : z 0 ≠ z 4) (hde : z 3 ≠ z 4) (hZ : z 4 < z 3 ∨ z 4 < z 0 ∨ z 1 < z 0) : StrictUnimodal z := by
  have c5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have e00 : (0 : ZMod 5) - 1 = 4 := by decide
  have e10 : (1 : ZMod 5) - 1 = 0 := by decide
  have e20 : (2 : ZMod 5) - 1 = 1 := by decide
  have e30 : (3 : ZMod 5) - 1 = 2 := by decide
  have e40 : (4 : ZMod 5) - 1 = 3 := by decide
  have f00 : (0 : ZMod 5) + 1 = 1 := by decide
  have f10 : (1 : ZMod 5) + 1 = 2 := by decide
  have f20 : (2 : ZMod 5) + 1 = 3 := by decide
  have f30 : (3 : ZMod 5) + 1 = 4 := by decide
  have f40 : (4 : ZMod 5) + 1 = 0 := by decide
  refine ⟨?_, ?_⟩
  · intro i
    rcases c5 i with rfl | rfl | rfl | rfl | rfl
    · rw [f00]; exact hab
    · rw [f10]; exact hcb.ne'
    · rw [f20]; exact hdc.ne'
    · rw [f30]; exact hde
    · rw [f40]; exact hae.symm
  · have key : ∀ p : ZMod 5, (z (p - 1) < z p ∧ z (p + 1) < z p) →
        (∀ i, i ≠ p → ¬ (z (i - 1) < z i ∧ z (i + 1) < z i)) →
        (univ.filter fun i : ZMod 5 => z (i - 1) < z i ∧ z (i + 1) < z i).card = 1 := by
      intro p hp hoth
      have : (univ.filter fun i : ZMod 5 => z (i - 1) < z i ∧ z (i + 1) < z i) = {p} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => by_contra fun hne => hoth i hne h, fun h => h ▸ hp⟩
      rw [this]; rfl
    by_cases h1 : z 0 < z 1
    · refine key 1 (by rw [e10, f10]; exact ⟨h1, hcb⟩) ?_
      intro i hi
      rcases c5 i with rfl | rfl | rfl | rfl | rfl
      · rw [e00, f00]; exact fun h => absurd h.2 (not_lt.mpr h1.le)
      · exact absurd rfl hi
      · rw [e20, f20]; exact fun h => absurd h.1 (not_lt.mpr hcb.le)
      · rw [e30, f30]; exact fun h => absurd h.1 (not_lt.mpr hdc.le)
      · rw [e40, f40]
        rcases hZ with h | h | h
        · exact fun h' => absurd h'.1 (not_lt.mpr h.le)
        · exact fun h' => absurd h'.2 (not_lt.mpr h.le)
        · exact absurd h (not_lt.mpr h1.le)
    · have h1' : z 1 < z 0 := lt_of_le_of_ne (not_lt.mp h1) hab.symm
      rcases lt_or_gt_of_ne hae with h4 | h4
      · refine key 4 (by rw [e40, f40]; exact ⟨by linarith, h4⟩) ?_
        intro i hi
        rcases c5 i with rfl | rfl | rfl | rfl | rfl
        · rw [e00, f00]; exact fun h => absurd h.1 (not_lt.mpr h4.le)
        · rw [e10, f10]; exact fun h => absurd h.1 (not_lt.mpr h1'.le)
        · rw [e20, f20]; exact fun h => absurd h.1 (not_lt.mpr hcb.le)
        · rw [e30, f30]; exact fun h => absurd h.1 (not_lt.mpr hdc.le)
        · exact absurd rfl hi
      · refine key 0 (by rw [e00, f00]; exact ⟨h4, h1'⟩) ?_
        intro i hi
        rcases c5 i with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hi
        · rw [e10, f10]; exact fun h => absurd h.1 (not_lt.mpr h1'.le)
        · rw [e20, f20]; exact fun h => absurd h.1 (not_lt.mpr hcb.le)
        · rw [e30, f30]; exact fun h => absurd h.1 (not_lt.mpr hdc.le)
        · rw [e40, f40]; exact fun h => absurd h.2 (not_lt.mpr h4.le)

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The letters left open by the derivation.  `Z1` (false in general) is dropped (derived as `b1tx2_Z1w`); the rest are special-position letters. -/
def B1TX2Let' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 1 - x 0, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 1 - x 3, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 1 - x 6, x 6 - x 2⟫ ≠ 0 ∧
  ⟪x 6 - x 3, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 6 - x 0, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 2 - x 6, x 4 - x 0⟫ ≠ 0 ∧
  F.f 7 (x 0) ≠ F.f 7 (x 1) ∧
  (∀ w ∈ ({0, 1} : Finset (Fin 7)),
    (∀ m ∈ ({0, 1, 5} : Finset (Fin 7)), m ≠ w → F.f 7 (x w) < F.f 7 (x m)) →
      ⟪F.N 7, cross (x 3 - x 6) (x w - x 6)⟫ ≠ 0 ∨ ⟪x w - x 6, x 3 - x 6⟫ < 0 ∨
        ⟪x w - x 3, x 6 - x 3⟫ < 0)

theorem b1tx2_ev_pos_w {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < A + μ * B := by
  rcases hA.lt_or_eq with h | h
  · exact eventually_pos_affine (Or.inl h)
  · exact eventually_pos_affine (Or.inr ⟨h.symm, hB⟩)

set_option maxHeartbeats 1000000 in
/-- **B1TX2: the `X2` side of `B1T` closes by one face chord view on facet `236`.** -/
theorem b1tx2_faceChordView' (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hX2 : F.f 3 (x 2) ≤ F.f 3 (x 6)) (hL : B1TX2Let' F) :
    FaceChordView F 7 := by
  obtain ⟨l10, l13, l16, l63, l60, lx2, hf01, hfoot⟩ := hL
  have hs := sp4_s_pos F hd
  have hZ1 := b1tx2_Z1w F hd hs1 hnH hT hX2
  have hH3c := b1tx2_H3c F hnH hT
  have hf50 := b1tx2_f50 F hd hs1
  have hz35 := b1tx2_z35 hd hT
  have h5u0 := b1tx2_e5 hT
  obtain ⟨fN0, fN1, fN2, fN3, fN3b, fN4, fN5, fN5b, fN6, fN7, fN7b, fN8⟩ := b1tx2_facets' F hX2
  -- sign of z3 - z5 at u0
  have hx2e4 : ⟪x 2 - x 6, x 4 - x 0⟫ < 0 := by
    refine lt_of_le_of_ne ?_ lx2
    by_contra hcon
    have hcon := not_le.mp hcon
    apply hnH
    refine ⟨2, by simp, 6, by simp, Or.inr ⟨?_, hcon⟩⟩
    rw [inner_sub_left]; linarith [hT.1, hT.2]
  have hA35 : 0 < ⟪x 3 - x 5, x 6 - x 2⟫ := by rw [hz35]; nlinarith
  have l65 : ⟪x 6 - x 5, x 6 - x 2⟫ ≠ 0 := by
    have : x 6 - x 5 = (x 6 - x 0) - (x 5 - x 0) := by abel
    rw [this, inner_sub_left, h5u0, sub_zero]; exact l60
  have l15 : ⟪x 1 - x 5, x 6 - x 2⟫ ≠ 0 := by
    have : x 1 - x 5 = (x 1 - x 0) - (x 5 - x 0) := by abel
    rw [this, inner_sub_left, h5u0, sub_zero]; exact l10
  have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have e35 := b1tx2_ev_pos (B := ⟪x 3 - x 5, x 3 - x 6⟫) hA35
  have eN0 := b1tx2_ev_neg (B := ⟪F.N 0, x 3 - x 6⟫) fN0
  have eN1 := b1tx2_ev_pos (B := ⟪F.N 1, x 3 - x 6⟫) fN1
  have eN2 := b1tx2_ev_neg (B := ⟪F.N 2, x 3 - x 6⟫) fN2
  have eN3 := b1tx2_ev_pos_w (B := ⟪F.N 3, x 3 - x 6⟫) fN3 fN3b
  have eN4 := b1tx2_ev_pos (B := ⟪F.N 4, x 3 - x 6⟫) fN4
  have eN6 := b1tx2_ev_neg (B := ⟪F.N 6, x 3 - x 6⟫) fN6
  have eN8 := b1tx2_ev_pos (B := ⟪F.N 8, x 3 - x 6⟫) fN8
  obtain ⟨_, hfin⟩ := (show ∀ᶠ μ in 𝓝[>] (0 : ℝ), FaceChordView F 7 from by
    filter_upwards [hev, b1tx2_ev_pair x 6 3 l63, b1tx2_ev_pair x 6 0 l60, b1tx2_ev_pair x 1 0 l10,
      b1tx2_ev_pair x 1 3 l13, b1tx2_ev_pair x 1 6 l16, b1tx2_ev_pair x 6 5 l65,
      b1tx2_ev_pair x 1 5 l15, e35, eN0, eN1, eN2, eN3, eN4, eN6, eN8] with μ hμ p63 p60 p10 p13 p16
      p65 p15 p35 q0 q1 q2 q3 q4 q6 q8
    obtain ⟨hμ0, hμ1⟩ := hμ
    set u := b1tx2U x μ with hu
    have iN : ∀ (n : ℝ³), ⟪n, u⟫ = ⟪n, x 6 - x 2⟫ + μ * ⟪n, x 3 - x 6⟫ := fun n => b1tx2_inner x μ n
    have hN0 : ⟪F.N 0, u⟫ < 0 := by rw [iN]; exact q0
    have hN1 : 0 < ⟪F.N 1, u⟫ := by rw [iN]; exact q1
    have hN2 : ⟪F.N 2, u⟫ < 0 := by rw [iN]; exact q2
    have hN3 : 0 < ⟪F.N 3, u⟫ := by rw [iN]; exact q3
    have hN4 : 0 < ⟪F.N 4, u⟫ := by rw [iN]; exact q4
    have hN5 : ⟪F.N 5, u⟫ < 0 := by rw [iN, fN5]; nlinarith
    have hN6 : ⟪F.N 6, u⟫ < 0 := by rw [iN]; exact q6
    have hN7 : ⟪F.N 7, u⟫ = 0 := by rw [iN, fN7, fN7b]; ring
    have hN8 : 0 < ⟪F.N 8, u⟫ := by rw [iN]; exact q8
    -- depths
    have hz50 : ⟪x 0, u⟫ < ⟪x 5, u⟫ := by
      have := b1tx2_z50 hT μ
      rw [inner_sub_left] at this
      nlinarith
    have hz35' : ⟪x 5, u⟫ < ⟪x 3, u⟫ := by
      have e : ⟪x 3, u⟫ - ⟪x 5, u⟫ = ⟪x 3 - x 5, x 6 - x 2⟫ + μ * ⟪x 3 - x 5, x 3 - x 6⟫ := by
        rw [← inner_sub_left, iN]
      linarith
    have d63 : ⟪x 3, u⟫ < ⟪x 6, u⟫ ∨ ⟪x 6, u⟫ < ⟪x 3, u⟫ := by
      rcases lt_or_gt_of_ne l63 with h | h
      · exact Or.inr (p63.1 h)
      · exact Or.inl (p63.2 h)
    have d60 : ⟪x 0, u⟫ < ⟪x 6, u⟫ ∨ ⟪x 6, u⟫ < ⟪x 0, u⟫ := by
      rcases lt_or_gt_of_ne l60 with h | h
      · exact Or.inr (p60.1 h)
      · exact Or.inl (p60.2 h)
    have d65 : ⟪x 5, u⟫ < ⟪x 6, u⟫ ∨ ⟪x 6, u⟫ < ⟪x 5, u⟫ := by
      rcases lt_or_gt_of_ne l65 with h | h
      · exact Or.inr (p65.1 h)
      · exact Or.inl (p65.2 h)
    have d10 : ⟪x 0, u⟫ < ⟪x 1, u⟫ ∨ ⟪x 1, u⟫ < ⟪x 0, u⟫ := by
      rcases lt_or_gt_of_ne l10 with h | h
      · exact Or.inr (p10.1 h)
      · exact Or.inl (p10.2 h)
    have d13 : ⟪x 3, u⟫ < ⟪x 1, u⟫ ∨ ⟪x 1, u⟫ < ⟪x 3, u⟫ := by
      rcases lt_or_gt_of_ne l13 with h | h
      · exact Or.inr (p13.1 h)
      · exact Or.inl (p13.2 h)
    have d16 : ⟪x 6, u⟫ < ⟪x 1, u⟫ ∨ ⟪x 1, u⟫ < ⟪x 6, u⟫ := by
      rcases lt_or_gt_of_ne l16 with h | h
      · exact Or.inr (p16.1 h)
      · exact Or.inl (p16.2 h)
    have d15 : ⟪x 5, u⟫ < ⟪x 1, u⟫ ∨ ⟪x 1, u⟫ < ⟪x 5, u⟫ := by
      rcases lt_or_gt_of_ne l15 with h | h
      · exact Or.inr (p15.1 h)
      · exact Or.inl (p15.2 h)
    have hZ : ⟪x 1, u⟫ < ⟪x 0, u⟫ ∨ ⟪x 1, u⟫ < ⟪x 6, u⟫ ∨ ⟪x 3, u⟫ < ⟪x 6, u⟫ := by
      rcases hZ1 with h | h | h
      · exact Or.inl (p10.1 h)
      · exact Or.inr (Or.inl (p16.1 h))
      · refine Or.inr (Or.inr (p63.2 ?_))
        rw [← neg_sub, inner_neg_left]; linarith
    have r0 : b1tx2Rim 0 = 6 := rfl
    have r1 : b1tx2Rim 1 = 3 := rfl
    have r2 : b1tx2Rim 2 = 5 := rfl
    have r3 : b1tx2Rim 3 = 0 := rfl
    have r4 : b1tx2Rim 4 = 1 := rfl
    have a01 : (0 : ZMod 5) + 1 = 1 := rfl
    have n63 : ⟪x 6, u⟫ ≠ ⟪x 3, u⟫ := d63.elim (fun h => h.ne') (fun h => h.ne)
    have n60 : ⟪x 6, u⟫ ≠ ⟪x 0, u⟫ := d60.elim (fun h => h.ne') (fun h => h.ne)
    have n65 : ⟪x 6, u⟫ ≠ ⟪x 5, u⟫ := d65.elim (fun h => h.ne') (fun h => h.ne)
    have n10 : ⟪x 1, u⟫ ≠ ⟪x 0, u⟫ := d10.elim (fun h => h.ne') (fun h => h.ne)
    have n13 : ⟪x 1, u⟫ ≠ ⟪x 3, u⟫ := d13.elim (fun h => h.ne') (fun h => h.ne)
    have n16 : ⟪x 1, u⟫ ≠ ⟪x 6, u⟫ := d16.elim (fun h => h.ne') (fun h => h.ne)
    have n15 : ⟪x 1, u⟫ ≠ ⟪x 5, u⟫ := d15.elim (fun h => h.ne') (fun h => h.ne)
    have c5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    have hinj : Function.Injective fun i : ZMod 5 => ⟪x (b1tx2Rim i), u⟫ := by
      intro i j hij
      simp only at hij
      rcases c5 i with rfl | rfl | rfl | rfl | rfl <;> rcases c5 j with rfl | rfl | rfl | rfl | rfl
      all_goals simp only [r0, r1, r2, r3, r4] at hij
      all_goals first | rfl | (exfalso; linarith) | exact absurd hij n63 | exact absurd hij.symm n63 |
        exact absurd hij n60 | exact absurd hij.symm n60 | exact absurd hij n65 |
        exact absurd hij.symm n65 | exact absurd hij n10 | exact absurd hij.symm n10 |
        exact absurd hij n13 | exact absurd hij.symm n13 | exact absurd hij n16 |
        exact absurd hij.symm n16 | exact absurd hij n15 | exact absurd hij.symm n15
    have hz : UniOrSep (fun i : ZMod 5 => x (b1tx2Rim i)) u := by
      refine Or.inl (b1tx2_su5w _ ?_ ?_ ?_ ?_ ?_ ?_)
      · exact hz50
      · exact hz35'
      · exact n63
      · exact n16.symm
      · exact n10.symm
      · exact hZ
    have hcr : cross u (x (b1tx2Rim (0 + 1)) - x (b1tx2Rim 0)) ≠ 0 := by
      rw [a01, r0, r1]
      exact cross_ne_zero_of_facet_signs F u 1 3 6 3 (by decide) (by decide) (by decide)
        (by decide) (mul_pos hN1 hN3)
    refine faceChordView_of_rimCert_cr (k := 5) (by norm_num) F 7 u b1tx2Rim 0 b1tx2Tn b1tx2Tp
      b1tx2Sp b1tx2_cert hN7 ?_ hcr ?_ hinj hz ?_
    · intro i hi
      rcases c5 i with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      · exact ⟨hN6, hN3⟩
      · exact ⟨hN2, hN3⟩
      · exact ⟨hN0, hN1⟩
      · exact ⟨hN5, hN1⟩
    · intro q hq hqr
      rw [a01, r0, r1]
      fin_cases q <;> first
        | exact absurd hq (by decide)
        | exact absurd rfl (hqr 0)
        | exact absurd rfl (hqr 1)
        | exact ⟨μ, -1, hμ0, hμ1, by norm_num, b1tx2_mid μ⟩
    · rcases lt_or_gt_of_ne hf01 with hf | hf
      · refine ⟨3, by rw [r3]; decide, fun m hm hmT => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd rfl hm | exact absurd hmT (by decide) | exact hf50 | exact hf
        · rw [a01, r0, r1, r3]
          refine hfoot 0 (by simp) (fun m hm hne => ?_)
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact absurd rfl hne
          · exact hf
          · exact hf50
      · refine ⟨4, by rw [r4]; decide, fun m hm hmT => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd rfl hm | exact absurd hmT (by decide) | exact hf.trans hf50 | exact hf
        · rw [a01, r0, r1, r4]
          refine hfoot 1 (by simp) (fun m hm hne => ?_)
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact hf
          · exact absurd rfl hne
          · exact hf.trans hf50).exists
  exact hfin

/-- **`B1TX2Cut'`**: the letters `B1TX2Let` fail on `B1T` with `X2`. -/
def B1TX2Cut' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ s t : ℝ, x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) → s < 1 → ¬ HlexB1 x → Q45TieLocusB1 x →
    F.f 3 (x 2) ≤ F.f 3 (x 6) → ¬ B1TX2Let' F

/-- **On the hole, `B1TX2Cut'` holds on both sides** (`C1T` is the `sym24` mirror). -/
theorem b1tx2Cut_of_hole' {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F) :
    B1TX2Cut' F ∧ B1TX2Cut' (Sym.sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨fun s t hd hs hnH hT hX hL => hA ⟨7, b1tx2_faceChordView' F hd hs hnH hT hX hL⟩, ?_⟩
  intro s t hd hs hnH hT hX hL
  exact hA ⟨_, faceChordView_sym F (b1tx2_faceChordView' (Sym.sym24 F) hd hs hnH hT hX hL)⟩

end Minimality.T24.OSpec
