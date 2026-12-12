module

public import Minimality.OffBandT2Assemble

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2Free


open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24 Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit Minimality.TailK2Close
  Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.OffBandWlog
  Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner Minimality.Frame Minimality.H21
  Minimality.T24.Stmt Minimality.TailWire Minimality.T24.ChamberAssembly
  Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.TailMirror Minimality.OpenSeven
  Minimality.TailAssembly Minimality.T24.M4 Minimality.TailEVT
  Minimality.OffBandView36 Minimality.OffBandDepths Minimality.OffBandShape Minimality.OffBandTies
  Minimality.OffBandT2Guards Minimality.OffBandT2Rows Minimality.OffBandFreeRows
  Minimality.OffBandT2Wire Minimality.OffBandT2Cert Minimality.TailRowsE Minimality.OffBandT2Assemble

/-! ## Step 1: pure real identities -/

theorem id_Lpos (a b c d e f s t : ℝ) :
    (d + e + f - 1) * (a*(e-1) - b*d) =
      (d + e - 1) * ((e-1)*(a+c-1) - b*(d+f)) +
        (e-1) * (-(c*(d+e-1) - f*(a+b-1) - (d+e+f-1))) := by ring

theorem id_P4ii (a b c d e f s t : ℝ) :
    (s-1) * ((e-1)*(a+c-1) - b*(d+f)) *
        ((s*b+t*e)*d - (1+s*(a-1)+t*(d-1))*(e-1)) =
      (a*(e-1) - b*d) * (t * ((s*c+t*f - 1)*(d+e-1) - f*((1+s*(a-1)+t*(d-1)) + (s*b+t*e)))) -
      ((a*(e-1) - b*d) + (s-1)*((a-1)*(e-1) - b*d)) *
        ((s-1)*((e-1)*(a+c-1) - b*(d+f)) + t*(c*(d+e-1) - f*(a+b-1) - (d+e+f-1))) := by ring

theorem id_P4ii0 (a b c d e f s t : ℝ) :
    (s*b+t*e)*d - (1+s*(a-1)+t*(d-1))*(e-1) =
      t*d + (s+t-1)*(e-1) - s*(a*(e-1) - b*d) := by ring


/-! ## Step 2: guards on the domain -/

set_option hygiene false in
macro "exH" l:Lean.Parser.Tactic.location : tactic => `(tactic| simp only [Matrix.det_fin_three, Matrix.of_apply,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] $l)

theorem t2_core {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s)
    (hσ : sigB Y s t = 0) (hτ : 0 ≤ tauB Y s t) (hA4 : 1 < Y 4 0 + Y 4 2) :
    0 < Y 5 0 + Y 5 1 + Y 5 2 - 1 ∧ 1 < Y 5 1 ∧
    0 ≤ (Y 5 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 5 0 + Y 5 2) := by
  obtain ⟨hX, hYn, he⟩ := xy_T2 H hs1 hσ hτ hA4
  have hY0 := H.hY0; have hY1 := H.hY1; have hY2 := H.hY2; have hY6 := H.hY6
  have a2 := H.a2
  exH at a2
  refine ⟨by nlinarith, he, hX⟩

/-- `L2N` holds on the whole T2 domain (ring identity `e * gm + q (d+e+f-1)`). -/
theorem l2n_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s)
    (hσ : sigB Y s t = 0) (hτ : 0 ≤ tauB Y s t) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hgm : 0 < gmB Y) : L2N Y := by
  obtain ⟨hd, he, -⟩ := t2_core H hs1 hσ hτ hA4
  have hY0 := H.hY0; have hY1 := H.hY1; have hY2 := H.hY2; have hY6 := H.hY6
  have key : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det =
      Y 5 1 * gmB Y + Y 3 1 * (Y 5 0 + Y 5 1 + Y 5 2 - 1) := by
    unfold gmB
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, hY6]
    ring
  unfold L2N
  rw [key]
  have := mul_pos H.p51 hgm
  have := mul_pos H.p31 hd
  linarith

/-- `P4N(ii)`: `q d - p (e-1) > 0`, no hypothesis on `p` versus `a`. -/
theorem p4ii_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s)
    (hσ : sigB Y s t = 0) (hτ : 0 ≤ tauB Y s t) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hgm : 0 < gmB Y) : 0 < Y 3 1 * Y 5 0 - Y 3 0 * (Y 5 1 - 1) := by
  obtain ⟨hd, he, hX⟩ := t2_core H hs1 hσ hτ hA4
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have ht := H.ht
  have hs1p : 0 < s - 1 := sub_pos.2 hs1
  have hσ' := hσ
  unfold sigB at hσ'
  unfold gmB at hgm
  simp only [e30, e31, e32] at hgm ⊢
  have hde : 0 < Y 5 0 + Y 5 1 - 1 := by linarith [H.p50]
  set a := Y 4 0; set b := Y 4 1; set c := Y 4 2; set d := Y 5 0; set e := Y 5 1; set f := Y 5 2
  set X := (e-1)*(a+c-1) - b*(d+f) with hXdef
  set Yy := c*(d+e-1) - f*(a+b-1) - (d+e+f-1) with hYdef
  have hσ2 : (s-1)*X + t*Yy = 0 := by
    have : (s-1)*X + t*Yy = (s-1)*((e-1)*(a+c-1) - b*(d+f)) +
      t*((c-1)*(d+e-1) - f*(a+b)) := by rw [hXdef, hYdef]; ring
    rw [this]; linarith
  have hL := id_Lpos a b c d e f s t
  have hP := id_P4ii a b c d e f s t
  have hP0 := id_P4ii0 a b c d e f s t
  rw [← hXdef, ← hYdef] at hL hP
  rcases hX.lt_or_eq with hXp | hX0
  · have hYneg : Yy < 0 := by
      by_contra hn; push Not at hn
      nlinarith [mul_pos hs1p hXp, mul_nonneg ht.le hn]
    have hLpos : 0 < a*(e-1) - b*d := by
      have h1 : 0 < (d+e+f-1) * (a*(e-1) - b*d) := by
        rw [hL]; nlinarith [mul_pos hde hXp, mul_pos (sub_pos.2 he) (neg_pos.2 hYneg)]
      exact pos_of_mul_pos_right h1 hd.le
    have hgm' : 0 < (s*c+t*f - 1)*(d+e-1) - f*((1+s*(a-1)+t*(d-1)) + (s*b+t*e)) := by
      have : 0 < (s * c + t * f - 1) * (d + e - 1) - f * (1 + s * (a - 1) + t * (d - 1) + (s * b + t * e)) := hgm
      exact this
    have h2 : 0 < (s-1)*X*((s*b+t*e)*d - (1+s*(a-1)+t*(d-1))*(e-1)) := by
      rw [hP, hσ2]
      simp only [mul_zero, sub_zero]
      exact mul_pos hLpos (mul_pos ht hgm')
    exact pos_of_mul_pos_right h2 (mul_pos hs1p hXp).le
  · have hY0' : Yy = 0 := by
      rw [← hX0] at hσ2
      have : t * Yy = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ht.ne'
      · exact h
    have hL0 : a*(e-1) - b*d = 0 := by
      have h1 : (d+e+f-1) * (a*(e-1) - b*d) = 0 := by rw [hL, ← hX0, hY0']; ring
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hd.ne'
      · exact h
    rw [hP0, hL0]
    nlinarith [H.hst, mul_pos ht H.p50, mul_pos H.hst (sub_pos.2 he)]

/-- `P4N(iii)`, no hypothesis on `p` versus `a`. -/
theorem p4iii_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s) :
    0 < -(Matrix.of ![Y 2 - Y 1, Y 5 - Y 1, Y 3 - Y 4]).det := by
  have hY0 := H.hY0; have hY1 := H.hY1; have hY2 := H.hY2; have hY6 := H.hY6
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have f1 := H.f1
  exH at f1
  have key : s * (-(Matrix.of ![Y 2 - Y 1, Y 5 - Y 1, Y 3 - Y 4]).det) =
      (s-1) * (-((Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * (-1)) * (-1)) + (s+t-1) * Y 5 2 := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6, e30, e31, e32]
    ring
  have hs0 : 0 < s := by linarith
  have h1 : 0 < s * (-(Matrix.of ![Y 2 - Y 1, Y 5 - Y 1, Y 3 - Y 4]).det) := by
    rw [key]
    have := mul_pos (sub_pos.2 hs1) H.f1
    have := mul_pos H.hst H.p52
    nlinarith
  exact pos_of_mul_pos_right h1 hs0.le

theorem p4iv_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s) (hpa : Y 3 0 ≤ Y 4 0) :
    0 < -(Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 3 - Y 4]).det := by
  have hY0 := H.hY0; have hY1 := H.hY1; have hY2 := H.hY2; have hY6 := H.hY6
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have key : -(Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 3 - Y 4]).det =
      Y 4 0 * (Y 3 2 - Y 4 2) + Y 4 2 * (Y 4 0 - Y 3 0) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6]
    ring
  rw [key]
  have h1 : 0 < Y 3 2 - Y 4 2 := by
    rw [e32]; nlinarith [mul_pos (sub_pos.2 hs1) H.p42, H.p52, H.ht]
  nlinarith [mul_pos H.p40 h1, mul_nonneg H.p42.le (sub_nonneg.2 hpa)]

theorem p4v_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s) (hpa : Y 3 0 ≤ Y 4 0) :
    0 < -(Matrix.of ![Y 5 - Y 1, Y 6 - Y 1, Y 3 - Y 4]).det := by
  have hY0 := H.hY0; have hY1 := H.hY1; have hY2 := H.hY2; have hY6 := H.hY6
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have key : -(Matrix.of ![Y 5 - Y 1, Y 6 - Y 1, Y 3 - Y 4]).det =
      Y 5 0 * (Y 3 1 - Y 4 1) + Y 5 1 * (Y 4 0 - Y 3 0) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6]
    ring
  rw [key]
  have h1 : 0 < Y 3 1 - Y 4 1 := by
    rw [e31]; nlinarith [mul_pos (sub_pos.2 hs1) H.p41, H.p51, H.ht, mul_pos H.ht H.p51]
  nlinarith [mul_pos H.p50 h1, mul_nonneg H.p51.le (sub_nonneg.2 hpa)]

theorem p4N_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s)
    (hσ : sigB Y s t = 0) (hτ : 0 ≤ tauB Y s t) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hgm : 0 < gmB Y) (hpa : Y 3 0 < Y 4 0) : P4N Y :=
  ⟨hpa, p4ii_of H hs1 hσ hτ hA4 hgm, p4iii_of H hs1, p4iv_of H hs1 hpa.le, p4v_of H hs1 hpa.le⟩


/-! ## Step 3: L8 for `Gamma_46 ≥ 0` via the tilt `(0, M, 1)` -/

theorem exists_M598 {A F b g : ℝ} (hA : 0 < A) (hF : 0 < F) (hb : 0 < b) :
    ∃ M : ℝ, 0 < M * A - b ∧ 0 < M * F + g := by
  refine ⟨(b + |g| + 1) / A + (|g| + 1) / F, ?_, ?_⟩
  · rw [add_mul, div_mul_cancel₀ _ hA.ne']
    nlinarith [abs_nonneg g, mul_pos (div_pos (by linarith [abs_nonneg g] : 0 < |g| + 1) hF) hA]
  · rw [add_mul, div_mul_cancel₀ _ hF.ne']
    nlinarith [abs_nonneg g, neg_abs_le g, mul_pos (div_pos (by linarith [abs_nonneg g] : 0 < b + |g| + 1) hA) hF]

open Minimality.HeadRowsC0234 in
set_option maxHeartbeats 4000000 in
theorem rho4_mem' {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1) (hc : 1 < Y 4 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (h42 : Y 4 2 * dg Y < Y 3 2 * (-dB2 Y))
    (h52 : Y 5 2 * dg Y ≤ Y 3 2 * ((-dB2 Y) - (-dB5 Y))) (M : ℝ)
    (hM1 : 0 < M * (Y 4 0 + Y 4 2 - 1) - Y 4 1)
    (hM2 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, ![0, M, 1]]).det)
    (h41 : 0 < Y 4 2 * dE0 Y + Y 4 1 * (Y 3 2 - Y 4 2)) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) ∧
      (![Y 4 0 + Y 4 2 - 1, Y 4 1, 0] : Fin 3 → ℝ) ∈ closure (cellSet (Finset.univ.image Y) (y0234 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have he0 : 0 < dE0 Y := H.e0
  have hmb2 : 0 < -dB2 Y := neg_pos.mpr H.b2
  have hmb5 : 0 < -dB5 Y := neg_pos.mpr H.b5
  refine mem_closure_cellSet_dir (d := ![0, M, 1]) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · have h0 : (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det = 0 := by chk
    have h : (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, ![0, M, 1]]).det = 1 := by chk
    exact Or.inr ⟨h0, lt_of_lt_of_eq (by exact one_pos) h.symm⟩
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det = Y 3 2 * (-dB2 Y) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p32 hmb2) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 4 - Y 0, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det = Y 4 2 * (-dB2 Y) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p42 hmb2) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det = Y 5 2 * (-dB2 Y) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p52 hmb2) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det = -dB2 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact hmb2) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det = Y 3 2 * (-dB2 Y) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p32 hmb2) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det =
        Y 3 2 * (Y 4 0 + Y 4 2 - 1) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p32 hA4) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det =
        Y 3 2 * (-dB2 Y) - Y 4 2 * dg Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det =
        Y 3 2 * ((-dB2 Y) - (-dB5 Y)) - Y 5 2 * dg Y := by chk
    rcases h52.lt_or_eq with hlt | heq
    · exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)
    · exact Or.inr ⟨h.trans (by linarith), hM2⟩
  · have h : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det =
        (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * Y 3 0 := by chk
    exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det =
        Y 4 2 * dE0 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p42 he0) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det =
        Y 4 2 * dE0 Y + Y 4 1 * (Y 3 2 - Y 4 2) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact h41) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det =
        Y 3 2 * (-dB2 Y) - Y 4 2 * dg Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det =
        (s + t - 1) * Y 4 2 * (-dB5 Y) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos (mul_pos H.hst H.p42) hmb5) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det =
        dE0 Y * (Y 4 2 - 1) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos he0 (sub_pos.mpr hc)) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det =
        Y 4 1 * Y 4 2 := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p41 H.p42) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det =
        Y 4 2 * (-dB2 Y) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p42 hmb2) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det =
        Y 4 2 * dE0 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p42 he0) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det =
        Y 4 2 * (-dB5 Y) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p42 hmb5) h.symm)
  · have h0 : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0]]).det = 0 := by chk
    have h : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, ![0, M, 1]]).det = M * (Y 4 0 + Y 4 2 - 1) - Y 4 1 := by chk
    exact Or.inr ⟨h0, lt_of_lt_of_eq hM1 h.symm⟩


open Minimality.HeadRowsC0234 in
theorem c0234b' {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1) (hc : 1 < Y 4 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (h42 : Y 4 2 * dg Y < Y 3 2 * (-dB2 Y))
    (h52 : Y 5 2 * dg Y ≤ Y 3 2 * ((-dB2 Y) - (-dB5 Y)))
    (h41 : 0 < Y 4 2 * dE0 Y + Y 4 1 * (Y 3 2 - Y 4 2)) (M : ℝ)
    (hM1 : 0 < M * (Y 4 0 + Y 4 2 - 1) - Y 4 1)
    (hM2 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, ![0, M, 1]]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 4)) ⬝ᵥ ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0] := by
  obtain ⟨hq₀, hρ⟩ := rho4_mem' H hA4 hc hAW h42 h52 M hM1 hM2 h41
  have hσ := sigma4_mem H hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0234 Y)
    (y_inj H) (Finset.univ.image Y) y_mem hρ hσ hlt)

open Minimality.HeadRowsC0234 in
/-- **L8 row** on `Gamma_46 ≥ 0`. -/
theorem l8_Y' {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hs1 : 1 < s) (hde : 1 ≤ Y 5 0 + Y 5 1) (hgm : 0 < gmB Y)
    (hdg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hσ : sigB Y s t = 0) (hG : 0 ≤ gam46 Y)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 4)) ⬝ᵥ ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0] := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have hY0 := H.hY0; have hY1 := H.hY1; have hY2 := H.hY2; have hY6 := H.hY6
  have hr : 1 < Y 3 2 := by
    by_contra hn
    push Not at hn
    unfold gmB at hgm
    nlinarith [mul_nonneg (sub_nonneg.2 hn) (show 0 ≤ Y 5 0 + Y 5 1 - 1 by linarith),
      mul_pos H.p52 (add_pos H.p30 H.p31)]
  have hA4' : 0 < Y 4 0 + Y 4 2 - 1 := by linarith
  have hdgY : dg Y < 0 := hdg
  have hdB2 : dB2 Y < 0 := H.b2
  have hdg' := hdg
  have hb2 := H.b2
  have hf1 := H.f1
  have hd4 := H.d4
  have he0 : 0 < dE0 Y := H.e0
  have hσ' := hσ
  have hG' := hG
  have hr' := hr
  unfold sigB at hσ'
  unfold gam46 at hG'
  exF at hdg' hb2 hf1 hd4
  simp only [e30, e31, e32] at hG'
  rw [e32] at hr'
  have hp := H.p30
  rw [e30] at hp
  have hc : 1 < Y 4 2 := by
    refine c_gt_one_of_gam (a := Y 4 0) (b := Y 4 1) (c := Y 4 2) (d := Y 5 0) (e := Y 5 1)
      (f := Y 5 2) (s := s) (t := t) H.p40 H.p52 (by linarith) hp hr' (by linarith)
      (by linarith) (by linarith) hσ' (by linarith)
  have hr0 : 0 < Y 3 2 := H.p32
  have hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) := by
    rw [e30, e31, e32]
    rw [e32] at hr0
    nlinarith [mul_pos hA4' hr0, mul_pos H.p41 hr0]
  have h42 : Y 4 2 * dg Y < Y 3 2 * (-dB2 Y) := by
    have h1 := mul_pos H.p42 (neg_pos.2 hdgY)
    have h2 := mul_pos H.p32 (neg_pos.2 hdB2)
    nlinarith
  have h52 : Y 5 2 * dg Y ≤ Y 3 2 * ((-dB2 Y) - (-dB5 Y)) := by
    unfold dg dB2 dB5
    exG
    linarith
  have h41 : 0 < Y 4 2 * dE0 Y + Y 4 1 * (Y 3 2 - Y 4 2) := by
    have h1 := mul_pos H.p42 he0
    have h2 : Y 3 2 - Y 4 2 = (s - 1) * Y 4 2 + t * Y 5 2 := by rw [e32]; ring
    have h3 := mul_pos H.p41 (show 0 < (s - 1) * Y 4 2 + t * Y 5 2 from
      add_pos (mul_pos (sub_pos.2 hs1) H.p42) (mul_pos H.ht H.p52))
    rw [h2]; linarith
  have hF : 0 < Y 3 2 * Y 5 0 - Y 3 0 * Y 5 2 := by
    have f1 := H.f1
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at f1
    linarith
  obtain ⟨M, hM1, hM2⟩ := exists_M598 (A := Y 4 0 + Y 4 2 - 1) (F := Y 3 2 * Y 5 0 - Y 3 0 * Y 5 2)
    (b := Y 4 1) (g := Y 3 0 * (Y 5 1 - 1) - (Y 3 1 - 1) * Y 5 0) hA4' hF H.p41
  have hdet : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, ![0, M, 1]]).det =
      M * (Y 3 2 * Y 5 0 - Y 3 0 * Y 5 2) + (Y 3 0 * (Y 5 1 - 1) - (Y 3 1 - 1) * Y 5 0) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, hY2]
    simp; ring
  exact c0234b' H hA4' hc hAW h42 h52 h41 M hM1 (by rw [hdet]; exact hM2) E hE hnot


section xlevel
variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- **L8 row** on `T2` with `Gamma_46 ≥ 0`. -/
theorem l8_of_T2' (hdom : CoreRestDomain x F s t) (hT : Tail x) (hg' : gdet (x ∘ pi24) < 0)
    (hσ : sigma542 F = 0) (hG : 0 ≤ gam46 (frameY x 1 0 2 6)) (hR : ¬ IsRupert (univ.image x)) :
    0 ≤ pr (Gm x) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 4)
      ![frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1, frameY x 1 0 2 6 4 1, 0] := by
  have C := tailCtx_of hdom hT
  have hs1 := s_gt_one_T2 hdom hT hg' hσ
  have hde := (Minimality.T24.chamber24_of_hole hdom).noCell.1.1
  exact row_of F hR fun E hE hn =>
    l8_Y' C.facts C.hA4 hs1 hde (gm_of_mirror F C.facts hg') C.hg (sigB_of_sigma F C.facts hσ) hG
      E hE hn


end xlevel

/-! ## Label 7: rim C2536 (vertex 1 hidden for `p > a`) -/

def yS7 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 6, Y 3, Y 5, Y 2]
noncomputable def rayS7 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![-(Y 4 0) + (Y 3 0), -(Y 4 1) + (Y 3 1), -(Y 4 2) + (Y 3 2)]
noncomputable def sigS7 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := Y 2 - Y 5

set_option hygiene false in
macro "chkS7" : tactic => `(tactic| (
  simp only [rayS7, sigS7, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2,
    H.hY6]
  try simp only [e30, e31, e32]
  ring))

/-! ## Label 7: cycle 6352 -/

lemma yS7_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : Function.Injective (yS7 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4S i
  have hj := zc4S j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [yS7] at hij; exact absurd hij (hne _ _ (by decide)))

lemma yS7_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, yS7 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4S i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

set_option maxHeartbeats 4000000 in
theorem rayS7_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hx1 : 0 < s - 1) (hx2 : 0 < -(Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2)) (hx3 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) - (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 0)*s - (Y 4 0) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2) - s - t + 1) (hx4 : 0 < (Y 4 0)*s - (Y 4 0) + (Y 4 1)*s - (Y 4 1) + (Y 4 2)*s - (Y 4 2) + (Y 5 0)*t + (Y 5 1)*t + (Y 5 2)*t - s - t + 1) (hx5 : 0 < (Y 4 0)*s - (Y 4 0) + (Y 5 0)*t - s - t + 1) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yS7 Y)) ∧
      rayS7 Y ∈ closure (cellSet (Finset.univ.image Y) (yS7 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  refine mem_closure_cellSet_dir (d := (![0, -1, 0] + (-1) • (Y 3 - Y 2))) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4S i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 0 - Y 6, rayS7 Y]).det = (t) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by chkS7
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.ht H.a6) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 1 - Y 6, rayS7 Y]).det = ((Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det) := by chkS7
    exact Or.inl (lt_of_lt_of_eq H.e1 h.symm)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6, rayS7 Y]).det = ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by chkS7
    exact Or.inl (lt_of_lt_of_eq H.d4 h.symm)
  · have h0 : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, rayS7 Y]).det = 0 := by chkS7
    have h : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, (![0, -1, 0] + (-1) • (Y 3 - Y 2))]).det = ((Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det) := by chkS7
    exact Or.inr ⟨h0, lt_of_lt_of_eq H.e1 h.symm⟩
  · have h : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, rayS7 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) * ((s + t - 1)) := by chkS7
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a6 H.hst) h.symm)
  · have h0 : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, rayS7 Y]).det = 0 := by chkS7
    have h : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, (![0, -1, 0] + (-1) • (Y 3 - Y 2))]).det = (s) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) := by chkS7
    exact Or.inr ⟨h0, lt_of_lt_of_eq (mul_pos H.hs H.a1) h.symm⟩
  · have h : (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, rayS7 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) * ((s + t - 1)) := by chkS7
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a1 H.hst) h.symm)
  · have h : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, rayS7 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s + t - 1)) := by chkS7
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a2 H.hst) h.symm)
  · have h0 : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, rayS7 Y]).det = 0 := by chkS7
    have h : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, (![0, -1, 0] + (-1) • (Y 3 - Y 2))]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) * ((s + t - 1)) := by chkS7
    exact Or.inr ⟨h0, lt_of_lt_of_eq (mul_pos H.a1 H.hst) h.symm⟩
  · have h : (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, rayS7 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) * ((s + t - 1)) := by chkS7
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a6 H.hst) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 0 - Y 5, rayS7 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s - 1)) := by chkS7
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a2 hx1) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, rayS7 Y]).det = ((-(Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2))) := by chkS7
    exact Or.inl (lt_of_lt_of_eq hx2 h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 3 - Y 5, rayS7 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s + t - 1)) := by chkS7
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a2 H.hst) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, rayS7 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s + t - 1)) := by chkS7
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a2 H.hst) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, rayS7 Y]).det = ((-(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) - (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 0)*s - (Y 4 0) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2) - s - t + 1)) := by chkS7
    exact Or.inl (lt_of_lt_of_eq hx3 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, rayS7 Y]).det = (((Y 4 0)*s - (Y 4 0) + (Y 4 1)*s - (Y 4 1) + (Y 4 2)*s - (Y 4 2) + (Y 5 0)*t + (Y 5 1)*t + (Y 5 2)*t - s - t + 1)) := by chkS7
    exact Or.inl (lt_of_lt_of_eq hx4 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, rayS7 Y]).det = (((Y 4 0)*s - (Y 4 0) + (Y 5 0)*t - s - t + 1)) := by chkS7
    exact Or.inl (lt_of_lt_of_eq hx5 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, rayS7 Y]).det = ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by chkS7
    exact Or.inl (lt_of_lt_of_eq H.d4 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, rayS7 Y]).det = ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by chkS7
    exact Or.inl (lt_of_lt_of_eq H.d4 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, rayS7 Y]).det = ((-(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) - (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 0)*s - (Y 4 0) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2) - s - t + 1)) := by chkS7
    exact Or.inl (lt_of_lt_of_eq hx3 h.symm)

set_option maxHeartbeats 4000000 in
theorem sigS7_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) 
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yS7 Y)) :
    sigS7 Y ∈ closure (convSet (yS7 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (yS7_inj H) yS7_mem hq₀) fun i => ?_
  have hi := zc4S i
  rcases hi with rfl | rfl | rfl | rfl
  · dsimp [omega]
    have h : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, sigS7 Y]).det = ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det) := by chkS7
    exact le_of_le_of_eq (H.d5).le h.symm
  · dsimp [omega]
    have h : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, sigS7 Y]).det = 0 := by chkS7
    exact h.ge
  · dsimp [omega]
    have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, sigS7 Y]).det = 0 := by chkS7
    exact h.ge
  · dsimp [omega]
    have h : (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, sigS7 Y]).det = ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det) := by chkS7
    exact le_of_le_of_eq (H.d5).le h.symm

/-- Row (label 7): conv-pair on the cycle 6352 with ray `rayS7` and cone vector `sigS7`. -/
theorem label7_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hx1 : 0 < s - 1) (hx2 : 0 < -(Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2)) (hx3 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) - (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 0)*s - (Y 4 0) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2) - s - t + 1) (hx4 : 0 < (Y 4 0)*s - (Y 4 0) + (Y 4 1)*s - (Y 4 1) + (Y 4 2)*s - (Y 4 2) + (Y 5 0)*t + (Y 5 1)*t + (Y 5 2)*t - s - t + 1) (hx5 : 0 < (Y 4 0)*s - (Y 4 0) + (Y 5 0)*t - s - t + 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS7 Y) ⬝ᵥ rayS7 Y := by
  obtain ⟨hq₀, hρ⟩ := rayS7_mem H hx1 hx2 hx3 hx4 hx5
  have hσ := sigS7_mem H  hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (yS7 Y)
    (yS7_inj H) (Finset.univ.image Y) yS7_mem hρ hσ hlt)



theorem p4_pgt_Y {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s)
    (hσ : sigB Y s t = 0) (hτ : 0 ≤ tauB Y s t) (hA4 : 1 < Y 4 0 + Y 4 2) (hpa : Y 4 0 < Y 3 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS6 Y) ⬝ᵥ rayS6 Y := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have hY0 := H.hY0; have hY1 := H.hY1; have hY2 := H.hY2; have hY6 := H.hY6
  obtain ⟨hdef, he, hX⟩ := t2_core H hs1 hσ hτ hA4
  obtain ⟨hX', hYn, -⟩ := xy_T2 H hs1 hσ hτ hA4
  have g2 := p4iii_of H hs1
  have d5 := H.d5
  have hpa' := hpa
  rw [e30] at hpa'
  exF at d5 g2
  have hx4 : 0 < (Y 4 0)*s - (Y 4 0) + (Y 4 1)*s - (Y 4 1) + (Y 4 2)*s - (Y 4 2) + (Y 5 0)*t + (Y 5 1)*t + (Y 5 2)*t - s - t + 1 := by
    nlinarith [mul_pos (sub_pos.2 hs1) (show 0 < Y 4 0 + Y 4 1 + Y 4 2 - 1 by linarith [H.p41]), mul_pos H.ht hdef]
  exact label7_of_not_rupert H (sub_pos.2 hs1) (by linarith) (by linarith [hX', hYn, d5]) hx4
    (by linarith) E hE hnot


/-- The one remaining gap of the P4 row: the boundary `p = a` (`x3` and `x4` have equal first
frame coordinate).  For `p < a` the row is `p4_Y`, for `p > a` it is `p4_pgt_Y`. -/
def P4AtPa : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → Tail x →
    gdet (x ∘ pi24) < 0 → sigma542 F ≤ tau542 F → sigma542 F = 0 → ¬ IsRupert (univ.image x) →
    frameY x 1 0 2 6 3 0 = frameY x 1 0 2 6 4 0 →
    0 ≤ pr (Gm x) (sigS6 (frameY x 1 0 2 6)) (rayS6 (frameY x 1 0 2 6))

/-! ## Steps 4-5: rows without guards -/

section xlevel2
variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- L5 row on `Gamma_46 ≤ 0`: for `Gamma_46 = 0` from the L8 row (`f1 * R8 = (a+c-1) * R5`). -/
theorem l5_of_T2_le (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x)
    (hg' : gdet (x ∘ pi24) < 0) (hσ : sigma542 F = 0) (hG : gam46 (frameY x 1 0 2 6) ≤ 0)
    (hR : ¬ IsRupert (univ.image x)) :
    0 ≤ pr (Gm x) (sigS5 (frameY x 1 0 2 6)) (rayS5 (frameY x 1 0 2 6)) := by
  rcases hG.lt_or_eq with h | h
  · exact l5_of_T2 hdom hT hL hσ h hR
  have h8 := l8_of_T2' hdom hT hg' hσ h.ge hR
  have C := tailCtx_of hdom hT
  have H := C.facts
  set Y := frameY x 1 0 2 6 with hYd
  have hA4' : 0 < Y 4 0 + Y 4 2 - 1 := by linarith [C.hA4]
  have hF : 0 < Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0 := by
    have f1 := H.f1
    have hY0 := H.hY0; have hY1 := H.hY1; have hY2 := H.hY2; have hY6 := H.hY6
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at f1
    linarith
  have hvec : (Y 4 0 + Y 4 2 - 1) • rayS5 Y = (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0) •
      ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0] := by
    unfold gam46 at h
    funext k; fin_cases k <;> simp [rayS5] <;> nlinarith [h]
  have hpr : (Y 4 0 + Y 4 2 - 1) * pr (Gm x) (sigS5 Y) (rayS5 Y) =
      (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0) * pr (Gm x) (Y 3 - Y 4) ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0] := by
    unfold pr
    rw [← smul_eq_mul, ← dotProduct_smul, hvec, dotProduct_smul, smul_eq_mul]
    rfl
  by_contra hn
  push Not at hn
  have := mul_neg_of_pos_of_neg hA4' hn
  have := mul_nonneg hF.le h8
  linarith

theorem p4_T2_free (hdom : CoreRestDomain x F s t) (hT : Tail x) (hg' : gdet (x ∘ pi24) < 0)
    (hst : sigma542 F ≤ tau542 F) (hσ : sigma542 F = 0) (hR : ¬ IsRupert (univ.image x))
    (hEq : P4AtPa) :
    0 ≤ pr (Gm x) (sigS6 (frameY x 1 0 2 6)) (rayS6 (frameY x 1 0 2 6)) := by
  have C := tailCtx_of hdom hT
  have hs1 := s_gt_one_T2 hdom hT hg' hσ
  have hgm := gm_of_mirror F C.facts hg'
  have hσB := sigB_of_sigma F C.facts hσ
  have hτ := tau_of_T2 hdom hst hσ
  rcases lt_trichotomy (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 4 0) with h | h | h
  · exact row_of F hR fun E hE hn =>
      p4_Y C.facts hs1 hσB hτ C.hA4 (p4N_of C.facts hs1 hσB hτ C.hA4 hgm h) E hE hn
  · exact hEq x F s t hdom hT hg' hst hσ hR h
  · exact row_of F hR fun E hE hn =>
      p4_pgt_Y C.facts hs1 hσB hτ C.hA4 h E hE hn

theorem t2_all_rows' (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x)
    (hLD : 0 ≤ LamD (Yf x)) (hg' : gdet (x ∘ pi24) < 0) (hst : sigma542 F ≤ tau542 F)
    (hσ : sigma542 F = 0) (hEq : P4AtPa) :
    IsRupert (univ.image x) ∨
      (RowsAD x ∧
        0 ≤ pr (Gm x) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 5)
          ![frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 1 - 1, 0, frameY x 1 0 2 6 5 2] ∧
        (gam46 (frameY x 1 0 2 6) ≤ 0 →
            0 ≤ pr (Gm x) (sigS5 (frameY x 1 0 2 6)) (rayS5 (frameY x 1 0 2 6))) ∧
        (0 < gam46 (frameY x 1 0 2 6) →
            0 ≤ pr (Gm x) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 4)
              ![frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1, frameY x 1 0 2 6 4 1, 0]) ∧
        0 ≤ pr (Gm x) (sigS6 (frameY x 1 0 2 6)) (rayS6 (frameY x 1 0 2 6))) := by
  by_cases hR : IsRupert (univ.image x)
  · exact Or.inl hR
  right
  rcases t2_rows hdom hT hL hLD hg' with h | h
  · exact absurd h hR
  have C := tailCtx_of hdom hT
  have hs1 := s_gt_one_T2 hdom hT hg' hσ
  have hgm := gm_of_mirror F C.facts hg'
  have hσB := sigB_of_sigma F C.facts hσ
  have hτ := tau_of_T2 hdom hst hσ
  exact ⟨h, l2_of_T2 hdom hT hg' hst hσ (l2n_of C.facts hs1 hσB hτ C.hA4 hgm) hR,
    fun hle => l5_of_T2_le hdom hT hL hg' hσ hle hR,
    fun hgt => l8_of_T2' hdom hT hg' hσ hgt.le hR,
    p4_T2_free hdom hT hg' hst hσ hR hEq⟩

end xlevel2


def OffBandT2Residual2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F = 0 → F.f 4 (x 5) ≤ F.f 4 (x 2) →
      ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫)) →
      (CellA5 (shY (frameY x 1 0 2 6)) ∨ CellA8 (shY (frameY x 1 0 2 6)) ∨
          ∃ lam, CertOK (shY (frameY x 1 0 2 6)) lam)


theorem offBandETieLow_of_residual2 (hEq : P4AtPa) (h : OffBandT2Residual2) : OffBandTies.OffBandETieLow := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
  have hcell := h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
  rcases t2_all_rows' hdom hT hL hLD hg' hst hσ hEq with hR | ⟨hAD, hL2, hL5, hL8, hP4⟩
  · exact hR
  exfalso
  set Y := frameY x 1 0 2 6 with hYdef
  have C := tailCtx_of hdom hT
  have H := C.facts
  have hs1 := s_gt_one_T2 hdom hT hg' hσ
  have hx := t2f_of_facts H hs1 C.hq1 C.hA4 C.hg
  have hE := frameE_det_ne_of_fac F
  obtain ⟨⟨hD1, -, -, hD4⟩, ⟨hA, -, hM4⟩, -⟩ := hAD
  have hsym : ∀ i j, Gm x i j = Gm x j i := fun i j => by
    have := congrFun (congrFun (Gm_symm x) i) j
    simpa using this.symm
  have hoff : ∀ i j : Fin 3, i ≠ j → Gm x i j ≤ 0 := fun i j hij => by
    simpa [Gm] using C.hGo i j hij
  have hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr (Gm x) w w := fun w hw => Gm_pd hE w hw
  have e6 : rayS6 Y = Y 3 - Y 4 := by
    funext k; fin_cases k <;> simp [rayS6] <;> ring
  rw [e6] at hP4
  have hY3 : Y 3 = ![Y 3 0, Y 3 1, Y 3 2] := by funext k; fin_cases k <;> rfl
  have hY4 : Y 4 = ![Y 4 0, Y 4 1, Y 4 2] := by funext k; fin_cases k <;> rfl
  have hY5 : Y 5 = ![Y 5 0, Y 5 1, Y 5 2] := by funext k; fin_cases k <;> rfl
  refine t2_certificate_Y (Y := Y) H.hY0 H.hY2 H.hY6 hY3 hY4 hY5 hx hsym
    (hoff 0 1 (by decide)) (hoff 0 2 (by decide)) (hoff 1 2 (by decide)) hpd hA hD1 hD4 hM4 hL2
    (fun hle => ?_) (fun hgt => ?_) hP4 hcell
  · have hle' : gam46 Y ≤ 0 := by rw [← gam_eq Y]; exact hle
    exact hL5 hle'
  · have hgt' : 0 < gam46 Y := by rw [← gam_eq Y]; exact hgt
    exact hL8 hgt'


end Minimality.OffBandT2Free
