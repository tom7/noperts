module
public import Minimality.OffBandT2Pa
public import Minimality.OffBandT2Res3


@[expose] public section

/-!
# s615: the ninth T2 row N5 and the 9-row certificate

`N5 := 0 ≤ <x0 - x4, x5 - x2>_G`, a conv-pair row on the rim `y0234 = [x0, x2, x3, x4]` at the closure ray
`rho5 = x5 - x2` (on the tie `sigma542 = 0`, a vertex ray of the c0234 cell: planes (0,2,5), (2,3,5) and the tie).
The two shape facts `F1 = c(e-1) - b f > 0`, `F2 = det(x4-x3, x1-x3, x5-x2) > 0` are proved here (s616 identities
`(a+b+c-1) F1 = b a2 + c X`, `(a+b+c-1) F2 = a2 (a t + b (s+t-1)) + c sigma`).  The perturbation direction for the
closure is `x5 - x4` (positive on all six rows that can vanish at `rho5`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.OffBandT2Res4

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE

/-! ## (1) The shape facts F1, F2 (s616) -/

theorem f1_pos_T2 {a b c d e f : ℝ} (hb : 0 < b) (hc : 0 < c) (hac : 1 ≤ a + c)
    (ha2 : 0 < c*(d+e-1) - f*(a+b-1)) (hX : 0 ≤ (e-1)*(a+c-1) - b*(d+f)) :
    0 < c*(e-1) - b*f := by
  have hk : (a+b+c-1) * (c*(e-1) - b*f) =
      b*(c*(d+e-1) - f*(a+b-1)) + c*((e-1)*(a+c-1) - b*(d+f)) := by ring
  have hp : 0 < a+b+c-1 := by linarith
  have h : 0 < (a+b+c-1) * (c*(e-1) - b*f) := by
    rw [hk]; nlinarith [mul_pos hb ha2, mul_nonneg hc.le hX]
  exact pos_of_mul_pos_right h hp.le

theorem f2_pos_T2 {a b c d e f s t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hst : 0 < s + t - 1) (hac : 1 ≤ a + c) (ha2 : 0 < c*(d+e-1) - f*(a+b-1))
    (hσ : (s-1)*((e-1)*(a+c-1) - b*(d+f)) + t*(c*(d+e-1) - f*(a+b-1) - (d+e+f-1)) = 0) :
    0 < t*((c*(d+e-1) - f*(a+b-1)) - f) + (s-1)*(c*(e-1) - b*f) := by
  have hk : (a+b+c-1) * (t*((c*(d+e-1) - f*(a+b-1)) - f) + (s-1)*(c*(e-1) - b*f)) =
      (c*(d+e-1) - f*(a+b-1))*(a*t + b*(s+t-1)) +
        c*((s-1)*((e-1)*(a+c-1) - b*(d+f)) + t*(c*(d+e-1) - f*(a+b-1) - (d+e+f-1))) := by ring
  rw [hσ, mul_zero, add_zero] at hk
  have hp : 0 < a+b+c-1 := by linarith
  have h : 0 < (a+b+c-1) * (t*((c*(d+e-1) - f*(a+b-1)) - f) + (s-1)*(c*(e-1) - b*f)) := by
    rw [hk]; exact mul_pos ha2 (by nlinarith [mul_pos ha ht, mul_pos hb hst])
  exact pos_of_mul_pos_right h hp.le

set_option hygiene false in
macro "chk5" : tactic => `(tactic| (
  simp only [Minimality.OffBandT2Wire.sigB, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]
  try simp only [e30, e31, e32]
  ring))

/-- `F1`, `F2` and `X` on T2, in frame coordinates. -/
theorem f12_Y {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s)
    (hσ : OffBandT2Wire.sigB Y s t = 0) (hτ : 0 ≤ OffBandT2Wire.tauB Y s t)
    (hA4 : 1 < Y 4 0 + Y 4 2) :
    0 ≤ (Y 5 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 5 0 + Y 5 2) ∧
    0 < Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2 ∧
    0 < t * ((Y 4 2 * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 4 0 + Y 4 1 - 1)) - Y 5 2) +
      (s - 1) * (Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2) := by
  obtain ⟨hX, -, -⟩ := OffBandT2Wire.xy_T2 H hs1 hσ hτ hA4
  have ea2 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det =
      Y 4 2 * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 4 0 + Y 4 1 - 1) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2]
    simp; ring
  have ha2 := H.a2
  rw [ea2] at ha2
  have hσ' := hσ
  unfold OffBandT2Wire.sigB at hσ'
  refine ⟨hX, ?_, ?_⟩
  · exact f1_pos_T2 (a := Y 4 0) (b := Y 4 1) (c := Y 4 2) (d := Y 5 0) (e := Y 5 1) (f := Y 5 2)
      H.p41 H.p42 hA4.le (by linarith [ha2]) (by linarith [hX])
  · exact f2_pos_T2 (a := Y 4 0) (b := Y 4 1) (c := Y 4 2) (d := Y 5 0) (e := Y 5 1) (f := Y 5 2)
      (s := s) (t := t) H.p40 H.p41 H.ht H.hst hA4.le (by linarith [ha2]) (by linarith [hσ'])

/-! ## (2) rho5 = x5 - x2 in the closed c0234 cell, sigma = x0 - x4 in the closed cone -/

open Minimality.HeadRowsC0234 in
set_option maxHeartbeats 8000000 in
theorem n5Ray_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hσ : OffBandT2Wire.sigB Y s t = 0)
    (hX : 0 ≤ (Y 5 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 5 0 + Y 5 2))
    (hF1 : 0 < Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2)
    (hF2 : 0 < t * ((Y 4 2 * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 4 0 + Y 4 1 - 1)) - Y 5 2) +
      (s - 1) * (Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2)) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) ∧
      (Y 5 - Y 2) ∈ closure (cellSet (Finset.univ.image Y) (y0234 Y)) := by
  obtain ⟨e30, e31, e32⟩ := OffBandT2Rows.x3coordsS H
  have A2 := H.a2
  refine mem_closure_cellSet_dir (d := Y 5 - Y 4) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := Minimality.TailRowsE.zc4 i
  have hw := Minimality.TailRowsE.fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  -- edge 0 -> 2
  · have h : (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, Y 5 - Y 2]).det = Y 5 2 := by chk5
    exact Or.inl (lt_of_lt_of_eq H.p52 h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 5 - Y 2]).det =
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by chk5
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.hs A2) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 4 - Y 0, Y 5 - Y 2]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by chk5
    exact Or.inl (lt_of_lt_of_eq A2 h.symm)
  · have h0 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 5 - Y 2]).det = 0 := by chk5
    have h : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 5 - Y 4]).det =
        -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 4 - Y 0]).det := by chk5
    exact Or.inr ⟨h0, lt_of_lt_of_eq (neg_pos.mpr H.c4) h.symm⟩
  · have h : (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, Y 5 - Y 2]).det =
        -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by chk5
    exact Or.inl (lt_of_lt_of_eq (neg_pos.mpr H.c6) h.symm)
  -- edge 2 -> 3
  · have h : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, Y 5 - Y 2]).det =
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by chk5
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.hs A2) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, Y 5 - Y 2]).det =
        (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * (-1) := by chk5
    exact Or.inl (lt_of_lt_of_eq H.f1 h.symm)
  · have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 5 - Y 2]).det =
        (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 2]).det * (-1) := by chk5
    exact Or.inl (lt_of_lt_of_eq H.f4 h.symm)
  · have h0 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 5 - Y 2]).det = 0 := by chk5
    have h : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 5 - Y 4]).det =
        (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 2]).det * (-1) := by chk5
    exact Or.inr ⟨h0, lt_of_lt_of_eq H.f4 h.symm⟩
  · have h : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := rfl
    exact Or.inl (lt_of_lt_of_eq H.d5 h.symm)
  -- edge 3 -> 4
  · have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 5 - Y 2]).det =
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by chk5
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.ht A2) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det =
        t * ((Y 4 2 * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 4 0 + Y 4 1 - 1)) - Y 5 2) +
          (s - 1) * (Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2) := by chk5
    exact Or.inl (lt_of_lt_of_eq hF2 h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, Y 5 - Y 2]).det =
        (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by chk5
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.hst A2) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, Y 5 - Y 2]).det =
        (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by chk5
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.hst A2) h.symm)
  · have h0 : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 5 - Y 2]).det = OffBandT2Wire.sigB Y s t := by
      chk5
    have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 5 - Y 4]).det =
        (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det := by chk5
    exact Or.inr ⟨h0.trans hσ, lt_of_lt_of_eq H.e5 h.symm⟩
  -- edge 4 -> 0
  · have h : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 5 - Y 2]).det =
        Y 4 2 * (Y 5 1 - 1) - Y 4 1 * Y 5 2 := by chk5
    exact Or.inl (lt_of_lt_of_eq hF1 h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 5 - Y 2]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by chk5
    exact Or.inl (lt_of_lt_of_eq A2 h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, Y 5 - Y 2]).det =
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by chk5
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.ht A2) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, Y 5 - Y 2]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by chk5
    exact Or.inl (lt_of_lt_of_eq A2 h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, Y 5 - Y 2]).det =
        (Y 5 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 5 0 + Y 5 2) := by chk5
    rcases hX.lt_or_eq with hx | hx
    · exact Or.inl (lt_of_lt_of_eq hx h.symm)
    · have hd : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, Y 5 - Y 4]).det =
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by chk5
      exact Or.inr ⟨h.trans hx.symm, lt_of_lt_of_eq H.a6 hd.symm⟩

open Minimality.HeadRowsC0234 in
theorem sig04_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) :
    (Y 0 - Y 4) ∈ closure (convSet (y0234 Y)) := by
  obtain ⟨e30, e31, e32⟩ := OffBandT2Rows.x3coordsS H
  have A2 := H.a2
  refine sigma_helper H hq₀ _ ?_ ?_ ?_ ?_
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 0 - Y 4]).det =
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by chk5
    rw [h]; exact (mul_pos H.ht A2).le
  · have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 0 - Y 4]).det =
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by chk5
    rw [h]; exact (mul_pos H.ht A2).le
  · have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 0 - Y 4]).det = 0 := by chk5
    exact h.ge
  · have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 0 - Y 4]).det = 0 := by chk5
    exact h.ge

open Minimality.HeadRowsC0234 in
/-- **Row N5** on T2: `<x0 - x4, x5 - x2>_G ≥ 0` unless Rupert (conv pair on rim 0234 at `rho5`). -/
theorem n5_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s)
    (hσ : OffBandT2Wire.sigB Y s t = 0) (hτ : 0 ≤ OffBandT2Wire.tauB Y s t)
    (hA4 : 1 < Y 4 0 + Y 4 2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 4)) ⬝ᵥ (Y 5 - Y 2) := by
  obtain ⟨hX, hF1, hF2⟩ := f12_Y H hs1 hσ hτ hA4
  obtain ⟨hq₀, hρ⟩ := n5Ray_mem H hσ hX hF1 hF2
  have hσ5 := sig04_mem H hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0234 Y)
    (y_inj H) (Finset.univ.image Y) y_mem hρ hσ5 hlt)

/-! ## (3) The 9-row certificate -/

open Minimality.OffBandDepths Minimality.OffBandT2Cert

variable {G : Matrix (Fin 3) (Fin 3) ℝ}

/-- Left vectors of `A, D1, D4, M4, L2, L5, L8, P4, N5`. -/
def t2S9 (x : Sh) : Fin 9 → Fin 3 → ℝ :=
  ![![1, -1, 0], ![1 - x.a, -x.b, -x.c], ![1 - x.d, -x.e, -x.f], ![1 - x.a, -x.b, -x.c],
    ![x.p - x.d, x.q - x.e, x.r - x.f], ![x.p - x.a, x.q - x.b, x.r - x.c],
    ![x.p - x.a, x.q - x.b, x.r - x.c], ![-x.d, 1 - x.e, -x.f], ![1 - x.a, -x.b, -x.c]]

/-- Right vectors of `A, D1, D4, M4, L2, L5, L8, P4, N5`. -/
def t2R9 (x : Sh) : Fin 9 → Fin 3 → ℝ :=
  ![![x.p, x.q + x.r - 1, 0], ![-x.p, -x.q, 1 - x.r], ![-x.p, 1 - x.q, -x.r],
    ![x.p, x.q + x.r - 1, 0], ![x.d + x.e - 1, 0, x.f],
    ![x.d * x.r - x.f * x.p, x.e * x.r - x.f * x.q + x.f - x.r, 0],
    ![x.a + x.c - 1, x.b, 0], ![x.p - x.a, x.q - x.b, x.r - x.c], ![x.d, x.e - 1, x.f]]

/-- A 9-row certificate combination: nonnegative, only the valid label, ObDualOK. -/
def CertOK9 (x : Sh) (lam : Fin 9 → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ (gam x ≤ 0 → lam 6 = 0) ∧ (0 < gam x → lam 5 = 0) ∧
    ObDualOK (mOf (t2S9 x) (t2R9 x) lam)

theorem t2_close9 (x : Sh) (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0) (h02 : G 0 2 ≤ 0)
    (h12 : G 1 2 ≤ 0) (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (hrow : ∀ i, i ≠ 5 → i ≠ 6 → 0 ≤ pr G (t2S9 x i) (t2R9 x i))
    (hL5 : gam x ≤ 0 → 0 ≤ pr G (t2S9 x 5) (t2R9 x 5))
    (hL8 : 0 < gam x → 0 ≤ pr G (t2S9 x 6) (t2R9 x 6))
    (lam : Fin 9 → ℝ) (hc : CertOK9 x lam) : False := by
  obtain ⟨hl, h6, h5, hm⟩ := hc
  refine close_of_dualOK hs h01 h02 h12 hpd (t2S9 x) (t2R9 x) lam (fun i => ?_) hm
  by_cases i5 : i = 5
  · subst i5
    by_cases hg : gam x ≤ 0
    · exact mul_nonneg (hl 5) (hL5 hg)
    · rw [h5 (by linarith)]; simp
  by_cases i6 : i = 6
  · subst i6
    by_cases hg : gam x ≤ 0
    · rw [h6 hg]; simp
    · exact mul_nonneg (hl 6) (hL8 (by linarith))
  exact mul_nonneg (hl i) (hrow i i5 i6)

/-- **The 9-row T2 certificate**: `CellA5 ∨ CellA8 ∨ ∃ lam, CertOK9`. -/
theorem t2_certificate9 (x : Sh) (hx : T2F x) (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0)
    (h02 : G 0 2 ≤ 0) (h12 : G 1 2 ≤ 0) (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (hrow : ∀ i, i ≠ 5 → i ≠ 6 → 0 ≤ pr G (t2S9 x i) (t2R9 x i))
    (hL5 : gam x ≤ 0 → 0 ≤ pr G (t2S9 x 5) (t2R9 x 5))
    (hL8 : 0 < gam x → 0 ≤ pr G (t2S9 x 6) (t2R9 x 6))
    (hcell : CellA5 x ∨ CellA8 x ∨ ∃ lam, CertOK9 x lam) : False := by
  have hA : 0 ≤ pr G (t2S x 0) (t2R x 0) := hrow 0 (by decide) (by decide)
  rcases hcell with h | h | ⟨lam, h⟩
  · exact cellA5_false x hx hs h01 h02 h12 hpd hA (hL5 h.1) h
  · exact cellA8_false x hx hs h01 h02 h12 hpd hA (hL8 h.1) h
  · exact t2_close9 x hs h01 h02 h12 hpd hrow hL5 hL8 lam h

/-- **Y-frame form** of `t2_certificate9` (rows of `t2_certificate_Y` plus `N5`). -/
theorem t2_certificate9_Y {Y : Fin 7 → Fin 3 → ℝ} {p q r a b c d e f : ℝ}
    (hY0 : Y 0 = ![1, 0, 0]) (hY2 : Y 2 = ![0, 1, 0]) (hY6 : Y 6 = ![0, 0, 1])
    (hY3 : Y 3 = ![p, q, r]) (hY4 : Y 4 = ![a, b, c]) (hY5 : Y 5 = ![d, e, f])
    (hx : T2F ⟨p, q, r, a, b, c, d, e, f⟩)
    (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0) (h02 : G 0 2 ≤ 0) (h12 : G 1 2 ≤ 0)
    (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (hA : 0 ≤ pr G (Y 0 - Y 2) (rA Y)) (hD1 : 0 ≤ pr G (Y 0 - Y 4) (Y 6 - Y 3))
    (hD4 : 0 ≤ pr G (Y 0 - Y 5) (Y 2 - Y 3)) (hM4 : 0 ≤ pr G (Y 0 - Y 4) (rA Y))
    (hL2 : 0 ≤ pr G (Y 3 - Y 5) ![d + e - 1, 0, f])
    (hL5 : gam ⟨p, q, r, a, b, c, d, e, f⟩ ≤ 0 →
      0 ≤ pr G (Y 3 - Y 4) ![d * r - f * p, e * r - f * q + f - r, 0])
    (hL8 : 0 < gam ⟨p, q, r, a, b, c, d, e, f⟩ → 0 ≤ pr G (Y 3 - Y 4) ![a + c - 1, b, 0])
    (hP4 : 0 ≤ pr G (Y 2 - Y 5) (Y 3 - Y 4))
    (hN5 : 0 ≤ pr G (Y 0 - Y 4) (Y 5 - Y 2))
    (hcell : CellA5 ⟨p, q, r, a, b, c, d, e, f⟩ ∨ CellA8 ⟨p, q, r, a, b, c, d, e, f⟩ ∨
      ∃ lam, CertOK9 ⟨p, q, r, a, b, c, d, e, f⟩ lam) : False := by
  have e02 : Y 0 - Y 2 = ![1, -1, 0] := by rw [hY0, hY2]; funext k; fin_cases k <;> simp
  have e04 : Y 0 - Y 4 = ![1 - a, -b, -c] := by rw [hY0, hY4]; funext k; fin_cases k <;> simp
  have e05 : Y 0 - Y 5 = ![1 - d, -e, -f] := by rw [hY0, hY5]; funext k; fin_cases k <;> simp
  have e63 : Y 6 - Y 3 = ![-p, -q, 1 - r] := by rw [hY6, hY3]; funext k; fin_cases k <;> simp
  have e23 : Y 2 - Y 3 = ![-p, 1 - q, -r] := by rw [hY2, hY3]; funext k; fin_cases k <;> simp
  have e35 : Y 3 - Y 5 = ![p - d, q - e, r - f] := by rw [hY3, hY5]; funext k; fin_cases k <;> simp
  have e34 : Y 3 - Y 4 = ![p - a, q - b, r - c] := by rw [hY3, hY4]; funext k; fin_cases k <;> simp
  have e25 : Y 2 - Y 5 = ![-d, 1 - e, -f] := by rw [hY2, hY5]; funext k; fin_cases k <;> simp
  have e52 : Y 5 - Y 2 = ![d, e - 1, f] := by rw [hY2, hY5]; funext k; fin_cases k <;> simp
  have eA : rA Y = ![p, q + r - 1, 0] := by
    funext k; fin_cases k <;> simp [rA, hY3]
  rw [e02, eA] at hA
  rw [e04, e63] at hD1
  rw [e05, e23] at hD4
  rw [e04, eA] at hM4
  rw [e35] at hL2
  rw [e34] at hL5 hL8
  rw [e25, e34] at hP4
  rw [e04, e52] at hN5
  refine t2_certificate9 _ hx hs h01 h02 h12 hpd (fun i h5 h6 => ?_)
    (by simpa [t2S9, t2R9] using hL5) (by simpa [t2S9, t2R9] using hL8) hcell
  fin_cases i
  · simpa [t2S9, t2R9] using hA
  · simpa [t2S9, t2R9] using hD1
  · simpa [t2S9, t2R9] using hD4
  · simpa [t2S9, t2R9] using hM4
  · simpa [t2S9, t2R9] using hL2
  · exact absurd rfl h5
  · exact absurd rfl h6
  · simpa [t2S9, t2R9] using hP4
  · simpa [t2S9, t2R9] using hN5

/-! ## (4) Residual4 and the wiring -/

open scoped RealInnerProductSpace
open Minimality.T24 Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit
  Minimality.TailK2Close Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet
  Minimality.OffBandWlog Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner
  Minimality.Frame Minimality.H21 Minimality.T24.Stmt Minimality.TailWire
  Minimality.T24.ChamberAssembly Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2
  Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly Minimality.TailMirror
  Minimality.OpenSeven Minimality.OffBandT2Free Minimality.OffBandT2Assemble
  Minimality.OffBandT2Guards Minimality.OffBandT2Wire Minimality.OffBandT2Rows

/-- `OffBandT2Residual3` with the 9-row certificate (`CertOK9`, extra row N5). -/
def OffBandT2Residual4 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F = 0 → F.f 4 (x 5) ≤ F.f 4 (x 2) →
      ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫)) → ¬ IsRupert (univ.image x) →
      (CellA5 (shY (frameY x 1 0 2 6)) ∨ CellA8 (shY (frameY x 1 0 2 6)) ∨
          ∃ lam, CertOK9 (shY (frameY x 1 0 2 6)) lam)

theorem offBandETieLow_of_residual4 (h : OffBandT2Residual4) : OffBandTies.OffBandETieLow := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
  by_contra hNR
  have hcell := h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat hNR
  rcases t2_all_rows' hdom hT hL hLD hg' hst hσ OffBandT2Pa.p4AtPa with hR | ⟨hAD, hL2, hL5, hL8, hP4⟩
  · exact hNR hR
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
  -- the new row N5
  have hσB := sigB_of_sigma F C.facts hσ
  have hτ := tau_of_T2 hdom hst hσ
  obtain ⟨E, hEp, hG, hnotE⟩ := gram_of_not_rupert hE hNR
  have hN5E := n5_of_not_rupert H hs1 hσB hτ C.hA4 E hEp hnotE
  rw [hG] at hN5E
  have hN5 : 0 ≤ pr (Gm x) (Y 0 - Y 4) (Y 5 - Y 2) := hN5E
  have hY3 : Y 3 = ![Y 3 0, Y 3 1, Y 3 2] := by funext k; fin_cases k <;> rfl
  have hY4 : Y 4 = ![Y 4 0, Y 4 1, Y 4 2] := by funext k; fin_cases k <;> rfl
  have hY5 : Y 5 = ![Y 5 0, Y 5 1, Y 5 2] := by funext k; fin_cases k <;> rfl
  refine t2_certificate9_Y (Y := Y) H.hY0 H.hY2 H.hY6 hY3 hY4 hY5 hx hsym
    (hoff 0 1 (by decide)) (hoff 0 2 (by decide)) (hoff 1 2 (by decide)) hpd hA hD1 hD4 hM4 hL2
    (fun hle => ?_) (fun hgt => ?_) hP4 hN5 hcell
  · have hle' : gam46 Y ≤ 0 := by rw [← gam_eq Y]; exact hle
    exact hL5 hle'
  · have hgt' : 0 < gam46 Y := by rw [← gam_eq Y]; exact hgt
    exact hL8 hgt'

/-- The 9-row residual is implied by the 8-row one (each 8-row certificate is a 9-row one with
`lam 8 = 0`). -/
theorem residual4_of_residual3 (h : OffBandT2Res3.OffBandT2Residual3) : OffBandT2Residual4 := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat hNR
  rcases h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat hNR with
    h5 | h8 | ⟨lam, hl, h6, h5, hm⟩
  · exact Or.inl h5
  · exact Or.inr (Or.inl h8)
  · refine Or.inr (Or.inr ⟨![lam 0, lam 1, lam 2, lam 3, lam 4, lam 5, lam 6, lam 7, 0], ?_, ?_, ?_, ?_⟩)
    · intro i; fin_cases i <;> simp [hl]
    · intro hg; exact h6 hg
    · intro hg; exact h5 hg
    · have he : mOf (t2S9 (shY (frameY x 1 0 2 6))) (t2R9 (shY (frameY x 1 0 2 6)))
          ![lam 0, lam 1, lam 2, lam 3, lam 4, lam 5, lam 6, lam 7, 0]
          = mOf (t2S (shY (frameY x 1 0 2 6))) (t2R (shY (frameY x 1 0 2 6))) lam := by
        funext k
        simp only [mOf, Fin.sum_univ_succ, Fin.sum_univ_zero]
        simp [t2S9, t2S, t2R9, t2R]
      rw [he]; exact hm

end Minimality.OffBandT2Res4
