module

public import Minimality.SeamRowK02
public import Minimality.TailFlipFacet

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.K02General

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0
  Minimality.T24.ResidueRows Minimality.T24.TailCerts Minimality.Frame Minimality.TailQNonpos
  Minimality.RimCell Minimality.TailFlipFacet

/-- facet functional proportional to the frame determinant on any facet through frame points a b c -/
theorem facet_ratio {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (a b c i j : Fin 7)
    (ha : F.f k (x a) = 0) (hb : F.f k (x b) = 0) (hc : F.f k (x c) = 0) :
    (Matrix.of ![frameY x 1 0 2 6 b - frameY x 1 0 2 6 a, frameY x 1 0 2 6 c - frameY x 1 0 2 6 a,
        frameY x 1 0 2 6 j - frameY x 1 0 2 6 a]).det * F.f k (x i) =
    (Matrix.of ![frameY x 1 0 2 6 b - frameY x 1 0 2 6 a, frameY x 1 0 2 6 c - frameY x 1 0 2 6 a,
        frameY x 1 0 2 6 i - frameY x 1 0 2 6 a]).det * F.f k (x j) := by
  obtain ⟨Y, hY_eq⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  rw [← hY_eq]
  have hE := frameE_det_ne_of_fac F
  let p := Y b - Y a
  let q := Y c - Y a
  let D : Fin 7 → ℝ := fun m => (Matrix.of ![p, q, Y m - Y a]).det
  let α := (Matrix.of ![Y i - Y a, q, Y j - Y a]).det
  let β := (Matrix.of ![p, Y i - Y a, Y j - Y a]).det
  have hY_comb : D j • (Y i - Y a) - D i • (Y j - Y a) = α • (Y b - Y a) + β • (Y c - Y a) := by
    ext m
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) m with rfl | rfl | rfl <;>
      (dsimp [D, α, β, p, q]
       simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
         smul_eq_mul]
       ring)
  have hmul : ∀ v : Fin 7,
      WithLp.ofLp (x v - x 1) = (frameE x 1 0 2 6) *ᵥ (Y v) := by
    intro v
    have hv := congrArg WithLp.ofLp (frame_eq (x := x) 1 0 2 6 hE v)
    simp only [WithLp.ofLp_add, Minimality.RimCell.emb] at hv
    rw [WithLp.ofLp_sub, hv, hY_eq]
    abel
  have hdiff : ∀ a b : Fin 7,
      WithLp.ofLp (x a - x b) = (frameE x 1 0 2 6) *ᵥ (Y a - Y b) := by
    intro a b
    rw [show x a - x b = (x a - x 1) - (x b - x 1) by abel, WithLp.ofLp_sub,
      hmul a, hmul b, Matrix.mulVec_sub]
  have hx_comb : D j • (x i - x a) - D i • (x j - x a) =
      α • (x b - x a) + β • (x c - x a) := by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, hdiff,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, ← Matrix.mulVec_add, hY_comb]
  have h := congrArg (fun v => ⟪F.N k, v⟫) hx_comb
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, F.inner_sub, ha, hb, hc] at h
  simp only [sub_zero, mul_zero, add_zero] at h
  show D j * F.f k (x i) = D i * F.f k (x j)
  linarith

/-- (A) `d0 < d5` gives a facet cell at facet `G = 235` (index 6). -/
theorem facetCellF_of_d0_lt_d5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : dD (frameY x 1 0 2 6) 0 < dD (frameY x 1 0 2 6) 5) : FacetCellF F := by
  have H := facts_of_fac F hs ht hx3
  have hG := facet_ratio F 6 2 3 5 6 0 (F.zero 6 2 (by decide)) (F.zero 6 3 (by decide))
    (F.zero 6 5 (by decide))
  have hH := facet_ratio F 7 2 3 6 5 0 (F.zero 7 2 (by decide)) (F.zero 7 3 (by decide))
    (F.zero 7 6 (by decide))
  generalize frameY x 1 0 2 6 = Y at *
  have hd0 : 0 < dD Y 0 := H.d0
  have hd5 : 0 < dD Y 5 := H.d5
  have hf0 := H.f0
  have hf6 := H.f6
  -- determinant identities
  have e5 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det = -dD Y 5 := by
    unfold dD
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]
    ring
  set g0 := (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det with hg0
  set F0 : ℝ := -g0 with hF0
  have hF0pos : 0 < F0 := by rw [hF0]; linarith
  rw [e5] at hf6 hG
  have hd0' : dD Y 0 = (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := rfl
  have hd5' : dD Y 5 = (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := rfl
  rw [← hd0', ← hd5'] at hH
  set A := -F.f 6 (x 0) with hA
  set B := -F.f 6 (x 6) with hB
  have hApos : 0 < A := neg_pos.mpr (F.neg 6 0 (by decide))
  have hBpos : 0 < B := neg_pos.mpr (F.neg 6 6 (by decide))
  set P := -F.f 7 (x 0) with hP
  set R := -F.f 7 (x 5) with hR
  have hPpos : 0 < P := neg_pos.mpr (F.neg 7 0 (by decide))
  -- G: g0 * f6(x6) = (-d5) * f6(x0) i.e. F0 * B = d5 * A
  have hGrel : F0 * B = dD Y 5 * A := by
    rw [hF0, hB, hA]; linarith
  have hHrel : dD Y 0 * R = dD Y 5 * P := by
    rw [hR, hP]; linarith
  set e : ℝ := min ((dD Y 5 - dD Y 0) / (2 * dD Y 0)) (F0 / (2 * dD Y 5)) with he
  have hepos : 0 < e := lt_min (div_pos (sub_pos.mpr h) (by positivity)) (div_pos hF0pos (by positivity))
  have he1 : e * dD Y 0 ≤ (dD Y 5 - dD Y 0) / 2 := by
    have := min_le_left ((dD Y 5 - dD Y 0) / (2 * dD Y 0)) (F0 / (2 * dD Y 5))
    rw [← he] at this
    have h2 := mul_le_mul_of_nonneg_right this hd0.le
    have : (dD Y 5 - dD Y 0) / (2 * dD Y 0) * dD Y 0 = (dD Y 5 - dD Y 0) / 2 := by
      field_simp
    linarith
  have he2 : e * dD Y 5 ≤ F0 / 2 := by
    have := min_le_right ((dD Y 5 - dD Y 0) / (2 * dD Y 0)) (F0 / (2 * dD Y 5))
    rw [← he] at this
    have h2 := mul_le_mul_of_nonneg_right this hd5.le
    have : F0 / (2 * dD Y 5) * dD Y 5 = F0 / 2 := by
      field_simp
    linarith
  have hBle : e * B ≤ A / 2 := by
    have h1 : (e * B) * F0 ≤ (A / 2) * F0 := by
      have := mul_le_mul_of_nonneg_right he2 hApos.le
      nlinarith [hGrel]
    exact le_of_mul_le_mul_right h1 hF0pos
  let u : ℝ³ := (x 5 - x 0) + e • (x 6 - x 0)
  have hin : ∀ k, ⟪F.N k, u⟫ = (F.f k (x 5) - F.f k (x 0)) + e * (F.f k (x 6) - F.f k (x 0)) := by
    intro k
    dsimp [u]
    rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub]
  refine ⟨6, u, ?_, fun k hk => ?_⟩
  · rw [hin, F.zero 6 5 (by decide)]
    have : F.f 6 (x 6) = -B := by rw [hB]; ring
    have h0 : F.f 6 (x 0) = -A := by rw [hA]; ring
    rw [this, h0]
    nlinarith
  · have hk' : k = 7 ∨ k = 3 ∨ k = 2 := by simpa [nb] using hk
    rcases hk' with rfl | rfl | rfl
    · rw [hin, F.zero 7 6 (by decide)]
      have h5 : F.f 7 (x 5) = -R := by rw [hR]; ring
      have h0 : F.f 7 (x 0) = -P := by rw [hP]; ring
      rw [h5, h0]
      have hm : dD Y 0 * ((-R - -P) + e * (0 - -P)) < 0 := by
        have := mul_le_mul_of_nonneg_right he1 hPpos.le
        nlinarith [hHrel]
      by_contra hge
      push Not at hge
      nlinarith [mul_nonneg hd0.le hge]
    · rw [hin, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]
      have := F.neg 3 6 (by decide)
      nlinarith
    · rw [hin, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]
      have := F.neg 2 6 (by decide)
      nlinarith


/-! ## (B) k02 row in general position -/

open Minimality.SeamRowK02 Minimality.TailRowsE

/-- The `Delta24` polynomial (as in `HeadK06`). -/
noncomputable def DelG (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
      ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
        (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2

/-- `W * D5 - p * f` -/
noncomputable def WDG (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Y 3 1 + Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 3 0 * Y 5 2

/-- the ray `n_H x n_C` (planes `236` and `025`) -/
noncomputable def rhoG (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 2]).det • (Y 6 - Y 2)
    - (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 2]).det • (Y 3 - Y 2)

theorem cell_valG (Y : Fin 7 → Fin 3 → ℝ) (x y v : Fin 7) :
    (Matrix.of ![Y y - Y x, Y v - Y x, rhoG Y]).det =
      (dD Y y - dD Y x) * (cK Y v - cK Y x) - (cK Y y - cK Y x) * (dD Y v - dD Y x) := by
  simp only [rhoG, cK, dD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

set_option hygiene false in
macro "chkY" : tactic => `(tactic| (
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  simp only [h3, DelG, WDG, cK, dD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    H.hY0, H.hY1, H.hY2, H.hY6]
  ring))

section G
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

theorem cK0 : cK Y 0 = 0 := by simp only [cK, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
theorem cK2 : cK Y 2 = 0 := by simp only [cK, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
theorem cK5 : cK Y 5 = 0 := by simp only [cK, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
theorem dD2 : dD Y 2 = 0 := by simp only [dD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
theorem dD3 : dD Y 3 = 0 := by simp only [dD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
theorem dD6 : dD Y 6 = 0 := by simp only [dD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring

theorem I64v1 (H : Facts Y s t) :
    dD Y 0 * (dD Y 4 * (cK Y 1 - cK Y 6) - (cK Y 4 - cK Y 6) * dD Y 1) =
      Y 3 0 * DelG Y + dD Y 4 * WDG Y := by chkY
theorem I64v5 (H : Facts Y s t) :
    dD Y 0 * (dD Y 4 * (0 - cK Y 6) - (cK Y 4 - cK Y 6) * dD Y 5) =
      dD Y 5 * DelG Y + dD Y 4 * (-cK Y 6) * (dD Y 0 - dD Y 5) := by chkY
theorem I40v1 (H : Facts Y s t) :
    dD Y 0 * ((dD Y 0 - dD Y 4) * (cK Y 1 - cK Y 4) - (0 - cK Y 4) * (dD Y 1 - dD Y 4)) =
      (Y 3 1 + Y 3 2 - 1) * DelG Y + (dD Y 0 - dD Y 4) * WDG Y := by chkY
theorem I40v3 (H : Facts Y s t) :
    (dD Y 0 - dD Y 4) * (cK Y 3 - cK Y 4) - (0 - cK Y 4) * (0 - dD Y 4) =
      t * (-cK Y 4) * (dD Y 0 - dD Y 5) := by chkY
theorem I64v0 (H : Facts Y s t) :
    dD Y 4 * (0 - cK Y 6) - (cK Y 4 - cK Y 6) * dD Y 0 = DelG Y := by chkY
theorem I40v6 (H : Facts Y s t) :
    (dD Y 0 - dD Y 4) * (cK Y 6 - cK Y 4) - (0 - cK Y 4) * (0 - dD Y 4) = DelG Y := by chkY


theorem dirA (Y : Fin 7 → Fin 3 → ℝ) :
    (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 2 - Y 1]).det = -cK Y 1 := by
  simp only [cK, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply]; ring
theorem dirB (Y : Fin 7 → Fin 3 → ℝ) :
    (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, Y 2 - Y 1]).det = dD Y 1 := by
  simp only [dD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply]; ring

theorem e64v1 (H : Facts Y s t) (hDel : 0 < DelG Y) (hWD : 0 < WDG Y) :
    0 < dD Y 4 * (cK Y 1 - cK Y 6) - (cK Y 4 - cK Y 6) * dD Y 1 := by
  have hp : 0 < dD Y 0 * (dD Y 4 * (cK Y 1 - cK Y 6) - (cK Y 4 - cK Y 6) * dD Y 1) := by
    rw [I64v1 H]; exact add_pos (mul_pos H.p30 hDel) (mul_pos H.d4 hWD)
  exact (mul_pos_iff_of_pos_left H.d0).mp hp
theorem e64v5 (H : Facts Y s t) (hDel : 0 < DelG Y) (h5 : dD Y 5 < dD Y 0) :
    0 < dD Y 4 * (0 - cK Y 6) - (cK Y 4 - cK Y 6) * dD Y 5 := by
  have hp : 0 < dD Y 0 * (dD Y 4 * (0 - cK Y 6) - (cK Y 4 - cK Y 6) * dD Y 5) := by
    rw [I64v5 H]
    have hd4 : 0 < dD Y 4 := H.d4
    have hd5 : 0 < dD Y 5 := H.d5
    have hq6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
    have := mul_pos (mul_pos hd4 hq6) (sub_pos.mpr h5)
    have := mul_pos hd5 hDel
    nlinarith
  exact (mul_pos_iff_of_pos_left H.d0).mp hp
theorem e40v1 (H : Facts Y s t) (hDel : 0 < DelG Y) (hWD : 0 < WDG Y) (hW : 0 < Y 3 1 + Y 3 2 - 1)
    (h4 : dD Y 4 ≤ dD Y 0) :
    0 < (dD Y 0 - dD Y 4) * (cK Y 1 - cK Y 4) - (0 - cK Y 4) * (dD Y 1 - dD Y 4) := by
  have hp : 0 < dD Y 0 * ((dD Y 0 - dD Y 4) * (cK Y 1 - cK Y 4) - (0 - cK Y 4) * (dD Y 1 - dD Y 4)) := by
    rw [I40v1 H]
    have := mul_nonneg (sub_nonneg.mpr h4) hWD.le
    nlinarith [mul_pos hW hDel]
  exact (mul_pos_iff_of_pos_left H.d0).mp hp

end G

theorem k02G_closure {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hDel : 0 < DelG Y)
    (hWD : 0 < WDG Y) (hW : 0 < Y 3 1 + Y 3 2 - 1) (h4 : dD Y 4 ≤ dD Y 0) (h5 : dD Y 5 < dD Y 0)
    (hc : cK Y 6 < cK Y 3) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yK02 Y)) ∧
    (rhoG Y) ∈ closure (cellSet (Finset.univ.image Y) (yK02 Y)) := by
  have nq1 : 0 < -cK Y 1 := neg_pos.mpr H.c1
  have nq3 : 0 < -cK Y 3 := neg_pos.mpr H.c3
  have nq4 : 0 < -cK Y 4 := neg_pos.mpr H.c4
  have nq6 : 0 < -cK Y 6 := neg_pos.mpr H.c6
  have hd0 : 0 < dD Y 0 := H.d0
  have hd1 : 0 < dD Y 1 := H.d1
  have hd4 : 0 < dD Y 4 := H.d4
  have hd5 : 0 < dD Y 5 := H.d5
  have E64v1 := e64v1 H hDel hWD
  have E64v5 := e64v5 H hDel h5
  have E40v1 := e40v1 H hDel hWD hW h4
  have I1 := I64v0 H
  have I2 := I40v3 H
  have I3 := I40v6 H
  have P1 := mul_pos H.ht nq4
  have P2 := mul_pos P1 (sub_pos.mpr h5)
  have P3 := mul_pos nq4 (sub_pos.mpr h5)
  refine mem_closure_cellSet_dir (d := Y 2 - Y 1) ?_
  intro i v hv hvi hvi1
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  have hi := zc4 i
  have hj := fc7 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  all_goals
    simp only [yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q,
      yK02_3, yK02_3p, yK02_3q]
  -- edge 02
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; nlinarith [mul_pos hd0 nq1]
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; nlinarith [mul_pos hd0 nq3]
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; nlinarith [mul_pos hd0 nq4]
  · refine Or.inr ⟨?_, ?_⟩
    · simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; ring
    · rw [dirA]; exact nq1
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; nlinarith [mul_pos hd0 nq6]
  -- edge 26
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; nlinarith [mul_pos hd0 nq6]
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; nlinarith [mul_pos hd1 nq6]
  · refine Or.inr ⟨?_, ?_⟩
    · simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; ring
    · rw [dirB]; exact hd1
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; nlinarith [mul_pos hd4 nq6]
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; nlinarith [mul_pos hd5 nq6]
  -- edge 64
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; linarith
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; linarith
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; nlinarith [mul_pos hd4 nq6]
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; nlinarith [mul_pos hd4 (sub_pos.mpr hc)]
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; linarith
  -- edge 40
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; linarith
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; nlinarith [mul_pos hd0 nq4]
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; nlinarith
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; nlinarith
  · refine Or.inl ?_; simp only [cell_valG, cK0, cK2, cK5, dD2, dD3, dD6]; nlinarith

theorem k02G_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (yK02 Y) := k02_inj_215 H

theorem k02G_sigma {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hDel : 0 < DelG Y)
    (hWD : 0 < WDG Y) (hW : 0 < Y 3 1 + Y 3 2 - 1) (h4 : dD Y 4 ≤ dD Y 0) (h5 : dD Y 5 < dD Y 0)
    (hc : cK Y 6 < cK Y 3) :
    (Y 2 - Y 0) ∈ closure (convSet (yK02 Y)) := by
  obtain ⟨⟨q₀, hq₀⟩, _⟩ := k02G_closure H hDel hWD hW h4 h5 hc
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (k02_inj_215 H) k02_mem_215 hq₀) fun i => ?_
  have hb2 := H.b2
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · simp only [omega, yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    exact le_of_eq (by ring)
  · simp only [omega, yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hb2 ⊢
    nlinarith
  · simp only [omega, yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hb2 ⊢
    nlinarith
  · simp only [omega, yK02_0, yK02_0p, yK02_0q, yK02_1, yK02_1p, yK02_1q, yK02_2, yK02_2p, yK02_2q, yK02_3, yK02_3p, yK02_3q]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    exact le_of_eq (by ring)

/-- (B) `K02` row in general position (cycle `0 2 6 4`, ray `rhoG = n_H x n_C`, generator `x2 - x0`):
`0 <= <(E^T E)(Y2 - Y0), rhoG>` under `not IsRupert`. -/
theorem k02_gen_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hDel : 0 < DelG Y) (hWD : 0 < WDG Y) (hW : 0 < Y 3 1 + Y 3 2 - 1)
    (h4 : dD Y 4 ≤ dD Y 0) (h5 : dD Y 5 < dD Y 0) (hc : cK Y 6 < cK Y 3)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 2 - Y 0)) ⬝ᵥ rhoG Y := by
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE _
    (k02_inj_215 H) (Finset.univ.image Y) k02_mem_215 ((k02G_closure H hDel hWD hW h4 h5 hc).2)
    (k02G_sigma H hDel hWD hW h4 h5 hc) hlt)

/-- Satisfiability at an exact tail point (`q = Y 3 1 > 1`, `g < 0`). -/
theorem k02G_instance :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), Facts Y s t ∧ 1 < Y 3 1 ∧
      (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0 ∧
      0 < DelG Y ∧ 0 < WDG Y ∧ 0 < Y 3 1 + Y 3 2 - 1 ∧ dD Y 4 ≤ dD Y 0 ∧ dD Y 5 < dD Y 0 ∧
      cK Y 6 < cK Y 3 := by
  refine ⟨![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![341/200, 1059/400, 369/400], ![1/2, 1/10, 19/20],
    ![7/5, 27/20, 2/5], ![0, 0, 1]], 3/20, 39/20, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (ext i; fin_cases i <;> norm_num) | norm_num [Matrix.det_fin_three]
  · norm_num
  · norm_num [Matrix.det_fin_three]
  · norm_num [DelG]
  · norm_num [WDG]
  · norm_num
  · norm_num [dD, Matrix.det_fin_three]
  · norm_num [dD, Matrix.det_fin_three]
  · norm_num [cK, Matrix.det_fin_three]

end Minimality.K02General
