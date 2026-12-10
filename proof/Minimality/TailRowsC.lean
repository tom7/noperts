import Minimality.TailRowsB
import Minimality.RowC01234N

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.TailRowsC

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE Minimality.TailRowsEG Minimality.TailFlipFacet Minimality.TailALFlip
  Minimality.RowC01234N Minimality.TailRowsB

/-- `e_k = det (x6 - x4, xk - x4, x6 - x3)` -/
noncomputable def eD (Y : Fin 7 → Fin 3 → ℝ) (k : Fin 7) : ℝ :=
  (Matrix.of ![Y 6 - Y 4, Y k - Y 4, Y 6 - Y 3]).det

/-- ray of (3a): `n_D x n_012 = (p, q + r - 1, 0)` (`p = x3.x`) -/
def rho3a (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]
/-- ray of (3b): `n_012 x n_H = (a2 - a1, a1, 0)` -/
noncomputable def rho3b (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![aD Y 2 - aD Y 1, aD Y 1, 0]
/-- ray of (5B), (6): `n_G x n_D`, Carbon's formula -/
noncomputable def rho5B (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-dF Y 1 * (aD Y 6 - aD Y 1) - (dF Y 6 - dF Y 1) * (aD Y 2 - aD Y 1),
    (dF Y 6 - dF Y 1) * (-aD Y 1) - (dF Y 0 - dF Y 1) * (aD Y 6 - aD Y 1),
    (dF Y 0 - dF Y 1) * (aD Y 2 - aD Y 1) + dF Y 1 * (-aD Y 1)]

set_option hygiene false in
macro "chk6" : tactic => `(tactic| (
  simp only [aD, dD, dF, dBk, A4, eD, cr3, dotp, rho3a, rho3b, rho5B, Lam2_244,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    H.hY0, H.hY1, H.hY2, H.hY6, e30, e31, e32]
  ring))

set_option hygiene false in
macro "cp4 " e:term : tactic => `(tactic| (
  simp only [hy0, hy1, hy2, hy3, hy01, hy11, hy21, hy31]
  exact Or.inl (lt_of_lt_of_eq $e (by chk6))))

set_option hygiene false in
macro "cp5 " e:term : tactic => `(tactic| (
  simp only [hy0, hy1, hy2, hy3, hy4, hy01, hy11, hy21, hy31, hy41]
  exact Or.inl (lt_of_lt_of_eq $e (by chk6))))

set_option hygiene false in
macro "tie4 " d:term ", " m:term ", " mu:term ", " hmu:term ", " hd:term : tactic => `(tactic| (
  simp only [hy0, hy1, hy2, hy3, hy01, hy11, hy21, hy31]
  refine Or.inr ⟨by chk6, ?_⟩
  exact det_pos_of_cr _ _ $d $m $mu $hmu (by chk6) (by chk6) (by chk6) $hd))

set_option hygiene false in
macro "tie5 " d:term ", " m:term ", " mu:term ", " hmu:term ", " hd:term : tactic => `(tactic| (
  simp only [hy0, hy1, hy2, hy3, hy4, hy01, hy11, hy21, hy31, hy41]
  refine Or.inr ⟨by chk6, ?_⟩
  exact det_pos_of_cr _ _ $d $m $mu $hmu (by chk6) (by chk6) (by chk6) $hd))

lemma tie_dir (m1 m2 : Fin 3 → ℝ) (h : 0 < dotp (cr3 m1 m2) (cr3 m1 m2)) :
    ∃ d : Fin 3 → ℝ, 0 < dotp m1 d ∧ 0 < dotp m2 d := by
  refine ⟨cr3 m2 (cr3 m1 m2) + cr3 (cr3 m1 m2) m1, ?_, ?_⟩
  · rw [(dirlem m1 m2 _ rfl).1]; exact h
  · rw [(dirlem m1 m2 _ rfl).2]; exact h

lemma det_pos_of_cr (u w d m : Fin 3 → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (h0 : cr3 u w 0 = μ * m 0) (h1 : cr3 u w 1 = μ * m 1) (h2 : cr3 u w 2 = μ * m 2)
    (hd : 0 < dotp m d) :
    0 < (Matrix.of ![u, w, d]).det := by
  rw [det_eq_dot]; unfold dotp at hd ⊢
  rw [h0, h1, h2]; nlinarith [mul_pos hμ hd]

lemma dotp_pos_of_det (u w r : Fin 3 → ℝ) (h : 0 < (Matrix.of ![u, w, r]).det) :
    0 < dotp r r := by
  by_contra hc
  push Not at hc
  have h0 : r 0 = 0 := by
    unfold dotp at hc; nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
  have h1 : r 1 = 0 := by
    unfold dotp at hc; nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
  have h2 : r 2 = 0 := by
    unfold dotp at hc; nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
  rw [det_eq_dot] at h; unfold dotp at h; rw [h0, h1, h2] at h; simp at h

/-! ### cycles -/
def y2346 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 2, Y 3, Y 4, Y 6]
def y12346 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 5 → Fin 3 → ℝ := ![Y 1, Y 2, Y 3, Y 4, Y 6]

lemma y2346_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y2346 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4 i
  have hj := zc4 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y2346] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y2346_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, y2346 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

lemma y12346_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y12346 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := Minimality.TailRowsE.zc5 i
  have hj := Minimality.TailRowsE.zc5 j
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y12346] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y12346_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 5, y12346 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := Minimality.TailRowsE.zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

lemma sig2346 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y2346 Y)) (σ : Fin 3 → ℝ)
    (h0 : 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, σ]).det)
    (h1 : 0 ≤ (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, σ]).det)
    (h2 : 0 ≤ (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, σ]).det)
    (h3 : 0 ≤ (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, σ]).det) :
    σ ∈ closure (convSet (y2346 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y2346_inj H) y2346_mem hq₀) fun i => ?_
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · dsimp [omega]; exact h0
  · dsimp [omega]; exact h1
  · dsimp [omega]; exact h2
  · dsimp [omega]; exact h3

lemma sig12346 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y12346 Y)) (σ : Fin 3 → ℝ)
    (h0 : 0 ≤ (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, σ]).det)
    (h1 : 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, σ]).det)
    (h2 : 0 ≤ (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, σ]).det)
    (h3 : 0 ≤ (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, σ]).det)
    (h4 : 0 ≤ (Matrix.of ![Y 1 - Y 6, Y 2 - Y 6, σ]).det) :
    σ ∈ closure (convSet (y12346 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y12346_inj H) y12346_mem hq₀) fun i => ?_
  have hi := Minimality.TailRowsE.zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · dsimp [omega]; exact h0
  · dsimp [omega]; exact h1
  · dsimp [omega]; exact h2
  · dsimp [omega]; exact h3
  · dsimp [omega]; exact h4

section rows
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

/-! ## Row (3a): C0264, rho = (p, q+r-1, 0), sigma = x4 - x0 -/

set_option maxHeartbeats 8000000 in
theorem rho3a_mem (H : Facts Y s t)
    (hLam2 : 0 < Lam2_244 Y) (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : Y 3 2 < 1)
    (h1 : 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * Y 3 0)
    (h2 : 0 < (Y 4 2 - 1) * Y 3 0 + dD Y 4)
    (h3 : 0 < (Y 4 2 - 1) * dD Y 5 + dD Y 4 * (1 - Y 5 2))
    (h4 : 0 < Y 4 2 * (dD Y 0 - dD Y 5) - Y 5 2 * (dD Y 0 - dD Y 4)) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0264 Y)) ∧
      rho3a Y ∈ closure (cellSet (Finset.univ.image Y) (y0264 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hy0 : y0264 Y 0 = Y 0 := rfl
  have hy1 : y0264 Y 1 = Y 2 := rfl
  have hy2 : y0264 Y 2 = Y 6 := rfl
  have hy3 : y0264 Y 3 = Y 4 := rfl
  have hy01 : y0264 Y (0 + 1) = Y 2 := rfl
  have hy11 : y0264 Y (1 + 1) = Y 6 := rfl
  have hy21 : y0264 Y (2 + 1) = Y 4 := rfl
  have hy31 : y0264 Y (3 + 1) = Y 0 := rfl
  have hnorm : 0 < dotp (cr3 (cr3 (Y 6 - Y 2) (Y 3 - Y 2)) (cr3 (Y 2 - Y 0) (Y 1 - Y 0)))
      (cr3 (cr3 (Y 6 - Y 2) (Y 3 - Y 2)) (cr3 (Y 2 - Y 0) (Y 1 - Y 0))) := by
    apply dotp_pos0
    have : (cr3 (cr3 (Y 6 - Y 2) (Y 3 - Y 2)) (cr3 (Y 2 - Y 0) (Y 1 - Y 0))) 0 = Y 3 0 := by chk6
    rw [this]; exact H.p30.ne'
  obtain ⟨d, hd1, hd2⟩ := tie_dir _ _ hnorm
  refine mem_closure_cellSet_dir (d := d) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · tie4 d, cr3 (Y 2 - Y 0) (Y 1 - Y 0), 1, one_pos, hd2
  · cp4 mul_pos H.p32 H.d0
  · cp4 mul_pos H.p42 H.d0
  · cp4 mul_pos H.p52 H.d0
  · cp4 H.d0
  · cp4 H.d0
  · cp4 H.p30
  · tie4 d, cr3 (Y 6 - Y 2) (Y 3 - Y 2), 1, one_pos, hd1
  · cp4 H.d4
  · cp4 H.d5
  · cp4 h1
  · cp4 h2
  · cp4 H.d4
  · cp4 mul_pos H.d4 (sub_pos.2 hr)
  · cp4 h3
  · cp4 mul_pos H.p42 hW
  · cp4 mul_pos H.p42 H.d0
  · cp4 mul_pos H.ht hLam2
  · cp4 h4
  · cp4 h1

lemma sig_x40 (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0264 Y)) :
    (Y 4 - Y 0) ∈ closure (convSet (y0264 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hb2 : 0 ≤ -dBk Y 2 := (neg_pos.mpr H.b2).le
  refine sig0264 H hq₀ (Y 4 - Y 0) ?_ ?_ ?_ ?_
  · have h : (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, Y 4 - Y 0]).det = -dBk Y 2 := by chk6
    rw [h]; exact hb2
  · have h : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, Y 4 - Y 0]).det = -dBk Y 2 := by chk6
    rw [h]; exact hb2
  · have h : (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, Y 4 - Y 0]).det = 0 := by chk6
    rw [h]
  · have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 4 - Y 0]).det = 0 := by chk6
    rw [h]

theorem row3a_of_not_rupert (H : Facts Y s t)
    (hLam2 : 0 < Lam2_244 Y) (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : Y 3 2 < 1)
    (h1 : 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * Y 3 0)
    (h2 : 0 < (Y 4 2 - 1) * Y 3 0 + dD Y 4)
    (h3 : 0 < (Y 4 2 - 1) * dD Y 5 + dD Y 4 * (1 - Y 5 2))
    (h4 : 0 < Y 4 2 * (dD Y 0 - dD Y 5) - Y 5 2 * (dD Y 0 - dD Y 4))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 4 - Y 0)) ⬝ᵥ rho3a Y := by
  obtain ⟨hq₀, hρ⟩ := rho3a_mem H hLam2 hW hr h1 h2 h3 h4
  have hσ := sig_x40 H hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0264 Y)
    (y0264_inj H) (Finset.univ.image Y) y0264_mem hρ hσ hlt)

/-! ## Row (3b): C0264, rho = (a2 - a1, a1, 0), sigma = x4 - x0 -/

set_option maxHeartbeats 8000000 in
theorem rho3b_mem (H : Facts Y s t)
    (hLam2 : 0 < Lam2_244 Y) (hA : aD Y 1 < aD Y 2) (hcr : Y 3 2 < Y 4 2) (hcf : Y 5 2 < Y 4 2)
    (h4 : 0 < (1 - Y 4 2) * aD Y 2 + Y 4 2 * aD Y 6)
    (h5 : 0 < (1 - Y 5 2) * aD Y 2 + Y 5 2 * aD Y 6) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0264 Y)) ∧
      rho3b Y ∈ closure (cellSet (Finset.univ.image Y) (y0264 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have ha1 : 0 < aD Y 1 := H.a1
  have ha2 : 0 < aD Y 2 := H.a2
  have ha6 : 0 < aD Y 6 := H.a6
  have hc0 : 0 < Y 4 2 := H.p42
  have hE1 : 0 < (1 - Y 4 2) * aD Y 1 + Y 4 2 * aD Y 6 := by
    rcases le_or_gt (Y 4 2) 1 with hc1 | hc1
    · nlinarith [mul_nonneg (sub_nonneg.2 hc1) ha1.le, mul_pos hc0 ha6]
    · nlinarith [mul_nonneg (sub_nonneg.2 hc1.le) (sub_nonneg.2 hA.le), h4]
  have hy0 : y0264 Y 0 = Y 0 := rfl
  have hy1 : y0264 Y 1 = Y 2 := rfl
  have hy2 : y0264 Y 2 = Y 6 := rfl
  have hy3 : y0264 Y 3 = Y 4 := rfl
  have hy01 : y0264 Y (0 + 1) = Y 2 := rfl
  have hy11 : y0264 Y (1 + 1) = Y 6 := rfl
  have hy21 : y0264 Y (2 + 1) = Y 4 := rfl
  have hy31 : y0264 Y (3 + 1) = Y 0 := rfl
  have hnorm : 0 < dotp (cr3 (cr3 (Y 2 - Y 0) (Y 1 - Y 0)) (cr3 (Y 5 - Y 0) (Y 4 - Y 0)))
      (cr3 (cr3 (Y 2 - Y 0) (Y 1 - Y 0)) (cr3 (Y 5 - Y 0) (Y 4 - Y 0))) := by
    apply dotp_pos
    have : (cr3 (cr3 (Y 2 - Y 0) (Y 1 - Y 0)) (cr3 (Y 5 - Y 0) (Y 4 - Y 0))) 1 =
        aD Y 1 := by chk6
    rw [this]; exact ha1.ne'
  obtain ⟨d, hd1, hd2⟩ := tie_dir _ _ hnorm
  refine mem_closure_cellSet_dir (d := d) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · tie4 d, cr3 (Y 2 - Y 0) (Y 1 - Y 0), 1, one_pos, hd1
  · cp4 mul_pos H.p32 H.a2
  · cp4 mul_pos H.p42 H.a2
  · cp4 mul_pos H.p52 H.a2
  · cp4 H.a2
  · cp4 H.a2
  · cp4 sub_pos.2 hA
  · cp4 hLam2
  · cp4 h4
  · cp4 h5
  · cp4 mul_pos H.p42 H.a6
  · cp4 hE1
  · cp4 h4
  · cp4 mul_pos H.a6 (sub_pos.2 hcr)
  · cp4 mul_pos H.a6 (sub_pos.2 hcf)
  · cp4 mul_pos H.p42 H.a1
  · cp4 mul_pos H.p42 H.a2
  · tie4 d, cr3 (Y 5 - Y 0) (Y 4 - Y 0), t, H.ht, hd2
  · tie4 d, cr3 (Y 5 - Y 0) (Y 4 - Y 0), 1, one_pos, hd2
  · cp4 mul_pos H.p42 H.a6

theorem row3b_of_not_rupert (H : Facts Y s t)
    (hLam2 : 0 < Lam2_244 Y) (hA : aD Y 1 < aD Y 2) (hcr : Y 3 2 < Y 4 2) (hcf : Y 5 2 < Y 4 2)
    (h4 : 0 < (1 - Y 4 2) * aD Y 2 + Y 4 2 * aD Y 6)
    (h5 : 0 < (1 - Y 5 2) * aD Y 2 + Y 5 2 * aD Y 6)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 4 - Y 0)) ⬝ᵥ rho3b Y := by
  obtain ⟨hq₀, hρ⟩ := rho3b_mem H hLam2 hA hcr hcf h4 h5
  have hσ := sig_x40 H hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0264 Y)
    (y0264_inj H) (Finset.univ.image Y) y0264_mem hρ hσ hlt)

/-! ## Row (5A): C01234, rho = x3 - x6 -/

set_option maxHeartbeats 8000000 in
theorem rho5A_mem (H : Facts Y s t) (hr : Y 3 2 < 1)
    (hd : 0 < dD Y 0 - dD Y 4 + eD Y 0) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y01234 Y)) ∧
      (Y 3 - Y 6) ∈ closure (cellSet (Finset.univ.image Y) (y01234 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hy0 : y01234 Y 0 = Y 0 := rfl
  have hy1 : y01234 Y 1 = Y 1 := rfl
  have hy2 : y01234 Y 2 = Y 2 := rfl
  have hy3 : y01234 Y 3 = Y 3 := rfl
  have hy4 : y01234 Y 4 = Y 4 := rfl
  have hy01 : y01234 Y (0 + 1) = Y 1 := rfl
  have hy11 : y01234 Y (1 + 1) = Y 2 := rfl
  have hy21 : y01234 Y (2 + 1) = Y 3 := rfl
  have hy31 : y01234 Y (3 + 1) = Y 4 := rfl
  have hy41 : y01234 Y (4 + 1) = Y 0 := rfl
  have h1r : 0 < 1 - Y 3 2 := sub_pos.2 hr
  have hnorm : 0 < dotp (cr3 (cr3 (Y 3 - Y 2) (Y 6 - Y 2)) (cr3 (Y 4 - Y 3) (Y 6 - Y 3)))
      (cr3 (cr3 (Y 3 - Y 2) (Y 6 - Y 2)) (cr3 (Y 4 - Y 3) (Y 6 - Y 3))) := by
    apply dotp_pos0
    have : (cr3 (cr3 (Y 3 - Y 2) (Y 6 - Y 2)) (cr3 (Y 4 - Y 3) (Y 6 - Y 3))) 0 =
        dD Y 4 * Y 3 0 := by chk6
    rw [this]; exact (mul_pos H.d4 H.p30).ne'
  obtain ⟨d, hd1, hd2⟩ := tie_dir _ _ hnorm
  refine mem_closure_cellSet_dir (d := d) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := Minimality.TailRowsE.zc5 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · cp5 h1r
  · cp5 H.p31
  · cp5 add_pos (mul_pos H.p31 H.p42) (mul_pos h1r H.p41)
  · cp5 add_pos (mul_pos H.p31 H.p52) (mul_pos h1r H.p51)
  · cp5 H.p31
  · cp5 h1r
  · cp5 H.p30
  · cp5 add_pos (mul_pos H.p30 H.p42) (mul_pos h1r H.p40)
  · cp5 add_pos (mul_pos H.p30 H.p52) (mul_pos h1r H.p50)
  · cp5 H.p30
  · cp5 H.d0
  · cp5 H.p30
  · cp5 H.d4
  · cp5 H.d5
  · tie5 d, cr3 (Y 3 - Y 2) (Y 6 - Y 2), 1, one_pos, hd1
  · cp5 H.e0
  · cp5 H.e1
  · cp5 H.e2
  · cp5 H.e5
  · tie5 d, cr3 (Y 4 - Y 3) (Y 6 - Y 3), 1, one_pos, hd2
  · cp5 add_pos (mul_pos H.p42 H.p31) (mul_pos H.p41 h1r)
  · cp5 hd
  · cp5 H.e0
  · cp5 H.a6
  · cp5 H.e0

theorem row5A_x01_of_not_rupert (H : Facts Y s t) (hr : Y 3 2 < 1)
    (hd : 0 < dD Y 0 - dD Y 4 + eD Y 0)
    (hN : 0 ≤ (Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 1)) ⬝ᵥ (Y 3 - Y 6) := by
  obtain ⟨hq₀, hρ⟩ := rho5A_mem H hr hd
  have hσ := sigmaA_mem_closure_convSet H hq₀ hN
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (y01234 Y)
    (y01234_inj H) (Finset.univ.image Y) y01234_mem hρ hσ hlt)

theorem row5A_x34_of_not_rupert (H : Facts Y s t) (hr : Y 3 2 < 1)
    (hd : 0 < dD Y 0 - dD Y 4 + eD Y 0)
    (hL1 : Y 3 2 ≤ Y 4 2) (hL2 : Y 4 0 * Y 3 2 ≤ Y 4 2 * Y 3 0) (hqb : Y 4 1 ≤ Y 3 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 4)) ⬝ᵥ (Y 3 - Y 6) := by
  obtain ⟨hq₀, hρ⟩ := rho5A_mem H hr hd
  have hσ := sigma_mem_closure_convSet_01234 H hq₀ hL1 hL2 hqb
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (y01234 Y)
    (y01234_inj H) (Finset.univ.image Y) y01234_mem hρ hσ hlt)

/-! ## Rows (5B) and (6): ray n_G x n_D -/

lemma rho5B_eq (H : Facts Y s t) :
    rho5B Y = cr3 (cr3 (Y 3 - Y 2) (Y 5 - Y 2)) (cr3 (Y 5 - Y 0) (Y 4 - Y 0)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  funext i; fin_cases i <;> chk6

lemma rho5B_norm (H : Facts Y s t) :
    0 < dotp (cr3 (cr3 (Y 3 - Y 2) (Y 5 - Y 2)) (cr3 (Y 5 - Y 0) (Y 4 - Y 0)))
      (cr3 (cr3 (Y 3 - Y 2) (Y 5 - Y 2)) (cr3 (Y 5 - Y 0) (Y 4 - Y 0))) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  rw [← rho5B_eq H]
  refine dotp_pos_of_det (Y 3 - Y 2) (Y 0 - Y 2) _ ?_
  have h : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, rho5B Y]).det = aD Y 2 * dF Y 0 := by chk6
  rw [h]; exact mul_pos H.a2 H.f0

-- (5B): ties `E23v5`, `E34v0`, `E34v5`
set_option maxHeartbeats 8000000 in
theorem rho5B_mem (H : Facts Y s t) (ht1 : 1 < t)
    (hE1 : 0 < dF Y 4 * (aD Y 6 - aD Y 1) + dF Y 6 * aD Y 1 - aD Y 6 * dF Y 1)
    (hE2 : 0 < dF Y 4 * (aD Y 6 - aD Y 2) + dF Y 6 * aD Y 2)
    (hE3 : 0 < dF Y 6 * aD Y 2 + (aD Y 6 - aD Y 2) * dF Y 0)
    (hE4 : 0 < dF Y 6 * (aD Y 2 - aD Y 1) + (aD Y 6 - aD Y 2) * dF Y 1) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y2346 Y)) ∧
      rho5B Y ∈ closure (cellSet (Finset.univ.image Y) (y2346 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hy0 : y2346 Y 0 = Y 2 := rfl
  have hy1 : y2346 Y 1 = Y 3 := rfl
  have hy2 : y2346 Y 2 = Y 4 := rfl
  have hy3 : y2346 Y 3 = Y 6 := rfl
  have hy01 : y2346 Y (0 + 1) = Y 3 := rfl
  have hy11 : y2346 Y (1 + 1) = Y 4 := rfl
  have hy21 : y2346 Y (2 + 1) = Y 6 := rfl
  have hy31 : y2346 Y (3 + 1) = Y 2 := rfl
  obtain ⟨d, hd1, hd2⟩ := tie_dir _ _ (rho5B_norm H)
  have ht' : 0 < s + t - 1 := H.hst
  refine mem_closure_cellSet_dir (d := d) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · cp4 mul_pos H.a2 H.f0
  · cp4 mul_pos H.a2 H.f1
  · cp4 mul_pos H.a2 H.f4
  · tie4 d, cr3 (Y 3 - Y 2) (Y 5 - Y 2), 1, one_pos, hd1
  · cp4 mul_pos H.a2 H.f6
  · tie4 d, cr3 (Y 5 - Y 0) (Y 4 - Y 0), t, H.ht, hd2
  · cp4 mul_pos H.f4 H.a1
  · cp4 mul_pos H.f4 H.a2
  · tie4 d, cr3 (Y 5 - Y 0) (Y 4 - Y 0), (s + t - 1), ht', hd2
  · cp4 mul_pos H.f4 H.a6
  · cp4 mul_pos (mul_pos H.a6 H.a2) (sub_pos.2 ht1)
  · cp4 hE1
  · cp4 hE2
  · cp4 mul_pos H.f4 H.a6
  · cp4 mul_pos H.f4 H.a6
  · cp4 hE3
  · cp4 hE4
  · cp4 mul_pos H.f6 H.a2
  · cp4 hE2
  · cp4 mul_pos H.f6 H.a2

theorem row5B_of_not_rupert (H : Facts Y s t) (ht1 : 1 < t)
    (hE1 : 0 < dF Y 4 * (aD Y 6 - aD Y 1) + dF Y 6 * aD Y 1 - aD Y 6 * dF Y 1)
    (hE2 : 0 < dF Y 4 * (aD Y 6 - aD Y 2) + dF Y 6 * aD Y 2)
    (hE3 : 0 < dF Y 6 * aD Y 2 + (aD Y 6 - aD Y 2) * dF Y 0)
    (hE4 : 0 < dF Y 6 * (aD Y 2 - aD Y 1) + (aD Y 6 - aD Y 2) * dF Y 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 2 - Y 6)) ⬝ᵥ rho5B Y := by
  obtain ⟨hq₀, hρ⟩ := rho5B_mem H ht1 hE1 hE2 hE3 hE4
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hσ := sig2346 H hq₀ (Y 2 - Y 6)
    (by have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 2 - Y 6]).det = dD Y 4 := by chk6
        rw [h]; exact H.d4.le)
    (by have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 2 - Y 6]).det = dD Y 4 := by chk6
        rw [h]; exact H.d4.le)
    (by have h : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 2 - Y 6]).det = 0 := by chk6
        rw [h])
    (by have h : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 2 - Y 6]).det = 0 := by chk6
        rw [h])
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y2346 Y)
    (y2346_inj H) (Finset.univ.image Y) y2346_mem hρ hσ hlt)

-- (6): seam, cycle 1,2,3,4,6
set_option maxHeartbeats 8000000 in
theorem rho6_mem (H : Facts Y s t) (ht1 : 1 < t)
    (hF : 0 < dF Y 6 * aD Y 1 - dF Y 1 * aD Y 6)
    (hE1 : 0 < dF Y 4 * (aD Y 6 - aD Y 1) + dF Y 6 * aD Y 1 - aD Y 6 * dF Y 1)
    (hE2 : 0 < dF Y 4 * (aD Y 6 - aD Y 2) + dF Y 6 * aD Y 2)
    (hG0 : 0 < aD Y 1 * (dF Y 6 - dF Y 0) + aD Y 6 * (dF Y 0 - dF Y 1))
    (hG2 : 0 < dF Y 1 * (aD Y 2 - aD Y 6) + dF Y 6 * (aD Y 1 - aD Y 2))
    (hH0 : 0 < dF Y 1 * aD Y 2 + (aD Y 1 - aD Y 2) * dF Y 0)
    (hH4 : 0 < dF Y 1 * aD Y 2 + (aD Y 1 - aD Y 2) * dF Y 4) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y12346 Y)) ∧
      rho5B Y ∈ closure (cellSet (Finset.univ.image Y) (y12346 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hy0 : y12346 Y 0 = Y 1 := rfl
  have hy1 : y12346 Y 1 = Y 2 := rfl
  have hy2 : y12346 Y 2 = Y 3 := rfl
  have hy3 : y12346 Y 3 = Y 4 := rfl
  have hy4 : y12346 Y 4 = Y 6 := rfl
  have hy01 : y12346 Y (0 + 1) = Y 2 := rfl
  have hy11 : y12346 Y (1 + 1) = Y 3 := rfl
  have hy21 : y12346 Y (2 + 1) = Y 4 := rfl
  have hy31 : y12346 Y (3 + 1) = Y 6 := rfl
  have hy41 : y12346 Y (4 + 1) = Y 1 := rfl
  obtain ⟨d, hd1, hd2⟩ := tie_dir _ _ (rho5B_norm H)
  have ht' : 0 < s + t - 1 := H.hst
  refine mem_closure_cellSet_dir (d := d) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := Minimality.TailRowsE.zc5 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · cp5 hH0
  · cp5 mul_pos H.f1 H.a2
  · cp5 hH4
  · cp5 mul_pos H.f1 H.a2
  · cp5 hG2
  · cp5 mul_pos H.a2 H.f0
  · cp5 mul_pos H.a2 H.f1
  · cp5 mul_pos H.a2 H.f4
  · tie5 d, cr3 (Y 3 - Y 2) (Y 5 - Y 2), 1, one_pos, hd1
  · cp5 mul_pos H.a2 H.f6
  · tie5 d, cr3 (Y 5 - Y 0) (Y 4 - Y 0), t, H.ht, hd2
  · cp5 mul_pos H.f4 H.a1
  · cp5 mul_pos H.f4 H.a2
  · tie5 d, cr3 (Y 5 - Y 0) (Y 4 - Y 0), (s + t - 1), ht', hd2
  · cp5 mul_pos H.f4 H.a6
  · cp5 mul_pos (mul_pos H.a6 H.a2) (sub_pos.2 ht1)
  · cp5 hE1
  · cp5 hE2
  · cp5 mul_pos H.f4 H.a6
  · cp5 mul_pos H.f4 H.a6
  · cp5 hG0
  · cp5 hG2
  · cp5 hF
  · cp5 hE1
  · cp5 hF

theorem row6_x16_of_not_rupert (H : Facts Y s t) (ht1 : 1 < t)
    (hF : 0 < dF Y 6 * aD Y 1 - dF Y 1 * aD Y 6)
    (hE1 : 0 < dF Y 4 * (aD Y 6 - aD Y 1) + dF Y 6 * aD Y 1 - aD Y 6 * dF Y 1)
    (hE2 : 0 < dF Y 4 * (aD Y 6 - aD Y 2) + dF Y 6 * aD Y 2)
    (hG0 : 0 < aD Y 1 * (dF Y 6 - dF Y 0) + aD Y 6 * (dF Y 0 - dF Y 1))
    (hG2 : 0 < dF Y 1 * (aD Y 2 - aD Y 6) + dF Y 6 * (aD Y 1 - aD Y 2))
    (hH0 : 0 < dF Y 1 * aD Y 2 + (aD Y 1 - aD Y 2) * dF Y 0)
    (hH4 : 0 < dF Y 1 * aD Y 2 + (aD Y 1 - aD Y 2) * dF Y 4)
    (hN1 : 0 ≤ Y 4 0 * (Y 3 1 - 1) - Y 3 0 * (Y 4 1 - 1))
    (hN2 : 0 ≤ Y 4 0 * Y 3 1 - Y 3 0 * Y 4 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 1 - Y 6)) ⬝ᵥ rho5B Y := by
  obtain ⟨hq₀, hρ⟩ := rho6_mem H ht1 hF hE1 hE2 hG0 hG2 hH0 hH4
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hσ := sig12346 H hq₀ (Y 1 - Y 6)
    (by have h : (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 1 - Y 6]).det = Y 3 0 := by chk6
        rw [h]; exact H.p30.le)
    (by have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 1 - Y 6]).det =
          Y 4 0 * (Y 3 1 - 1) - Y 3 0 * (Y 4 1 - 1) := by chk6
        rw [h]; exact hN1)
    (by have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 1 - Y 6]).det =
          Y 4 0 * Y 3 1 - Y 3 0 * Y 4 1 := by chk6
        rw [h]; exact hN2)
    (by have h : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 1 - Y 6]).det = 0 := by chk6
        rw [h])
    (by have h : (Matrix.of ![Y 1 - Y 6, Y 2 - Y 6, Y 1 - Y 6]).det = 0 := by chk6
        rw [h])
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (y12346 Y)
    (y12346_inj H) (Finset.univ.image Y) y12346_mem hρ hσ hlt)

theorem row6_x12_of_not_rupert (H : Facts Y s t) (ht1 : 1 < t)
    (hF : 0 < dF Y 6 * aD Y 1 - dF Y 1 * aD Y 6)
    (hE1 : 0 < dF Y 4 * (aD Y 6 - aD Y 1) + dF Y 6 * aD Y 1 - aD Y 6 * dF Y 1)
    (hE2 : 0 < dF Y 4 * (aD Y 6 - aD Y 2) + dF Y 6 * aD Y 2)
    (hG0 : 0 < aD Y 1 * (dF Y 6 - dF Y 0) + aD Y 6 * (dF Y 0 - dF Y 1))
    (hG2 : 0 < dF Y 1 * (aD Y 2 - aD Y 6) + dF Y 6 * (aD Y 1 - aD Y 2))
    (hH0 : 0 < dF Y 1 * aD Y 2 + (aD Y 1 - aD Y 2) * dF Y 0)
    (hH4 : 0 < dF Y 1 * aD Y 2 + (aD Y 1 - aD Y 2) * dF Y 4)
    (hP1 : 0 ≤ Y 3 0 * Y 4 2 - Y 4 0 * Y 3 2)
    (hP2 : 0 ≤ Y 3 0 * Y 4 2 - Y 4 0 * Y 3 2 + Y 4 0 - Y 3 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 1 - Y 2)) ⬝ᵥ rho5B Y := by
  obtain ⟨hq₀, hρ⟩ := rho6_mem H ht1 hF hE1 hE2 hG0 hG2 hH0 hH4
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hσ := sig12346 H hq₀ (Y 1 - Y 2)
    (by have h : (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 1 - Y 2]).det = 0 := by chk6
        rw [h])
    (by have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 1 - Y 2]).det =
          Y 3 0 * Y 4 2 - Y 4 0 * Y 3 2 := by chk6
        rw [h]; exact hP1)
    (by have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 1 - Y 2]).det =
          Y 3 0 * Y 4 2 - Y 4 0 * Y 3 2 + Y 4 0 - Y 3 0 := by chk6
        rw [h]; exact hP2)
    (by have h : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 1 - Y 2]).det = Y 4 0 := by chk6
        rw [h]; exact H.p40.le)
    (by have h : (Matrix.of ![Y 1 - Y 6, Y 2 - Y 6, Y 1 - Y 2]).det = 0 := by chk6
        rw [h])
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (y12346 Y)
    (y12346_inj H) (Finset.univ.image Y) y12346_mem hρ hσ hlt)

end rows

/-! ## Satisfiability: tail points T1, T2 of tail_sel.lines and a seam point S (g = 0). -/

noncomputable def YT1 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![91332005809/100000000000, 4288023467637/1000000000000, 127768726763/1000000000000], ![1317337/1000000, 67993/50000, 303891/1000000], ![851947/1000000, 2992617/1000000, 11147/500000], ![0, 0, 1]]
noncomputable def YT2 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![224140068511/250000000000, 2110534799067/500000000000, 67957562883/100000000000], ![10491/10000, 404687/1000000, 829731/1000000], ![952801/1000000, 140973/100000, 31521/500000], ![0, 0, 1]]
noncomputable def YSeam : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![27919052260854186597/31299235717000000000, 3282094345574880539017/1377166371548000000000, 6058704242709101351601/13771663715480000000000], ![18701/25000, 53051/100000, 762803/1000000], ![949169/1000000, 383137/250000, 1143/5000], ![0, 0, 1]]

lemma facts_T1 : Facts YT1 (326199/1000000) (1284641/1000000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [YT1] <;> (try norm_num))
  | (simp [YT1, Matrix.det_fin_three]; try norm_num)

lemma facts_T2 : Facts YT2 (302361/500000) (705161/250000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [YT2] <;> (try norm_num))
  | (simp [YT2, Matrix.det_fin_three]; try norm_num)

lemma facts_Seam : Facts YSeam (4941/40000) (520676500000/344291592887) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [YSeam] <;> (try norm_num))
  | (simp [YSeam, Matrix.det_fin_three]; try norm_num)

lemma g_Seam : (Matrix.of ![YSeam 4 - YSeam 0, YSeam 6 - YSeam 0, YSeam 3 - YSeam 2]).det = 0 := by
  simp [YSeam, Matrix.det_fin_three]; norm_num

def lits3a (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  0 < Lam2_244 Y ∧ 0 < Y 3 1 + Y 3 2 - 1 ∧ Y 3 2 < 1 ∧
  0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * Y 3 0 ∧
  0 < (Y 4 2 - 1) * Y 3 0 + dD Y 4 ∧
  0 < (Y 4 2 - 1) * dD Y 5 + dD Y 4 * (1 - Y 5 2) ∧
  0 < Y 4 2 * (dD Y 0 - dD Y 5) - Y 5 2 * (dD Y 0 - dD Y 4)

def lits3b (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  0 < Lam2_244 Y ∧ aD Y 1 < aD Y 2 ∧ Y 3 2 < Y 4 2 ∧ Y 5 2 < Y 4 2 ∧
  0 < (1 - Y 4 2) * aD Y 2 + Y 4 2 * aD Y 6 ∧ 0 < (1 - Y 5 2) * aD Y 2 + Y 5 2 * aD Y 6

def lits5A (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  Y 3 2 < 1 ∧ 0 < dD Y 0 - dD Y 4 + eD Y 0 ∧
  0 ≤ (Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1) ∧
  Y 3 2 ≤ Y 4 2 ∧ Y 4 0 * Y 3 2 ≤ Y 4 2 * Y 3 0 ∧ Y 4 1 ≤ Y 3 1

def lits5B (Y : Fin 7 → Fin 3 → ℝ) (t : ℝ) : Prop :=
  1 < t ∧ 0 < dF Y 4 * (aD Y 6 - aD Y 1) + dF Y 6 * aD Y 1 - aD Y 6 * dF Y 1 ∧
  0 < dF Y 4 * (aD Y 6 - aD Y 2) + dF Y 6 * aD Y 2 ∧
  0 < dF Y 6 * aD Y 2 + (aD Y 6 - aD Y 2) * dF Y 0 ∧
  0 < dF Y 6 * (aD Y 2 - aD Y 1) + (aD Y 6 - aD Y 2) * dF Y 1

def lits6 (Y : Fin 7 → Fin 3 → ℝ) (t : ℝ) : Prop :=
  1 < t ∧ 0 < dF Y 6 * aD Y 1 - dF Y 1 * aD Y 6 ∧
  0 < dF Y 4 * (aD Y 6 - aD Y 1) + dF Y 6 * aD Y 1 - aD Y 6 * dF Y 1 ∧
  0 < dF Y 4 * (aD Y 6 - aD Y 2) + dF Y 6 * aD Y 2 ∧
  0 < aD Y 1 * (dF Y 6 - dF Y 0) + aD Y 6 * (dF Y 0 - dF Y 1) ∧
  0 < dF Y 1 * (aD Y 2 - aD Y 6) + dF Y 6 * (aD Y 1 - aD Y 2) ∧
  0 < dF Y 1 * aD Y 2 + (aD Y 1 - aD Y 2) * dF Y 0 ∧
  0 < dF Y 1 * aD Y 2 + (aD Y 1 - aD Y 2) * dF Y 4

def lits6x (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  0 ≤ Y 4 0 * (Y 3 1 - 1) - Y 3 0 * (Y 4 1 - 1) ∧ 0 ≤ Y 4 0 * Y 3 1 - Y 3 0 * Y 4 1

def lits6y (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  0 ≤ Y 3 0 * Y 4 2 - Y 4 0 * Y 3 2 ∧ 0 ≤ Y 3 0 * Y 4 2 - Y 4 0 * Y 3 2 + Y 4 0 - Y 3 0

lemma ex_T1 : Facts YT1 (326199/1000000) (1284641/1000000) ∧ lits3a YT1 ∧
    lits5B YT1 (1284641/1000000) := by
  refine ⟨facts_T1, ?_, ?_⟩
  · unfold lits3a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [YT1, Lam2_244, aD, dD, Matrix.det_fin_three] <;> norm_num
  · unfold lits5B
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (norm_num; done) | (simp [YT1, aD, dF, Matrix.det_fin_three] <;> norm_num)

lemma ex_T2 : Facts YT2 (302361/500000) (705161/250000) ∧ lits3a YT2 ∧ lits5A YT2 := by
  refine ⟨facts_T2, ?_, ?_⟩
  · unfold lits3a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [YT2, Lam2_244, aD, dD, Matrix.det_fin_three] <;> norm_num
  · unfold lits5A
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [YT2, dD, eD, Matrix.det_fin_three] <;> norm_num

lemma ex_Seam : Facts YSeam (4941/40000) (520676500000/344291592887) ∧
    (Matrix.of ![YSeam 4 - YSeam 0, YSeam 6 - YSeam 0, YSeam 3 - YSeam 2]).det = 0 ∧
    lits3a YSeam ∧ lits3b YSeam ∧ lits6 YSeam (520676500000/344291592887) ∧ lits6x YSeam ∧ lits6y YSeam := by
  refine ⟨facts_Seam, g_Seam, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lits3a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [YSeam, Lam2_244, aD, dD, Matrix.det_fin_three] <;> norm_num
  · unfold lits3b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [YSeam, Lam2_244, aD, dD, Matrix.det_fin_three] <;> norm_num
  · unfold lits6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (norm_num; done) | (simp [YSeam, aD, dF, Matrix.det_fin_three] <;> norm_num)
  · unfold lits6x
    refine ⟨?_, ?_⟩ <;> simp [YSeam] <;> norm_num
  · unfold lits6y
    refine ⟨?_, ?_⟩ <;> simp [YSeam] <;> norm_num

end Minimality.TailRowsC
