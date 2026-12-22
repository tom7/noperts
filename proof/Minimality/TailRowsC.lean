module

public import Minimality.TailRowsB
public import Minimality.RowC01234N
public import Minimality.RowDirs

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000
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
  first | ring1 | ring_nf))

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
    ∃ d : Fin 3 → ℝ, 0 < dotp m1 d ∧ 0 < dotp m2 d :=
  RowDirs.tie_dir m1 m2 h

lemma det_pos_of_cr (u w d m : Fin 3 → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (h0 : cr3 u w 0 = μ * m 0) (h1 : cr3 u w 1 = μ * m 1) (h2 : cr3 u w 2 = μ * m 2)
    (hd : 0 < dotp m d) :
    0 < (Matrix.of ![u, w, d]).det := by
  rw [det_eq_dot]; unfold dotp at hd ⊢
  rw [h0, h1, h2]; nlinarith [mul_pos hμ hd]

/-! ### cycles -/
def y12346 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 5 → Fin 3 → ℝ := ![Y 1, Y 2, Y 3, Y 4, Y 6]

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

/-! ## Rows (5B) and (6): ray n_G x n_D -/

-- (5B): ties `E23v5`, `E34v0`, `E34v5`

-- (6): seam, cycle 1,2,3,4,6

end rows

/-! ## Satisfiability: tail points T1, T2 of tail_sel.lines and a seam point S (g = 0). -/

end Minimality.TailRowsC
