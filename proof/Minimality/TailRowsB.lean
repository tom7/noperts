import Minimality.TailRowsEG
import Minimality.HeadRowsC0234

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.TailRowsB

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE Minimality.TailRow2346 Minimality.TailRowsEG

def nZ (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 2 - Y 0) (Y 1 - Y 0)
def nA (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 6 - Y 2) (Y 1 - Y 2)
def nC (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 2 - Y 0) (Y 5 - Y 0)
def mc6 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 5 0 + Y 5 1 + Y 5 2 - 1
def D5d (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 5 0 + Y 5 1 - 1

/-- row (3) ray: `n_012 x n_G = (F1, F0 - F1, 0)` -/
def rhoT3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![dF Y 1, dF Y 0 - dF Y 1, 0]
/-- row (6) ray: `n_126 x n_C = (0, D5, f)` -/
def rhoT6 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![0, D5d Y, Y 5 2]
def dirT3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (nZ Y) (rhoT3 Y) + cr3 (rhoT3 Y) (nE Y)
def dirT6 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (nC Y) (rhoT6 Y) + cr3 (rhoT6 Y) (nA Y)

set_option hygiene false in
macro "chk3" : tactic => `(tactic| (
  simp only [dA1, dA2, dA6, dB2, dg, dD4, dF, dBk, A4, e0d, rho3, cr3, nE, nG, dir3, dotp,
    nZ, nA, nC, mc6, D5d, rhoT3, rhoT6, dirT3, dirT6,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, H.hY0, H.hY1, H.hY2, H.hY6]
  try rw [e30, e31, e32]
  ring))

lemma rhoT3_eq (Y : Fin 7 → Fin 3 → ℝ) {s t : ℝ} (H : Facts Y s t) :
    rhoT3 Y = cr3 (nE Y) (nZ Y) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  funext i; fin_cases i <;> chk3

lemma rhoT6_eq (Y : Fin 7 → Fin 3 → ℝ) {s t : ℝ} (H : Facts Y s t) :
    rhoT6 Y = cr3 (nA Y) (nC Y) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  funext i; fin_cases i <;> chk3

lemma dotp_pos0 (r : Fin 3 → ℝ) (h : r 0 ≠ 0) : 0 < dotp r r := by
  unfold dotp; nlinarith [sq_pos_of_ne_zero h, sq_nonneg (r 1), sq_nonneg (r 2)]
lemma dotp_pos2 (r : Fin 3 → ℝ) (h : r 2 ≠ 0) : 0 < dotp r r := by
  unfold dotp; nlinarith [sq_pos_of_ne_zero h, sq_nonneg (r 1), sq_nonneg (r 0)]

/-! ## cycle (0,2,6,4) -/
def y0264 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 2, Y 6, Y 4]

lemma y0264_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y0264 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4 i
  have hj := zc4 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y0264] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y0264_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, y0264 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

lemma sig0264 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0264 Y)) (σ : Fin 3 → ℝ)
    (h0 : 0 ≤ (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, σ]).det)
    (h1 : 0 ≤ (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, σ]).det)
    (h2 : 0 ≤ (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, σ]).det)
    (h3 : 0 ≤ (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, σ]).det) :
    σ ∈ closure (convSet (y0264 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y0264_inj H) y0264_mem hq₀) fun i => ?_
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · dsimp [omega]; exact h0
  · dsimp [omega]; exact h1
  · dsimp [omega]; exact h2
  · dsimp [omega]; exact h3

/-! ## Row (4) -/

theorem c04635x_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : 1 < t) (hg : dg Y < 0) (hF : dF Y 4 < dF Y 6)
    (h4c : dA6 Y < -dBk Y 2)
    (h4d : 0 < dF Y 6 * (e0d Y - Y 4 1) - e0d Y * dF Y 1)
    (h4e : 0 < dA6 Y * (dF Y 1 - dF Y 0) + Y 4 1 * dF Y 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 5 - Y 3)) ⬝ᵥ rho3 Y := by
  obtain ⟨hq₀, hρ⟩ := rho3_closure_c04635 H ht1 hg hF h4c h4d h4e
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hσ := sig4 H hq₀ (Y 5 - Y 3)
    (by have h : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 3]).det = (t - 1) * dA6 Y := by chk2
        rw [h]; exact mul_nonneg (by linarith) H.a6.le)
    (by have h : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 5 - Y 3]).det = (s + t - 1) * dA6 Y := by chk2
        rw [h]; exact mul_nonneg H.hst.le H.a6.le)
    (by have h : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, Y 5 - Y 3]).det = 0 := by chk2
        rw [h])
    (by have h : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 5 - Y 3]).det = 0 := by chk2
        rw [h])
    (by have h : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 5 - Y 3]).det = 0 := by chk2
        rw [h])
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (yC4 Y)
    (yC4_inj H) (Finset.univ.image Y) yC4_mem hρ hσ hlt)

/-! ## Row (3) -/

set_option maxHeartbeats 8000000 in
theorem rhoT3_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (h1 : dF Y 1 < dF Y 0) (h2 : (-dBk Y 2) * dF Y 1 < A4 Y * dF Y 0)
    (h3 : 0 < Y 4 2 * dF Y 0 + Y 3 2 * (dF Y 4 - dF Y 0))
    (h4 : 0 < (Y 4 2 - Y 3 2) * dF Y 1 + Y 3 2 * dF Y 4)
    (h5 : 0 < (Y 4 2 - Y 3 2) * dF Y 6 + dF Y 4 * (Y 3 2 - 1))
    (h6 : Y 5 2 < Y 3 2) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (HeadRowsC0234.y0234 Y)) ∧
      rhoT3 Y ∈ closure (cellSet (Finset.univ.image Y) (HeadRowsC0234.y0234 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hF0 : 0 < dF Y 0 := H.f0
  have hF1 : 0 < dF Y 1 := H.f1
  have hF4 : 0 < dF Y 4 := H.f4
  have hF6 : 0 < dF Y 6 := H.f6
  have hr : 0 < Y 3 2 := H.p32
  have hc : 0 < Y 4 2 := H.p42
  have hf : 0 < Y 5 2 := H.p52
  have hd1 : 0 < dotp (rhoT3 Y) (rhoT3 Y) := dotp_pos0 _ (by
    show dF Y 1 ≠ 0
    exact hF1.ne')
  have hy : ∀ i : Fin 1, True := fun _ => trivial
  refine mem_closure_cellSet_dir (d := dirT3 Y) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- E02 v1 (tie)
    have h0 : (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, rhoT3 Y]).det = 0 := by chk3
    have hd : (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, dirT3 Y]).det = dotp (rhoT3 Y) (rhoT3 Y) := by
      rw [det_eq_dot]; exact (dirlem _ _ _ (rhoT3_eq Y H)).2
    exact Or.inr ⟨h0, lt_of_lt_of_eq hd1 hd.symm⟩
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, rhoT3 Y]).det = Y 3 2 * dF Y 0 := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hr hF0) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 4 - Y 0, rhoT3 Y]).det = Y 4 2 * dF Y 0 := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hc hF0) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, rhoT3 Y]).det = Y 5 2 * dF Y 0 := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hf hF0) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, rhoT3 Y]).det = dF Y 0 := by chk3
    exact Or.inl (lt_of_lt_of_eq hF0 h.symm)
  · -- E23
    have h : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, rhoT3 Y]).det = Y 3 2 * dF Y 0 := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hr hF0) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, rhoT3 Y]).det = Y 3 2 * dF Y 1 := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hr hF1) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, rhoT3 Y]).det = Y 3 2 * dF Y 4 := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hr hF4) h.symm)
  · -- E23 v5 (tie)
    have h0 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, rhoT3 Y]).det = 0 := by chk3
    have hd : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, dirT3 Y]).det = dotp (rhoT3 Y) (rhoT3 Y) := by
      rw [det_eq_dot]; exact (dirlem _ _ _ (rhoT3_eq Y H)).1
    exact Or.inr ⟨h0, lt_of_lt_of_eq hd1 hd.symm⟩
  · have h : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, rhoT3 Y]).det = Y 3 2 * dF Y 6 := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hr hF6) h.symm)
  · -- E34
    have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, rhoT3 Y]).det =
        Y 4 2 * dF Y 0 + Y 3 2 * (dF Y 4 - dF Y 0) := by chk3
    exact Or.inl (lt_of_lt_of_eq h3 h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rhoT3 Y]).det =
        (Y 4 2 - Y 3 2) * dF Y 1 + Y 3 2 * dF Y 4 := by chk3
    exact Or.inl (lt_of_lt_of_eq h4 h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, rhoT3 Y]).det = Y 3 2 * dF Y 4 := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hr hF4) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, rhoT3 Y]).det = dF Y 4 * (Y 3 2 - Y 5 2) := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF4 (sub_pos.mpr h6)) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, rhoT3 Y]).det =
        (Y 4 2 - Y 3 2) * dF Y 6 + dF Y 4 * (Y 3 2 - 1) := by chk3
    exact Or.inl (lt_of_lt_of_eq h5 h.symm)
  · -- E40
    have h : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, rhoT3 Y]).det = Y 4 2 * (dF Y 0 - dF Y 1) := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hc (sub_pos.mpr h1)) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, rhoT3 Y]).det = Y 4 2 * dF Y 0 := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hc hF0) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, rhoT3 Y]).det =
        Y 4 2 * dF Y 0 + Y 3 2 * (dF Y 4 - dF Y 0) := by chk3
    exact Or.inl (lt_of_lt_of_eq h3 h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rhoT3 Y]).det * Y 3 2 =
        (Y 3 2 - Y 5 2) * Y 4 2 * dF Y 0 + Y 5 2 * (Y 4 2 * dF Y 0 + Y 3 2 * (dF Y 4 - dF Y 0)) := by chk3
    have hp : 0 < (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rhoT3 Y]).det * Y 3 2 := by
      rw [h]
      have := mul_pos (mul_pos (sub_pos.mpr h6) hc) hF0
      have := mul_pos hf h3
      linarith
    exact Or.inl ((mul_pos_iff_of_pos_right hr).mp hp)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rhoT3 Y]).det =
        A4 Y * dF Y 0 - (-dBk Y 2) * dF Y 1 := by chk3
    exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)

theorem c0234t_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (h1 : dF Y 1 < dF Y 0) (h2 : (-dBk Y 2) * dF Y 1 < A4 Y * dF Y 0)
    (h3 : 0 < Y 4 2 * dF Y 0 + Y 3 2 * (dF Y 4 - dF Y 0))
    (h4 : 0 < (Y 4 2 - Y 3 2) * dF Y 1 + Y 3 2 * dF Y 4)
    (h5 : 0 < (Y 4 2 - Y 3 2) * dF Y 6 + dF Y 4 * (Y 3 2 - 1))
    (h6 : Y 5 2 < Y 3 2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 4)) ⬝ᵥ rhoT3 Y := by
  obtain ⟨hq₀, hρ⟩ := rhoT3_mem H h1 h2 h3 h4 h5 h6
  have hσ := HeadRowsC0234.sigma4_mem H hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (HeadRowsC0234.y0234 Y)
    (HeadRowsC0234.y_inj H) (Finset.univ.image Y) HeadRowsC0234.y_mem hρ hσ hlt)

/-! ## Row (6) -/

set_option maxHeartbeats 8000000 in
theorem rhoT6_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hD : 0 < D5d Y) (hd1 : Y 5 0 < 1)
    (ha : Y 3 0 * (mc6 Y - dA2 Y) < Y 4 0 * (mc6 Y - dF Y 0))
    (hb : 0 < dA2 Y + (Y 4 0 - 1) * Y 5 2)
    (hc' : 0 < (Y 4 0 - Y 5 0) * mc6 Y + Y 5 0 * dA2 Y)
    (he : 0 < A4 Y * D5d Y - Y 4 1 * Y 5 2) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0264 Y)) ∧
      rhoT6 Y ∈ closure (cellSet (Finset.univ.image Y) (y0264 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hF0 : 0 < dF Y 0 := H.f0
  have ha2 : 0 < dA2 Y := H.a2
  have hm : 0 < mc6 Y := by
    have := H.c6
    have h : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det = -mc6 Y := by chk3
    linarith
  have hf : 0 < Y 5 2 := H.p52
  have hpd : 0 < Y 5 0 := H.p50
  have hpa : 0 < Y 4 0 := H.p40
  have hpp : 0 < Y 3 0 := H.p30
  have hdd : 0 < dotp (rhoT6 Y) (rhoT6 Y) := dotp_pos2 _ (by
    show Y 5 2 ≠ 0
    exact hf.ne')
  refine mem_closure_cellSet_dir (d := dirT6 Y) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- E02 v1
    have h : (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, rhoT6 Y]).det = Y 5 2 := by chk3
    exact Or.inl (lt_of_lt_of_eq hf h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, rhoT6 Y]).det = dF Y 0 := by chk3
    exact Or.inl (lt_of_lt_of_eq hF0 h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 4 - Y 0, rhoT6 Y]).det = dA2 Y := by chk3
    exact Or.inl (lt_of_lt_of_eq ha2 h.symm)
  · -- E02 v5 tie
    have h0 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, rhoT6 Y]).det = 0 := by chk3
    have hd : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, dirT6 Y]).det = dotp (rhoT6 Y) (rhoT6 Y) := by
      rw [det_eq_dot]; exact (dirlem _ _ _ (rhoT6_eq Y H)).2
    exact Or.inr ⟨h0, lt_of_lt_of_eq hdd hd.symm⟩
  · have h : (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, rhoT6 Y]).det = mc6 Y := by chk3
    exact Or.inl (lt_of_lt_of_eq hm h.symm)
  · -- E26 v0
    have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, rhoT6 Y]).det = mc6 Y := by chk3
    exact Or.inl (lt_of_lt_of_eq hm h.symm)
  · -- E26 v1 tie
    have h0 : (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, rhoT6 Y]).det = 0 := by chk3
    have hd : (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, dirT6 Y]).det = dotp (rhoT6 Y) (rhoT6 Y) := by
      rw [det_eq_dot]; exact (dirlem _ _ _ (rhoT6_eq Y H)).1
    exact Or.inr ⟨h0, lt_of_lt_of_eq hdd hd.symm⟩
  · have h : (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, rhoT6 Y]).det = Y 3 0 * mc6 Y := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hpp hm) h.symm)
  · have h : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, rhoT6 Y]).det = Y 4 0 * mc6 Y := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hpa hm) h.symm)
  · have h : (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, rhoT6 Y]).det = Y 5 0 * mc6 Y := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hpd hm) h.symm)
  · -- E64
    have h : (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, rhoT6 Y]).det = A4 Y * D5d Y - Y 4 1 * Y 5 2 := by chk3
    exact Or.inl (lt_of_lt_of_eq he h.symm)
  · have h : (Matrix.of ![Y 4 - Y 6, Y 1 - Y 6, rhoT6 Y]).det = Y 4 0 * D5d Y := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hpa hD) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 6, Y 2 - Y 6, rhoT6 Y]).det = Y 4 0 * mc6 Y := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos hpa hm) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, rhoT6 Y]).det =
        Y 4 0 * (mc6 Y - dF Y 0) - Y 3 0 * (mc6 Y - dA2 Y) := by chk3
    exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 6, Y 5 - Y 6, rhoT6 Y]).det =
        (Y 4 0 - Y 5 0) * mc6 Y + Y 5 0 * dA2 Y := by chk3
    exact Or.inl (lt_of_lt_of_eq hc' h.symm)
  · -- E40
    have h : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, rhoT6 Y]).det = dA2 Y + (Y 4 0 - 1) * Y 5 2 := by chk3
    exact Or.inl (lt_of_lt_of_eq hb h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, rhoT6 Y]).det = dA2 Y := by chk3
    exact Or.inl (lt_of_lt_of_eq ha2 h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, rhoT6 Y]).det = t * dA2 Y * (1 - Y 5 0) := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos H.ht ha2) (sub_pos.mpr hd1)) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rhoT6 Y]).det = dA2 Y * (1 - Y 5 0) := by chk3
    exact Or.inl (lt_of_lt_of_eq (mul_pos ha2 (sub_pos.mpr hd1)) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rhoT6 Y]).det = A4 Y * D5d Y - Y 4 1 * Y 5 2 := by chk3
    exact Or.inl (lt_of_lt_of_eq he h.symm)

theorem c0264t_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hD : 0 < D5d Y) (hd1 : Y 5 0 < 1)
    (ha : Y 3 0 * (mc6 Y - dA2 Y) < Y 4 0 * (mc6 Y - dF Y 0))
    (hb : 0 < dA2 Y + (Y 4 0 - 1) * Y 5 2)
    (hc' : 0 < (Y 4 0 - Y 5 0) * mc6 Y + Y 5 0 * dA2 Y)
    (he : 0 < A4 Y * D5d Y - Y 4 1 * Y 5 2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 4 - Y 6)) ⬝ᵥ rhoT6 Y := by
  obtain ⟨hq₀, hρ⟩ := rhoT6_mem H hD hd1 ha hb hc' he
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hσ := sig0264 H hq₀ (Y 4 - Y 6)
    (by have h : (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, Y 4 - Y 6]).det = -dBk Y 2 := by chk3
        rw [h]; exact (neg_pos.mpr H.b2).le)
    (by have h : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, Y 4 - Y 6]).det = 0 := by chk3
        rw [h])
    (by have h : (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, Y 4 - Y 6]).det = 0 := by chk3
        rw [h])
    (by have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 4 - Y 6]).det = -dBk Y 2 := by chk3
        rw [h]; exact (neg_pos.mpr H.b2).le)
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0264 Y)
    (y0264_inj H) (Finset.univ.image Y) y0264_mem hρ hσ hlt)

/-! ## Satisfiable instance: tail shape s205M205_002687 of tail_sel.lines (s = 11297/100000,
t = 1231073/1000000); all literals of rows (3) and (6) hold strictly. -/
noncomputable def YS : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![164534199503/200000000000, 2345051501787/1000000000000, 451588130461/1000000000000],
    ![639599/500000, 21823/500000, 143229/125000],
    ![166067/200000, 1900879/1000000, 261677/1000000], ![0, 0, 1]]

lemma facts_exS : Facts YS (11297/100000) (1231073/1000000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [YS] <;> (try norm_num))
  | (simp [YS, Matrix.det_fin_three]; try norm_num)

lemma lits3_exS :
    dF YS 1 < dF YS 0 ∧ (-dBk YS 2) * dF YS 1 < A4 YS * dF YS 0 ∧
    0 < YS 4 2 * dF YS 0 + YS 3 2 * (dF YS 4 - dF YS 0) ∧
    0 < (YS 4 2 - YS 3 2) * dF YS 1 + YS 3 2 * dF YS 4 ∧
    0 < (YS 4 2 - YS 3 2) * dF YS 6 + dF YS 4 * (YS 3 2 - 1) ∧ YS 5 2 < YS 3 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [YS, dF, dBk, A4, Matrix.det_fin_three] <;> norm_num

lemma lits6_exS :
    0 < D5d YS ∧ YS 5 0 < 1 ∧
    YS 3 0 * (mc6 YS - dA2 YS) < YS 4 0 * (mc6 YS - dF YS 0) ∧
    0 < dA2 YS + (YS 4 0 - 1) * YS 5 2 ∧
    0 < (YS 4 0 - YS 5 0) * mc6 YS + YS 5 0 * dA2 YS ∧
    0 < A4 YS * D5d YS - YS 4 1 * YS 5 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [YS, dF, dA2, mc6, D5d, A4, Matrix.det_fin_three] <;> norm_num

/-- row (4) hypotheses: the instance `Yex4` of `TailRowsEG`. -/
lemma lits4_ex : Facts Yex4 1 (3/2) ∧ 1 < (3/2 : ℝ) ∧ dg Yex4 < 0 ∧ dF Yex4 4 < dF Yex4 6 ∧
    dA6 Yex4 < -dBk Yex4 2 ∧
    0 < dF Yex4 6 * (e0d Yex4 - Yex4 4 1) - e0d Yex4 * dF Yex4 1 ∧
    0 < dA6 Yex4 * (dF Yex4 1 - dF Yex4 0) + Yex4 4 1 * dF Yex4 0 :=
  ⟨facts_ex4, lits_ex4⟩

end Minimality.TailRowsB
