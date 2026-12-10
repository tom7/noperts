import Minimality.HeadRowsB
import Minimality.NotFacetBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.HeadRowsC01635

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE Minimality.HeadRowsC0234 Minimality.HeadRowsB

def dF (Y : Fin 7 → Fin 3 → ℝ) (k : Fin 7) : ℝ :=
  (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y k - Y 2]).det * (-1)
def cC6 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det

def cr3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
def dotp (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma det_eq_dot (u w d : Fin 3 → ℝ) :
    (Matrix.of ![u, w, d]).det = dotp (cr3 u w) d := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, cr3, dotp]; ring

/-- direction `d = n2 x r + r x n1` (`r = n1 x n2`) has `n1 . d = n2 . d = |r|^2`. -/
lemma dirlem (n1 n2 : Fin 3 → ℝ) :
    dotp n1 (cr3 n2 (cr3 n1 n2) + cr3 (cr3 n1 n2) n1) = dotp (cr3 n1 n2) (cr3 n1 n2) ∧
    dotp n2 (cr3 n2 (cr3 n1 n2) + cr3 (cr3 n1 n2) n1) = dotp (cr3 n1 n2) (cr3 n1 n2) := by
  simp only [dotp, cr3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> ring

lemma dotp_pos (r : Fin 3 → ℝ) (h : r 1 ≠ 0) : 0 < dotp r r := by
  unfold dotp; nlinarith [sq_pos_of_ne_zero h, sq_nonneg (r 0), sq_nonneg (r 2)]

lemma zc5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

def y01635 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 5 → Fin 3 → ℝ := ![Y 0, Y 1, Y 6, Y 3, Y 5]

lemma y5_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : Function.Injective (y01635 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc5 i
  have hj := zc5 j
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y01635] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y5_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 5, y01635 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

set_option hygiene false in
macro "chk5" : tactic => `(tactic| (
  simp only [dF, cC6, dA2, dA6, dB2, dB5, dg, dH0, dH4, dH5, dE0, cr3, dotp, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
    Pi.add_apply, H.hY0, H.hY1, H.hY2, H.hY6]
  try simp only [e30, e31, e32]
  ring))

lemma sigma_helper5 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y01635 Y)) (σ : Fin 3 → ℝ)
    (h0 : 0 ≤ (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, σ]).det)
    (h1 : 0 ≤ (Matrix.of ![Y 6 - Y 1, Y 3 - Y 1, σ]).det)
    (h2 : 0 ≤ (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, σ]).det)
    (h3 : 0 ≤ (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, σ]).det)
    (h4 : 0 ≤ (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, σ]).det) :
    σ ∈ closure (convSet (y01635 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y5_inj H) y5_mem hq₀) fun i => ?_
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · dsimp [omega]; exact h0
  · dsimp [omega]; exact h1
  · dsimp [omega]; exact h2
  · dsimp [omega]; exact h3
  · dsimp [omega]; exact h4

/-- sigma = x5 - x0 lies in the closed conv cone; the only literal is `0 <= p e - q (d - 1)`. -/
theorem sigma5_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y01635 Y))
    (hconv : 0 ≤ Y 3 0 * Y 5 1 - Y 3 1 * (Y 5 0 - 1)) :
    (Y 5 - Y 0) ∈ closure (convSet (y01635 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  refine sigma_helper5 H hq₀ _ ?_ ?_ ?_ ?_ ?_
  · have h : (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det = Y 5 1 := by chk5
    rw [h]; exact H.p51.le
  · have h : (Matrix.of ![Y 6 - Y 1, Y 3 - Y 1, Y 5 - Y 0]).det =
        Y 3 0 * Y 5 1 - Y 3 1 * (Y 5 0 - 1) := by chk5
    rw [h]; exact hconv
  · have h : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, Y 5 - Y 0]).det = s * dA6 Y := by chk5
    rw [h]; exact (mul_pos H.hs H.a6).le
  · have h : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 5 - Y 0]).det = 0 := by chk5
    exact h.ge
  · have h : (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, Y 5 - Y 0]).det = 0 := by chk5
    exact h.ge

/-! ## Row (1): rho = x2 - x3 -/

def nA1 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 3 - Y 6) (Y 2 - Y 6)
def nB1 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 5 - Y 3) (Y 2 - Y 3)
def dir1 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cr3 (nB1 Y) (cr3 (nA1 Y) (nB1 Y)) + cr3 (cr3 (nA1 Y) (nB1 Y)) (nA1 Y)

lemma r1_comp {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    cr3 (nA1 Y) (nB1 Y) 1 = dH5 Y * (1 - Y 3 1) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  simp only [nA1, nB1, dir1, cr3, dH5]
  chk5

set_option maxHeartbeats 8000000 in
theorem rho1_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq : Y 3 1 < 1) (hd : dH5 Y ≤ dH0 Y) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y01635 Y)) ∧
      (Y 2 - Y 3) ∈ closure (cellSet (Finset.univ.image Y) (y01635 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hd0 : 0 < dH0 Y := H.d0
  have hd4 : 0 < dH4 Y := H.d4
  have hd5 : 0 < dH5 Y := H.d5
  have ha2 : 0 < dA2 Y := H.a2
  have hf0 : 0 < dF Y 0 := H.f0
  have hf1 : 0 < dF Y 1 := H.f1
  have hf4 : 0 < dF Y 4 := H.f4
  have hf6 : 0 < dF Y 6 := H.f6
  have hq' : 0 < 1 - Y 3 1 := by linarith
  have hdirpos : 0 < dotp (cr3 (nA1 Y) (nB1 Y)) (cr3 (nA1 Y) (nB1 Y)) :=
    dotp_pos _ (by rw [r1_comp H]; exact (mul_pos hd5 hq').ne')
  refine mem_closure_cellSet_dir (d := dir1 Y) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc5 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- edge 01
    have h : (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, Y 2 - Y 3]).det = Y 3 2 := by chk5
    exact Or.inl (lt_of_lt_of_eq H.p32 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 0, Y 3 - Y 0, Y 2 - Y 3]).det = Y 3 2 := by chk5
    exact Or.inl (lt_of_lt_of_eq H.p32 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 0, Y 4 - Y 0, Y 2 - Y 3]).det =
        Y 3 2 * Y 4 1 + (1 - Y 3 1) * Y 4 2 := by chk5
    exact Or.inl (lt_of_lt_of_eq (by nlinarith [mul_pos H.p32 H.p41, mul_pos hq' H.p42]) h.symm)
  · have h : (Matrix.of ![Y 1 - Y 0, Y 5 - Y 0, Y 2 - Y 3]).det =
        Y 3 2 * Y 5 1 + (1 - Y 3 1) * Y 5 2 := by chk5
    exact Or.inl (lt_of_lt_of_eq (by nlinarith [mul_pos H.p32 H.p51, mul_pos hq' H.p52]) h.symm)
  · have h : (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, Y 2 - Y 3]).det = 1 - Y 3 1 := by chk5
    exact Or.inl (lt_of_lt_of_eq hq' h.symm)
  · -- edge 16
    have h : (Matrix.of ![Y 6 - Y 1, Y 0 - Y 1, Y 2 - Y 3]).det = 1 - Y 3 1 := by chk5
    exact Or.inl (lt_of_lt_of_eq hq' h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 2 - Y 1, Y 2 - Y 3]).det = Y 3 0 := by chk5
    exact Or.inl (lt_of_lt_of_eq H.p30 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 3 - Y 1, Y 2 - Y 3]).det = Y 3 0 := by chk5
    exact Or.inl (lt_of_lt_of_eq H.p30 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 4 - Y 1, Y 2 - Y 3]).det =
        (1 - Y 3 1) * Y 4 0 + Y 3 0 * Y 4 1 := by chk5
    exact Or.inl (lt_of_lt_of_eq (by nlinarith [mul_pos hq' H.p40, mul_pos H.p30 H.p41]) h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 5 - Y 1, Y 2 - Y 3]).det =
        (1 - Y 3 1) * Y 5 0 + Y 3 0 * Y 5 1 := by chk5
    exact Or.inl (lt_of_lt_of_eq (by nlinarith [mul_pos hq' H.p50, mul_pos H.p30 H.p51]) h.symm)
  · -- edge 63
    have h : (Matrix.of ![Y 3 - Y 6, Y 0 - Y 6, Y 2 - Y 3]).det = dH0 Y := by chk5
    exact Or.inl (lt_of_lt_of_eq hd0 h.symm)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 1 - Y 6, Y 2 - Y 3]).det = Y 3 0 := by chk5
    exact Or.inl (lt_of_lt_of_eq H.p30 h.symm)
  · have h0 : (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6, Y 2 - Y 3]).det = 0 := by chk5
    have h : (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6, dir1 Y]).det =
        dotp (cr3 (nA1 Y) (nB1 Y)) (cr3 (nA1 Y) (nB1 Y)) := by
      rw [det_eq_dot]; exact (dirlem (nA1 Y) (nB1 Y)).1
    exact Or.inr ⟨h0, lt_of_lt_of_eq hdirpos h.symm⟩
  · have h : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 2 - Y 3]).det = dH4 Y := by chk5
    exact Or.inl (lt_of_lt_of_eq hd4 h.symm)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, Y 2 - Y 3]).det = dH5 Y := by chk5
    exact Or.inl (lt_of_lt_of_eq hd5 h.symm)
  · -- edge 35
    have h : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 2 - Y 3]).det = dF Y 0 := by chk5
    exact Or.inl (lt_of_lt_of_eq hf0 h.symm)
  · have h : (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, Y 2 - Y 3]).det = dF Y 1 := by chk5
    exact Or.inl (lt_of_lt_of_eq hf1 h.symm)
  · have h0 : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, Y 2 - Y 3]).det = 0 := by chk5
    have h : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, dir1 Y]).det =
        dotp (cr3 (nA1 Y) (nB1 Y)) (cr3 (nA1 Y) (nB1 Y)) := by
      rw [det_eq_dot]; exact (dirlem (nA1 Y) (nB1 Y)).2
    exact Or.inr ⟨h0, lt_of_lt_of_eq hdirpos h.symm⟩
  · have h : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, Y 2 - Y 3]).det = dF Y 4 := by chk5
    exact Or.inl (lt_of_lt_of_eq hf4 h.symm)
  · have h : (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, Y 2 - Y 3]).det = dH5 Y := by chk5
    exact Or.inl (lt_of_lt_of_eq hd5 h.symm)
  · -- edge 50
    have h : (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, Y 2 - Y 3]).det =
        Y 5 1 * Y 3 2 + Y 5 2 * (1 - Y 3 1) := by chk5
    exact Or.inl (lt_of_lt_of_eq (by nlinarith [mul_pos H.p51 H.p32, mul_pos H.p52 hq']) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 2 - Y 3]).det = dF Y 0 := by chk5
    exact Or.inl (lt_of_lt_of_eq hf0 h.symm)
  · have h : (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 2 - Y 3]).det = dF Y 0 := by chk5
    exact Or.inl (lt_of_lt_of_eq hf0 h.symm)
  · have h : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 2 - Y 3]).det = dA2 Y := by chk5
    exact Or.inl (lt_of_lt_of_eq ha2 h.symm)
  · have h : (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 2 - Y 3]).det = (dH0 Y - dH5 Y) + dF Y 0 := by chk5
    exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)

/-- Row (1) (Carbon A237 (1)): conv-pair on `(x0, x1, x6, x3, x5)`, rho = x2 - x3 (= n_H x n_G / d5),
sigma = x5 - x0.  Strict: `q < 1`.  Non-strict: `d5 <= d0` (from NotFacetBundle) and the conv literal
`q (d - 1) <= p e`. -/
theorem c01635a_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq : Y 3 1 < 1) (hd : dH5 Y ≤ dH0 Y)
    (hconv : Y 3 1 * (Y 5 0 - 1) ≤ Y 3 0 * Y 5 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 5 - Y 0)) ⬝ᵥ (Y 2 - Y 3) := by
  obtain ⟨hq₀, hρ⟩ := rho1_mem H hq hd
  have hσ := sigma5_mem H hq₀ (by linarith)
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (y01635 Y)
    (y5_inj H) (Finset.univ.image Y) y5_mem hρ hσ hlt)

/-! ## Row (5): rho = x2 - x0 -/

def nA5 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 1 - Y 0) (Y 2 - Y 0)
def nB5 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 0 - Y 5) (Y 2 - Y 5)
def dir5 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cr3 (nB5 Y) (cr3 (nA5 Y) (nB5 Y)) + cr3 (cr3 (nA5 Y) (nB5 Y)) (nA5 Y)

lemma r5_comp {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    cr3 (nA5 Y) (nB5 Y) 1 = - Y 5 2 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  simp only [nA5, nB5, dir5, cr3]
  chk5

set_option maxHeartbeats 8000000 in
theorem rho5_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (L1 : (Y 4 2 - 1) * (Y 3 0 + Y 3 1) < (Y 3 2 - 1) * (Y 4 0 + Y 4 1))
    (L2 : (Y 5 2 - 1) * (Y 3 0 + Y 3 1) < (Y 3 2 - 1) * (Y 5 0 + Y 5 1))
    (L3 : Y 5 2 * (Y 3 0 + Y 3 1) < Y 3 2 * (Y 5 0 + Y 5 1)) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y01635 Y)) ∧
      (Y 2 - Y 0) ∈ closure (cellSet (Finset.univ.image Y) (y01635 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hd0 : 0 < dH0 Y := H.d0
  have ha2 : 0 < dA2 Y := H.a2
  have hf0 : 0 < dF Y 0 := H.f0
  have hf4 : 0 < dF Y 4 := H.f4
  have hc6 : 0 < -cC6 Y := neg_pos.mpr H.c6
  have hdirpos : 0 < dotp (cr3 (nA5 Y) (nB5 Y)) (cr3 (nA5 Y) (nB5 Y)) :=
    dotp_pos _ (by rw [r5_comp H]; exact (neg_ne_zero.mpr H.p52.ne'))
  refine mem_closure_cellSet_dir (d := dir5 Y) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc5 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- edge 01
    have h0 : (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, Y 2 - Y 0]).det = 0 := by chk5
    have h : (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, dir5 Y]).det =
        dotp (cr3 (nA5 Y) (nB5 Y)) (cr3 (nA5 Y) (nB5 Y)) := by
      rw [det_eq_dot]; exact (dirlem (nA5 Y) (nB5 Y)).1
    exact Or.inr ⟨h0, lt_of_lt_of_eq hdirpos h.symm⟩
  · have h : (Matrix.of ![Y 1 - Y 0, Y 3 - Y 0, Y 2 - Y 0]).det = Y 3 2 := by chk5
    exact Or.inl (lt_of_lt_of_eq H.p32 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 0, Y 4 - Y 0, Y 2 - Y 0]).det = Y 4 2 := by chk5
    exact Or.inl (lt_of_lt_of_eq H.p42 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det = Y 5 2 := by chk5
    exact Or.inl (lt_of_lt_of_eq H.p52 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det = 1 := by chk5
    exact Or.inl (lt_of_lt_of_eq one_pos h.symm)
  · -- edge 16
    have h : (Matrix.of ![Y 6 - Y 1, Y 0 - Y 1, Y 2 - Y 0]).det = 1 := by chk5
    exact Or.inl (lt_of_lt_of_eq one_pos h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 2 - Y 1, Y 2 - Y 0]).det = 1 := by chk5
    exact Or.inl (lt_of_lt_of_eq one_pos h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 3 - Y 1, Y 2 - Y 0]).det = Y 3 0 + Y 3 1 := by chk5
    exact Or.inl (lt_of_lt_of_eq (add_pos H.p30 H.p31) h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 4 - Y 1, Y 2 - Y 0]).det = Y 4 0 + Y 4 1 := by chk5
    exact Or.inl (lt_of_lt_of_eq (add_pos H.p40 H.p41) h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 5 - Y 1, Y 2 - Y 0]).det = Y 5 0 + Y 5 1 := by chk5
    exact Or.inl (lt_of_lt_of_eq (add_pos H.p50 H.p51) h.symm)
  · -- edge 63
    have h : (Matrix.of ![Y 3 - Y 6, Y 0 - Y 6, Y 2 - Y 0]).det = dH0 Y := by chk5
    exact Or.inl (lt_of_lt_of_eq hd0 h.symm)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 1 - Y 6, Y 2 - Y 0]).det = Y 3 0 + Y 3 1 := by chk5
    exact Or.inl (lt_of_lt_of_eq (add_pos H.p30 H.p31) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6, Y 2 - Y 0]).det = dH0 Y := by chk5
    exact Or.inl (lt_of_lt_of_eq hd0 h.symm)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 2 - Y 0]).det =
        (Y 3 2 - 1) * (Y 4 0 + Y 4 1) - (Y 4 2 - 1) * (Y 3 0 + Y 3 1) := by chk5
    exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, Y 2 - Y 0]).det =
        (Y 3 2 - 1) * (Y 5 0 + Y 5 1) - (Y 5 2 - 1) * (Y 3 0 + Y 3 1) := by chk5
    exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)
  · -- edge 35
    have h : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 2 - Y 0]).det = dF Y 0 := by chk5
    exact Or.inl (lt_of_lt_of_eq hf0 h.symm)
  · have h : (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, Y 2 - Y 0]).det =
        Y 3 2 * (Y 5 0 + Y 5 1) - Y 5 2 * (Y 3 0 + Y 3 1) := by chk5
    exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)
  · have h : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, Y 2 - Y 0]).det = dF Y 0 := by chk5
    exact Or.inl (lt_of_lt_of_eq hf0 h.symm)
  · have h : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, Y 2 - Y 0]).det = dF Y 4 := by chk5
    exact Or.inl (lt_of_lt_of_eq hf4 h.symm)
  · have h : (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, Y 2 - Y 0]).det =
        (Y 3 2 - 1) * (Y 5 0 + Y 5 1) - (Y 5 2 - 1) * (Y 3 0 + Y 3 1) := by chk5
    exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)
  · -- edge 50
    have h : (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, Y 2 - Y 0]).det = Y 5 2 := by chk5
    exact Or.inl (lt_of_lt_of_eq H.p52 h.symm)
  · have h0 : (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 2 - Y 0]).det = 0 := by chk5
    have h : (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, dir5 Y]).det =
        dotp (cr3 (nA5 Y) (nB5 Y)) (cr3 (nA5 Y) (nB5 Y)) := by
      rw [det_eq_dot]; exact (dirlem (nA5 Y) (nB5 Y)).2
    exact Or.inr ⟨h0, lt_of_lt_of_eq hdirpos h.symm⟩
  · have h : (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 2 - Y 0]).det = dF Y 0 := by chk5
    exact Or.inl (lt_of_lt_of_eq hf0 h.symm)
  · have h : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 2 - Y 0]).det = dA2 Y := by chk5
    exact Or.inl (lt_of_lt_of_eq ha2 h.symm)
  · have h : (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 2 - Y 0]).det = -cC6 Y := by chk5
    exact Or.inl (lt_of_lt_of_eq hc6 h.symm)

/-- Row (5) (Carbon A237 (5)): conv-pair on `(x0, x1, x6, x3, x5)`, rho = x2 - x0 (= n_012 x n_C / f),
sigma = x5 - x0.  Strict: the three cell literals L1-L3.  Non-strict: the conv literal. -/
theorem c01635b_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (L1 : (Y 4 2 - 1) * (Y 3 0 + Y 3 1) < (Y 3 2 - 1) * (Y 4 0 + Y 4 1))
    (L2 : (Y 5 2 - 1) * (Y 3 0 + Y 3 1) < (Y 3 2 - 1) * (Y 5 0 + Y 5 1))
    (L3 : Y 5 2 * (Y 3 0 + Y 3 1) < Y 3 2 * (Y 5 0 + Y 5 1))
    (hconv : Y 3 1 * (Y 5 0 - 1) ≤ Y 3 0 * Y 5 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 5 - Y 0)) ⬝ᵥ (Y 2 - Y 0) := by
  obtain ⟨hq₀, hρ⟩ := rho5_mem H L1 L2 L3
  have hσ := sigma5_mem H hq₀ (by linarith)
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (y01635 Y)
    (y5_inj H) (Finset.univ.image Y) y5_mem hρ hσ hlt)

/-! ## Satisfiability at the head shape `Yc` (s208headM16_004885) -/

lemma sat1 :
    Yc 3 1 < 1 ∧ dH5 Yc ≤ dH0 Yc ∧ Yc 3 1 * (Yc 5 0 - 1) ≤ Yc 3 0 * Yc 5 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Yc, dH0, dH5, Matrix.det_fin_three] <;> norm_num

lemma sat5 :
    (Yc 4 2 - 1) * (Yc 3 0 + Yc 3 1) < (Yc 3 2 - 1) * (Yc 4 0 + Yc 4 1) ∧
    (Yc 5 2 - 1) * (Yc 3 0 + Yc 3 1) < (Yc 3 2 - 1) * (Yc 5 0 + Yc 5 1) ∧
    Yc 5 2 * (Yc 3 0 + Yc 3 1) < Yc 3 2 * (Yc 5 0 + Yc 5 1) ∧
    Yc 3 1 * (Yc 5 0 - 1) ≤ Yc 3 0 * Yc 5 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Yc] <;> norm_num

end Minimality.HeadRowsC01635
