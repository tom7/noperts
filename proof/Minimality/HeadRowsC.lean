module

public import Minimality.RowC01234N
public import Minimality.HeadRowsB

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.HeadRowsC

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE
  Minimality.TailFlipFacet Minimality.TailALFlip Minimality.RowC01234N Minimality.HeadRowsC0234
  Minimality.HeadRowsB

def dot3 (u w : Fin 3 → ℝ) : ℝ := u 0 * w 0 + u 1 * w 1 + u 2 * w 2

macro "dtt" H:term : tactic =>
  `(tactic| (try rw [h3_of $H]
             simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, ($H).hY0, ($H).hY1, ($H).hY2, ($H).hY6]; ring))

/-! ## Item (2): cycle (0,1,6,3,4) -/

def y01634 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 5 → Fin 3 → ℝ := ![Y 0, Y 1, Y 6, Y 3, Y 4]

lemma y01634_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y01634 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc5 i
  have hj := zc5 j
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y01634] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y01634_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 5, y01634 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

def nD2 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (Y 3 - Y 2) (Y 6 - Y 2)
def nH2 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (Y 4 - Y 0) (Y 5 - Y 0)
def dd244 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (nD2 Y - nH2 Y) (rho244 Y)
def R244 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := dot3 (rho244 Y) (rho244 Y)

lemma keyG (a b : Fin 3 → ℝ) :
    dot3 a (cr244 (a - b) (cr244 a b)) = - dot3 (cr244 a b) (cr244 a b) ∧
    dot3 b (cr244 (a - b) (cr244 a b)) = - dot3 (cr244 a b) (cr244 a b) := by
  unfold dot3 cr244
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> ring

lemma key2 (Y : Fin 7 → Fin 3 → ℝ) :
    dot3 (nD2 Y) (dd244 Y) = - R244 Y ∧ dot3 (nH2 Y) (dd244 Y) = - R244 Y :=
  keyG (nD2 Y) (nH2 Y)

lemma R244_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hLam : 0 < Lam244 Y) :
    0 < R244 Y := by
  have h1 := rho_y H
  unfold R244 dot3
  rw [h1]; nlinarith [sq_nonneg (rho244 Y 0), sq_nonneg (rho244 Y 2), mul_pos hLam hLam]

lemma L1 (Y : Fin 7 → Fin 3 → ℝ) (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6, w]).det = - dot3 (nD2 Y) w := by
  unfold nD2 dot3 cr244
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply]; ring

lemma L2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, w]).det = - t * dot3 (nH2 Y) w := by
  unfold nH2 dot3 cr244; dtt H

lemma L3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, w]).det = - (s + t - 1) * dot3 (nH2 Y) w := by
  unfold nH2 dot3 cr244; dtt H

lemma L4 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, w]).det = - t * dot3 (nH2 Y) w := by
  unfold nH2 dot3 cr244; dtt H

lemma L5 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, w]).det = - dot3 (nH2 Y) w := by
  unfold nH2 dot3 cr244; dtt H

theorem id164 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (dD Y 6 - dD Y 1) * (aD Y 4 - aD Y 1) - (aD Y 6 - aD Y 1) * (dD Y 4 - dD Y 1) =
      Y 4 0 * Lam244 Y + Y 4 1 * (Y 3 0 * (aD Y 6 - aD Y 2)) := by
  unfold Lam244 aD dD; dtt H

theorem id165 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (dD Y 6 - dD Y 1) * (aD Y 5 - aD Y 1) - (aD Y 6 - aD Y 1) * (dD Y 5 - dD Y 1) =
      Y 5 0 * Lam244 Y + Y 5 1 * (Y 3 0 * (aD Y 6 - aD Y 2)) := by
  unfold Lam244 aD dD; dtt H

set_option maxHeartbeats 6400000 in
theorem rho_mem_01634 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : 0 < Lam244 Y) (hLam2 : 0 < Lam2_244 Y) (ha : aD Y 2 < aD Y 6) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y01634 Y)) ∧
      rho244 Y ∈ closure (cellSet (Finset.univ.image Y) (y01634 Y)) := by
  have ha1 : 0 < aD Y 1 := H.a1
  have ha2 : 0 < aD Y 2 := H.a2
  have ha6 : 0 < aD Y 6 := H.a6
  have hD0 : 0 < dD Y 0 := H.d0
  have hD1 : 0 < dD Y 1 := H.d1
  have hD4 : 0 < dD Y 4 := H.d4
  have hD5 : 0 < dD Y 5 := H.d5
  have hL : 0 < aD Y 1 * dD Y 0 + aD Y 6 * (dD Y 1 - dD Y 0) := hLam
  have hL2 : 0 < aD Y 1 * dD Y 0 + aD Y 2 * (dD Y 1 - dD Y 0) := hLam2
  have hD40 : dD Y 4 < dD Y 0 := by
    have h := id40 H
    have : 0 < aD Y 1 * (dD Y 0 - dD Y 4) := by
      rw [h]; exact add_pos (mul_pos H.p42 hLam) (mul_pos H.p41 hLam2)
    have := (mul_pos_iff_of_pos_left ha1).mp this; linarith
  have hD50 : dD Y 5 < dD Y 0 := by
    have h := id50 H
    have : 0 < aD Y 1 * (dD Y 0 - dD Y 5) := by
      rw [h]; exact add_pos (mul_pos H.p52 hLam) (mul_pos H.p51 hLam2)
    have := (mul_pos_iff_of_pos_left ha1).mp this; linarith
  have hR := R244_pos H hLam
  obtain ⟨k1, k2⟩ := key2 Y
  have dz1 : (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6, dd244 Y]).det = R244 Y := by rw [L1, k1]; ring
  have dz2 : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, dd244 Y]).det = t * R244 Y := by rw [L2 H, k2]; ring
  have dz3 : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, dd244 Y]).det = (s + t - 1) * R244 Y := by
    rw [L3 H, k2]; ring
  have dz4 : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, dd244 Y]).det = t * R244 Y := by rw [L4 H, k2]; ring
  have dz5 : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, dd244 Y]).det = R244 Y := by rw [L5 H, k2]; ring
  have hy0 : y01634 Y 0 = Y 0 := rfl
  have hy1 : y01634 Y 1 = Y 1 := rfl
  have hy2 : y01634 Y 2 = Y 6 := rfl
  have hy3 : y01634 Y 3 = Y 3 := rfl
  have hy4 : y01634 Y 4 = Y 4 := rfl
  have hy01 : y01634 Y (0 + 1) = Y 1 := rfl
  have hy11 : y01634 Y (1 + 1) = Y 6 := rfl
  have hy21 : y01634 Y (2 + 1) = Y 3 := rfl
  have hy31 : y01634 Y (3 + 1) = Y 4 := rfl
  have hy41 : y01634 Y (4 + 1) = Y 0 := rfl
  refine mem_closure_cellSet_dir (d := dd244 Y) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc5 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  all_goals simp only [hy0, hy1, hy2, hy3, hy4, hy01, hy11, hy21, hy31, hy41]
  all_goals first
    | (left; rw [E_gen Y 0 1 2]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [hL2])
    | (left; rw [E_gen Y 0 1 3]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos ha1 hD0])
    | (left; rw [E_gen Y 0 1 4]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos ha1 (sub_pos.2 hD40)])
    | (left; rw [E_gen Y 0 1 5]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos ha1 (sub_pos.2 hD50)])
    | (left; rw [E_gen Y 0 1 6]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [hL])
    | (left; rw [E_gen Y 1 6 0]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [hL])
    | (left; rw [E_gen Y 1 6 2]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos hD1 (sub_pos.2 ha)])
    | (left; rw [E_gen Y 1 6 3]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos hD1 ha6])
    | (left; rw [E_gen Y 6 3 0]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos ha6 hD0])
    | (left; rw [E_gen Y 6 3 1]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos ha6 hD1])
    | (left; rw [E_gen Y 6 3 4]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos ha6 hD4])
    | (left; rw [E_gen Y 6 3 5]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos ha6 hD5])
    | (left; rw [E_gen Y 3 4 1]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos hD4 ha1])
    | (left; rw [E_gen Y 3 4 2]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos hD4 ha2])
    | (left; rw [E_gen Y 3 4 6]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos hD4 ha6])
    | (left; rw [E_gen Y 4 0 1]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos (sub_pos.2 hD40) ha1])
    | (left; rw [E_gen Y 4 0 2]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos (sub_pos.2 hD40) ha2])
    | (left; rw [E_gen Y 4 0 6]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; nlinarith [mul_pos (sub_pos.2 hD40) ha6])
    | (left; rw [E_gen Y 1 6 4, id164 H]; exact add_pos_of_pos_of_nonneg (mul_pos H.p40 hLam) (mul_nonneg H.p41.le (mul_nonneg H.p30.le (sub_nonneg.2 ha.le))))
    | (left; rw [E_gen Y 1 6 5, id165 H]; exact add_pos_of_pos_of_nonneg (mul_pos H.p50 hLam) (mul_nonneg H.p51.le (mul_nonneg H.p30.le (sub_nonneg.2 ha.le))))
    | (right; refine ⟨?_, ?_⟩
       · rw [E_gen Y 6 3 2]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; ring
       · rw [dz1]; exact hR)
    | (right; refine ⟨?_, ?_⟩
       · rw [E_gen Y 3 4 0]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; ring
       · rw [dz2]; exact mul_pos H.ht hR)
    | (right; refine ⟨?_, ?_⟩
       · rw [E_gen Y 3 4 5]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; ring
       · rw [dz3]; exact mul_pos H.hst hR)
    | (right; refine ⟨?_, ?_⟩
       · rw [E_gen Y 4 0 3]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; ring
       · rw [dz4]; exact mul_pos H.ht hR)
    | (right; refine ⟨?_, ?_⟩
       · rw [E_gen Y 4 0 5]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; ring
       · rw [dz5]; exact hR)

/-- Conv membership helper for the cycle (0,1,6,3,4). -/
lemma sigma_helper01634 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y01634 Y)) (σ : Fin 3 → ℝ)
    (h0 : 0 ≤ (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, σ]).det)
    (h1 : 0 ≤ (Matrix.of ![Y 6 - Y 1, Y 3 - Y 1, σ]).det)
    (h2 : 0 ≤ (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, σ]).det)
    (h3 : 0 ≤ (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, σ]).det)
    (h4 : 0 ≤ (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, σ]).det) :
    σ ∈ closure (convSet (y01634 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y01634_inj H) y01634_mem hq₀) fun i => ?_
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem sigmaA_01634 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y01634 Y))
    (hN : 0 ≤ Y 4 2 * Y 3 1 + Y 4 1 * (1 - Y 3 2)) :
    (Y 3 - Y 6) ∈ closure (convSet (y01634 Y)) := by
  refine sigma_helper01634 H hq₀ _ ?_ ?_ ?_ ?_ ?_
  · have h : (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, Y 3 - Y 6]).det = Y 3 1 := by dtt H
    rw [h]; exact H.p31.le
  · have h : (Matrix.of ![Y 6 - Y 1, Y 3 - Y 1, Y 3 - Y 6]).det = 0 := by dtt H
    exact h.ge
  · have h : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 3 - Y 6]).det = 0 := by dtt H
    exact h.ge
  · have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 3 - Y 6]).det = t * aD Y 6 := by unfold aD; dtt H
    rw [h]; exact (mul_pos H.ht H.a6).le
  · have h : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 3 - Y 6]).det =
        Y 4 2 * Y 3 1 + Y 4 1 * (1 - Y 3 2) := by dtt H
    rw [h]; exact hN

theorem sigmaB_01634 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y01634 Y))
    (hB0 : Y 4 1 ≤ Y 3 1) (hB1 : Y 4 1 * Y 3 0 ≤ Y 4 0 * Y 3 1)
    (hB4 : Y 4 1 * Y 3 2 ≤ Y 4 2 * Y 3 1) :
    (Y 3 - Y 4) ∈ closure (convSet (y01634 Y)) := by
  refine sigma_helper01634 H hq₀ _ ?_ ?_ ?_ ?_ ?_
  · have h : (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, Y 3 - Y 4]).det = Y 3 1 - Y 4 1 := by dtt H
    rw [h]; linarith
  · have h : (Matrix.of ![Y 6 - Y 1, Y 3 - Y 1, Y 3 - Y 4]).det = Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0 := by dtt H
    rw [h]; linarith
  · have h : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 3 - Y 4]).det = 0 := by dtt H
    exact h.ge
  · have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 3 - Y 4]).det = 0 := by dtt H
    exact h.ge
  · have h : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 3 - Y 4]).det =
        Y 4 2 * Y 3 1 - Y 4 1 * Y 3 2 := by dtt H
    rw [h]; linarith

/-- Row c01634a: cycle (0,1,6,3,4), rho = n_D x n_H, sigma = x3 - x6.  Strict: Lam, Lam2, a6 > a2. -/
theorem c01634a_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : 0 < Lam244 Y) (hLam2 : 0 < Lam2_244 Y) (ha : aD Y 2 < aD Y 6)
    (hN : 0 ≤ Y 4 2 * Y 3 1 + Y 4 1 * (1 - Y 3 2))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 6)) ⬝ᵥ rho244 Y := by
  obtain ⟨hq₀, hρ⟩ := rho_mem_01634 H hLam hLam2 ha
  have hσ := sigmaA_01634 H hq₀ hN
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (y01634 Y)
    (y01634_inj H) (Finset.univ.image Y) y01634_mem hρ hσ hlt)

/-- Row c01634b: same rho, sigma = x3 - x4. -/
theorem c01634b_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLam : 0 < Lam244 Y) (hLam2 : 0 < Lam2_244 Y) (ha : aD Y 2 < aD Y 6)
    (hB0 : Y 4 1 ≤ Y 3 1) (hB1 : Y 4 1 * Y 3 0 ≤ Y 4 0 * Y 3 1)
    (hB4 : Y 4 1 * Y 3 2 ≤ Y 4 2 * Y 3 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 4)) ⬝ᵥ rho244 Y := by
  obtain ⟨hq₀, hρ⟩ := rho_mem_01634 H hLam hLam2 ha
  have hσ := sigmaB_01634 H hq₀ hB0 hB1 hB4
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (y01634 Y)
    (y01634_inj H) (Finset.univ.image Y) y01634_mem hρ hσ hlt)

/-! ## Item (7): cycle (0,5,3,6) -/

noncomputable def FF7 (Y : Fin 7 → Fin 3 → ℝ) (k : Fin 7) : ℝ :=
  (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y k - Y 2]).det * (-1)
noncomputable def rho7 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![FF7 Y 1 - FF7 Y 6, 0, FF7 Y 0 - FF7 Y 1]
def y0536s (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]

lemma y0536_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y0536s Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4 i
  have hj := zc4 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y0536s] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y0536_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, y0536s Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

macro "c7" H:term : tactic =>
  `(tactic| (simp only [FF7, rho7]
             try rw [h3_of $H]
             simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, ($H).hY0, ($H).hY1, ($H).hY2, ($H).hY6]; ring))
theorem c7_051 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, rho7 Y]).det = Y 5 1 * (FF7 Y 0 - FF7 Y 1) := by c7 H

theorem c7_052 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, rho7 Y]).det = FF7 Y 0 * (Y 5 1 - 1) := by c7 H

theorem c7_053 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rho7 Y]).det = FF7 Y 0 * (Y 5 1 - Y 3 1) := by c7 H

theorem c7_054 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rho7 Y]).det = Y 5 1 * (FF7 Y 0 - FF7 Y 4) - Y 4 1 * FF7 Y 0 := by c7 H

theorem c7_056 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, rho7 Y]).det = Y 5 1 * (FF7 Y 0 - FF7 Y 6) := by c7 H

theorem c7_530 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, rho7 Y]).det = (Y 5 1 - Y 3 1) * FF7 Y 0 := by c7 H

theorem c7_531 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, rho7 Y]).det = (Y 5 1 - Y 3 1) * FF7 Y 1 := by c7 H

theorem c7_534 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, rho7 Y]).det = (Y 5 1 - Y 3 1) * FF7 Y 4 := by c7 H

theorem c7_536 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, rho7 Y]).det = (Y 5 1 - Y 3 1) * FF7 Y 6 := by c7 H

theorem c7_532 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 5, Y 2 - Y 5, rho7 Y]).det = 0 := by c7 H

theorem c7_360 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, rho7 Y]).det = Y 3 1 * (FF7 Y 0 - FF7 Y 6) := by c7 H

theorem c7_361 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, rho7 Y]).det = Y 3 1 * (FF7 Y 1 - FF7 Y 6) := by c7 H

theorem c7_362 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, rho7 Y]).det = FF7 Y 6 * (1 - Y 3 1) := by c7 H

theorem c7_364 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, rho7 Y]).det = Y 3 1 * (FF7 Y 4 - FF7 Y 6) + Y 4 1 * FF7 Y 6 := by c7 H

theorem c7_365 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, rho7 Y]).det = FF7 Y 6 * (Y 5 1 - Y 3 1) := by c7 H

theorem c7_601 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, rho7 Y]).det = 0 := by c7 H

theorem c7_602 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, rho7 Y]).det = (FF7 Y 0 - FF7 Y 6) * 1 := by c7 H

theorem c7_603 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, rho7 Y]).det = (FF7 Y 0 - FF7 Y 6) * Y 3 1 := by c7 H

theorem c7_604 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, rho7 Y]).det = (FF7 Y 0 - FF7 Y 6) * Y 4 1 := by c7 H

theorem c7_605 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, rho7 Y]).det = (FF7 Y 0 - FF7 Y 6) * Y 5 1 := by c7 H


noncomputable def R7 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := dot3 (rho7 Y) (rho7 Y)
def g7 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (Y 3 - Y 5) (Y 2 - Y 5)
noncomputable def d7 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (![0, 1, 0] - g7 Y) (rho7 Y)

lemma hrho7 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    cr244 (g7 Y) ![0, 1, 0] = rho7 Y := by
  unfold g7
  simp only [rho7, FF7]
  rw [h3_of H]
  funext i
  fin_cases i <;>
    simp [cr244, Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;> ring

lemma keyG7 (g e : Fin 3 → ℝ) :
    dot3 g (cr244 (e - g) (cr244 g e)) = dot3 (cr244 g e) (cr244 g e) ∧
    dot3 e (cr244 (e - g) (cr244 g e)) = dot3 (cr244 g e) (cr244 g e) := by
  unfold dot3 cr244
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> ring

lemma key7 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    dot3 (g7 Y) (d7 Y) = R7 Y ∧ dot3 ![0, 1, 0] (d7 Y) = R7 Y := by
  have h := hrho7 H
  unfold d7 R7
  rw [← h]
  exact keyG7 (g7 Y) ![0, 1, 0]

lemma dz7a {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 5, Y 2 - Y 5, d7 Y]).det = R7 Y := by
  rw [← (key7 H).1]; unfold g7 dot3 cr244
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply]; ring

lemma dz7b {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, d7 Y]).det = R7 Y := by
  rw [← (key7 H).2]; unfold dot3
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring

lemma R7_pos {Y : Fin 7 → Fin 3 → ℝ} (h16 : FF7 Y 6 < FF7 Y 1) : 0 < R7 Y := by
  unfold R7 dot3 rho7
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (FF7 Y 0 - FF7 Y 1), mul_pos (sub_pos.2 h16) (sub_pos.2 h16)]

set_option maxHeartbeats 6400000 in
theorem rho_mem_0536 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq : Y 3 1 < 1) (he : 1 < Y 5 1) (h01 : FF7 Y 1 < FF7 Y 0) (h16 : FF7 Y 6 < FF7 Y 1)
    (h4 : Y 4 1 * FF7 Y 0 < Y 5 1 * (FF7 Y 0 - FF7 Y 4))
    (h5 : 0 < Y 3 1 * (FF7 Y 4 - FF7 Y 6) + Y 4 1 * FF7 Y 6) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0536s Y)) ∧
      rho7 Y ∈ closure (cellSet (Finset.univ.image Y) (y0536s Y)) := by
  have hF0 : 0 < FF7 Y 0 := H.f0
  have hF1 : 0 < FF7 Y 1 := H.f1
  have hF4 : 0 < FF7 Y 4 := H.f4
  have hF6 : 0 < FF7 Y 6 := H.f6
  have hF06 : 0 < FF7 Y 0 - FF7 Y 6 := by linarith
  have hF01 : 0 < FF7 Y 0 - FF7 Y 1 := by linarith
  have hF16 : 0 < FF7 Y 1 - FF7 Y 6 := by linarith
  have heq : 0 < Y 5 1 - Y 3 1 := by linarith   -- e >= 1 and q < 1 give e > q
  have hqp : 0 < Y 3 1 := H.p31
  have hep : 0 < Y 5 1 := H.p51
  have hbp : 0 < Y 4 1 := H.p41
  have hR := R7_pos h16 (Y := Y)
  have hy0 : y0536s Y 0 = Y 0 := rfl
  have hy1 : y0536s Y 1 = Y 5 := rfl
  have hy2 : y0536s Y 2 = Y 3 := rfl
  have hy3 : y0536s Y 3 = Y 6 := rfl
  have hy01 : y0536s Y (0 + 1) = Y 5 := rfl
  have hy11 : y0536s Y (1 + 1) = Y 3 := rfl
  have hy21 : y0536s Y (2 + 1) = Y 6 := rfl
  have hy31 : y0536s Y (3 + 1) = Y 0 := rfl
  refine mem_closure_cellSet_dir (d := d7 Y) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  all_goals simp only [hy0, hy1, hy2, hy3, hy01, hy11, hy21, hy31]
  all_goals first
    | (left; rw [c7_051 H]; exact mul_pos hep hF01)
    | (left; rw [c7_052 H]; exact mul_pos hF0 (by linarith))
    | (left; rw [c7_053 H]; exact mul_pos hF0 heq)
    | (left; rw [c7_054 H]; exact by linarith)
    | (left; rw [c7_056 H]; exact mul_pos hep hF06)
    | (left; rw [c7_530 H]; exact mul_pos heq hF0)
    | (left; rw [c7_531 H]; exact mul_pos heq hF1)
    | (left; rw [c7_534 H]; exact mul_pos heq hF4)
    | (left; rw [c7_536 H]; exact mul_pos heq hF6)
    | (right; refine ⟨?_, ?_⟩
       · rw [c7_532 H]
       · rw [dz7a H]; exact hR)
    | (left; rw [c7_360 H]; exact mul_pos hqp hF06)
    | (left; rw [c7_361 H]; exact mul_pos hqp hF16)
    | (left; rw [c7_362 H]; exact mul_pos hF6 (by linarith))
    | (left; rw [c7_364 H]; exact h5)
    | (left; rw [c7_365 H]; exact mul_pos hF6 heq)
    | (right; refine ⟨?_, ?_⟩
       · rw [c7_601 H]
       · rw [dz7b H]; exact hR)
    | (left; rw [c7_602 H]; exact mul_pos hF06 one_pos)
    | (left; rw [c7_603 H]; exact mul_pos hF06 hqp)
    | (left; rw [c7_604 H]; exact mul_pos hF06 hbp)
    | (left; rw [c7_605 H]; exact mul_pos hF06 hep)

lemma sigma_helper0536 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0536s Y)) (σ : Fin 3 → ℝ)
    (h0 : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, σ]).det)
    (h1 : 0 ≤ (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, σ]).det)
    (h2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, σ]).det)
    (h3 : 0 ≤ (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, σ]).det) :
    σ ∈ closure (convSet (y0536s Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y0536_inj H) y0536_mem hq₀) fun i => ?_
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem sigma0536 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0536s Y)) :
    (Y 0 - Y 6) ∈ closure (convSet (y0536s Y)) := by
  refine sigma_helper0536 H hq₀ _ ?_ ?_ ?_ ?_
  · have h : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, Y 0 - Y 6]).det = s * aD Y 6 := by unfold aD; dtt H
    rw [h]; exact (mul_pos H.hs H.a6).le
  · have h : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, Y 0 - Y 6]).det = s * aD Y 6 := by unfold aD; dtt H
    rw [h]; exact (mul_pos H.hs H.a6).le
  · have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, Y 0 - Y 6]).det = 0 := by dtt H
    exact h.ge
  · have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 0 - Y 6]).det = 0 := by dtt H
    exact h.ge

/-- Row c0536: cycle (0,5,3,6), rho = (F1-F6, 0, F0-F1), sigma = x0 - x6.  Strict literals. -/
theorem c0536_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq : Y 3 1 < 1) (he : 1 < Y 5 1) (h01 : FF7 Y 1 < FF7 Y 0) (h16 : FF7 Y 6 < FF7 Y 1)
    (h4 : Y 4 1 * FF7 Y 0 < Y 5 1 * (FF7 Y 0 - FF7 Y 4))
    (h5 : 0 < Y 3 1 * (FF7 Y 4 - FF7 Y 6) + Y 4 1 * FF7 Y 6)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ rho7 Y := by
  obtain ⟨hq₀, hρ⟩ := rho_mem_0536 H hq he h01 h16 h4 h5
  have hσ := sigma0536 H hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0536s Y)
    (y0536_inj H) (Finset.univ.image Y) y0536_mem hρ hσ hlt)

/-! ## Satisfiability -/

noncomputable def Y2 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![36285894627/50000000000, 9509529639/20000000000, 51707672091/50000000000],
    ![192237/200000, 155691/1000000, 7023/6250],
    ![12261/31250, 423373/500000, 1679/250000], ![0, 0, 1]]

theorem Y2_facts : Facts Y2 (45899/50000) (78549/200000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (simp [Y2, Matrix.det_fin_three] <;> norm_num)

theorem Y2_hyps :
    0 < Lam244 Y2 ∧ 0 < Lam2_244 Y2 ∧ aD Y2 2 < aD Y2 6 ∧
    0 ≤ Y2 4 2 * Y2 3 1 + Y2 4 1 * (1 - Y2 3 2) ∧
    Y2 4 1 ≤ Y2 3 1 ∧ Y2 4 1 * Y2 3 0 ≤ Y2 4 0 * Y2 3 1 ∧ Y2 4 1 * Y2 3 2 ≤ Y2 4 2 * Y2 3 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Lam244, Lam2_244, aD, dD, Y2, Matrix.det_fin_three] <;> norm_num

noncomputable def Y7 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![104067361989/200000000000, 37014687031/40000000000, 13380767449/20000000000],
    ![3653/8000, 62057/1000000, 88989/100000],
    ![10508/15625, 512799/500000, 5051/12500], ![0, 0, 1]]

theorem Y7_facts : Facts Y7 (70357/200000) (176197/200000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (simp [Y7, Matrix.det_fin_three]; try norm_num)

theorem Y7_hyps :
    Y7 3 1 < 1 ∧ 1 < Y7 5 1 ∧ FF7 Y7 1 < FF7 Y7 0 ∧ FF7 Y7 6 < FF7 Y7 1 ∧
    Y7 4 1 * FF7 Y7 0 < Y7 5 1 * (FF7 Y7 0 - FF7 Y7 4) ∧
    0 < Y7 3 1 * (FF7 Y7 4 - FF7 Y7 6) + Y7 4 1 * FF7 Y7 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [FF7, Y7, Matrix.det_fin_three] <;> norm_num

end Minimality.HeadRowsC
