module

public import Minimality.TailRowsE

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.HeadRowsC0234

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE

def dA2 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
def dA6 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
def dB2 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det
def dB5 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det
def dg (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det
def dH0 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det
def dH4 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det
def dH5 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det
def dE0 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det

def y0234 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 2, Y 3, Y 4]

lemma y_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : Function.Injective (y0234 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4 i
  have hj := zc4 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y0234] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, y0234 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

lemma x3coords {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) ∧ Y 3 1 = s * Y 4 1 + t * Y 5 1 ∧
    Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun H.hx3 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  · have := congrFun H.hx3 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  · have := congrFun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith

set_option hygiene false in
macro "chk" : tactic => `(tactic| (
  simp only [dA2, dA6, dB2, dB5, dg, dH0, dH4, dH5, dE0, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2,
    H.hY6]
  try simp only [e30, e31, e32]
  ring))

lemma sigma_helper {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) (σ : Fin 3 → ℝ)
    (h0 : 0 ≤ (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, σ]).det)
    (h1 : 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, σ]).det)
    (h2 : 0 ≤ (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, σ]).det)
    (h3 : 0 ≤ (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, σ]).det) :
    σ ∈ closure (convSet (y0234 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y_inj H) y_mem hq₀) fun i => ?_
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · dsimp [omega]; exact h0
  · dsimp [omega]; exact h1
  · dsimp [omega]; exact h2
  · dsimp [omega]; exact h3

/-! ## Row (3): rho3 = (p, W, 0), sigma3 = x0 - x2 -/

set_option maxHeartbeats 4000000 in
theorem rho3_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y)) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) ∧
      (![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] : Fin 3 → ℝ) ∈ closure (cellSet (Finset.univ.image Y) (y0234 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hd0 : 0 < dH0 Y := H.d0
  have hd4 : 0 < dH4 Y := H.d4
  have hd5 : 0 < dH5 Y := H.d5
  have ha2 : 0 < dA2 Y := H.a2
  have hmb2 : 0 < -dB2 Y := neg_pos.mpr H.b2
  refine mem_closure_cellSet_dir (d := ![0, -2, 1]) ?_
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
    have h0 : (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det = 0 := by chk
    have h : (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, ![0, -2, 1]]).det = 1 := by chk
    exact Or.inr ⟨h0, lt_of_lt_of_eq (by exact one_pos) h.symm⟩
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det = Y 3 2 * dH0 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p32 hd0) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 4 - Y 0, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det = Y 4 2 * dH0 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p42 hd0) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det = Y 5 2 * dH0 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p52 hd0) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det = dH0 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact hd0) h.symm)
  · -- E23 v0
    have h : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det = Y 3 2 * dH0 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p32 hd0) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det = Y 3 0 * Y 3 2 := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p30 H.p32) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det = Y 3 2 * dH4 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p32 hd4) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det = Y 3 2 * dH5 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p32 hd5) h.symm)
  · have h0 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det = 0 := by chk
    have h : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, ![0, -2, 1]]).det = Y 3 0 := by chk
    exact Or.inr ⟨h0, lt_of_lt_of_eq (by exact H.p30) h.symm⟩
  · -- E34 v0
    have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        t * ((1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.ht hLam) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact h31) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det = Y 3 2 * dH4 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p32 hd4) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact h35) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        dH4 Y * (Y 3 2 - 1) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos hd4 (sub_pos.mpr hr)) h.symm)
  · -- E40 v1
    have h : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        Y 4 2 * (Y 3 1 + Y 3 2 - 1) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p42 hW) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det = Y 4 2 * dH0 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.p42 hd0) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        t * ((1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y) := by chk
    exact Or.inl (lt_of_lt_of_eq (by exact mul_pos H.ht hLam) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        Y 4 2 * (dH0 Y - dH5 Y) - Y 5 2 * (dH0 Y - dH4 Y) := by chk
    exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]]).det =
        (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * Y 3 0 := by chk
    exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)

theorem sigma3_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) :
    (Y 0 - Y 2) ∈ closure (convSet (y0234 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have ha2 : 0 < dA2 Y := H.a2
  refine sigma_helper H hq₀ _ ?_ ?_ ?_ ?_
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 0 - Y 2]).det = 0 := by chk
    exact h.ge
  · have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 0 - Y 2]).det = t * dA2 Y := by chk
    rw [h]; exact (mul_pos H.ht ha2).le
  · have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 0 - Y 2]).det = t * dA2 Y := by chk
    rw [h]; exact (mul_pos H.ht ha2).le
  · have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 0 - Y 2]).det = 0 := by chk
    exact h.ge

/-- Row (3): conv-pair on the cycle `(x0, x2, x3, x4)`. -/
theorem c0234a_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 2)) ⬝ᵥ ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] := by
  obtain ⟨hq₀, hρ⟩ := rho3_mem H hW hr hAW hLam h31 h35 h45
  have hσ := sigma3_mem H hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0234 Y)
    (y_inj H) (Finset.univ.image Y) y_mem hρ hσ hlt)

/-! ## Row (4): rho4 = (A4, b, 0), sigma4 = x3 - x4 -/

set_option maxHeartbeats 4000000 in
theorem rho4_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1) (hc : 1 < Y 4 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (h42 : Y 4 2 * dg Y < Y 3 2 * (-dB2 Y))
    (h52 : Y 5 2 * dg Y < Y 3 2 * ((-dB2 Y) - (-dB5 Y)))
    (h41 : 0 < Y 4 2 * dE0 Y + Y 4 1 * (Y 3 2 - Y 4 2)) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) ∧
      (![Y 4 0 + Y 4 2 - 1, Y 4 1, 0] : Fin 3 → ℝ) ∈ closure (cellSet (Finset.univ.image Y) (y0234 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have he0 : 0 < dE0 Y := H.e0
  have hmb2 : 0 < -dB2 Y := neg_pos.mpr H.b2
  have hmb5 : 0 < -dB5 Y := neg_pos.mpr H.b5
  refine mem_closure_cellSet_dir (d := ![-2, 0, 1]) ?_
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
    have h : (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, ![-2, 0, 1]]).det = 1 := by chk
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
    exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)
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
    have h : (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, ![-2, 0, 1]]).det = Y 4 1 := by chk
    exact Or.inr ⟨h0, lt_of_lt_of_eq (by exact H.p41) h.symm⟩

theorem sigma4_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) :
    (Y 3 - Y 4) ∈ closure (convSet (y0234 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have ha2 : 0 < dA2 Y := H.a2
  refine sigma_helper H hq₀ _ ?_ ?_ ?_ ?_
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 3 - Y 4]).det = t * dA2 Y := by chk
    rw [h]; exact (mul_pos H.ht ha2).le
  · have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 3 - Y 4]).det = 0 := by chk
    exact h.ge
  · have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 3 - Y 4]).det = 0 := by chk
    exact h.ge
  · have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 3 - Y 4]).det = t * dA2 Y := by chk
    rw [h]; exact (mul_pos H.ht ha2).le

/-- Row (4): conv-pair on the cycle `(x0, x2, x3, x4)`. -/
theorem c0234b_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1) (hc : 1 < Y 4 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (h42 : Y 4 2 * dg Y < Y 3 2 * (-dB2 Y))
    (h52 : Y 5 2 * dg Y < Y 3 2 * ((-dB2 Y) - (-dB5 Y)))
    (h41 : 0 < Y 4 2 * dE0 Y + Y 4 1 * (Y 3 2 - Y 4 2))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 4)) ⬝ᵥ ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0] := by
  obtain ⟨hq₀, hρ⟩ := rho4_mem H hA4 hc hAW h42 h52 h41
  have hσ := sigma4_mem H hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0234 Y)
    (y_inj H) (Finset.univ.image Y) y_mem hρ hσ hlt)

/-! ## Head instance (s208headM16_021464) -/

noncomputable def Yex : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![171996861703/100000000000, 48370961401/50000000000, 1837591080749/500000000000],
    ![1854277/1000000, 31397/500000, 1057689/500000],
    ![470893/1000000, 415483/500000, 489823/1000000], ![0, 0, 1]]

lemma facts_ex : Facts Yex (186741/125000) (525659/500000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [Yex] <;> norm_num)
  | (simp [Yex, Matrix.det_fin_three]; try norm_num)

lemma head_ex :
    Yex 3 1 < 1 ∧ 0 < dg Yex ∧ 0 < Yex 3 1 + Yex 3 2 - 1 ∧
    0 ≤ (Yex 3 1 + Yex 3 2 - 1) * (Yex 4 0 + Yex 4 2 - 1) * (Yex 5 0 + Yex 5 1 - 1) -
      ((Yex 3 1 + Yex 3 2 - 1) * Yex 4 1 * Yex 5 2 + (Yex 4 0 + Yex 4 2 - 1) * Yex 3 0 * Yex 5 2 +
        (Yex 5 0 + Yex 5 1 - 1) * Yex 3 0 * Yex 4 1) - 2 * Yex 3 0 * Yex 4 1 * Yex 5 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [Yex, dg, Matrix.det_fin_three] <;> norm_num

lemma hyps3_ex :
    0 < Yex 3 1 + Yex 3 2 - 1 ∧ 1 < Yex 3 2 ∧
    Yex 4 1 * Yex 3 0 < (Yex 4 0 + Yex 4 2 - 1) * (Yex 3 1 + Yex 3 2 - 1) ∧
    0 < (1 - Yex 3 2) * dA2 Yex + Yex 3 2 * dA6 Yex ∧
    0 < (Yex 4 2 - Yex 3 2) * Yex 3 0 + Yex 3 2 * dH4 Yex ∧
    0 < (Yex 4 2 - Yex 3 2) * dH5 Yex + dH4 Yex * (Yex 3 2 - Yex 5 2) ∧
    Yex 5 2 * (dH0 Yex - dH4 Yex) < Yex 4 2 * (dH0 Yex - dH5 Yex) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [Yex, dA2, dA6, dH0, dH4, dH5, Matrix.det_fin_three] <;> norm_num

lemma hyps4_ex :
    0 < Yex 4 0 + Yex 4 2 - 1 ∧ 1 < Yex 4 2 ∧
    Yex 4 1 * Yex 3 0 < (Yex 4 0 + Yex 4 2 - 1) * (Yex 3 1 + Yex 3 2 - 1) ∧
    Yex 4 2 * dg Yex < Yex 3 2 * (-dB2 Yex) ∧
    Yex 5 2 * dg Yex < Yex 3 2 * ((-dB2 Yex) - (-dB5 Yex)) ∧
    0 < Yex 4 2 * dE0 Yex + Yex 4 1 * (Yex 3 2 - Yex 4 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [Yex, dg, dB2, dB5, dE0, Matrix.det_fin_three] <;> norm_num

end Minimality.HeadRowsC0234
