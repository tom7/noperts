module

public import Minimality.TailRowsE

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

namespace Minimality.TailRow2346

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE

def dA1 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
def dA2 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
def dA6 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
def dB2 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det
def dg (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det
def dD4 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det

def yT (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 2, Y 3, Y 4, Y 6]

lemma yT_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : Function.Injective (yT Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4 i
  have hj := zc4 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [yT] at hij; exact absurd hij (hne _ _ (by decide)))

lemma yT_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, yT Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

set_option hygiene false in
macro "chk" : tactic => `(tactic| (
  simp only [dA1, dA2, dA6, dB2, dg, dD4, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
  try rw [e30, e31, e32]
  ring))


lemma e62v5_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ha1 : 1 < t) (ha2 : 0 < t * dA2 Y + dg Y) (ha3 : 1 < Y 4 0) :
    0 < -dB2 Y - dA6 Y + dA2 Y := by
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun H.hx3 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun H.hx3 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  have key : t * (-dB2 Y - dA6 Y + dA2 Y) =
      (t - 1) * ((Y 4 0 - 1) + Y 4 1 + Y 4 2) + (t * dA2 Y + dg Y) := by chk
  have hpos : 0 < t * (-dB2 Y - dA6 Y + dA2 Y) := by
    rw [key]
    have := mul_pos (sub_pos.mpr ha1) (add_pos (add_pos (sub_pos.mpr ha3) H.p41) H.p42)
    linarith
  exact pos_of_mul_pos_right hpos H.ht.le

set_option maxHeartbeats 4000000 in
theorem rho_mem_closure {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ha1 : 1 < t) (ha2 : 0 < t * dA2 Y + dg Y) (ha3 : 1 < Y 4 0)
    (ha4 : 0 < Y 3 0 * Y 4 2 + Y 3 2 * (1 - Y 4 0)) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yT Y)) ∧
      (Y 0 - Y 4) ∈ closure (cellSet (Finset.univ.image Y) (yT Y)) := by
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun H.hx3 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun H.hx3 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  have hA1 : 0 < dA1 Y := H.a1
  have hA2 : 0 < dA2 Y := H.a2
  have hA6 : 0 < dA6 Y := H.a6
  have hB2 : 0 < -dB2 Y := neg_pos.mpr H.b2
  have ht1 : 0 < t - 1 := sub_pos.mpr ha1
  have ha3' : 0 < Y 4 0 - 1 := sub_pos.mpr ha3
  have hy0 : yT Y 0 = Y 2 := rfl
  have hy1 : yT Y 1 = Y 3 := rfl
  have hy2 : yT Y 2 = Y 4 := rfl
  have hy3 : yT Y 3 = Y 6 := rfl
  have hy01 : yT Y (0 + 1) = Y 3 := rfl
  have hy11 : yT Y (1 + 1) = Y 4 := rfl
  have hy21 : yT Y (2 + 1) = Y 6 := rfl
  have hy31 : yT Y (3 + 1) = Y 2 := rfl
  refine mem_closure_cellSet_dir (d := ![1, 0, 0]) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- E23 v0
    have h : (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, Y 0 - Y 4]).det = t * dA2 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.ht hA2) h.symm)
  · -- E23 v1
    have h : (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, Y 0 - Y 4]).det =
        Y 3 0 * Y 4 2 + Y 3 2 * (1 - Y 4 0) := by chk
    exact Or.inl (lt_of_lt_of_eq ha4 h.symm)
  · -- E23 v4
    have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 0 - Y 4]).det = t * dA2 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.ht hA2) h.symm)
  · -- E23 v5
    have h : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 4]).det = (t - 1) * dA2 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (mul_pos ht1 hA2) h.symm)
  · -- E23 v6
    have h : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 4]).det = t * dA2 Y + dg Y := by chk
    exact Or.inl (lt_of_lt_of_eq ha2 h.symm)
  · -- E34 v0
    have h0 : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 0 - Y 4]).det = 0 := by chk
    have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, ![1, 0, 0]]).det = t * dA1 Y := by chk
    exact Or.inr ⟨h0, lt_of_lt_of_eq (mul_pos H.ht hA1) h.symm⟩
  · -- E34 v1
    have h : (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, Y 0 - Y 4]).det = t * dA1 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.ht hA1) h.symm)
  · -- E34 v2
    have h : (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, Y 0 - Y 4]).det = t * dA2 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.ht hA2) h.symm)
  · -- E34 v5
    have h0 : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, Y 0 - Y 4]).det = 0 := by chk
    have h : (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, ![1, 0, 0]]).det = (s + t - 1) * dA1 Y := by chk
    exact Or.inr ⟨h0, lt_of_lt_of_eq (mul_pos H.hst hA1) h.symm⟩
  · -- E34 v6
    have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 0 - Y 4]).det = t * dA6 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.ht hA6) h.symm)
  · -- E46 v0
    have h0 : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 0 - Y 4]).det = 0 := by chk
    have h : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, ![1, 0, 0]]).det = Y 4 1 := by chk
    exact Or.inr ⟨h0, lt_of_lt_of_eq H.p41 h.symm⟩
  · -- E46 v1
    have h : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 0 - Y 4]).det = Y 4 1 := by chk
    exact Or.inl (lt_of_lt_of_eq H.p41 h.symm)
  · -- E46 v2
    have h : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 0 - Y 4]).det = -dB2 Y := by chk
    exact Or.inl (lt_of_lt_of_eq hB2 h.symm)
  · -- E46 v3
    have h : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 0 - Y 4]).det = t * dA6 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.ht hA6) h.symm)
  · -- E46 v5
    have h : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 0 - Y 4]).det = dA6 Y := by chk
    exact Or.inl (lt_of_lt_of_eq hA6 h.symm)
  · -- E62 v0
    have h : (Matrix.of ![Y 2 - Y 6, Y 0 - Y 6, Y 0 - Y 4]).det = -dB2 Y := by chk
    exact Or.inl (lt_of_lt_of_eq hB2 h.symm)
  · -- E62 v1
    have h : (Matrix.of ![Y 2 - Y 6, Y 1 - Y 6, Y 0 - Y 4]).det = Y 4 0 - 1 := by chk
    exact Or.inl (lt_of_lt_of_eq ha3' h.symm)
  · -- E62 v3
    have h : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 0 - Y 4]).det = t * dA2 Y + dg Y := by chk
    exact Or.inl (lt_of_lt_of_eq ha2 h.symm)
  · -- E62 v4
    have h : (Matrix.of ![Y 2 - Y 6, Y 4 - Y 6, Y 0 - Y 4]).det = -dB2 Y := by chk
    exact Or.inl (lt_of_lt_of_eq hB2 h.symm)
  · -- E62 v5
    have h : (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, Y 0 - Y 4]).det =
        -dB2 Y - dA6 Y + dA2 Y := by chk
    exact Or.inl (lt_of_lt_of_eq (e62v5_pos H ha1 ha2 ha3) h.symm)

set_option maxHeartbeats 4000000 in
theorem sigma_mem_closure {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yT Y))
    (ha5 : Y 4 1 ≤ Y 3 1) :
    (![Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0, 0,
        (Y 3 1 * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2 - 1)) -
          (Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0)] : Fin 3 → ℝ) ∈ closure (convSet (yT Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (yT_inj H) yT_mem hq₀) fun i => ?_
  have hD4 : 0 < dD4 Y := H.d4
  have hy0 : yT Y 0 = Y 2 := rfl
  have hy1 : yT Y 1 = Y 3 := rfl
  have hy2 : yT Y 2 = Y 4 := rfl
  have hy3 : yT Y 3 = Y 6 := rfl
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · have h1 : yT Y (0 + 1) = Y 3 := rfl
    have h2 : yT Y (0 + 2) = Y 4 := rfl
    dsimp [omega]; rw [hy0, h1, h2]
    have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, ![Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0, 0,
        (Y 3 1 * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2 - 1)) -
          (Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0)]]).det = (Y 3 1 - Y 4 1) * dD4 Y := by chk
    rw [h]; exact mul_nonneg (sub_nonneg.mpr ha5) hD4.le
  · have h1 : yT Y (1 + 1) = Y 4 := rfl
    have h2 : yT Y (1 + 2) = Y 6 := rfl
    dsimp [omega]; rw [hy1, h1, h2]
    have h : (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, ![Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0, 0,
        (Y 3 1 * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2 - 1)) -
          (Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0)]]).det = 0 := by chk
    rw [h]
  · have h1 : yT Y (2 + 1) = Y 6 := rfl
    have h2 : yT Y (2 + 2) = Y 2 := rfl
    dsimp [omega]; rw [hy2, h1, h2]
    have h : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, ![Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0, 0,
        (Y 3 1 * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2 - 1)) -
          (Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0)]]).det = Y 4 1 * dD4 Y := by chk
    rw [h]; exact mul_nonneg H.p41.le hD4.le
  · have h1 : yT Y (3 + 1) = Y 2 := rfl
    have h2 : yT Y (3 + 2) = Y 3 := rfl
    dsimp [omega]; rw [hy3, h1, h2]
    have h : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, ![Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0, 0,
        (Y 3 1 * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2 - 1)) -
          (Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0)]]).det = Y 3 1 * dD4 Y := by chk
    rw [h]; exact mul_nonneg H.p31.le hD4.le

/-- Tail conv-pair fact on the 4-cycle `(x2, x3, x4, x6)`. -/
theorem t2346_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ha1 : 1 < t) (ha2 : 0 < t * dA2 Y + dg Y) (ha3 : 1 < Y 4 0)
    (ha4 : 0 < Y 3 0 * Y 4 2 + Y 3 2 * (1 - Y 4 0)) (ha5 : Y 4 1 ≤ Y 3 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ ![Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0, 0,
        (Y 3 1 * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2 - 1)) -
          (Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0)]) ⬝ᵥ (Y 0 - Y 4) := by
  obtain ⟨hq₀, hρ⟩ := rho_mem_closure H ha1 ha2 ha3 ha4
  have hσ := sigma_mem_closure H hq₀ ha5
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (yT Y)
    (yT_inj H) (Finset.univ.image Y) yT_mem hρ hσ hlt)


/-- Satisfiable instance: a = 3, b = 1/2, c = 5/2, (d,e,f) = (2,1,1/2), s = 1, t = 2. -/
noncomputable def Yex : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![5, 5/2, 7/2], ![3, 1/2, 5/2], ![2, 1, 1/2], ![0, 0, 1]]

lemma facts_ex : Facts Yex 1 2 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [Yex] <;> (try norm_num))
  | (simp [Yex, Matrix.det_fin_three]; try norm_num)

lemma hyps_ex : 1 < (2:ℝ) ∧ 0 < 2 * dA2 Yex + dg Yex ∧ 1 < Yex 4 0 ∧
    0 < Yex 3 0 * Yex 4 2 + Yex 3 2 * (1 - Yex 4 0) ∧ Yex 4 1 ≤ Yex 3 1 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩ <;>
  simp [Yex, dA2, dg, Matrix.det_fin_three] <;> (try norm_num)

end Minimality.TailRow2346
