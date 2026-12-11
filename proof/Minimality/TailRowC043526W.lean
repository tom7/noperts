module

public import Minimality.TailRowC043526
public import Minimality.WedgeClosure

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Minimality.TailRowC043526W

open scoped Matrix
open Finset Filter Minimality Minimality.CornerEQ Minimality.TailRowsE
  Minimality.TailRow2346 Minimality.T24.ResidueRows Minimality.RimCell
  Minimality.TailRowsEG Minimality.TailRowC043526 Minimality.WedgeClosure

private lemma dotp_posW (r : Fin 3 → ℝ) (h : r 1 ≠ 0) : 0 < dotp r r := by
  unfold dotp; nlinarith [sq_pos_of_ne_zero h, sq_nonneg (r 0), sq_nonneg (r 2)]

set_option hygiene false in
macro "chkW" : tactic => `(tactic| (
  try dsimp only [cr3, nE, nG, dotp]
  simp only [dA1, dA2, dA6, dB2, dg, dD4, dF, dBk, A4, e0d, rho3, cr3, nE, nG, dotp,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    H.hY0, H.hY1, H.hY2, H.hY6, e30, e31, e32]
  try dsimp only
  ring))

/-- Determinant of `[a, b, rho3 Y]` when `a = α₁ • nE Y + β₁ • nG Y` and `b = α₂ • nE Y + β₂ • nG Y`. -/
private lemma det_ab_rho3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    {a b : Fin 3 → ℝ} {α₁ β₁ α₂ β₂ : ℝ}
    (ha : a = α₁ • nE Y + β₁ • nG Y) (hb : b = α₂ • nE Y + β₂ • nG Y) :
    (Matrix.of ![a, b, rho3 Y]).det = (α₁ * β₂ - α₂ * β₁) * dotp (rho3 Y) (rho3 Y) := by
  subst ha hb
  have hr := rho_eq H
  rw [hr]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cr3, dotp]
  ring

/-- Express `n` in `cone(a, b)` from `M • n = α • nE Y + β • nG Y` with `α, β ≥ 0`, `α + β > 0`. -/
private lemma wedge_comb {n a b nE nG : Fin 3 → ℝ} {M α₁ β₁ α₂ β₂ α β : ℝ}
    (hM : 0 < M) (ha : a = α₁ • nE + β₁ • nG) (hb : b = α₂ • nE + β₂ • nG)
    (hα₁ : 0 < α₁) (hβ₁ : β₁ ≤ 0) (hα₂ : α₂ ≤ 0) (hβ₂ : 0 < β₂)
    (hD : 0 < α₁ * β₂ - α₂ * β₁)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β)
    (hn : M • n = α • nE + β • nG) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 < c₁ + c₂ ∧ n = c₁ • a + c₂ • b := by
  set D := α₁ * β₂ - α₂ * β₁
  refine ⟨(α * β₂ - β * α₂) / (M * D), (α₁ * β - β₁ * α) / (M * D), ?_, ?_, ?_, ?_⟩
  · refine div_nonneg ?_ (mul_pos hM hD).le
    nlinarith [mul_nonneg hα hβ₂.le, mul_nonneg hβ (neg_nonneg.mpr hα₂)]
  · refine div_nonneg ?_ (mul_pos hM hD).le
    nlinarith [mul_nonneg hα₁.le hβ, mul_nonneg (neg_nonneg.mpr hβ₁) hα]
  · rw [← add_div]
    refine div_pos ?_ (mul_pos hM hD)
    have h1 : 0 ≤ α * β₂ - β * α₂ := by
      nlinarith [mul_nonneg hα hβ₂.le, mul_nonneg hβ (neg_nonneg.mpr hα₂)]
    have h2 : 0 ≤ α₁ * β - β₁ * α := by
      nlinarith [mul_nonneg hα₁.le hβ, mul_nonneg (neg_nonneg.mpr hβ₁) hα]
    have hsum : (α * β₂ - β * α₂) + (α₁ * β - β₁ * α) =
        α * (β₂ - β₁) + β * (α₁ - α₂) := by ring
    rw [hsum]
    rcases lt_or_eq_of_le hα with hαp | hα0
    · have h1p : 0 < α * (β₂ - β₁) := mul_pos hαp (by linarith)
      have h2n : 0 ≤ β * (α₁ - α₂) := mul_nonneg hβ (by linarith)
      linarith
    · have hβp : 0 < β := by linarith
      have h2p : 0 < β * (α₁ - α₂) := mul_pos hβp (by linarith)
      rw [← hα0]; linarith
  · have hM0 : M ≠ 0 := hM.ne'
    have hD0 : D ≠ 0 := hD.ne'
    ext k
    have hnk := congrFun hn k
    have hak := congrFun ha k
    have hbk := congrFun hb k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hnk hak hbk ⊢
    rw [hak, hbk]
    field_simp [hM0, hD0]
    linear_combination (β₂ * α₁ - β₁ * α₂) * hnk

/-- Auxiliary `t = 1` closure using a cone `(a, b)` in `span(nE Y, nG Y)`. -/
private theorem rho3_closure_c043526_t1_aux {Y : Fin 7 → Fin 3 → ℝ} {s : ℝ} (H : Facts Y s 1)
    (hg : dg Y < 0) (hF06 : dF Y 6 < dF Y 0)
    (hA6b : -dBk Y 2 < dA6 Y) (hb32 : dBk Y 3 < dBk Y 2)
    (h26_1 : 0 < (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6)
    (h43_1 : 0 < (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, rho3 Y]).det)
    {a b : Fin 3 → ℝ} {α₁ β₁ α₂ β₂ : ℝ}
    (ha : a = α₁ • nE Y + β₁ • nG Y) (hb : b = α₂ • nE Y + β₂ • nG Y)
    (hα₁ : 0 < α₁) (hβ₁ : β₁ ≤ 0) (hα₂ : α₂ ≤ 0) (hβ₂ : 0 < β₂)
    (hD : 0 < α₁ * β₂ - α₂ * β₁)
    (h041 : ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 < c₁ + c₂ ∧
      cr3 (Y 4 - Y 0) (Y 1 - Y 0) = c₁ • a + c₂ • b)
    (h351 : ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 < c₁ + c₂ ∧
      cr3 (Y 5 - Y 3) (Y 1 - Y 3) = c₁ • a + c₂ • b) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yC6 Y)) ∧
      rho3 Y ∈ closure (cellSet (Finset.univ.image Y) (yC6 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have ha2 : 0 < dA2 Y := H.a2
  have ha6 : 0 < dA6 Y := H.a6
  have hF0 : 0 < dF Y 0 := H.f0
  have hF1 : 0 < dF Y 1 := H.f1
  have hF6 : 0 < dF Y 6 := H.f6
  have hbk2 : 0 < -dBk Y 2 := neg_pos.mpr H.b2
  have hF06p : 0 < dF Y 0 - dF Y 6 := sub_pos.mpr hF06
  have hF46p : 0 < dF Y 4 - dF Y 6 := by
    have h40 : s * dF Y 4 = (s + 1 - 1) * dF Y 0 := by chkW
    have h04 : dF Y 0 ≤ dF Y 4 := by
      have h40' : s * dF Y 4 = s * dF Y 0 := by linarith
      exact le_of_eq ((mul_left_cancel₀ H.hs.ne' h40').symm)
    linarith [hF06]
  have hb32p : 0 < (-dBk Y 3) - (-dBk Y 2) := sub_pos.mpr (neg_lt_neg hb32)
  have hng : 0 < -dg Y := neg_pos.mpr hg
  have hAm : 0 < dA6 Y - (-dBk Y 2) := sub_pos.mpr hA6b
  have hρ1 : rho3 Y 1 ≠ 0 := by
    have : rho3 Y 1 = Y 4 1 * (dF Y 0 - dF Y 6) := by simp [rho3]
    rw [this]; exact (mul_pos H.p41 hF06p).ne'
  have hdd : 0 < dotp (rho3 Y) (rho3 Y) := dotp_posW _ hρ1
  have hab : 0 < (Matrix.of ![a, b, rho3 Y]).det := by
    rw [det_ab_rho3 H ha hb]
    exact mul_pos hD hdd
  set M := dF Y 0 - dF Y 6
  have hM : 0 < M := hF06p
  have hy0 : yC6 Y 0 = Y 0 := rfl
  have hy1 : yC6 Y 1 = Y 4 := rfl
  have hy2 : yC6 Y 2 = Y 3 := rfl
  have hy3 : yC6 Y 3 = Y 5 := rfl
  have hy4 : yC6 Y 4 = Y 2 := rfl
  have hy5 : yC6 Y 5 = Y 6 := rfl
  have hy01 : yC6 Y (0 + 1) = Y 4 := rfl
  have hy11 : yC6 Y (1 + 1) = Y 3 := rfl
  have hy21 : yC6 Y (2 + 1) = Y 5 := rfl
  have hy31 : yC6 Y (3 + 1) = Y 2 := rfl
  have hy41 : yC6 Y (4 + 1) = Y 6 := rfl
  have hy51 : yC6 Y (5 + 1) = Y 0 := rfl
  refine mem_closure_cellSet_wedge hab ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc6 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (rw [hy0] at hvi; exact absurd rfl hvi)
    try (rw [hy01] at hvi1; exact absurd rfl hvi1)
    try (rw [hy1] at hvi; exact absurd rfl hvi)
    try (rw [hy11] at hvi1; exact absurd rfl hvi1)
    try (rw [hy2] at hvi; exact absurd rfl hvi)
    try (rw [hy21] at hvi1; exact absurd rfl hvi1)
    try (rw [hy3] at hvi; exact absurd rfl hvi)
    try (rw [hy31] at hvi1; exact absurd rfl hvi1)
    try (rw [hy4] at hvi; exact absurd rfl hvi)
    try (rw [hy41] at hvi1; exact absurd rfl hvi1)
    try (rw [hy5] at hvi; exact absurd rfl hvi)
    try (rw [hy51] at hvi1; exact absurd rfl hvi1)
  all_goals
    try rw [hy0]
    try rw [hy01]
    try rw [hy1]
    try rw [hy11]
    try rw [hy2]
    try rw [hy21]
    try rw [hy3]
    try rw [hy31]
    try rw [hy4]
    try rw [hy41]
    try rw [hy5]
    try rw [hy51]
  · -- E04 v1
    have h : (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, rho3 Y]).det = 0 := by chkW
    exact Or.inr ⟨h, h041⟩
  · -- E04 v2
    have h : (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, rho3 Y]).det = 0 := by chkW
    refine Or.inr ⟨h, wedge_comb hM ha hb hα₁ hβ₁ hα₂ hβ₂ hD hbk2.le hF0.le (add_pos hbk2 hF0) ?_⟩
    ext k; fin_cases k <;> dsimp [M] <;> chkW
  · -- E04 v3
    have h : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, rho3 Y]).det = 0 := by chkW
    refine Or.inr ⟨h, wedge_comb hM ha hb hα₁ hβ₁ hα₂ hβ₂ hD ha6.le hF0.le (add_pos ha6 hF0) ?_⟩
    ext k; fin_cases k <;> dsimp [M] <;> chkW
  · -- E04 v5
    have h : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, rho3 Y]).det = 0 := by chkW
    refine Or.inr ⟨h, wedge_comb hM ha hb hα₁ hβ₁ hα₂ hβ₂ hD ha6.le hF0.le (add_pos ha6 hF0) ?_⟩
    ext k; fin_cases k <;> dsimp [M] <;> chkW
  · -- E04 v6
    have h : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, rho3 Y]).det = 0 := by chkW
    refine Or.inr ⟨h, wedge_comb hM ha hb hα₁ hβ₁ hα₂ hβ₂ hD le_rfl hM.le (by linarith) ?_⟩
    ext k; fin_cases k <;> dsimp [M] <;> chkW
  · -- E43 v0
    have h : (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, rho3 Y]).det = 0 := by chkW
    refine Or.inr ⟨h, wedge_comb hM ha hb hα₁ hβ₁ hα₂ hβ₂ hD ha6.le hF0.le (add_pos ha6 hF0) ?_⟩
    ext k; fin_cases k <;> dsimp [M] <;> chkW
  · -- E43 v1
    exact Or.inl h43_1
  · -- E43 v2
    have h : (Matrix.of ![Y 3 - Y 4, Y 2 - Y 4, rho3 Y]).det =
        (s + 1 - 1) * dA2 Y * (-dg Y) := by chkW
    rw [h]
    exact Or.inl (mul_pos (mul_pos (by linarith [H.hs]) ha2) hng)
  · -- E43 v5
    have h : (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, rho3 Y]).det = 0 := by chkW
    refine Or.inr ⟨h, wedge_comb hM ha hb hα₁ hβ₁ hα₂ hβ₂ hD
      (mul_pos H.hs ha6).le (mul_pos H.hs hF0).le (add_pos (mul_pos H.hs ha6) (mul_pos H.hs hF0)) ?_⟩
    ext k; fin_cases k <;> dsimp [M] <;> chkW
  · -- E43 v6
    have h : (Matrix.of ![Y 3 - Y 4, Y 6 - Y 4, rho3 Y]).det =
        1 * dA6 Y * (dF Y 4 - dF Y 6) := by chkW
    rw [h]
    exact Or.inl (mul_pos (mul_pos one_pos ha6) hF46p)
  · -- E35 v0
    have h : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, rho3 Y]).det = 0 := by chkW
    refine Or.inr ⟨h, wedge_comb hM ha hb hα₁ hβ₁ hα₂ hβ₂ hD
      (mul_pos H.hs ha6).le (mul_pos H.hs hF0).le (add_pos (mul_pos H.hs ha6) (mul_pos H.hs hF0)) ?_⟩
    ext k; fin_cases k <;> dsimp [M] <;> chkW
  · -- E35 v1
    have h : (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, rho3 Y]).det = 0 := by chkW
    exact Or.inr ⟨h, h351⟩
  · -- E35 v2
    have h : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, rho3 Y]).det = 0 := by chkW
    refine Or.inr ⟨h, wedge_comb hM ha hb hα₁ hβ₁ hα₂ hβ₂ hD hM.le le_rfl (by linarith) ?_⟩
    ext k; fin_cases k <;> dsimp [M] <;> chkW
  · -- E35 v4
    have h : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, rho3 Y]).det = 0 := by chkW
    refine Or.inr ⟨h, wedge_comb hM ha hb hα₁ hβ₁ hα₂ hβ₂ hD
      (mul_pos H.hs ha6).le (mul_pos H.hs hF0).le (add_pos (mul_pos H.hs ha6) (mul_pos H.hs hF0)) ?_⟩
    ext k; fin_cases k <;> dsimp [M] <;> chkW
  · -- E35 v6
    have h : (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, rho3 Y]).det = 0 := by chkW
    refine Or.inr ⟨h, wedge_comb hM ha hb hα₁ hβ₁ hα₂ hβ₂ hD
      (mul_pos H.hs ha6).le (mul_pos H.hs hF6).le (add_pos (mul_pos H.hs ha6) (mul_pos H.hs hF6)) ?_⟩
    ext k; fin_cases k <;> dsimp [M] <;> chkW
  · -- E52 v0
    have h : (Matrix.of ![Y 2 - Y 5, Y 0 - Y 5, rho3 Y]).det =
        s * dA2 Y * (dA6 Y - (-dBk Y 2)) := by chkW
    rw [h]
    exact Or.inl (mul_pos (mul_pos H.hs ha2) hAm)
  · -- E52 v1
    have h : (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, rho3 Y]).det =
        dF Y 1 * (dA6 Y - (-dBk Y 2)) := by chkW
    rw [h]
    exact Or.inl (mul_pos hF1 hAm)
  · -- E52 v3
    have h : (Matrix.of ![Y 2 - Y 5, Y 3 - Y 5, rho3 Y]).det = 0 := by chkW
    refine Or.inr ⟨h, wedge_comb hM ha hb hα₁ hβ₁ hα₂ hβ₂ hD hM.le le_rfl (by linarith) ?_⟩
    ext k; fin_cases k <;> dsimp [M] <;> chkW
  · -- E52 v4
    have h : (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, rho3 Y]).det =
        (s + 1 - 1) * dA2 Y * (dA6 Y - (-dBk Y 2)) := by chkW
    rw [h]
    exact Or.inl (mul_pos (mul_pos (by linarith [H.hs]) ha2) hAm)
  · -- E52 v6
    have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, rho3 Y]).det =
        dF Y 6 * (dA6 Y - (-dBk Y 2)) := by chkW
    rw [h]
    exact Or.inl (mul_pos hF6 hAm)
  · -- E26 v0
    have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, rho3 Y]).det =
        (-dBk Y 2) * (dF Y 0 - dF Y 6) := by chkW
    rw [h]
    exact Or.inl (mul_pos hbk2 hF06p)
  · -- E26 v1
    have h : (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, rho3 Y]).det =
        (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6 := by chkW
    rw [h]
    exact Or.inl h26_1
  · -- E26 v3
    have h : (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, rho3 Y]).det =
        ((-dBk Y 3) - (-dBk Y 2)) * dF Y 6 := by chkW
    rw [h]
    exact Or.inl (mul_pos hb32p hF6)
  · -- E26 v4
    have h : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, rho3 Y]).det =
        (-dBk Y 2) * (dF Y 4 - dF Y 6) := by chkW
    rw [h]
    exact Or.inl (mul_pos hbk2 hF46p)
  · -- E26 v5
    have h : (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, rho3 Y]).det =
        (dA6 Y - (-dBk Y 2)) * dF Y 6 := by chkW
    rw [h]
    exact Or.inl (mul_pos hAm hF6)
  · -- E60 v1
    have h : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, rho3 Y]).det =
        Y 4 1 * (dF Y 0 - dF Y 6) := by chkW
    rw [h]
    exact Or.inl (mul_pos H.p41 hF06p)
  · -- E60 v2
    have h : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, rho3 Y]).det =
        (-dBk Y 2) * (dF Y 0 - dF Y 6) := by chkW
    rw [h]
    exact Or.inl (mul_pos hbk2 hF06p)
  · -- E60 v3
    have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, rho3 Y]).det =
        1 * dA6 Y * (dF Y 0 - dF Y 6) := by chkW
    rw [h]
    exact Or.inl (mul_pos (mul_pos one_pos ha6) hF06p)
  · -- E60 v4
    have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, rho3 Y]).det = 0 := by chkW
    refine Or.inr ⟨h, wedge_comb hM ha hb hα₁ hβ₁ hα₂ hβ₂ hD le_rfl hM.le (by linarith) ?_⟩
    ext k; fin_cases k <;> dsimp [M] <;> chkW
  · -- E60 v5
    have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, rho3 Y]).det =
        dA6 Y * (dF Y 0 - dF Y 6) := by chkW
    rw [h]
    exact Or.inl (mul_pos ha6 hF06p)

/-- At `t = 1`, `rho3 Y ∈ closure (cellSet (Finset.univ.image Y) (yC6 Y))` unconditionally
(discharging `ht1_dir` via a 4-case cone choice in `span(nE Y, nG Y)`). -/
theorem rho3_closure_c043526_t1 {Y : Fin 7 → Fin 3 → ℝ} {s : ℝ} (H : Facts Y s 1)
    (hg : dg Y < 0) (hF06 : dF Y 6 < dF Y 0)
    (hA6b : -dBk Y 2 < dA6 Y) (hb32 : dBk Y 3 < dBk Y 2)
    (h26_1 : 0 < (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6)
    (h43_1 : 0 < (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, rho3 Y]).det) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yC6 Y)) ∧
      rho3 Y ∈ closure (cellSet (Finset.univ.image Y) (yC6 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hM : 0 < dF Y 0 - dF Y 6 := sub_pos.mpr hF06
  have hn041 : (dF Y 0 - dF Y 6) • cr3 (Y 4 - Y 0) (Y 1 - Y 0) =
      Y 4 1 • nE Y + (dF Y 0 - dF Y 1) • nG Y := by
    ext k; fin_cases k <;> chkW
  have hn351 : (dF Y 0 - dF Y 6) • cr3 (Y 5 - Y 3) (Y 1 - Y 3) =
      (s * (dA6 Y - Y 4 1)) • nE Y + (s * dF Y 1) • nG Y := by
    ext k; fin_cases k <;> chkW
  by_cases h1 : dF Y 1 ≤ dF Y 0 <;> by_cases h2 : Y 4 1 ≤ dA6 Y
  · -- Case 1: a = nE, b = nG
    have ha : nE Y = (1 : ℝ) • nE Y + (0 : ℝ) • nG Y := by simp
    have hb : nG Y = (0 : ℝ) • nE Y + (1 : ℝ) • nG Y := by simp
    exact rho3_closure_c043526_t1_aux H hg hF06 hA6b hb32 h26_1 h43_1 ha hb
      one_pos le_rfl le_rfl one_pos (by norm_num)
      (wedge_comb hM ha hb one_pos le_rfl le_rfl one_pos (by norm_num)
        H.p41.le (sub_nonneg.mpr h1) (by linarith [H.p41]) hn041)
      (wedge_comb hM ha hb one_pos le_rfl le_rfl one_pos (by norm_num)
        (mul_nonneg H.hs.le (sub_nonneg.mpr h2)) (mul_pos H.hs H.f1).le
        (by nlinarith [mul_pos H.hs H.f1, mul_nonneg H.hs.le (sub_nonneg.mpr h2)]) hn351)
  · -- Case 2: a = nE, b = cr3 (Y 5 - Y 3) (Y 1 - Y 3)
    push Not at h2
    have ha : nE Y = (1 : ℝ) • nE Y + (0 : ℝ) • nG Y := by simp
    have hb : cr3 (Y 5 - Y 3) (Y 1 - Y 3) =
        (s * (dA6 Y - Y 4 1) / (dF Y 0 - dF Y 6)) • nE Y +
        (s * dF Y 1 / (dF Y 0 - dF Y 6)) • nG Y := by
      have hM0 : dF Y 0 - dF Y 6 ≠ 0 := hM.ne'
      ext k
      have hk := congrFun hn351 k
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk ⊢
      field_simp [hM0]
      linarith
    have hα₂ : s * (dA6 Y - Y 4 1) / (dF Y 0 - dF Y 6) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos H.hs.le (sub_neg.mpr h2).le) hM.le
    have hβ₂ : 0 < s * dF Y 1 / (dF Y 0 - dF Y 6) :=
      div_pos (mul_pos H.hs H.f1) hM
    have hD : 0 < (1 : ℝ) * (s * dF Y 1 / (dF Y 0 - dF Y 6)) -
        (s * (dA6 Y - Y 4 1) / (dF Y 0 - dF Y 6)) * 0 := by linarith
    exact rho3_closure_c043526_t1_aux H hg hF06 hA6b hb32 h26_1 h43_1 ha hb
      one_pos le_rfl hα₂ hβ₂ hD
      (wedge_comb hM ha hb one_pos le_rfl hα₂ hβ₂ hD
        H.p41.le (sub_nonneg.mpr h1) (by linarith [H.p41]) hn041)
      ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
  · -- Case 3: a = cr3 (Y 4 - Y 0) (Y 1 - Y 0), b = nG
    push Not at h1
    have ha : cr3 (Y 4 - Y 0) (Y 1 - Y 0) =
        (Y 4 1 / (dF Y 0 - dF Y 6)) • nE Y +
        ((dF Y 0 - dF Y 1) / (dF Y 0 - dF Y 6)) • nG Y := by
      have hM0 : dF Y 0 - dF Y 6 ≠ 0 := hM.ne'
      ext k
      have hk := congrFun hn041 k
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk ⊢
      field_simp [hM0]
      linarith
    have hb : nG Y = (0 : ℝ) • nE Y + (1 : ℝ) • nG Y := by simp
    have hα₁ : 0 < Y 4 1 / (dF Y 0 - dF Y 6) := div_pos H.p41 hM
    have hβ₁ : (dF Y 0 - dF Y 1) / (dF Y 0 - dF Y 6) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_neg.mpr h1).le hM.le
    have hD : 0 < (Y 4 1 / (dF Y 0 - dF Y 6)) * 1 -
        0 * ((dF Y 0 - dF Y 1) / (dF Y 0 - dF Y 6)) := by linarith
    exact rho3_closure_c043526_t1_aux H hg hF06 hA6b hb32 h26_1 h43_1 ha hb
      hα₁ hβ₁ le_rfl one_pos hD
      ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
      (wedge_comb hM ha hb hα₁ hβ₁ le_rfl one_pos hD
        (mul_nonneg H.hs.le (sub_nonneg.mpr h2)) (mul_pos H.hs H.f1).le
        (by nlinarith [mul_pos H.hs H.f1, mul_nonneg H.hs.le (sub_nonneg.mpr h2)]) hn351)
  · -- Case 4: a = cr3 (Y 4 - Y 0) (Y 1 - Y 0), b = cr3 (Y 5 - Y 3) (Y 1 - Y 3)
    push Not at h1 h2
    have ha : cr3 (Y 4 - Y 0) (Y 1 - Y 0) =
        (Y 4 1 / (dF Y 0 - dF Y 6)) • nE Y +
        ((dF Y 0 - dF Y 1) / (dF Y 0 - dF Y 6)) • nG Y := by
      have hM0 : dF Y 0 - dF Y 6 ≠ 0 := hM.ne'
      ext k
      have hk := congrFun hn041 k
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk ⊢
      field_simp [hM0]
      linarith
    have hb : cr3 (Y 5 - Y 3) (Y 1 - Y 3) =
        (s * (dA6 Y - Y 4 1) / (dF Y 0 - dF Y 6)) • nE Y +
        (s * dF Y 1 / (dF Y 0 - dF Y 6)) • nG Y := by
      have hM0 : dF Y 0 - dF Y 6 ≠ 0 := hM.ne'
      ext k
      have hk := congrFun hn351 k
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk ⊢
      field_simp [hM0]
      linarith
    have hα₁ : 0 < Y 4 1 / (dF Y 0 - dF Y 6) := div_pos H.p41 hM
    have hβ₁ : (dF Y 0 - dF Y 1) / (dF Y 0 - dF Y 6) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_neg.mpr h1).le hM.le
    have hα₂ : s * (dA6 Y - Y 4 1) / (dF Y 0 - dF Y 6) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos H.hs.le (sub_neg.mpr h2).le) hM.le
    have hβ₂ : 0 < s * dF Y 1 / (dF Y 0 - dF Y 6) :=
      div_pos (mul_pos H.hs H.f1) hM
    have hD : 0 < (Y 4 1 / (dF Y 0 - dF Y 6)) * (s * dF Y 1 / (dF Y 0 - dF Y 6)) -
        (s * (dA6 Y - Y 4 1) / (dF Y 0 - dF Y 6)) * ((dF Y 0 - dF Y 1) / (dF Y 0 - dF Y 6)) := by
      have hM0 : dF Y 0 - dF Y 6 ≠ 0 := hM.ne'
      have hid : (Y 4 1 / (dF Y 0 - dF Y 6)) * (s * dF Y 1 / (dF Y 0 - dF Y 6)) -
          (s * (dA6 Y - Y 4 1) / (dF Y 0 - dF Y 6)) * ((dF Y 0 - dF Y 1) / (dF Y 0 - dF Y 6)) =
          s * (Y 4 1 * dF Y 0 + dA6 Y * (dF Y 1 - dF Y 0)) / (dF Y 0 - dF Y 6) ^ 2 := by
        field_simp [hM0]; ring
      rw [hid]
      exact div_pos (mul_pos H.hs (add_pos (mul_pos H.p41 H.f0) (mul_pos H.a6 (sub_pos.mpr h1))))
        (sq_pos_of_pos hM)
    exact rho3_closure_c043526_t1_aux H hg hF06 hA6b hb32 h26_1 h43_1 ha hb
      hα₁ hβ₁ hα₂ hβ₂ hD
      ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
      ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩

/-- Closure of `rho3 Y` in `C043526 = (0, 4, 3, 5, 2, 6)` for all `1 ≤ t`, without `ht1_dir`. -/
theorem rho3_closure_c043526' {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : 1 ≤ t) (hg : dg Y < 0) (hF06 : dF Y 6 < dF Y 0)
    (hA6b : -dBk Y 2 < dA6 Y) (hb32 : dBk Y 3 < dBk Y 2)
    (h26_1 : 0 < (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6)
    (h43_1 : 0 < (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, rho3 Y]).det) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yC6 Y)) ∧
      rho3 Y ∈ closure (cellSet (Finset.univ.image Y) (yC6 Y)) := by
  rcases eq_or_lt_of_le ht1 with rfl | hgt
  · exact rho3_closure_c043526_t1 H hg hF06 hA6b hb32 h26_1 h43_1
  · exact rho3_closure_c043526 H ht1 hg hF06 hA6b hb32 h26_1 h43_1 (fun h => absurd h hgt.ne')

/-- Tail conv-pair row on the 6-cycle `C043526 = (0, 4, 3, 5, 2, 6)` for `t ≥ 1`,
without the `ht1_dir` hypothesis: `0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ rho3 Y` under `¬ IsRupert`. -/
theorem c043526_of_not_rupert' {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : 1 ≤ t) (hg : dg Y < 0) (hF06 : dF Y 6 < dF Y 0)
    (hA6b : -dBk Y 2 < dA6 Y) (hb32 : dBk Y 3 < dBk Y 2)
    (h26_1 : 0 < (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6)
    (h43_1 : 0 < (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, rho3 Y]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ rho3 Y := by
  obtain ⟨⟨q₀, hq₀⟩, hρ⟩ := rho3_closure_c043526' H ht1 hg hF06 hA6b hb32 h26_1 h43_1
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hσ : (Y 6 - Y 0) ∈ closure (convSet (yC6 Y)) := by
    refine Minimality.CornerEQ.mem_closure_convSet
      (cellSet_subset_convSet (by norm_num) (yC6_inj H) yC6_mem hq₀) fun i => ?_
    have hi := zc6 i
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · have e0 : yC6 Y (0 + 1) = Y 4 := rfl
      have e1 : yC6 Y (0 + 2) = Y 3 := rfl
      have e2 : yC6 Y 0 = Y 0 := rfl
      have h : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 6 - Y 0]).det = t * dA6 Y := by chkW
      dsimp [omega]; rw [e0, e1, e2, h]; exact (mul_pos H.ht H.a6).le
    · have e0 : yC6 Y (1 + 1) = Y 3 := rfl
      have e1 : yC6 Y (1 + 2) = Y 5 := rfl
      have e2 : yC6 Y 1 = Y 4 := rfl
      have h : (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, Y 6 - Y 0]).det = (s + t - 1) * dA6 Y := by chkW
      dsimp [omega]; rw [e0, e1, e2, h]; exact (mul_pos H.hst H.a6).le
    · have e0 : yC6 Y (2 + 1) = Y 5 := rfl
      have e1 : yC6 Y (2 + 2) = Y 2 := rfl
      have e2 : yC6 Y 2 = Y 3 := rfl
      have h : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, Y 6 - Y 0]).det = dF Y 0 - dF Y 6 := by chkW
      dsimp [omega]; rw [e0, e1, e2, h]; exact (sub_pos.mpr hF06).le
    · have e0 : yC6 Y (3 + 1) = Y 2 := rfl
      have e1 : yC6 Y (3 + 2) = Y 6 := rfl
      have e2 : yC6 Y 3 = Y 5 := rfl
      have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, Y 6 - Y 0]).det =
          -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by chkW
      dsimp [omega]; rw [e0, e1, e2, h]; exact (neg_pos.mpr H.c6).le
    · have e0 : yC6 Y (4 + 1) = Y 6 := rfl
      have e1 : yC6 Y (4 + 2) = Y 0 := rfl
      have e2 : yC6 Y 4 = Y 2 := rfl
      have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, Y 6 - Y 0]).det = 0 := by chkW
      dsimp [omega]; rw [e0, e1, e2, h]
    · have e0 : yC6 Y (5 + 1) = Y 0 := rfl
      have e1 : yC6 Y (5 + 2) = Y 4 := rfl
      have e2 : yC6 Y 5 = Y 6 := rfl
      have h : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, Y 6 - Y 0]).det = 0 := by chkW
      dsimp [omega]; rw [e0, e1, e2, h]
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 6) E hE _
    (yC6_inj H) (Finset.univ.image Y) yC6_mem hρ hσ hlt)

end Minimality.TailRowC043526W
