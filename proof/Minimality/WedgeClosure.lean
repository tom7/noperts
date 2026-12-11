module

public import Minimality.TailRowsEG

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.WedgeClosure

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE Minimality.TailRow2346 Minimality.TailRowsEG

/-- (1) Wedge direction: `n = α a + β b` (α, β ≥ 0, α + β > 0), `0 < det[a,b,ρ]` gives
`0 < n . (b x ρ + ρ x a)`. -/
theorem wedge_dir_pos {a b ρ n : Fin 3 → ℝ} (hab : 0 < (Matrix.of ![a, b, ρ]).det)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β) (hn : n = α • a + β • b) :
    0 < dotp n (cr3 b ρ + cr3 ρ a) := by
  have key : dotp n (cr3 b ρ + cr3 ρ a) = (α + β) * (Matrix.of ![a, b, ρ]).det := by
    subst hn
    simp only [dotp, cr3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [key]; exact mul_pos hαβ hab

/-- (2) Closure of a cell cone when every vanishing cell normal lies in the cone of `a`, `b`. -/
theorem mem_closure_cellSet_wedge {k : ℕ} [NeZero k] {Y : Finset (Fin 3 → ℝ)}
    {y : ZMod k → Fin 3 → ℝ} {ρ a b : Fin 3 → ℝ} (hab : 0 < (Matrix.of ![a, b, ρ]).det)
    (h : ∀ i : ZMod k, ∀ v ∈ Y, v ≠ y i → v ≠ y (i + 1) →
      0 < (Matrix.of ![y (i + 1) - y i, v - y i, ρ]).det ∨
      ((Matrix.of ![y (i + 1) - y i, v - y i, ρ]).det = 0 ∧
        ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
          cr3 (y (i + 1) - y i) (v - y i) = α • a + β • b)) :
    (∃ q₀, q₀ ∈ cellSet Y y) ∧ ρ ∈ closure (cellSet Y y) := by
  refine mem_closure_cellSet_dir (d := cr3 b ρ + cr3 ρ a) ?_
  intro i v hv h1 h2
  rcases h i v hv h1 h2 with hp | ⟨hz, α, β, hα, hβ, hαβ, hn⟩
  · exact Or.inl hp
  · refine Or.inr ⟨hz, ?_⟩
    rw [det_eq_dot]
    exact wedge_dir_pos hab hα hβ hαβ hn

/-! ### Row (4) weak literal -/

lemma cr3_cr3 (a b c : Fin 3 → ℝ) :
    cr3 (cr3 a b) c = (dotp a c) • b - (dotp b c) • a := by
  funext i; fin_cases i <;> simp [cr3, dotp] <;> ring

lemma L1 (Y : Fin 7 → Fin 3 → ℝ) (v u : Fin 7) :
    dotp (nE Y) (Y v - Y u) = dF Y u - dF Y v := by
  simp only [dotp, nE, cr3, dF, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
  ring

lemma L2 (Y : Fin 7 → Fin 3 → ℝ) (v u : Fin 7) :
    dotp (nG Y) (Y v - Y u) = dBk Y v - dBk Y u := by
  simp only [dotp, nG, cr3, dBk, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
  ring

lemma dF_2 (Y : Fin 7 → Fin 3 → ℝ) : dF Y 2 = 0 := by
  simp only [dF, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
lemma dF_3 (Y : Fin 7 → Fin 3 → ℝ) : dF Y 3 = 0 := by
  simp only [dF, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
lemma dF_5 (Y : Fin 7 → Fin 3 → ℝ) : dF Y 5 = 0 := by
  simp only [dF, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
lemma dBk_4 (Y : Fin 7 → Fin 3 → ℝ) : dBk Y 4 = 0 := by
  simp only [dBk, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
lemma dBk_6 (Y : Fin 7 → Fin 3 → ℝ) : dBk Y 6 = 0 := by
  simp only [dBk, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring

/-- on `F4 = F6`, `Y6 - Y4` is a positive multiple of `rho3`. -/
lemma ucomp {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (heq : dF Y 4 = dF Y 6) :
    (dF Y 6 - dF Y 0) • (Y 6 - Y 4) = rho3 Y := by
  have hr := rho_eq H
  have h0 : dotp (nE Y) (Y 6 - Y 4) = 0 := by rw [L1]; linarith
  have h1 : dotp (nG Y) (Y 6 - Y 4) = 0 := by rw [L2, dBk_4, dBk_6]; ring
  have hc : cr3 (rho3 Y) (Y 6 - Y 4) = 0 := by
    rw [hr, cr3_cr3, h0, h1]; simp
  have c0 := congrFun hc 0
  have c2 := congrFun hc 2
  have e1 : rho3 Y 1 = Y 4 1 * (dF Y 0 - dF Y 6) := by simp [rho3]
  have u1 : (Y 6 - Y 4) 1 = - Y 4 1 := by simp [H.hY6]
  have u0 : (Y 6 - Y 4) 0 = - Y 4 0 := by simp [H.hY6]
  have u2 : (Y 6 - Y 4) 2 = 1 - Y 4 2 := by simp [H.hY6]
  simp only [cr3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at c0 c2
  have hp : Y 4 1 ≠ 0 := H.p41.ne'
  funext i; fin_cases i
  · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ hp
    rw [u0]; rw [e1, u1, u0] at c2
    linear_combination c2
  · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
    rw [e1, u1]; ring
  · simp only [Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ hp
    rw [u2]; rw [e1, u1, u2] at c0
    linear_combination (-1) * c0

lemma cone_par {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (heq : dF Y 4 = dF Y 6)
    (hF60 : 0 < dF Y 6 - dF Y 0) (w : Fin 3 → ℝ)
    (h1 : 0 ≤ -dotp (nG Y) w) (h2 : 0 ≤ dotp (nE Y) w)
    (h3 : 0 < -dotp (nG Y) w + dotp (nE Y) w) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
      cr3 (Y 6 - Y 4) w = α • nE Y + β • nG Y := by
  have hu : Y 6 - Y 4 = (dF Y 6 - dF Y 0)⁻¹ • rho3 Y := by
    rw [← ucomp H heq, smul_smul, inv_mul_cancel₀ hF60.ne', one_smul]
  have hμ : 0 < (dF Y 6 - dF Y 0)⁻¹ := inv_pos.mpr hF60
  refine ⟨(dF Y 6 - dF Y 0)⁻¹ * (-dotp (nG Y) w), (dF Y 6 - dF Y 0)⁻¹ * dotp (nE Y) w,
    mul_nonneg hμ.le h1, mul_nonneg hμ.le h2, ?_, ?_⟩
  · rw [← mul_add]; exact mul_pos hμ h3
  · rw [hu, rho_eq H]
    funext i; fin_cases i <;> simp [cr3, dotp] <;> ring

lemma cone_par2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (heq : dF Y 4 = dF Y 6)
    (hF60 : 0 < dF Y 6 - dF Y 0) (w : Fin 3 → ℝ)
    (h1 : 0 ≤ -dotp (nG Y) w) (h2 : 0 ≤ dotp (nE Y) w)
    (h3 : 0 < -dotp (nG Y) w + dotp (nE Y) w) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
      cr3 w (Y 4 - Y 6) = α • nE Y + β • nG Y := by
  obtain ⟨α, β, ha, hb, hs, h⟩ := cone_par H heq hF60 w h1 h2 h3
  refine ⟨α, β, ha, hb, hs, ?_⟩
  rw [← h]
  funext i; fin_cases i <;> simp [cr3] <;> ring

lemma cone_E46 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (heq : dF Y 4 = dF Y 6)
    (hF60 : 0 < dF Y 6 - dF Y 0) (k : Fin 7) (hb : 0 < -dBk Y k) (hf : 0 ≤ dF Y 4 - dF Y k) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
      cr3 (Y 6 - Y 4) (Y k - Y 4) = α • nE Y + β • nG Y := by
  have e1 := L1 Y k 4
  have e2 := L2 Y k 4
  rw [dBk_4] at e2
  refine cone_par H heq hF60 _ ?_ ?_ ?_ <;> linarith

lemma cone_E63 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (heq : dF Y 4 = dF Y 6)
    (hF60 : 0 < dF Y 6 - dF Y 0) (hb : 0 < -dBk Y 3) (hf : 0 < dF Y 6) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
      cr3 (Y 3 - Y 6) (Y 4 - Y 6) = α • nE Y + β • nG Y := by
  have e1 := L1 Y 3 6
  have e2 := L2 Y 3 6
  rw [dBk_6, dF_3] at *
  refine cone_par2 H heq hF60 _ ?_ ?_ ?_ <;> linarith

/-! ### (3) weak row (4) -/

set_option maxHeartbeats 16000000 in
theorem rho3_closure_c04635_weak {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : 1 < t) (hg : dg Y < 0) (hF : dF Y 4 ≤ dF Y 6)
    (h4c : dA6 Y < -dBk Y 2)
    (h4d : 0 < dF Y 6 * (e0d Y - Y 4 1) - e0d Y * dF Y 1)
    (h4e : 0 < dA6 Y * (dF Y 1 - dF Y 0) + Y 4 1 * dF Y 0) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yC4 Y)) ∧
      rho3 Y ∈ closure (cellSet (Finset.univ.image Y) (yC4 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have ha2 : 0 < dA2 Y := H.a2
  have ha6 : 0 < dA6 Y := H.a6
  have hF0 : 0 < dF Y 0 := H.f0
  have hF1 : 0 < dF Y 1 := H.f1
  have hF4 : 0 < dF Y 4 := H.f4
  have hF6 : 0 < dF Y 6 := H.f6
  have hbk1 : 0 < -dBk Y 1 := neg_pos.mpr H.b1
  have hbk2 : 0 < -dBk Y 2 := neg_pos.mpr H.b2
  have hbk3 : 0 < -dBk Y 3 := neg_pos.mpr H.b3
  have hbk5 : 0 < -dBk Y 5 := neg_pos.mpr H.b5
  have hF04 : dF Y 0 - dF Y 4 = (1 - t) * dA2 Y := by chk2
  have ht1p : 0 < t - 1 := sub_pos.mpr ht1
  have he0 : 0 < e0d Y := H.e0
  have hF60 : 0 < dF Y 6 - dF Y 0 := by nlinarith [mul_pos ht1p ha2]
  have hng : 0 < -dg Y := neg_pos.mpr hg
  have hMa : 0 < (-dBk Y 2) - dA6 Y := sub_pos.mpr h4c
  have hρ1 : rho3 Y 1 ≠ 0 := by
    have : rho3 Y 1 = Y 4 1 * (dF Y 0 - dF Y 6) := by simp [rho3]
    rw [this]; exact (mul_neg_of_pos_of_neg H.p41 (by linarith)).ne
  have hdd : 0 < dotp (rho3 Y) (rho3 Y) := dotp_pos _ hρ1
  have hab : 0 < (Matrix.of ![nE Y, nG Y, rho3 Y]).det := by
    rw [det_eq_dot, ← rho_eq H]; exact hdd
  have hy0 : yC4 Y 0 = Y 0 := rfl
  have hy1 : yC4 Y 1 = Y 4 := rfl
  have hy2 : yC4 Y 2 = Y 6 := rfl
  have hy3 : yC4 Y 3 = Y 3 := rfl
  have hy4 : yC4 Y 4 = Y 5 := rfl
  have hF14 : dF Y 4 = dF Y 6 → 0 ≤ dF Y 4 - dF Y 1 := by
    intro heq
    by_contra hc
    push Not at hc
    rw [heq] at hc
    nlinarith [mul_pos hF6 H.p41, mul_neg_of_pos_of_neg he0 hc]
  refine mem_closure_cellSet_wedge (a := nE Y) (b := nG Y) hab ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := TailRowsEG.zc5 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- E04 v1
    have h : (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, rho3 Y]).det = (t - 1) * (dA2 Y) * (-dBk Y 1) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha2) hbk1) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, rho3 Y]).det = (t - 1) * (dA2 Y) * (-dBk Y 2) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha2) hbk2) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, rho3 Y]).det = (t - 1) * (dA2 Y) * (-dBk Y 3) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha2) hbk3) h.symm)
  · have h : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, rho3 Y]).det = (t - 1) * (dA2 Y) * (-dBk Y 5) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha2) hbk5) h.symm)
  · -- E04 v6
    have h0 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, rho3 Y]).det = 0 := by chk2
    have hc : cr3 (Y 4 - Y 0) (Y 6 - Y 0) = nG Y := by
      funext i; fin_cases i <;> simp [cr3, nE, nG] <;> ring
    exact Or.inr ⟨h0, 0, 1, le_refl _, zero_le_one, by norm_num, hc.trans (by simp)⟩
  · -- E46 v0
    have h0 : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, rho3 Y]).det = 0 := by chk2
    have hc : cr3 (Y 6 - Y 4) (Y 0 - Y 4) = nG Y := by
      funext i; fin_cases i <;> simp [cr3, nE, nG] <;> ring
    exact Or.inr ⟨h0, 0, 1, le_refl _, zero_le_one, by norm_num, hc.trans (by simp)⟩
  · -- E46 v1
    have h : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, rho3 Y]).det = (dF Y 6 - dF Y 4) * (-dBk Y 1) := by chk2
    rcases hF.lt_or_eq with hlt | heq
    · exact Or.inl (lt_of_lt_of_eq (mul_pos (sub_pos.mpr hlt) hbk1) h.symm)
    · exact Or.inr ⟨h.trans (by rw [heq]; ring), cone_E46 H heq hF60 1 hbk1 (hF14 heq)⟩
  · have h : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, rho3 Y]).det = (dF Y 6 - dF Y 4) * (-dBk Y 2) := by chk2
    rcases hF.lt_or_eq with hlt | heq
    · exact Or.inl (lt_of_lt_of_eq (mul_pos (sub_pos.mpr hlt) hbk2) h.symm)
    · exact Or.inr ⟨h.trans (by rw [heq]; ring),
        cone_E46 H heq hF60 2 hbk2 (by rw [dF_2]; linarith)⟩
  · have h : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, rho3 Y]).det = (dF Y 6 - dF Y 4) * (-dBk Y 3) := by chk2
    rcases hF.lt_or_eq with hlt | heq
    · exact Or.inl (lt_of_lt_of_eq (mul_pos (sub_pos.mpr hlt) hbk3) h.symm)
    · exact Or.inr ⟨h.trans (by rw [heq]; ring),
        cone_E46 H heq hF60 3 hbk3 (by rw [dF_3]; linarith)⟩
  · have h : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, rho3 Y]).det = (dF Y 6 - dF Y 4) * (-dBk Y 5) := by chk2
    rcases hF.lt_or_eq with hlt | heq
    · exact Or.inl (lt_of_lt_of_eq (mul_pos (sub_pos.mpr hlt) hbk5) h.symm)
    · exact Or.inr ⟨h.trans (by rw [heq]; ring),
        cone_E46 H heq hF60 5 hbk5 (by rw [dF_5]; linarith)⟩
  · -- E63 v0
    have h : (Matrix.of ![Y 3 - Y 6, Y 0 - Y 6, rho3 Y]).det = (e0d Y) * (dF Y 6 - dF Y 0) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos he0 hF60) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 1 - Y 6, rho3 Y]).det = dF Y 6 * (e0d Y - Y 4 1) - e0d Y * dF Y 1 := by chk2
    exact Or.inl (lt_of_lt_of_eq h4d h.symm)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6, rho3 Y]).det = (dF Y 6) * (-dg Y) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF6 hng) h.symm)
  · -- E63 v4
    have h : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, rho3 Y]).det = (e0d Y) * (dF Y 6 - dF Y 4) := by chk2
    rcases hF.lt_or_eq with hlt | heq
    · exact Or.inl (lt_of_lt_of_eq (mul_pos he0 (sub_pos.mpr hlt)) h.symm)
    · exact Or.inr ⟨h.trans (by rw [heq]; ring), cone_E63 H heq hF60 hbk3 hF6⟩
  · have h : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, rho3 Y]).det = (dF Y 6) * (dA6 Y) * (t - 1) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos hF6 ha6) ht1p) h.symm)
  · -- E35 v0
    have h : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, rho3 Y]).det = (t - 1) * (dA6 Y) * (dF Y 0) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha6) hF0) h.symm)
  · have h : (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, rho3 Y]).det = (t - 1) * (dA6 Y) * (dF Y 1) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha6) hF1) h.symm)
  · have h0 : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, rho3 Y]).det = 0 := by chk2
    have hc : cr3 (Y 5 - Y 3) (Y 2 - Y 3) = nE Y := by
      funext i; fin_cases i <;> simp [cr3, nE, nG] <;> ring
    exact Or.inr ⟨h0, 1, 0, zero_le_one, le_refl _, by norm_num, hc.trans (by simp)⟩
  · have h : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, rho3 Y]).det = (t - 1) * (dA6 Y) * (dF Y 4) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha6) hF4) h.symm)
  · have h : (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, rho3 Y]).det = (t - 1) * (dA6 Y) * (dF Y 6) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha6) hF6) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, rho3 Y]).det = dA6 Y * (dF Y 1 - dF Y 0) + Y 4 1 * dF Y 0 := by chk2
    exact Or.inl (lt_of_lt_of_eq h4e h.symm)
  · have h : (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, rho3 Y]).det = (dF Y 0) * ((-dBk Y 2) - dA6 Y) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF0 hMa) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, rho3 Y]).det = (dF Y 0) * (dA6 Y) * (t - 1) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos hF0 ha6) ht1p) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, rho3 Y]).det = (dA6 Y) * (dA2 Y) * (t - 1) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ha6 ha2) ht1p) h.symm)
  · have h : (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, rho3 Y]).det = (dA6 Y) * (dF Y 6 - dF Y 0) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos ha6 hF60) h.symm)

/-- (3) Tail conv-pair row (4) with `F4 ≤ F6` (weak).  Other literals unchanged. -/
theorem c04635_of_not_rupert_weak {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : 1 < t) (hg : dg Y < 0) (hF : dF Y 4 ≤ dF Y 6)
    (h4c : dA6 Y < -dBk Y 2)
    (h4d : 0 < dF Y 6 * (e0d Y - Y 4 1) - e0d Y * dF Y 1)
    (h4e : 0 < dA6 Y * (dF Y 1 - dF Y 0) + Y 4 1 * dF Y 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 3)) ⬝ᵥ rho3 Y := by
  obtain ⟨hq₀, hρ⟩ := rho3_closure_c04635_weak H ht1 hg hF h4c h4d h4e
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hσ := sig4 H hq₀ (Y 6 - Y 3)
    (by have h : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 6 - Y 3]).det = e0d Y := by chk2
        rw [h]; exact H.e0.le)
    (by have h : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 6 - Y 3]).det = 0 := by chk2
        rw [h])
    (by have h : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, Y 6 - Y 3]).det = 0 := by chk2
        rw [h])
    (by have h : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 6 - Y 3]).det = s * dA6 Y := by chk2
        rw [h]; exact (mul_pos H.hs H.a6).le)
    (by have h : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 6 - Y 3]).det = dA6 Y := by chk2
        rw [h]; exact H.a6.le)
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (yC4 Y)
    (yC4_inj H) (Finset.univ.image Y) yC4_mem hρ hσ hlt)

/-! ### (4) exact point ON the stratum `F4 = F6` -/
noncomputable def Yexw : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![7, 45/4, 27/4], ![3, 4, 7/2], ![3, 7/2, 1], ![0, 0, 1]]

lemma facts_exw : Facts Yexw (3/2) (3/2) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [Yexw] <;> (try norm_num))
  | (simp [Yexw, Matrix.det_fin_three]; try norm_num)

lemma lits_exw : (1 : ℝ) < 3/2 ∧ dg Yexw < 0 ∧ dF Yexw 4 = dF Yexw 6 ∧
    dA6 Yexw < -dBk Yexw 2 ∧
    0 < dF Yexw 6 * (e0d Yexw - Yexw 4 1) - e0d Yexw * dF Yexw 1 ∧
    0 < dA6 Yexw * (dF Yexw 1 - dF Yexw 0) + Yexw 4 1 * dF Yexw 0 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [Yexw, dg, dF, dBk, A4, dA6, e0d, Matrix.det_fin_three] <;> norm_num

end Minimality.WedgeClosure
