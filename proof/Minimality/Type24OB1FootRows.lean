module

public import Minimality.Type24OB1FootWin

/-!
# Type24OB1FootRows

Type 24 OB1 foot letters, tightened: frow_* helpers; foot_hF_sign (det24 x * det3 (x6-x0) (x1-x0) N016 > 0, so hF holds with s = eps = sign det24); foot_hdir_id (det3 N (x6-x0) m* = -det3 (x6-x0)(x1-x0) N016) and foot_hdir_row (sigma = -eps works for hdir, same sigma as hF); foot_rupert_five' / foot_rupert_four' without hdir, hF (sigma = -foot_eps x inside the hR rows); fwin_faceChordView' without hF; fwin_uni_four: UniOrSep of the 4-rim (0,6,3,5) at u(s) from six nonzero depth rows frow_D and two interleaving sign rows. Satisfiable at M_u1_u901_123_C31_D_best (EXACT, C++ BigRat, not Lean): frame det24 = 1, eps = 1, sigma = -1, 20 of 20 five-rim rows negative, distinct depths, noncrown; depth rows at s* +- 0.01 and +- 0.001: all six nonzero, hn and hp hold.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.T24.Foot

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.FaceChord

section frow
variable {x : Fin 7 → ℝ³}

theorem frow_N_c (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, x 2 - x 1⟫ < 0 := by
  rw [F.inner_sub, F.zero 1 1 (by simp [s0x_S24])]
  have := F.neg 1 2 (by simp [s0x_S24]); linarith

theorem frow_P_eq (F : S0xFac 9 s0x_S24 x) :
    det3 (x 6 - x 0) (x 1 - x 0) (F.N 1) = - det3 (x 6 - x 1) (x 0 - x 1) (F.N 1) := by
  simp only [fwin_det3_vol, vol3, PiLp.sub_apply]; ring

theorem frow_det_P (F : S0xFac 9 s0x_S24 x) :
    det24 x * ⟪F.N 1, F.N 1⟫ = det3 (x 6 - x 1) (x 0 - x 1) (F.N 1) * ⟪x 2 - x 1, F.N 1⟫ := by
  have h := fwin_orth (x 0 - x 1) (F.N 1) (x 6 - x 1) (x 2 - x 1)
    (by rw [real_inner_comm]; exact fwin_N_perp0 F) (by rw [real_inner_comm]; exact fwin_N_perp6 F)
  have e : vol3 (x 0 - x 1) (F.N 1) (x 6 - x 1) = det3 (x 6 - x 1) (x 0 - x 1) (F.N 1) := by
    rw [fwin_det3_vol]; simp only [vol3]; ring
  rw [e] at h
  have : det24 x = vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := rfl
  rw [this]; linarith

/-- **hF sign.**  `det24 x` and `det3 (x6 - x0) (x1 - x0) N016` have the same strict sign. -/
theorem foot_hF_sign (F : S0xFac 9 s0x_S24 x) (hD : det24 x ≠ 0) :
    0 < det24 x * det3 (x 6 - x 0) (x 1 - x 0) (F.N 1) := by
  have hNN : 0 < ⟪F.N 1, F.N 1⟫ := real_inner_self_pos.2 (foot_N_ne F)
  have hc := frow_N_c F
  have e : det24 x * ⟪F.N 1, F.N 1⟫ = -(det3 (x 6 - x 0) (x 1 - x 0) (F.N 1)) * ⟪x 2 - x 1, F.N 1⟫ := by
    rw [frow_det_P F, frow_P_eq F]; ring
  set P := det3 (x 6 - x 0) (x 1 - x 0) (F.N 1) with hP
  set d := det24 x
  set NN := ⟪F.N 1, F.N 1⟫
  set cN := ⟪x 2 - x 1, F.N 1⟫
  have hc' : cN < 0 := by linarith [real_inner_comm (F.N 1) (x 2 - x 1)]
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0] at e
    have : d * NN = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hD h
    · exact hNN.ne' h
  have h1 : 0 < d * P * NN := by
    have : d * P * NN = P ^ 2 * (-cN) := by linear_combination P * e
    rw [this]; exact mul_pos (by positivity) (by linarith)
  exact (mul_pos_iff_of_pos_right hNN).1 h1

/-- The frame orientation `ε = sign (det24 x)`. -/
noncomputable def foot_eps (x : Fin 7 → ℝ³) : ℝ := if 0 < det24 x then 1 else -1

theorem foot_eps_cases (x : Fin 7 → ℝ³) : foot_eps x = 1 ∨ foot_eps x = -1 := by
  unfold foot_eps; split_ifs <;> simp

/-- `hF` row: `0 < ε det3 (x6 - x0) (x1 - x0) N016`. -/
theorem foot_hF_row (F : S0xFac 9 s0x_S24 x) (hD : det24 x ≠ 0) :
    0 < foot_eps x * det3 (x 6 - x 0) (x 1 - x 0) (F.N 1) := by
  have h := foot_hF_sign F hD
  unfold foot_eps
  split_ifs with hp
  · linarith [(pos_iff_pos_of_mul_pos h).1 hp]
  · have hn : det24 x < 0 := lt_of_le_of_ne (not_lt.1 hp) hD
    have := (neg_iff_neg_of_mul_pos h).1 hn
    linarith

theorem foot_hF_ne (F : S0xFac 9 s0x_S24 x) (hD : det24 x ≠ 0) :
    det3 (x 6 - x 0) (x 1 - x 0) (F.N 1) ≠ 0 := by
  intro h; have := foot_hF_sign F hD; rw [h, mul_zero] at this; exact lt_irrefl _ this

theorem foot_hdir_id (F : S0xFac 9 s0x_S24 x) :
    det3 (F.N 1) (x 6 - x 0) (foot_m x) = - det3 (x 6 - x 0) (x 1 - x 0) (F.N 1) := by
  rw [fwin_det3_vol, fwin_det3_vol]
  simp only [foot_m, vol3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- `hdir` row with `σ = -ε`: `0 < (-ε) det3 N (x6 - x0) m*`. -/
theorem foot_hdir_row (F : S0xFac 9 s0x_S24 x) (hD : det24 x ≠ 0) :
    0 < (- foot_eps x) * det3 (F.N 1) (x 6 - x 0) (foot_m x) := by
  rw [foot_hdir_id]; have := foot_hF_row F hD; linarith

theorem foot_rupert_five' (F : S0xFac 9 s0x_S24 x) (hD : det24 x ≠ 0) (hO : H24K.SAT.OB1 x)
    (hR : ∀ i : ZMod 5, i ≠ 0 → ∀ j : Fin 7, j ≠ foot_r5 i → j ≠ foot_r5 (i + 1) →
      0 < (- foot_eps x) * det3 (x (foot_r5 (i + 1)) - x (foot_r5 i)) (x j - x (foot_r5 i)) (foot_m x))
    (d63 : ⟪x 6, foot_m x⟫ ≠ ⟪x 3, foot_m x⟫) (d65 : ⟪x 6, foot_m x⟫ ≠ ⟪x 5, foot_m x⟫)
    (d23 : ⟪x 2, foot_m x⟫ ≠ ⟪x 3, foot_m x⟫) (d25 : ⟪x 2, foot_m x⟫ ≠ ⟪x 5, foot_m x⟫)
    (d35 : ⟪x 3, foot_m x⟫ ≠ ⟪x 5, foot_m x⟫)
    (hnc : ⟪x 6, foot_m x⟫ < ⟪x 5, foot_m x⟫ ∨ ⟪x 3, foot_m x⟫ < ⟪x 2, foot_m x⟫ ∨
      ⟪x 3, foot_m x⟫ < ⟪x 5, foot_m x⟫) :
    IsRupert (Finset.univ.image x) := by
  have hσ : (- foot_eps x) = 1 ∨ (- foot_eps x) = -1 := by
    rcases foot_eps_cases x with h | h <;> simp [h]
  exact foot_rupert_five F hD hO (- foot_eps x) (foot_eps x) hσ (foot_hdir_row F hD) (foot_hF_row F hD)
    hR d63 d65 d23 d25 d35 hnc

theorem foot_rupert_four' (F : S0xFac 9 s0x_S24 x) (hD : det24 x ≠ 0) (hO : H24K.SAT.OB1 x)
    (hR : ∀ i : ZMod 4, i ≠ 0 → ∀ j : Fin 7, j ≠ foot_r4 i → j ≠ foot_r4 (i + 1) →
      0 < (- foot_eps x) * det3 (x (foot_r4 (i + 1)) - x (foot_r4 i)) (x j - x (foot_r4 i)) (foot_m x))
    (d63 : ⟪x 6, foot_m x⟫ ≠ ⟪x 3, foot_m x⟫) (d65 : ⟪x 6, foot_m x⟫ ≠ ⟪x 5, foot_m x⟫)
    (d35 : ⟪x 3, foot_m x⟫ ≠ ⟪x 5, foot_m x⟫) :
    IsRupert (Finset.univ.image x) := by
  have hσ : (- foot_eps x) = 1 ∨ (- foot_eps x) = -1 := by
    rcases foot_eps_cases x with h | h <;> simp [h]
  exact foot_rupert_four F hD hO (- foot_eps x) (foot_eps x) hσ (foot_hdir_row F hD) (foot_hF_row F hD)
    hR d63 d65 d35

/-- `fwin_faceChordView` without the `hF` hypothesis (it follows from `S0xFac` and `det24 ≠ 0`). -/
theorem fwin_faceChordView' (F : S0xFac 9 s0x_S24 x) (hD : det24 x ≠ 0) (hO : H24K.SAT.OB1 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7) (hr0 : r 0 = 0) (hr1 : r 1 = 6)
    (w : ZMod k) (ρ s : ℝ) (hρ : ρ ≠ 0) (hs0 : 0 < s) (hs1 : s < 1)
    (hcyc : ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 →
      0 < ρ * det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) (fwin_u x s))
    (hin : ∀ q, q ∉ s0x_S24 1 → (∀ j, q ≠ r j) → ∀ i : ZMod k,
      0 < ρ * det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) (fwin_u x s))
    (hz : ∀ i j : ZMod k, i ≠ j →
      (fwin_H x (r i) - fwin_H x (r j)) + (s - foot_s x) * (fwin_Q x (r i) - fwin_Q x (r j)) ≠ 0)
    (hU : UniOrSep (fun i => x (r i)) (fwin_u x s))
    (hwS : r w ∉ s0x_S24 1)
    (hfar : ∀ m, m ≠ w → r m ∉ s0x_S24 1 → F.f 1 (x (r w)) < F.f 1 (x (r m)))
    (hw : fwin_H x (r w) ≠ ⟪foot_m x, foot_m x⟫) :
    FaceChordView F 1 :=
  fwin_faceChordView F hD hO hk r hr0 hr1 w ρ s hρ hs0 hs1 hcyc hin hz hU hwS hfar (foot_hF_ne F hD) hw

/-! ## UniOrSep on the 4-rim `(0, 6, 3, 5)` at `u(s)` -/

/-- Depth difference `D v w = ⟪x v - x w, -u(s)⟫ = (H_v - H_w) + (s - s*) (Q_v - Q_w)`. -/
noncomputable def frow_D (x : Fin 7 → ℝ³) (s : ℝ) (v w : Fin 7) : ℝ :=
  (fwin_H x v - fwin_H x w) + (s - foot_s x) * (fwin_Q x v - fwin_Q x w)

theorem frow_lt (x : Fin 7 → ℝ³) (s : ℝ) (v w : Fin 7) (h : 0 < frow_D x s v w) :
    ⟪x v, fwin_u x s⟫ < ⟪x w, fwin_u x s⟫ := by
  have := fwin_depth_diff x s v w; unfold frow_D at h; linarith

theorem frow_gt (x : Fin 7 → ℝ³) (s : ℝ) (v w : Fin 7) (h : frow_D x s v w < 0) :
    ⟪x w, fwin_u x s⟫ < ⟪x v, fwin_u x s⟫ := by
  have := fwin_depth_diff x s v w; unfold frow_D at h; linarith

theorem frow_ne (x : Fin 7 → ℝ³) (s : ℝ) (v w : Fin 7) (h : frow_D x s v w ≠ 0) :
    ⟪x v, fwin_u x s⟫ ≠ ⟪x w, fwin_u x s⟫ := by
  intro e
  have := fwin_depth_diff x s v w
  apply h; unfold frow_D; rw [e, sub_self] at this; linarith

theorem frow_su4 {z : ZMod 4 → ℝ} (hinj : Function.Injective z)
    (hn : z 0 < z 1 ∨ z 0 < z 3 ∨ z 2 < z 1 ∨ z 2 < z 3)
    (hp : z 1 < z 0 ∨ z 3 < z 0 ∨ z 1 < z 2 ∨ z 3 < z 2) : StrictUnimodal z := by
  have d01 : z 0 ≠ z 1 := fun h => by have := hinj h; revert this; decide
  have d02 : z 0 ≠ z 2 := fun h => by have := hinj h; revert this; decide
  have d03 : z 0 ≠ z 3 := fun h => by have := hinj h; revert this; decide
  have d12 : z 1 ≠ z 2 := fun h => by have := hinj h; revert this; decide
  have d13 : z 1 ≠ z 3 := fun h => by have := hinj h; revert this; decide
  have d23 : z 2 ≠ z 3 := fun h => by have := hinj h; revert this; decide
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i
    · exact d01
    · exact d12
    · exact d23
    · exact fun h => d03 h.symm
  · rw [Finset.card_filter]
    have hu : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [hu]
    have e1 : (0 : ZMod 4) - 1 = 3 := by decide
    have e2 : (1 : ZMod 4) - 1 = 0 := by decide
    have e3 : (2 : ZMod 4) - 1 = 1 := by decide
    have e4 : (3 : ZMod 4) - 1 = 2 := by decide
    have f1 : (0 : ZMod 4) + 1 = 1 := by decide
    have f2 : (1 : ZMod 4) + 1 = 2 := by decide
    have f3 : (2 : ZMod 4) + 1 = 3 := by decide
    have f4 : (3 : ZMod 4) + 1 = 0 := by decide
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [e1, e2, e3, e4, f1, f2, f3, f4]
    rcases lt_or_gt_of_ne d01 with h01 | h01 <;> rcases lt_or_gt_of_ne d02 with h02 | h02 <;>
    rcases lt_or_gt_of_ne d03 with h03 | h03 <;> rcases lt_or_gt_of_ne d12 with h12 | h12 <;>
    rcases lt_or_gt_of_ne d13 with h13 | h13 <;> rcases lt_or_gt_of_ne d23 with h23 | h23 <;>
    simp [h01, h02, h03, h12, h13, h23, not_lt_of_gt, not_lt_of_ge, h01.le, h02.le, h03.le, h12.le,
      h13.le, h23.le] <;> first | omega |
      (exfalso; rcases hn with h | h | h | h <;> linarith) |
      (exfalso; rcases hp with h | h | h | h <;> linarith)

/-- **`UniOrSep` for the 4-rim `(0, 6, 3, 5)` at the window view `u(s)`** from depth rows.  The six
depth differences `D v w = (H_v - H_w) + (s - s*)(Q_v - Q_w)` are nonzero, and the two diagonals
`{0, 3}` (rim positions 0, 2) and `{6, 5}` (positions 1, 3) interleave: some `D` has each sign.
(`D v w > 0` means `x_v` is deeper-negative, i.e. `⟪x_v, u(s)⟫ < ⟪x_w, u(s)⟫`.) -/
theorem fwin_uni_four (x : Fin 7 → ℝ³) (s : ℝ)
    (d06 : frow_D x s 0 6 ≠ 0) (d03 : frow_D x s 0 3 ≠ 0) (d05 : frow_D x s 0 5 ≠ 0)
    (d63 : frow_D x s 6 3 ≠ 0) (d65 : frow_D x s 6 5 ≠ 0) (d35 : frow_D x s 3 5 ≠ 0)
    (hn : 0 < frow_D x s 0 6 ∨ 0 < frow_D x s 0 5 ∨ 0 < frow_D x s 3 6 ∨ 0 < frow_D x s 3 5)
    (hp : frow_D x s 0 6 < 0 ∨ frow_D x s 0 5 < 0 ∨ frow_D x s 3 6 < 0 ∨ frow_D x s 3 5 < 0) :
    UniOrSep (fun i => x (foot_r4 i)) (fwin_u x s) := by
  have sw : ∀ v w, frow_D x s w v = - frow_D x s v w := fun v w => by unfold frow_D; ring
  have n36 : frow_D x s 3 6 ≠ 0 := by rw [sw]; exact neg_ne_zero.2 d63
  have n30 : frow_D x s 3 0 ≠ 0 := by rw [sw]; exact neg_ne_zero.2 d03
  have n50 : frow_D x s 5 0 ≠ 0 := by rw [sw]; exact neg_ne_zero.2 d05
  have n60 : frow_D x s 6 0 ≠ 0 := by rw [sw]; exact neg_ne_zero.2 d06
  have n56 : frow_D x s 5 6 ≠ 0 := by rw [sw]; exact neg_ne_zero.2 d65
  have n53 : frow_D x s 5 3 ≠ 0 := by rw [sw]; exact neg_ne_zero.2 d35
  left
  have hv : ∀ p q : ZMod 4, p ≠ q → frow_D x s (foot_r4 p) (foot_r4 q) ≠ 0 := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp [foot_r4] at hpq ⊢ <;> first | exact absurd rfl hpq | with_reducible exact d06 | with_reducible exact d03 | with_reducible exact d05 | with_reducible exact d63 | with_reducible exact d65 | with_reducible exact d35 | with_reducible exact n36 | with_reducible exact n30 | with_reducible exact n50 | with_reducible exact n60 | with_reducible exact n56 | with_reducible exact n53
  have hinj : Function.Injective (fun i : ZMod 4 => ⟪x (foot_r4 i), fwin_u x s⟫) := by
    intro p q h
    by_contra hne
    exact frow_ne x s _ _ (hv p q hne) h
  refine frow_su4 hinj ?_ ?_
  · rcases hn with h | h | h | h
    · exact Or.inl (frow_lt x s 0 6 h)
    · exact Or.inr (Or.inl (frow_lt x s 0 5 h))
    · exact Or.inr (Or.inr (Or.inl (frow_lt x s 3 6 h)))
    · exact Or.inr (Or.inr (Or.inr (frow_lt x s 3 5 h)))
  · rcases hp with h | h | h | h
    · exact Or.inl (frow_gt x s 0 6 h)
    · exact Or.inr (Or.inl (frow_gt x s 0 5 h))
    · exact Or.inr (Or.inr (Or.inl (frow_gt x s 3 6 h)))
    · exact Or.inr (Or.inr (Or.inr (frow_gt x s 3 5 h)))

end frow
end Minimality.T24.Foot
