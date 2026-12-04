module

public import Minimality.Type24OB1Foot
public import Minimality.FaceChordFac

/-!
# Type24OB1FootWin

Type 24 OB1, f4 window (facet 016, chord 0-6, views u(s) = (x1-x0) - s (x6-x0)): FK0 depth identity at u(s) (fwin_depth, fwin_depth_diff, oblique forms fwin_H_obl, fwin_Q_obl), FK1 hoff identity zeta det3 (x6-x0)(xw-x0) N016 = det3 (x6-x1)(x0-x1) N016 (H_w - zeta) (fwin_hoff_id, fwin_hoff), FK2 generic letter fwin_faceChordView (FaceChordView F 1 at u(s) from rim rows, linear depth rows, UniOrSep, strict min w, hoff row).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace

namespace Minimality.T24.Foot

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.FaceChord

theorem fwin_det3_vol (a b c : ℝ³) : det3 a b c = vol3 a b c := by
  unfold det3 cross vol3
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The view of the `016` window: `u(s) = (x1 - x0) - s (x6 - x0) = -m(s)`. -/
noncomputable def fwin_u (x : Fin 7 → ℝ³) (s : ℝ) : ℝ³ := (x 1 - x 0) - s • (x 6 - x 0)

/-- `H_v = ⟪x_v - x1, m*⟫` (`= ζ h_v`). -/
noncomputable def fwin_H (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ := ⟪x v - x 1, foot_m x⟫

/-- `Q_v = ⟪x_v - x1, x6 - x0⟫`. -/
noncomputable def fwin_Q (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ := ⟪x v - x 1, x 6 - x 0⟫

theorem fwin_u_eq (x : Fin 7 → ℝ³) (s : ℝ) :
    fwin_u x s = -(foot_m x + (s - foot_s x) • (x 6 - x 0)) := by
  unfold fwin_u foot_m; module

/-- **FK0** (depth identity at view `u(s)`). -/
theorem fwin_depth (x : Fin 7 → ℝ³) (s : ℝ) (v : Fin 7) :
    ⟪x v - x 1, fwin_u x s⟫ = -(fwin_H x v + (s - foot_s x) * fwin_Q x v) := by
  rw [fwin_u_eq, inner_neg_right, inner_add_right, inner_smul_right]; rfl

/-- Depth difference of two vertices at `u(s)`. -/
theorem fwin_depth_diff (x : Fin 7 → ℝ³) (s : ℝ) (v w : Fin 7) :
    ⟪x v, fwin_u x s⟫ - ⟪x w, fwin_u x s⟫ =
      -((fwin_H x v - fwin_H x w) + (s - foot_s x) * (fwin_Q x v - fwin_Q x w)) := by
  have h1 := fwin_depth x s v
  have h2 := fwin_depth x s w
  rw [inner_sub_left] at h1 h2
  linarith

/-- **FK0 in oblique coordinates**: the foot part. -/
theorem fwin_H_obl {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) (v : Fin 7) :
    fwin_H x v = ⟪foot_m x, foot_m x⟫ * (oblX0 x v + oblX6 x v) +
      oblX2 x v * ⟪x 2 - x 1, foot_m x⟫ := foot_height_x hD v

/-- **FK0 in oblique coordinates**: the slope part,
`Q_v = X0 ⟪a, b - a⟫ + X2 ⟪c, b - a⟫ + X6 ⟪b, b - a⟫` (`a = x0 - x1`, `c = x2 - x1`, `b = x6 - x1`). -/
theorem fwin_Q_obl {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) (v : Fin 7) :
    fwin_Q x v = oblX0 x v * ⟪x 0 - x 1, x 6 - x 0⟫ + oblX2 x v * ⟪x 2 - x 1, x 6 - x 0⟫ +
      oblX6 x v * ⟪x 6 - x 1, x 6 - x 0⟫ := by
  have h := cramer_vec (x 1) (x 0) (x 2) (x 6) (x v) hD
  have e : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    have := congrArg (fun y => y - x 1) h
    rw [show oblX0 x v = vol3 (x v - x 1) (x 2 - x 1) (x 6 - x 1) / vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) from rfl,
      show oblX2 x v = vol3 (x 0 - x 1) (x v - x 1) (x 6 - x 1) / vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) from rfl,
      show oblX6 x v = vol3 (x 0 - x 1) (x 2 - x 1) (x v - x 1) / vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) from rfl]
    refine this.trans ?_; abel
  unfold fwin_Q
  rw [e, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]

/-! ## FK1: the hoff identity -/

/-- Orthogonal Cramer: for mutually orthogonal `e1 e2 e3` with `E = vol3 e1 e2 e3`,
`E ⟪c, e2⟫ = vol3 e1 c e3 ⟪e2, e2⟫`. -/
theorem fwin_orth (e1 e2 e3 c : ℝ³) (h12 : ⟪e1, e2⟫ = 0) (h32 : ⟪e3, e2⟫ = 0) :
    vol3 e1 e2 e3 * ⟪c, e2⟫ = vol3 e1 c e3 * ⟪e2, e2⟫ := by
  have h := congrArg (fun v => ⟪v, e2⟫) (vol3_smul_cramer e1 e2 e3 c)
  simp only [inner_smul_left, inner_add_left, h12, h32, conj_trivial] at h
  linarith

/-- **FK1 core.**  `N ⟂ a, b`, `D = det3 b a N`: `ζ det3 (b - a) (w - a) N = D (⟪w, m⟫ - ζ)`. -/
theorem fwin_hoff_core (a b c w N : ℝ³) (hD : vol3 a c b ≠ 0) (hNa : ⟪N, a⟫ = 0) (hNb : ⟪N, b⟫ = 0) :
    ⟪foot_mv a b, foot_mv a b⟫ * det3 (b - a) (w - a) N =
      det3 b a N * (⟪w, foot_mv a b⟫ - ⟪foot_mv a b, foot_mv a b⟫) := by
  set m := foot_mv a b with hm
  set s := foot_sv a b with hs
  have hmm : m = (1 - s) • a + s • b := rfl
  have hNm : ⟪m, N⟫ = 0 := by
    rw [hmm, inner_add_left, inner_smul_left, inner_smul_left, real_inner_comm N a, real_inner_comm N b, hNa, hNb]; simp
  have hdm : ⟪b - a, m⟫ = 0 := by
    have := foot_dm a b c hD
    rw [← neg_sub a b, inner_neg_left, this, neg_zero]
  have hdN : ⟪b - a, N⟫ = 0 := by
    rw [inner_sub_left, real_inner_comm N b, real_inner_comm N a, hNb, hNa]; ring
  have hNm' : ⟪N, m⟫ = 0 := by rw [real_inner_comm]; exact hNm
  have hEeq : vol3 (b - a) m N = vol3 b a N := by
    rw [hmm]; simp only [vol3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have horth := fwin_orth (b - a) m N c hdm hNm'
  rw [hEeq] at horth
  -- Cramer for w
  have hw := foot_height a b c w hD
  have hcr := cramer_vec 0 a c b w (by simpa using hD)
  simp only [sub_zero, zero_add] at hcr
  set X0 := vol3 w c b / vol3 a c b
  set X2 := vol3 a w b / vol3 a c b
  set X6 := vol3 a c w / vol3 a c b
  have hdet : det3 (b - a) (w - a) N = (X0 - 1 + X6) * det3 b a N + X2 * det3 (b - a) c N := by
    rw [fwin_det3_vol, fwin_det3_vol, fwin_det3_vol, hcr]
    simp only [vol3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hc : ⟪m, m⟫ * det3 (b - a) c N = det3 b a N * ⟪c, m⟫ := by
    rw [fwin_det3_vol, fwin_det3_vol]; linarith
  rw [hdet]
  rw [hw]
  linear_combination X2 * hc

section frame
variable {x : Fin 7 → ℝ³}

theorem fwin_N_perp0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
  rw [F.inner_sub, F.zero 1 0 (by simp [s0x_S24]), F.zero 1 1 (by simp [s0x_S24])]; ring

theorem fwin_N_perp6 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, x 6 - x 1⟫ = 0 := by
  rw [F.inner_sub, F.zero 1 6 (by simp [s0x_S24]), F.zero 1 1 (by simp [s0x_S24])]; ring

theorem fwin_N_perpu (F : S0xFac 9 s0x_S24 x) (s : ℝ) : ⟪F.N 1, fwin_u x s⟫ = 0 := by
  have h10 : ⟪F.N 1, x 1 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 1 0 (by simp [s0x_S24]), F.zero 1 1 (by simp [s0x_S24])]; ring
  have h60 : ⟪F.N 1, x 6 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 1 0 (by simp [s0x_S24]), F.zero 1 6 (by simp [s0x_S24])]; ring
  unfold fwin_u
  rw [inner_sub_right, inner_smul_right, h10, h60]; ring

/-- **FK1** (hoff identity): `ζ det3 (x6 - x0) (x_w - x0) N016 = det3 (x6 - x1) (x0 - x1) N016 * (H_w - ζ)`,
i.e. `det3 (x6 - x0) (x_w - x0) N = D (h_w - 1)` with `D = det3 (x6 - x1) (x0 - x1) N` and `h_w = H_w / ζ`. -/
theorem fwin_hoff_id (F : S0xFac 9 s0x_S24 x) (hD : det24 x ≠ 0) (w : Fin 7) :
    ⟪foot_m x, foot_m x⟫ * det3 (x 6 - x 0) (x w - x 0) (F.N 1) =
      det3 (x 6 - x 1) (x 0 - x 1) (F.N 1) * (fwin_H x w - ⟪foot_m x, foot_m x⟫) := by
  have := fwin_hoff_core (x 0 - x 1) (x 6 - x 1) (x 2 - x 1) (x w - x 1) (F.N 1) hD
    (fwin_N_perp0 F) (fwin_N_perp6 F)
  rw [← foot_m_eq] at this
  rw [show x 6 - x 1 - (x 0 - x 1) = x 6 - x 0 by abel,
    show x w - x 1 - (x 0 - x 1) = x w - x 0 by abel] at this
  exact this

theorem fwin_D_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hF : det3 (x 6 - x 0) (x 1 - x 0) (F.N 1) ≠ 0) : det3 (x 6 - x 1) (x 0 - x 1) (F.N 1) ≠ 0 := by
  intro h; apply hF
  have : det3 (x 6 - x 0) (x 1 - x 0) (F.N 1) = - det3 (x 6 - x 1) (x 0 - x 1) (F.N 1) := by
    simp only [fwin_det3_vol, vol3, PiLp.sub_apply]; ring
  rw [this, h, neg_zero]

/-- hoff, first disjunct, from `H_w ≠ ζ` (i.e. `h_w ≠ 1`). -/
theorem fwin_hoff (F : S0xFac 9 s0x_S24 x) (hD : det24 x ≠ 0) (hO : H24K.SAT.OB1 x) (w : Fin 7)
    (hF : det3 (x 6 - x 0) (x 1 - x 0) (F.N 1) ≠ 0) (hw : fwin_H x w ≠ ⟪foot_m x, foot_m x⟫) :
    ⟪F.N 1, cross (x 6 - x 0) (x w - x 0)⟫ ≠ 0 := by
  intro h
  have hz := foot_zeta_pos hD hO
  have e := fwin_hoff_id F hD w
  have : det3 (x 6 - x 0) (x w - x 0) (F.N 1) = 0 := by
    unfold det3; rw [real_inner_comm]; exact h
  rw [this, mul_zero] at e
  rcases mul_eq_zero.1 e.symm with h1 | h1
  · exact fwin_D_ne F hF h1
  · exact hw (by linarith)

/-- **FK2 (f4 letter, generic rim).**  `FaceChordView F 1` at the window view `u(s)`, `0 < s < 1`, for a rim
`r` through the chord `0 → 6` (`r 0 = 0`, `r 1 = 6`, `1` not on the rim).  `hcyc`, `hin` are the rim/orientation rows
(metric-free in `s`), `hz` the depth rows (`H_v - H_w + (s - s*)(Q_v - Q_w) ≠ 0`, linear in `s`, FK0),
`hU` the unimodality of the rim at `u(s)`, `hwS`, `hfar` the strict minimum `w` of `f_016`, `hw` the hoff row. -/
theorem fwin_faceChordView (F : S0xFac 9 s0x_S24 x) (hD : det24 x ≠ 0) (hO : H24K.SAT.OB1 x)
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
    (hF : det3 (x 6 - x 0) (x 1 - x 0) (F.N 1) ≠ 0)
    (hw : fwin_H x (r w) ≠ ⟪foot_m x, foot_m x⟫) :
    FaceChordView F 1 := by
  refine ⟨fwin_u x s, k, inferInstance, r, 0, w, ρ, fwin_N_perpu F s, hk, ?_, ?_, hρ, hcyc, hin, ?_, ?_,
    hU, hwS, hfar, ?_⟩
  · rw [hr0]; simp [s0x_S24]
  · rw [zero_add, hr1]; simp [s0x_S24]
  · intro q hq hqr
    have h0 := hqr 0
    have h1 := hqr 1
    rw [hr0] at h0; rw [hr1] at h1
    have hq3 : q = 0 ∨ q = 1 ∨ q = 6 := by simpa [s0x_S24] using hq
    have hq1 : q = 1 := by
      rcases hq3 with rfl | h | rfl
      · exact (h0 rfl).elim
      · exact h
      · exact (h1 rfl).elim
    refine ⟨s, 1, hs0, hs1, one_ne_zero, ?_⟩
    rw [hq1, zero_add, hr0, hr1]; unfold fwin_u; module
  · intro i j hij
    by_contra hne
    apply hz i j hne
    have := fwin_depth_diff x s (r i) (r j)
    simp only at hij
    rw [hij, sub_self] at this
    linarith
  · rw [zero_add, hr0, hr1]
    exact Or.inl (fwin_hoff F hD hO (r w) hF hw)

end frame

end Minimality.T24.Foot
