/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Minimality.Type24TailEmpty
public import Minimality.Type24TailHinge
public import Minimality.Type24TailS0S60
public import Minimality.Type24TailCoverTH


@[expose] public section

/-!
# Type 24 tail cover on `T ∧ H` without `hsamp319`, `hg1t` (`Type24TailCoverTH2`)

One closer `tailCert_j0_of_TH` for all four `j = 0` choices (triple `T_node20`, identity SQ-B0),
and `tail_cover_of_TH''` with `htie` narrowed to three ties (referee of Carbon A171).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

namespace Minimality.T24.TailCoverTH2

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.TailEmpty
  Minimality.T24.TailS319 Minimality.T24.TailS410 Minimality.T24.TailS0S60
  Minimality.T24.TailCoverTH

/-! ### copies of private helpers -/

private theorem level0_nonpos_of_not_lexPosL {r : Fin 2 → ℝ} (h : ¬ LexPosL r) : r 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  exact h ⟨0, fun l' hl' => absurd hl' (by simp), hlt⟩

private theorem z3 (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)

private theorem zmod5_add1 :
    ((0 : ZMod 5) + 1 = 1) ∧ ((1 : ZMod 5) + 1 = 2) ∧ ((2 : ZMod 5) + 1 = 3) ∧
      ((3 : ZMod 5) + 1 = 4) ∧ ((4 : ZMod 5) + 1 = 0) := by decide

private theorem zmod5_add2 :
    ((0 : ZMod 5) + 2 = 2) ∧ ((1 : ZMod 5) + 2 = 3) ∧ ((2 : ZMod 5) + 2 = 4) ∧
      ((3 : ZMod 5) + 2 = 0) ∧ ((4 : ZMod 5) + 2 = 1) := by decide

private theorem zmod4_add1 :
    ((0 : ZMod 4) + 1 = 1) ∧ ((1 : ZMod 4) + 1 = 2) ∧
      ((2 : ZMod 4) + 1 = 3) ∧ ((3 : ZMod 4) + 1 = 0) := by decide

private theorem zmod4_add2 :
    ((0 : ZMod 4) + 2 = 2) ∧ ((1 : ZMod 4) + 2 = 3) ∧
      ((2 : ZMod 4) + 2 = 0) ∧ ((3 : ZMod 4) + 2 = 1) := by decide

private theorem zc5 (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem c70_eval : (c70 0 = 0) ∧ (c70 1 = 1) ∧ (c70 2 = 6) ∧ (c70 3 = 3) ∧ (c70 4 = 5) := by
  decide

private theorem c92_eval : (c92 0 = 0) ∧ (c92 1 = 2) ∧ (c92 2 = 3) ∧ (c92 3 = 4) := by
  decide

private theorem rho70_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h1 : Y 1 = ![0, 0, 0])
    (h2 : Y 2 = ![0, 1, 0]) (h6 : Y 6 = ![0, 0, 1]) :
    rho70 Y = ![-Y 3 0, 0, -(Y 3 1 + Y 3 2 - 1)] := by
  ext c
  rcases z3 c with rfl | rfl | rfl <;>
    (simp only [rho70, h0, h1, h2, h6, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.neg_apply]; ring)

private theorem sig70_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h1 : Y 1 = ![0, 0, 0]) (h6 : Y 6 = ![0, 0, 1]) :
    sig70 Y = ![-Y 3 1, 0, 0] := by
  ext c
  rcases z3 c with rfl | rfl | rfl <;>
    (simp only [sig70, nu70, c70, zmod5_add1, zmod5_add2, h0, h1, h6, cross3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.neg_apply]; ring)

private theorem rho92_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h1 : Y 1 = ![0, 0, 0])
    (h2 : Y 2 = ![0, 1, 0]) (h6 : Y 6 = ![0, 0, 1]) :
    rho92 Y = ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] := by
  ext c
  rcases z3 c with rfl | rfl | rfl <;>
    (simp only [rho92, rho410, h0, h1, h2, h6, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring)

private theorem sig92_eq (Y : Fin 7 → Fin 3 → ℝ)
    (h0 : Y 0 = ![1, 0, 0]) (h2 : Y 2 = ![0, 1, 0]) :
    sig92 Y = ![Y 3 2, -Y 3 2, 0] := by
  ext c
  rcases z3 c with rfl | rfl | rfl <;>
    (simp only [sig92, nu410, c410, zmod4_add1, zmod4_add2, h0, h2, cross3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring)

private theorem omega_edge_lin (Y : Fin 7 → Fin 3 → ℝ) {k : ℕ} (cyc : ZMod k → Fin 7)
    (i : ZMod k) (w1 w2 : Fin 3 → ℝ) (c : ℝ) :
    RimCell.omega (w1 + c • w2) (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)) =
      RimCell.omega w1 (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)) +
      c * RimCell.omega w2 (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)) := by
  simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem frameE_det_ne_of_fac' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    (frameE x 1 0 2 6).det ≠ 0 := by
  have T := type24OfFac F
  have hdet : (frameE x 1 0 2 6).det = det24 x := by
    rw [det24, vol3]
    simp only [frameE, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
    ring
  rw [hdet]; exact T.det_ne

/-! ### C. The triple `T_node20` -/

/-- sigma of `T_node20`: `(Y5 - Y0) + a5 (Y1 - Y0)`. -/
def sigN20 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![-1, Y 5 1, Y 5 2]

noncomputable def s0_N20_TH (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  TailS0S60.strictPerturb Finset.univ ⟨0, Finset.mem_univ _⟩
    (fun i v => RimCell.omega v (Y (c70 (i + 1)) - Y (c70 i)) (Y (c70 (i + 2)) - Y (c70 i)))
    (sigN20 Y) ![0, 1, 0]

/-- Sign facts on the frame coordinates. -/
private theorem coordFacts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) :
    1 < frameY x 1 0 2 6 3 1 ∧ 1 < frameY x 1 0 2 6 3 2 ∧ 0 < frameY x 1 0 2 6 3 0 ∧
    0 < frameY x 1 0 2 6 5 1 ∧ 0 < frameY x 1 0 2 6 5 2 ∧ 0 < frameY x 1 0 2 6 5 0 := by
  have hE := frameE_det_ne_of_fac' F
  refine ⟨?_, ?_, coord_pos_2 F 3 (Or.inl rfl), coord_pos_1 F 5 (Or.inr (Or.inr rfl)),
    coord_pos_0 F 5 (Or.inr (Or.inr rfl)), coord_pos_2 F 5 (Or.inr (Or.inr rfl))⟩
  · have := b3_gt_one F hC hg1
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa using hc.symm ▸ this
  · have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa using hc.symm ▸ this

private theorem pivValid_withSigma {Y : Fin 7 → Fin 3 → ℝ} {k : ℕ} [NeZero k]
    {cyc : ZMod k → Fin 7} {ρ σ q0 s0 σ' s0' : Fin 3 → ℝ} (h : PivValid Y cyc ρ σ q0 s0)
    (h1 : ∀ i : ZMod k, 0 ≤ RimCell.omega σ' (Y (cyc (i + 1)) - Y (cyc i))
      (Y (cyc (i + 2)) - Y (cyc i)))
    (h2 : ∀ i : ZMod k, 0 < RimCell.omega s0' (Y (cyc (i + 1)) - Y (cyc i))
      (Y (cyc (i + 2)) - Y (cyc i))) : PivValid Y cyc ρ σ' q0 s0' :=
  ⟨h.1, h.2.1, h1, h2⟩

private theorem N20_core (Y : Fin 7 → Fin 3 → ℝ) {s t : ℝ} (hs : 0 < s)
    (Y0 : Y 0 = ![1, 0, 0]) (Y1 : Y 1 = ![0, 0, 0]) (Y6 : Y 6 = ![0, 0, 1])
    (h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k))
    (ht1 : 1 ≤ t) (ha3 : 0 < Y 3 0) (hb3 : 0 < Y 3 1) (hb5 : 0 < Y 5 1) (hc5 : 0 < Y 5 2) (ha5 : 0 < Y 5 0)
    (hb4 : 0 < Y 4 1)
    (hd1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det)
    (hd6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) :
    (∀ i : ZMod 5, 0 ≤ RimCell.omega (sigN20 Y) (Y (c70 (i + 1)) - Y (c70 i))
      (Y (c70 (i + 2)) - Y (c70 i))) ∧
    (∀ i : ZMod 5, 0 < RimCell.omega (s0_N20_TH Y) (Y (c70 (i + 1)) - Y (c70 i))
      (Y (c70 (i + 2)) - Y (c70 i))) := by
  have v0 : RimCell.omega (sigN20 Y) (Y (c70 (0 + 1)) - Y (c70 0)) (Y (c70 (0 + 2)) - Y (c70 0))
      = Y 5 1 := by
    simp only [zmod5_add1, zmod5_add2, c70_eval]
    rw [Y0, Y1, Y6]; simp only [sigN20, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have v1 : RimCell.omega (sigN20 Y) (Y (c70 (1 + 1)) - Y (c70 1)) (Y (c70 (1 + 2)) - Y (c70 1))
      = Y 3 1 + Y 3 0 * Y 5 1 := by
    simp only [zmod5_add1, zmod5_add2, c70_eval]
    rw [Y1, Y6]; simp only [sigN20, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have v2 : RimCell.omega (sigN20 Y) (Y (c70 (2 + 1)) - Y (c70 2)) (Y (c70 (2 + 2)) - Y (c70 2))
      = s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det +
        Y 5 0 * ((s * Y 4 1 + (t - 1) * Y 5 1) +
          s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) := by
    simp only [zmod5_add1, zmod5_add2, c70_eval]
    rw [Y6]
    simp only [sigN20, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1]
    ring
  have v3 : RimCell.omega (sigN20 Y) (Y (c70 (3 + 1)) - Y (c70 3)) (Y (c70 (3 + 2)) - Y (c70 3))
      = s * Y 5 0 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
    simp only [zmod5_add1, zmod5_add2, c70_eval]
    simp only [sigN20, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1]
    ring
  have v4 : RimCell.omega (sigN20 Y) (Y (c70 (4 + 1)) - Y (c70 4)) (Y (c70 (4 + 2)) - Y (c70 4))
      = 0 := by
    simp only [zmod5_add1, zmod5_add2, c70_eval]
    rw [Y0, Y1]; simp only [sigN20, RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have w4 : RimCell.omega ![0, 1, 0] (Y (c70 (4 + 1)) - Y (c70 4)) (Y (c70 (4 + 2)) - Y (c70 4))
      = Y 5 2 := by
    simp only [zmod5_add1, zmod5_add2, c70_eval]
    rw [Y0, Y1]; simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have hsN : ∀ i : ZMod 5, 0 ≤ RimCell.omega (sigN20 Y) (Y (c70 (i + 1)) - Y (c70 i))
      (Y (c70 (i + 2)) - Y (c70 i)) := by
    intro i
    have hcore : 0 ≤ s * Y 4 1 + (t - 1) * Y 5 1 :=
      add_nonneg (mul_nonneg hs.le hb4.le) (mul_nonneg (by linarith) hb5.le)
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl
    · rw [v0]; exact hb5.le
    · rw [v1]; exact add_nonneg hb3.le (mul_pos ha3 hb5).le
    · rw [v2]
      exact add_nonneg (mul_pos hs hd6).le (mul_nonneg ha5.le
        (add_nonneg hcore (mul_pos hs hd1).le))
    · rw [v3]; exact mul_nonneg (mul_nonneg hs.le ha5.le) hd1.le
    · rw [v4]
  refine ⟨hsN, ?_⟩
  intro i
  unfold s0_N20_TH
  refine TailS0S60.strictPerturb_pos Finset.univ ⟨0, Finset.mem_univ _⟩
    (fun j v => RimCell.omega v (Y (c70 (j + 1)) - Y (c70 j)) (Y (c70 (j + 2)) - Y (c70 j)))
    (fun j w1 w2 c => omega_edge_lin Y c70 j w1 w2 c) (sigN20 Y) ![0, 1, 0]
    (fun j _ => hsN j) ?_ i (Finset.mem_univ _)
  intro j _ hz
  have hcore : 0 ≤ s * Y 4 1 + (t - 1) * Y 5 1 :=
    add_nonneg (mul_nonneg hs.le hb4.le) (mul_nonneg (by linarith) hb5.le)
  rcases zc5 j with rfl | rfl | rfl | rfl | rfl
  · rw [v0] at hz; exact absurd hz hb5.ne'
  · rw [v1] at hz; exfalso; nlinarith [mul_pos ha3 hb5]
  · rw [v2] at hz; exfalso
    nlinarith [mul_pos hs hd6, mul_nonneg ha5.le (add_nonneg hcore (mul_pos hs hd1).le)]
  · rw [v3] at hz; exfalso
    exact (mul_pos (mul_pos hs ha5) hd1).ne' hz
  · rw [w4]; exact hc5


theorem pivValid_N20_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6)) :
    PivValid (frameY x 1 0 2 6) c70 (rho70 (frameY x 1 0 2 6)) (sigN20 (frameY x 1 0 2 6))
      (q0_70_TH (frameY x 1 0 2 6)) (s0_N20_TH (frameY x 1 0 2 6)) := by
  have hopen : S60Open (frameY x 1 0 2 6) (q0_70_TH (frameY x 1 0 2 6))
      (s0_70_TH (frameY x 1 0 2 6)) (q0_92_TH (frameY x 1 0 2 6)) (s0_92_TH (frameY x 1 0 2 6)) :=
    s60Open_of_TH F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB
  have hpiv := pivValid_T70_of_TH F hC hs hx3 hg1 hPhiB _ _ _ _ hopen
  have hE := frameE_det_ne_of_fac' F
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, frameY x 1 0 2 6 3 k = frameY x 1 0 2 6 0 k +
      s * (frameY x 1 0 2 6 4 k - frameY x 1 0 2 6 0 k) +
      t * (frameY x 1 0 2 6 5 k - frameY x 1 0 2 6 0 k) := by
    intro k; have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  obtain ⟨hb3, _, ha3, hb5, hc5, ha5⟩ := coordFacts F hC hg1 hg5
  have hcore := N20_core (frameY x 1 0 2 6) hs (frameY_0 hE) frameY_1 (frameY_6 hE) h3c
    (t_ge_one F hC hs ht hx3 hg1 hg3) ha3 (by linarith) hb5 hc5 ha5
    (coord_pos_1 F 4 (Or.inr (Or.inl rfl)))
    (d0345_pos F 1 (Or.inl rfl)) (d0345_pos F 6 (Or.inr (Or.inr rfl)))
  exact pivValid_withSigma hpiv hcore.1 hcore.2


/-! ### The SQ-B0 matrix identity -/

/-- The off-diagonal matrix of the SQ-B0 identity. -/
noncomputable def Efun (a3 S : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, -a3 / 2, 0], ![-a3 / 2, 0, -S / 2], ![0, -S / 2, 0]]

theorem sqB0_id (Y : Fin 7 → Fin 3 → ℝ)
    (Y0 : Y 0 = ![1, 0, 0]) (Y1 : Y 1 = ![0, 0, 0]) (Y2 : Y 2 = ![0, 1, 0])
    (Y6 : Y 6 = ![0, 0, 1]) (a b : Fin 3) :
    ((Y 3 2 - 1) * Y 5 1 * (Y 3 1 + Y 3 2 - 1) * Y 3 2) * pivC (rho70 Y) (sig70 Y) a b +
    (Y 3 1 ^ 2 * ((Y 5 1 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2)) *
      pivC (rho92 Y) (sig92 Y) a b +
    (Y 3 1 * Y 3 2 * (Y 3 2 - 1) * (Y 3 1 + Y 3 2 - 1)) * pivC (rho70 Y) (sigN20 Y) a b +
    (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1) *
      ((Y 5 1 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2)) *
      symOuter (Y 2 - Y 0) (Y 6 - Y 3) a b =
    Y 3 1 * Y 3 2 * (Y 3 2 - 1) * (Y 5 2 * (rho70 Y a * rho70 Y b) +
      ((Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2) * Efun (Y 3 0) (Y 3 1 + Y 3 2 - 1) a b) := by
  rw [rho70_eq Y Y0 Y1 Y2 Y6, sig70_eq Y Y0 Y1 Y6,
    rho92_eq Y Y0 Y1 Y2 Y6, sig92_eq Y Y0 Y2]
  rcases z3 a with rfl | rfl | rfl <;> rcases z3 b with rfl | rfl | rfl <;>
    (simp only [pivC, symOuter, sigN20, Efun, Y0, Y2, Y6,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.sub_apply]; ring)

set_option maxHeartbeats 8000000 in
private theorem leaf70 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hinj : Function.Injective x) (q s : Fin 3 → ℝ)
    (h : PivValid (frameY x 1 0 2 6) c70 (rho70 (frameY x 1 0 2 6)) (sig70 (frameY x 1 0 2 6)) q s)
    (hp : 0 < pairG (frameGram x 1 0 2 6) (pivC (rho70 (frameY x 1 0 2 6)) (sig70 (frameY x 1 0 2 6)))) :
    IsRupert (univ.image x) :=
  pivLeaf_poly x 1 0 2 6 hE hinj (k := 5) (by norm_num) c70 c70_inj _ _ q s
    h.1 h.2.1 h.2.2.1 h.2.2.2 hp

set_option maxHeartbeats 8000000 in
private theorem leaf92 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hinj : Function.Injective x) (q s : Fin 3 → ℝ)
    (h : PivValid (frameY x 1 0 2 6) c92 (rho92 (frameY x 1 0 2 6)) (sig92 (frameY x 1 0 2 6)) q s)
    (hp : 0 < pairG (frameGram x 1 0 2 6) (pivC (rho92 (frameY x 1 0 2 6)) (sig92 (frameY x 1 0 2 6)))) :
    IsRupert (univ.image x) :=
  pivLeaf_poly x 1 0 2 6 hE hinj (k := 4) (by norm_num) c92 c410_inj _ _ q s
    h.1 h.2.1 h.2.2.1 h.2.2.2 hp

set_option maxHeartbeats 8000000 in
private theorem leafN {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hinj : Function.Injective x) (q s : Fin 3 → ℝ)
    (h : PivValid (frameY x 1 0 2 6) c70 (rho70 (frameY x 1 0 2 6)) (sigN20 (frameY x 1 0 2 6)) q s)
    (hp : 0 < pairG (frameGram x 1 0 2 6) (pivC (rho70 (frameY x 1 0 2 6)) (sigN20 (frameY x 1 0 2 6)))) :
    IsRupert (univ.image x) :=
  pivLeaf_poly x 1 0 2 6 hE hinj (k := 5) (by norm_num) c70 c70_inj _ _ q s
    h.1 h.2.1 h.2.2.1 h.2.2.2 hp

set_option maxHeartbeats 8000000 in
theorem tailCert_j0_core {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (q70 s70 q92 s92 sN : Fin 3 → ℝ)
    (hp70 : PivValid (frameY x 1 0 2 6) c70 (rho70 (frameY x 1 0 2 6))
      (sig70 (frameY x 1 0 2 6)) q70 s70)
    (hp92 : PivValid (frameY x 1 0 2 6) c92 (rho92 (frameY x 1 0 2 6))
      (sig92 (frameY x 1 0 2 6)) q92 s92)
    (hpN : PivValid (frameY x 1 0 2 6) c70 (rho70 (frameY x 1 0 2 6))
      (sigN20 (frameY x 1 0 2 6)) q70 sN)
    (i : Fin 4) : TailCert x i 0 := by
  intro hE hGo _ _ _ hfail2
  have hb0 : pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 0 0) ≤ 0 :=
    level0_nonpos_of_not_lexPosL hfail2
  have hinj := EdgeViewLink.inj_of_fac24 F
  by_cases h1 : 0 < pairG (frameGram x 1 0 2 6)
      (pivC (rho70 (frameY x 1 0 2 6)) (sig70 (frameY x 1 0 2 6)))
  · exact leaf70 hE hinj q70 s70 hp70 h1
  by_cases h2 : 0 < pairG (frameGram x 1 0 2 6)
      (pivC (rho92 (frameY x 1 0 2 6)) (sig92 (frameY x 1 0 2 6)))
  · exact leaf92 hE hinj q92 s92 hp92 h2
  by_cases h3 : 0 < pairG (frameGram x 1 0 2 6)
      (pivC (rho70 (frameY x 1 0 2 6)) (sigN20 (frameY x 1 0 2 6)))
  · exact leafN hE hinj q70 sN hpN h3
  push Not at h1 h2 h3
  exfalso
  have Y0 := frameY_0 hE
  have Y1 : frameY x 1 0 2 6 1 = ![0, 0, 0] := frameY_1
  have Y2 := frameY_2 hE
  have Y6 := frameY_6 hE
  obtain ⟨hb3, hc3, ha3, hb5, hc5, ha5⟩ := coordFacts F hC hg1 hg5
  set Y := frameY x 1 0 2 6 with hYdef
  set G := frameGram x 1 0 2 6 with hGdef
  have hS : 0 < Y 3 1 + Y 3 2 - 1 := by linarith
  have hD : 0 < (Y 5 1 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2 := by positivity
  have key : ∀ a b, ((Y 3 2 - 1) * Y 5 1 * (Y 3 1 + Y 3 2 - 1) * Y 3 2) * pivC (rho70 Y) (sig70 Y) a b +
    (Y 3 1 ^ 2 * ((Y 5 1 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2)) *
      pivC (rho92 Y) (sig92 Y) a b +
    (Y 3 1 * Y 3 2 * (Y 3 2 - 1) * (Y 3 1 + Y 3 2 - 1)) * pivC (rho70 Y) (sigN20 Y) a b +
    (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1) *
      ((Y 5 1 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2)) *
      rowL2_note x 1 0 2 6 0 0 a b =
    Y 3 1 * Y 3 2 * (Y 3 2 - 1) * (Y 5 2 * (rho70 Y a * rho70 Y b) +
      ((Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2) * Efun (Y 3 0) (Y 3 1 + Y 3 2 - 1) a b) :=
    fun a b => sqB0_id Y Y0 Y1 Y2 Y6 a b
  have hsym := frameGram_symm x 1 0 2 6
  have hG01 : G 0 1 ≤ 0 := hGo 0 1 (by decide)
  have hG12 : G 1 2 ≤ 0 := hGo 1 2 (by decide)
  have hG10 : G 1 0 = G 0 1 := hsym 1 0
  have hG21 : G 2 1 = G 1 2 := hsym 2 1
  have hrne : rho70 Y ≠ 0 := by
    intro h
    have := congrFun h 0
    rw [rho70_eq Y Y0 Y1 Y2 Y6] at this
    simp at this
    linarith
  have hQ : 0 < ∑ a, ∑ b, rho70 Y a * G a b * rho70 Y b := frameGram_quad x 1 0 2 6 hE _ hrne
  have hb3' : 0 < Y 3 1 := by linarith
  have hc3' : 0 < Y 3 2 := by linarith
  have hc3m : 0 < Y 3 2 - 1 := by linarith
  have hL : pairG G (fun a b =>
      ((Y 3 2 - 1) * Y 5 1 * (Y 3 1 + Y 3 2 - 1) * Y 3 2) * pivC (rho70 Y) (sig70 Y) a b +
    (Y 3 1 ^ 2 * ((Y 5 1 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2)) *
      pivC (rho92 Y) (sig92 Y) a b +
    (Y 3 1 * Y 3 2 * (Y 3 2 - 1) * (Y 3 1 + Y 3 2 - 1)) * pivC (rho70 Y) (sigN20 Y) a b +
    (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1) *
      ((Y 5 1 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2)) *
      rowL2_note x 1 0 2 6 0 0 a b) =
      ((Y 3 2 - 1) * Y 5 1 * (Y 3 1 + Y 3 2 - 1) * Y 3 2) * pairG G (pivC (rho70 Y) (sig70 Y)) +
      (Y 3 1 ^ 2 * ((Y 5 1 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2)) *
        pairG G (pivC (rho92 Y) (sig92 Y)) +
      (Y 3 1 * Y 3 2 * (Y 3 2 - 1) * (Y 3 1 + Y 3 2 - 1)) *
        pairG G (pivC (rho70 Y) (sigN20 Y)) +
      (Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1) *
        ((Y 5 1 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2)) *
        pairG G (rowL2_note x 1 0 2 6 0 0) := by
    simp only [pairG, Fin.sum_univ_three]; ring
  have hR : pairG G (fun a b =>
    Y 3 1 * Y 3 2 * (Y 3 2 - 1) * (Y 5 2 * (rho70 Y a * rho70 Y b) +
      ((Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2) * Efun (Y 3 0) (Y 3 1 + Y 3 2 - 1) a b)) =
      Y 3 1 * Y 3 2 * (Y 3 2 - 1) * (Y 5 2 * (∑ a, ∑ b, rho70 Y a * G a b * rho70 Y b) +
        ((Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2) * (-(Y 3 0 * G 0 1) - (Y 3 1 + Y 3 2 - 1) * G 1 2)) := by
    simp only [pairG, Fin.sum_univ_three, Efun, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination
      (Y 3 1 * Y 3 2 * (Y 3 2 - 1) * ((Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2) * (-(Y 3 0) / 2)) * hG10 +
      (Y 3 1 * Y 3 2 * (Y 3 2 - 1) * ((Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2) *
        (-(Y 3 1 + Y 3 2 - 1) / 2)) * hG21
  have hsum := congrArg (pairG G) (funext fun a => funext fun b => key a b)
  rw [hL, hR] at hsum
  have hRpos : 0 < Y 3 1 * Y 3 2 * (Y 3 2 - 1) * (Y 5 2 * (∑ a, ∑ b, rho70 Y a * G a b * rho70 Y b) +
        ((Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2) *
          (-(Y 3 0 * G 0 1) - (Y 3 1 + Y 3 2 - 1) * G 1 2)) := by
    apply mul_pos (mul_pos (mul_pos hb3' hc3') hc3m)
    have hR0 : 0 ≤ -(Y 3 0 * G 0 1) - (Y 3 1 + Y 3 2 - 1) * G 1 2 := by
      have e1 := mul_nonneg ha3.le (neg_nonneg.2 hG01)
      have e2 := mul_nonneg hS.le (neg_nonneg.2 hG12)
      linarith
    have := mul_pos hc5 hQ
    have := mul_nonneg (by nlinarith [mul_pos ha3 hc5] : (0:ℝ) ≤ (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2) hR0
    linarith
  have hK1 : 0 ≤ (Y 3 2 - 1) * Y 5 1 * (Y 3 1 + Y 3 2 - 1) * Y 3 2 := by positivity
  have hK2 : 0 ≤ Y 3 1 ^ 2 * ((Y 5 1 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2) := by positivity
  have hK3 : 0 ≤ Y 3 1 * Y 3 2 * (Y 3 2 - 1) * (Y 3 1 + Y 3 2 - 1) := by positivity
  have hK4 : 0 ≤ Y 3 1 * Y 3 2 * (Y 3 1 + Y 3 2 - 1) *
      ((Y 5 1 + 1) * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * Y 5 2) := by positivity
  have t1 := mul_nonpos_of_nonneg_of_nonpos hK1 h1
  have t2 := mul_nonpos_of_nonneg_of_nonpos hK2 h2
  have t3 := mul_nonpos_of_nonneg_of_nonpos hK3 h3
  have t4 := mul_nonpos_of_nonneg_of_nonpos hK4 hb0
  linarith


theorem tailCert_j0_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (i : Fin 4) : TailCert x i 0 := by
  have hopen : S60Open (frameY x 1 0 2 6) (q0_70_TH (frameY x 1 0 2 6))
      (s0_70_TH (frameY x 1 0 2 6)) (q0_92_TH (frameY x 1 0 2 6)) (s0_92_TH (frameY x 1 0 2 6)) :=
    s60Open_of_TH F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB
  exact tailCert_j0_core F hC hg1 hg5 (q0_70_TH (frameY x 1 0 2 6)) (s0_70_TH (frameY x 1 0 2 6))
    (q0_92_TH (frameY x 1 0 2 6)) (s0_92_TH (frameY x 1 0 2 6)) (s0_N20_TH (frameY x 1 0 2 6))
    (pivValid_T70_of_TH F hC hs hx3 hg1 hPhiB _ _ _ _ hopen)
    (pivValid_T92_of_TH F hC ht hx3 hg5 hPhiA _ _ _ _ hopen)
    (pivValid_N20_of_TH F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB) i


/-- **`tail_cover_of_TH''`:** `tail_cover_of_TH'` without `hsamp319` and `hg1t`, and with `htie`
narrowed to the three remaining ties. -/
theorem tail_cover_of_TH'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hg13 : F.f 4 (x 3) < F.f 4 (x 2) ∨ F.f 6 (x 6) < F.f 6 (x 4))
    (hg56 : F.f 2 (x 3) < F.f 2 (x 6) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hg36 : F.f 6 (x 6) < F.f 6 (x 4) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (htie : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) = 0 ∨
      pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 3 0) = 0 ∨
      pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 1 0) = 0 →
      IsRupert (univ.image x)) :
    IsRupert (univ.image x) := by
  refine tail_cover' F hC hs ht hx3 hg1 hg3 hg5 hg6 hg13 hg56 hg36 hGo ?_
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact tailCert_j0_of_TH F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB 0
  · exact tailCert_240_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inr (Or.inr h))) 0
  · exact tailCert_02_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB
      (fun h => htie (Or.inl h))
  · exact tailCert_j3_of_T F hC hg5 0
  · exact tailCert_j0_of_TH F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB 1
  · exact tailCert_240_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inr (Or.inr h))) 1
  · exact tailCert_12_of_T F hC hs ht hx3 hg1 hg5 hg6
  · exact tailCert_j3_of_T F hC hg5 1
  · exact tailCert_j0_of_TH F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB 2
  · exact tailCert_240_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inr (Or.inr h))) 2
  · exact absurd rfl hij
  · exact tailCert_j3_of_T F hC hg5 2
  · exact tailCert_j0_of_TH F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB 3
  · exact tailCert_418_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inr (Or.inl h))) 1
  · exact tailCert_418_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inr (Or.inl h))) 2
  · exact tailCert_418_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inr (Or.inl h))) 3

/-- Exact sample for the polynomial hypotheses of `pivValid_N20_of_TH` (`N20_core`):
`s = t = 1`, `Y 3 = Y 4 + Y 5 - Y 0`. -/
example : let Y : Fin 7 → Fin 3 → ℝ :=
    ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![2, 2, 3], ![2, 1, 2], ![1, 1, 1], ![0, 0, 1]]
    (∀ i : ZMod 5, 0 ≤ RimCell.omega (sigN20 Y) (Y (c70 (i + 1)) - Y (c70 i))
      (Y (c70 (i + 2)) - Y (c70 i))) ∧
    (∀ i : ZMod 5, 0 < RimCell.omega (s0_N20_TH Y) (Y (c70 (i + 1)) - Y (c70 i))
      (Y (c70 (i + 2)) - Y (c70 i))) := by
  intro Y
  refine N20_core Y (s := 1) (t := 1) one_pos rfl rfl rfl ?_ le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k; fin_cases k <;> norm_num [Y]
  all_goals norm_num [Y, Matrix.det_fin_three]

end Minimality.T24.TailCoverTH2
