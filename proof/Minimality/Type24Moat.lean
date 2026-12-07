/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailCoverTH2

@[expose] public section

/-!
# Type 24, Lemma 1 (the moat) of A172 (`Type24Moat`)

On the locus `S0xFac 9 s0x_S24` with `CbarIn`, Lemma M (`x 3 - x 0 = s (x 4 - x 0) + t (x 5 - x 0)`),
`b3 > 1`, `c3 > 1`, `Delta24 > 0`, the moat sides `g1`, `g5` (strict: `mG1 > 0`, `mG5 > 0`),
`PhiA, PhiB >= 0` and OB1 (off-diagonal `frameGram <= 0`), the solid is Rupert.

Six pivot triples `P1 = (0 5 2 6)`, `P2 = (0 2 6 4)`, `T6 = (0 2 3 4)`, `T6R = (0 5 3 6)`,
`T3 = (0 1 6 3 5)`, `T3R = (0 4 3 2 1)` are `PivValid` with existence witnesses (`core_*`), and the
identities (Z) / (Z4) of `final_arith` contradict "all pairings <= 0".  The two sigma literals
`v635`, `v432` are proved from `MA` (`v635_pos`, `v432_pos`).  The generated certificates
(`core_*`: one `linarith` per validity literal, products of the named atoms of `MA`) come from
exact LP searches.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

namespace Minimality.T24.Moat

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.TailEmpty
  Minimality.T24.TailS319 Minimality.T24.TailS410 Minimality.T24.TailS0S60

/-! ### cycles and frame coordinates -/

def cP1 : ZMod 4 → Fin 7 := ![0, 5, 2, 6]
def cP2 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def cT6 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
def cT6R : ZMod 4 → Fin 7 := ![0, 5, 3, 6]
def cT3 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def cT3R : ZMod 5 → Fin 7 := ![0, 4, 3, 2, 1]

theorem cP1_eval : (cP1 0 = 0) ∧ (cP1 1 = 5) ∧ (cP1 2 = 2) ∧ (cP1 3 = 6) := by decide
theorem cP2_eval : (cP2 0 = 0) ∧ (cP2 1 = 2) ∧ (cP2 2 = 6) ∧ (cP2 3 = 4) := by decide
theorem cT6_eval : (cT6 0 = 0) ∧ (cT6 1 = 2) ∧ (cT6 2 = 3) ∧ (cT6 3 = 4) := by decide
theorem cT6R_eval : (cT6R 0 = 0) ∧ (cT6R 1 = 5) ∧ (cT6R 2 = 3) ∧ (cT6R 3 = 6) := by decide
theorem cT3_eval : (cT3 0 = 0) ∧ (cT3 1 = 1) ∧ (cT3 2 = 6) ∧ (cT3 3 = 3) ∧ (cT3 4 = 5) := by decide
theorem cT3R_eval : (cT3R 0 = 0) ∧ (cT3R 1 = 4) ∧ (cT3R 2 = 3) ∧ (cT3R 3 = 2) ∧ (cT3R 4 = 1) := by decide
theorem cP1_inj : Function.Injective cP1 := by decide
theorem cP2_inj : Function.Injective cP2 := by decide
theorem cT6_inj : Function.Injective cT6 := by decide
theorem cT6R_inj : Function.Injective cT6R := by decide
theorem cT3_inj : Function.Injective cT3 := by decide
theorem cT3R_inj : Function.Injective cT3R := by decide

theorem mz4_add1 : ((0 : ZMod 4) + 1 = 1) ∧ ((1 : ZMod 4) + 1 = 2) ∧
    ((2 : ZMod 4) + 1 = 3) ∧ ((3 : ZMod 4) + 1 = 0) := by decide
theorem mz4_add2 : ((0 : ZMod 4) + 2 = 2) ∧ ((1 : ZMod 4) + 2 = 3) ∧
    ((2 : ZMod 4) + 2 = 0) ∧ ((3 : ZMod 4) + 2 = 1) := by decide
theorem mz5_add1 : ((0 : ZMod 5) + 1 = 1) ∧ ((1 : ZMod 5) + 1 = 2) ∧ ((2 : ZMod 5) + 1 = 3) ∧
    ((3 : ZMod 5) + 1 = 4) ∧ ((4 : ZMod 5) + 1 = 0) := by decide
theorem mz5_add2 : ((0 : ZMod 5) + 2 = 2) ∧ ((1 : ZMod 5) + 2 = 3) ∧ ((2 : ZMod 5) + 2 = 4) ∧
    ((3 : ZMod 5) + 2 = 0) ∧ ((4 : ZMod 5) + 2 = 1) := by decide
theorem mzc4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
theorem mzc5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
theorem mzf7 : ∀ w : Fin 7, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by decide

def pa3 (s t a4 a5 : ℝ) : ℝ := 1 + s * (a4 - 1) + t * (a5 - 1)
def pb3 (s t b4 b5 : ℝ) : ℝ := s * b4 + t * b5
def pc3 (s t c4 c5 : ℝ) : ℝ := s * c4 + t * c5

/-- Frame coordinates `Y` with `Y 3 = Y 0 + s (Y 4 - Y 0) + t (Y 5 - Y 0)`. -/
def Yp (s t a4 b4 c4 a5 b5 c5 : ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![pa3 s t a4 a5, pb3 s t b4 b5, pc3 s t c4 c5],
    ![a4, b4, c4], ![a5, b5, c5], ![0, 0, 1]]

/-- the six `ρ`-vectors, in the coordinates `a3 b3 c3` etc. (`S = b3 + c3 - 1`) -/
def rP1 (a3 b3 c3 a4 b4 c4 : ℝ) : Fin 3 → ℝ :=
  ![a3 * ((a4 + c4 - 1) + b4), b4 * (a3 + (b3 + c3 - 1)), (a4 + c4 - 1) * (b3 + c3 - 1) - b4 * a3]
def rP2 (a3 b3 c3 a5 b5 c5 : ℝ) : Fin 3 → ℝ :=
  ![a3 * ((a5 + b5 - 1) + c5), (b3 + c3 - 1) * (a5 + b5 - 1) - a3 * c5, c5 * (a3 + (b3 + c3 - 1))]
def rT6 (a3 b3 c3 : ℝ) : Fin 3 → ℝ := ![a3, b3 + c3 - 1, 0]
def rT3 (a3 b3 c3 : ℝ) : Fin 3 → ℝ := ![-a3, 0, -(b3 + c3 - 1)]
def rT6R (a3 b3 c3 : ℝ) : Fin 3 → ℝ := ![a3, 0, b3 + c3 - 1]
def rT3R (a3 b3 c3 : ℝ) : Fin 3 → ℝ := ![-a3, -(b3 + c3 - 1), 0]
def sP1 : Fin 3 → ℝ := ![-1, 0, 1]
def sP2 : Fin 3 → ℝ := ![-1, 1, 0]
def sT6 : Fin 3 → ℝ := ![1, -1, 0]
def sT3 : Fin 3 → ℝ := ![-1, 0, 0]
def sT6R : Fin 3 → ℝ := ![1, 0, -1]
def sT3R : Fin 3 → ℝ := ![-1, 0, 0]

theorem exists_strict {ι : Type*} (S : Finset ι) (f : ι → (Fin 3 → ℝ) → ℝ)
    (hlin : ∀ a w1 w2 c, f a (w1 + c • w2) = f a w1 + c * f a w2) (u v : Fin 3 → ℝ)
    (hnn : ∀ a ∈ S, 0 ≤ f a u) (hpos : ∀ a ∈ S, f a u = 0 → 0 < f a v) :
    ∃ w, ∀ a ∈ S, 0 < f a w := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨u, by simp⟩
  · exact ⟨_, TailS0S60.strictPerturb_pos S hS f hlin u v hnn hpos⟩

theorem det_last_lin (u v w1 w2 : Fin 3 → ℝ) (c : ℝ) :
    (Matrix.of ![u, v, w1 + c • w2]).det =
      (Matrix.of ![u, v, w1]).det + c * (Matrix.of ![u, v, w2]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem exists_pivValid {k : ℕ} [NeZero k] (Y : Fin 7 → Fin 3 → ℝ) (cyc : ZMod k → Fin 7)
    (ρ σ dq ds : Fin 3 → ℝ)
    (hlit : ∀ i : ZMod k, ∀ w : Fin 7, w ≠ cyc i → w ≠ cyc (i + 1) →
      0 ≤ (Matrix.of ![Y (cyc (i + 1)) - Y (cyc i), Y w - Y (cyc i), ρ]).det ∧
      ((Matrix.of ![Y (cyc (i + 1)) - Y (cyc i), Y w - Y (cyc i), ρ]).det = 0 →
        0 < (Matrix.of ![Y (cyc (i + 1)) - Y (cyc i), Y w - Y (cyc i), dq]).det))
    (hsig : ∀ i : ZMod k,
      0 ≤ RimCell.omega σ (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)) ∧
      (RimCell.omega σ (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)) = 0 →
        0 < RimCell.omega ds (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)))) :
    ∃ q0 s0, PivValid Y cyc ρ σ q0 s0 := by
  classical
  obtain ⟨q0, hq0⟩ := exists_strict
    (Finset.univ.filter fun p : ZMod k × Fin 7 => p.2 ≠ cyc p.1 ∧ p.2 ≠ cyc (p.1 + 1))
    (fun p v => (Matrix.of ![Y (cyc (p.1 + 1)) - Y (cyc p.1), Y p.2 - Y (cyc p.1), v]).det)
    (fun p w1 w2 c => det_last_lin _ _ w1 w2 c) ρ dq
    (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact (hlit p.1 p.2 hp.1 hp.2).1)
    (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact (hlit p.1 p.2 hp.1 hp.2).2)
  obtain ⟨s0, hs0⟩ := exists_strict (Finset.univ : Finset (ZMod k))
    (fun i v => RimCell.omega v (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)))
    (fun i w1 w2 c => by
      simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    σ ds (fun i _ => (hsig i).1) (fun i _ => (hsig i).2)
  refine ⟨q0, s0, fun i w h1 h2 => (hlit i w h1 h2).1, fun i w h1 h2 => ?_,
    fun i => (hsig i).1, fun i => hs0 i (Finset.mem_univ _)⟩
  exact hq0 (i, w) (by simp [h1, h2])


/-- The positivity atoms (depth determinants of the frame `Yp`) used by the validity literals. -/


structure MA (s t a4 b4 c4 a5 b5 c5 : ℝ) : Prop where
  q_s : 0 < (s)
  q_t : 0 < (t)
  q_a4 : 0 < (a4)
  q_b4 : 0 < (b4)
  q_c4 : 0 < (c4)
  q_a5 : 0 < (a5)
  q_b5 : 0 < (b5)
  q_c5 : 0 < (c5)
  q_a3 : 0 < (a4*s + a5*t - s - t + 1)
  q_bet : 0 < (b4*s + b5*t - 1)
  q_gam : 0 < (c4*s + c5*t - 1)
  q_b3 : 0 < (b4*s + b5*t)
  q_c3 : 0 < (c4*s + c5*t)
  q_S : 0 < (b4*s + b5*t + c4*s + c5*t - 1)
  q_Q0 : 0 < (a4*s + a5*t + b4*s + b5*t + c4*s + c5*t - s - t)
  q_r : 0 < (a4 + c4 - 1)
  q_om5 : 0 < (a5 + b5 - 1)
  q_f1 : 0 < (-b4*c5 + b5*c4)
  q_f2 : 0 < (-a4*c5 + a5*c4 - b4*c5 + b5*c4 - c4 + c5)
  q_f6 : 0 < (a4*b5 - a5*b4 - b4*c5 + b4 + b5*c4 - b5)
  q_Qd4 : 0 < (a4*b5*t + a4*c5*t + a4*s - a4 - a5*b4*t - a5*c4*t + a5*t + b4*s + b4*t - b4 + c4*s + c4*t - c4 - s - t + 1)
  q_Qd5 : 0 < (-a4*b5*s - a4*c5*s + a4*s + a5*b4*s + a5*c4*s + a5*t - a5 + b5*s + b5*t - b5 + c5*s + c5*t - c5 - s - t + 1)
  q_P2 : 0 < (a4 + b4 + c4 - 1)
  q_P3 : 0 < (a4*b5*t - a5*b4*t - b4*c5*t + b4*t + b5*c4*t - b5*t)
  q_P5 : 0 < (a4*b5 - a5*b4 - b4*c5 + b4 + b5*c4 - b5)
  q_E3 : 0 < (-a4*c5*s + a5*c4*s - b4*c5*s + b5*c4*s - c4*s + c5*s)
  q_E4 : 0 < (-a4*c5 + a5*c4 - b4*c5 + b5*c4 - c4 + c5)
  q_E6 : 0 < (a5 + b5 + c5 - 1)
  q_K0 : 0 < (a4*b5*t - a5*b4*t - b4*c5*t + b4*t + b5*c4*t - b5*t)
  q_K1 : 0 < (a4*b5*t - a5*b4*t + b4*s + b4*t - b4)
  q_K2 : 0 < (a4*b5*t + a4*c5*t + a4*s - a4 - a5*b4*t - a5*c4*t + a5*t + b4*s + b4*t - b4 + c4*s + c4*t - c4 - s - t + 1)
  q_K5 : 0 < (a4*b5*s + a4*b5*t - a4*b5 - a5*b4*s - a5*b4*t + a5*b4 - b4*c5*s - b4*c5*t + b4*c5 + b4*s + b4*t - b4 + b5*c4*s + b5*c4*t - b5*c4 - b5*s - b5*t + b5)
  q_stm1 : 0 < (s + t - 1)
  q_D24 : 0 < (-a4^2*c5*s + a4*a5*b5*t + a4*a5*c4*s - a4*a5 - 2*a4*b4*c5*s + a4*b5^2*t + a4*b5*c4*s + a4*b5*c5*t - a4*b5*t - a4*b5 - a4*c4*c5*s - a4*c4*s + 2*a4*c5*s - a4*c5 + a4 - a5^2*b4*t - a5*b4*b5*t + a5*b4*c4*s - 2*a5*b4*c5*t + 2*a5*b4*t - a5*b4 + a5*b5*c4*t - a5*b5*t + a5*c4^2*s - a5*c4*s - a5*c4 + a5 - b4^2*c5*s + b4*b5*c4*s - b4*b5*c5*t + b4*b5*t - b4*b5 - b4*c4*c5*s - b4*c4*s - b4*c5^2*t + 2*b4*c5*s + 2*b4*c5*t - b4*c5 - b4*t + b4 + b5^2*c4*t - b5^2*t + b5*c4^2*s + b5*c4*c5*t - b5*c4*s - b5*c4*t - b5*c4 - b5*c5*t + b5*t + b5 - c4^2*s + c4*c5*s - c4*c5 + c4*s + c4 - c5*s + c5 - 1)
  q_mG1 : 0 < (-a4*b5*t + a4 + a5*b4*t + b4*c5*t - b4*t + b4 - b5*c4*t + b5*t + c4 - 1)
  q_mG5 : 0 < (a4*c5*s - a5*c4*s + a5 + b4*c5*s - b5*c4*s + b5 + c4*s - c5*s + c5 - 1)
  q_PhiA : 0 ≤ (a4*b5*c4*s + a4*b5*c5*t + a4*c4*c5*s + a4*c5^2*t - a4*c5 - a5*b4*c4*s - a5*b4*c5*t - a5*c4^2*s - a5*c4*c5*t + a5*c4 + b4*c4*s + b4*c5*t - b4*c5 - b5*c4*s + b5*c4 - b5*c5*t + c4^2*s - c4*c5*s + c4*c5*t - c4 - c5^2*t + c5)
  q_PhiB : 0 ≤ (-a4*b4*b5*s - a4*b4*c5*s - a4*b5^2*t - a4*b5*c5*t + a4*b5 + a5*b4^2*s + a5*b4*b5*t + a5*b4*c4*s - a5*b4 + a5*b5*c4*t - b4^2*s + b4*b5*s - b4*b5*t - b4*c4*s + b4*c5*s - b4*c5 + b4 + b5^2*t - b5*c4*t + b5*c4 + b5*c5*t - b5)


theorem v635_pos {s t a4 b4 c4 a5 b5 c5 : ℝ} (h : MA s t a4 b4 c4 a5 b5 c5) :
    0 < (-b4*c5*s + b4*s + b5*c4*s + b5*t - b5) := by
  have key : (a4*s + a5*t + b4*s + b5*t + c4*s + c5*t - s - t) * (-b4*c5*s + b4*s + b5*c4*s + b5*t - b5) =
      (b4*s + b5*t) * (-a4*b5*s - a4*c5*s + a4*s + a5*b4*s + a5*c4*s + a5*t - a5 + b5*s + b5*t - b5 + c5*s + c5*t - c5 - s - t + 1)
      + s * (b4*s + b5*t + c4*s + c5*t - 1) * (a4*b5 - a5*b4 - b4*c5 + b4 + b5*c4 - b5) := by ring
  have hp := add_pos (mul_pos h.q_b3 h.q_Qd5) (mul_pos (mul_pos h.q_s h.q_S) h.q_f6)
  by_contra hn
  rw [not_lt] at hn
  nlinarith [mul_nonneg h.q_Q0.le (neg_nonneg.2 hn)]

theorem v432_pos {s t a4 b4 c4 a5 b5 c5 : ℝ} (h : MA s t a4 b4 c4 a5 b5 c5) :
    0 < (-b4*c5*t + b5*c4*t + c4*s - c4 + c5*t) := by
  have key : (a4*s + a5*t + b4*s + b5*t + c4*s + c5*t - s - t) * (-b4*c5*t + b5*c4*t + c4*s - c4 + c5*t) =
      (c4*s + c5*t) * (a4*b5*t + a4*c5*t + a4*s - a4 - a5*b4*t - a5*c4*t + a5*t + b4*s + b4*t - b4 + c4*s + c4*t - c4 - s - t + 1)
      + t * (b4*s + b5*t + c4*s + c5*t - 1) * (-a4*c5 + a5*c4 - b4*c5 + b5*c4 - c4 + c5) := by ring
  have hp := add_pos (mul_pos h.q_c3 h.q_Qd4) (mul_pos (mul_pos h.q_t h.q_S) h.q_f2)
  by_contra hn
  rw [not_lt] at hn
  nlinarith [mul_nonneg h.q_Q0.le (neg_nonneg.2 hn)]

set_option maxHeartbeats 4000000 in
theorem core_T6 (s t a4 b4 c4 a5 b5 c5 : ℝ) (h : MA s t a4 b4 c4 a5 b5 c5) :
    ∃ q0 s0, PivValid (Yp s t a4 b4 c4 a5 b5 c5) cT6 (rT6 (pa3 s t a4 a5) (pb3 s t b4 b5) (pc3 s t c4 c5)) sT6 q0 s0 := by
  refine exists_pivValid _ _ _ _ ((Yp s t a4 b4 c4 a5 b5 c5 4 - Yp s t a4 b4 c4 a5 b5 c5 2)) ((Yp s t a4 b4 c4 a5 b5 c5 0 - Yp s t a4 b4 c4 a5 b5 c5 1)) ?_ ?_
  · intro i w hw1 hw2
    rcases mzc4 i with rfl | rfl | rfl | rfl <;>
      rcases mzf7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide) hw1
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_c4]
    · exact absurd (by decide) hw2
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c3 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c3 h.q_Q0)]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c4 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c4 h.q_Q0)]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c5 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c5 h.q_Q0)]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_Q0]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_Q0]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c3 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c3 h.q_Q0)]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_a3 h.q_c3)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_a3 h.q_c3)]
    · exact absurd (by decide) hw1
    · exact absurd (by decide) hw2
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c3 h.q_Qd4)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c3 h.q_Qd4)]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c3 h.q_Qd5)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c3 h.q_Qd5)]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_Qd4]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_nonneg h.q_t.le h.q_PhiA)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [(mul_pos h.q_t h.q_f2)]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        refine le_of_mul_le_mul_left ?_ h.q_Q0
        linarith [(mul_nonneg (mul_pos h.q_t h.q_a3).le h.q_PhiA), (mul_pos (mul_pos h.q_c3 h.q_S) h.q_Qd4)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exact absurd hz (ne_of_gt (lt_of_mul_lt_mul_left (by linarith [(mul_nonneg (mul_pos h.q_t h.q_a3).le h.q_PhiA), (mul_pos (mul_pos h.q_c3 h.q_S) h.q_Qd4)]) h.q_Q0.le))
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c3 h.q_Qd4)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c3 h.q_Qd4)]
    · exact absurd (by decide) hw1
    · exact absurd (by decide) hw2
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_nonneg h.q_stm1.le h.q_PhiA)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [(mul_pos h.q_f2 h.q_stm1)]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_gam h.q_Qd4)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_gam h.q_Qd4)]
    · exact absurd (by decide) hw2
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c4 h.q_S)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c4 h.q_S)]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c4 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c4 h.q_Q0)]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_nonneg h.q_t.le h.q_PhiA)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [(mul_pos h.q_t h.q_f2)]
    · exact absurd (by decide) hw1
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_PhiA]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [h.q_f2]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_P3, (mul_pos h.q_gam h.q_P2)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_P3, (mul_pos h.q_gam h.q_P2)]
  · intro i
    rcases mzc4 i with rfl | rfl | rfl | rfl
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_c3]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_t h.q_f2)]
      · intro hz
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_t h.q_f2)]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_t h.q_f2)]
      · intro hz
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_t h.q_f2)]
    · simp only [mz4_add1, mz4_add2, cT6_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_c4]


set_option maxHeartbeats 4000000 in
theorem core_T6R (s t a4 b4 c4 a5 b5 c5 : ℝ) (h : MA s t a4 b4 c4 a5 b5 c5) :
    ∃ q0 s0, PivValid (Yp s t a4 b4 c4 a5 b5 c5) cT6R (rT6R (pa3 s t a4 a5) (pb3 s t b4 b5) (pc3 s t c4 c5)) sT6R q0 s0 := by
  refine exists_pivValid _ _ _ _ ((Yp s t a4 b4 c4 a5 b5 c5 4 - Yp s t a4 b4 c4 a5 b5 c5 6)) ((Yp s t a4 b4 c4 a5 b5 c5 0 - Yp s t a4 b4 c4 a5 b5 c5 1)) ?_ ?_
  · intro i w hw1 hw2
    rcases mzc4 i with rfl | rfl | rfl | rfl <;>
      rcases mzf7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide) hw1
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b5 h.q_S)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b5 h.q_S)]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_E3, (mul_pos h.q_bet h.q_E6)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_E3, (mul_pos h.q_bet h.q_E6)]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_nonneg h.q_s.le h.q_PhiB)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [(mul_pos h.q_s h.q_f6)]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_PhiB]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [h.q_f6]
    · exact absurd (by decide) hw2
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b5 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b5 h.q_Q0)]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_nonneg h.q_s.le h.q_PhiB)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [(mul_pos h.q_s h.q_f6)]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        refine le_of_mul_le_mul_left ?_ h.q_Q0
        linarith [(mul_nonneg (mul_pos h.q_s h.q_a3).le h.q_PhiB), (mul_pos (mul_pos h.q_b3 h.q_S) h.q_Qd5)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exact absurd hz (ne_of_gt (lt_of_mul_lt_mul_left (by linarith [(mul_nonneg (mul_pos h.q_s h.q_a3).le h.q_PhiB), (mul_pos (mul_pos h.q_b3 h.q_S) h.q_Qd5)]) h.q_Q0.le))
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_bet h.q_Qd5)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_bet h.q_Qd5)]
    · exact absurd (by decide) hw2
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_nonneg h.q_stm1.le h.q_PhiB)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [h.q_K5]
    · exact absurd (by decide) hw1
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b3 h.q_Qd5)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b3 h.q_Qd5)]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b3 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b3 h.q_Q0)]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_a3 h.q_b3)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_a3 h.q_b3)]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_Qd4]
    · exact absurd (by decide) hw1
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b3 h.q_Qd4)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b3 h.q_Qd4)]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b3 h.q_Qd5)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b3 h.q_Qd5)]
    · exact absurd (by decide) hw2
    · exact absurd (by decide) hw2
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_b4]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_Q0]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_Q0]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b3 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b3 h.q_Q0)]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b4 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b4 h.q_Q0)]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b5 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b5 h.q_Q0)]
    · exact absurd (by decide) hw1
  · intro i
    rcases mzc4 i with rfl | rfl | rfl | rfl
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_s h.q_f6)]
      · intro hz
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_s h.q_f6)]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_s h.q_f6)]
      · intro hz
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_s h.q_f6)]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_b3]
    · simp only [mz4_add1, mz4_add2, cT6R_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_b5]


set_option maxHeartbeats 4000000 in
theorem core_T3 (s t a4 b4 c4 a5 b5 c5 : ℝ) (h : MA s t a4 b4 c4 a5 b5 c5) :
    ∃ q0 s0, PivValid (Yp s t a4 b4 c4 a5 b5 c5) cT3 (rT3 (pa3 s t a4 a5) (pb3 s t b4 b5) (pc3 s t c4 c5)) sT3 q0 s0 := by
  have hv := (v635_pos h).le
  refine exists_pivValid _ _ _ _ ((Yp s t a4 b4 c4 a5 b5 c5 2 - Yp s t a4 b4 c4 a5 b5 c5 0)) ((Yp s t a4 b4 c4 a5 b5 c5 2 - Yp s t a4 b4 c4 a5 b5 c5 0)) ?_ ?_
  · intro i w hw1 hw2
    rcases mzc5 i with rfl | rfl | rfl | rfl | rfl <;>
      rcases mzf7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide) hw1
    · exact absurd (by decide) hw2
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_S]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_S]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b3 h.q_S)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b3 h.q_S)]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b4 h.q_S)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b4 h.q_S)]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b5 h.q_S)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b5 h.q_S)]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact lt_of_mul_lt_mul_left (by linarith [h.q_Q0]) h.q_Q0.le
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact lt_of_mul_lt_mul_left (by linarith [h.q_Q0]) h.q_Q0.le
    · exact absurd (by decide) hw1
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_a3]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_a3]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_a3 h.q_b3)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_a3 h.q_b3)]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b4 h.q_a3)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b4 h.q_a3)]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b5 h.q_a3)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b5 h.q_a3)]
    · exact absurd (by decide) hw2
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b3 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b3 h.q_Q0)]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_a3 h.q_b3)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_a3 h.q_b3)]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_Q0]
    · exact absurd (by decide) hw2
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b3 h.q_Qd4)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b3 h.q_Qd4)]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b3 h.q_Qd5)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b3 h.q_Qd5)]
    · exact absurd (by decide) hw1
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_nonneg h.q_s.le h.q_PhiB)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [h.q_E3]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        refine le_of_mul_le_mul_left ?_ h.q_Q0
        linarith [(mul_nonneg (mul_pos h.q_s h.q_a3).le h.q_PhiB), (mul_pos (mul_pos h.q_b3 h.q_S) h.q_Qd5)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exact absurd hz (ne_of_gt (lt_of_mul_lt_mul_left (by linarith [(mul_nonneg (mul_pos h.q_s h.q_a3).le h.q_PhiB), (mul_pos (mul_pos h.q_b3 h.q_S) h.q_Qd5)]) h.q_Q0.le))
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_bet h.q_Qd5)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_bet h.q_Qd5)]
    · exact absurd (by decide) hw1
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_nonneg h.q_stm1.le h.q_PhiB)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [(mul_pos h.q_f2 h.q_stm1)]
    · exact absurd (by decide) hw2
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b3 h.q_Qd5)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b3 h.q_Qd5)]
    · exact absurd (by decide) hw2
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b5 h.q_S)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b5 h.q_S)]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_E3, (mul_pos h.q_bet h.q_E6)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_E3, (mul_pos h.q_bet h.q_E6)]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_nonneg h.q_s.le h.q_PhiB)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [h.q_E3]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_PhiB]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [h.q_f2]
    · exact absurd (by decide) hw1
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b5 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b5 h.q_Q0)]
  · intro i
    rcases mzc5 i with rfl | rfl | rfl | rfl | rfl
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact lt_of_mul_lt_mul_left (by linarith [h.q_Q0]) h.q_Q0.le
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_b3]
      · intro hz
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_b3]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        refine le_of_mul_le_mul_left ?_ h.q_Q0
        linarith [(mul_pos h.q_b3 h.q_Qd5), (mul_nonneg h.q_Q0.le hv), (mul_pos (mul_pos h.q_s h.q_S) h.q_f6)]
      · intro hz
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exact absurd hz (ne_of_gt (lt_of_mul_lt_mul_left (by linarith [(mul_pos h.q_b3 h.q_Qd5), (mul_nonneg h.q_Q0.le hv), (mul_pos (mul_pos h.q_s h.q_S) h.q_f6)]) h.q_Q0.le))
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_s h.q_f1)]
      · intro hz
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_s h.q_f1)]
    · simp only [mz5_add1, mz5_add2, cT3_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_c5]


set_option maxHeartbeats 4000000 in
theorem core_T3R (s t a4 b4 c4 a5 b5 c5 : ℝ) (h : MA s t a4 b4 c4 a5 b5 c5) :
    ∃ q0 s0, PivValid (Yp s t a4 b4 c4 a5 b5 c5) cT3R (rT3R (pa3 s t a4 a5) (pb3 s t b4 b5) (pc3 s t c4 c5)) sT3R q0 s0 := by
  have hv := (v432_pos h).le
  refine exists_pivValid _ _ _ _ ((Yp s t a4 b4 c4 a5 b5 c5 6 - Yp s t a4 b4 c4 a5 b5 c5 0)) ((Yp s t a4 b4 c4 a5 b5 c5 4 - Yp s t a4 b4 c4 a5 b5 c5 2)) ?_ ?_
  · intro i w hw1 hw2
    rcases mzc5 i with rfl | rfl | rfl | rfl | rfl <;>
      rcases mzf7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide) hw1
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c4 h.q_S)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c4 h.q_S)]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c4 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c4 h.q_Q0)]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_nonneg h.q_t.le h.q_PhiA)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [h.q_P3]
    · exact absurd (by decide) hw2
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_PhiA]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [h.q_f6]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_P3, (mul_pos h.q_gam h.q_P2)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_P3, (mul_pos h.q_gam h.q_P2)]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_nonneg h.q_t.le h.q_PhiA)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [h.q_P3]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        refine le_of_mul_le_mul_left ?_ h.q_Q0
        linarith [(mul_nonneg (mul_pos h.q_t h.q_a3).le h.q_PhiA), (mul_pos (mul_pos h.q_c3 h.q_S) h.q_Qd4)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exact absurd hz (ne_of_gt (lt_of_mul_lt_mul_left (by linarith [(mul_nonneg (mul_pos h.q_t h.q_a3).le h.q_PhiA), (mul_pos (mul_pos h.q_c3 h.q_S) h.q_Qd4)]) h.q_Q0.le))
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c3 h.q_Qd4)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c3 h.q_Qd4)]
    · exact absurd (by decide) hw2
    · exact absurd (by decide) hw1
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_nonneg h.q_stm1.le h.q_PhiA)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        linarith [h.q_K5]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_gam h.q_Qd4)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_gam h.q_Qd4)]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c3 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c3 h.q_Q0)]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_a3 h.q_c3)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_a3 h.q_c3)]
    · exact absurd (by decide) hw2
    · exact absurd (by decide) hw1
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c3 h.q_Qd4)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c3 h.q_Qd4)]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c3 h.q_Qd5)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c3 h.q_Qd5)]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_Q0]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact lt_of_mul_lt_mul_left (by linarith [h.q_Q0]) h.q_Q0.le
    · exact absurd (by decide) hw2
    · exact absurd (by decide) hw1
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_a3 h.q_c3)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_a3 h.q_c3)]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c4 h.q_a3)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c4 h.q_a3)]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c5 h.q_a3)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c5 h.q_a3)]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_a3]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_a3]
    · exact absurd (by decide) hw2
    · exact absurd (by decide) hw1
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact lt_of_mul_lt_mul_left (by linarith [h.q_Q0]) h.q_Q0.le
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c3 h.q_S)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c3 h.q_S)]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c4 h.q_S)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c4 h.q_S)]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c5 h.q_S)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c5 h.q_S)]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_S]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_S]
  · intro i
    rcases mzc5 i with rfl | rfl | rfl | rfl | rfl
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_t h.q_f1)]
      · intro hz
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_t h.q_f1)]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        refine le_of_mul_le_mul_left ?_ h.q_Q0
        linarith [(mul_pos h.q_c3 h.q_Qd4), (mul_nonneg h.q_Q0.le hv), (mul_pos (mul_pos h.q_t h.q_S) h.q_f2)]
      · intro hz
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exact absurd hz (ne_of_gt (lt_of_mul_lt_mul_left (by linarith [(mul_pos h.q_c3 h.q_Qd4), (mul_nonneg h.q_Q0.le hv), (mul_pos (mul_pos h.q_t h.q_S) h.q_f2)]) h.q_Q0.le))
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_c3]
      · intro hz
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_c3]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_c4]
    · simp only [mz5_add1, mz5_add2, cT3R_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_c4]


set_option maxHeartbeats 4000000 in
theorem core_P1 (s t a4 b4 c4 a5 b5 c5 : ℝ) (h : MA s t a4 b4 c4 a5 b5 c5) :
    ∃ q0 s0, PivValid (Yp s t a4 b4 c4 a5 b5 c5) cP1 (rP1 (pa3 s t a4 a5) (pb3 s t b4 b5) (pc3 s t c4 c5) a4 b4 c4) sP1 q0 s0 := by
  refine exists_pivValid _ _ _ _ ((Yp s t a4 b4 c4 a5 b5 c5 6 - Yp s t a4 b4 c4 a5 b5 c5 1)) ((Yp s t a4 b4 c4 a5 b5 c5 0 - Yp s t a4 b4 c4 a5 b5 c5 1)) ?_ ?_
  · intro i w hw1 hw2
    rcases mzc4 i with rfl | rfl | rfl | rfl <;>
      rcases mzf7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide) hw1
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        refine le_of_mul_le_mul_left ?_ h.q_Q0
        linarith [(mul_pos h.q_b3 h.q_D24), (mul_pos h.q_P3 h.q_mG5), (mul_pos (mul_pos h.q_s h.q_f6) h.q_P3), (mul_pos (mul_pos h.q_gam h.q_Q0) h.q_f6)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exact absurd hz (ne_of_gt (lt_of_mul_lt_mul_left (by linarith [(mul_pos h.q_b3 h.q_D24), (mul_pos h.q_P3 h.q_mG5), (mul_pos (mul_pos h.q_s h.q_f6) h.q_P3), (mul_pos (mul_pos h.q_gam h.q_Q0) h.q_f6)]) h.q_Q0.le))
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_D24]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_D24]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_P3 h.q_E3), (mul_pos (mul_pos h.q_s h.q_f6) h.q_mG1)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_P3 h.q_E3), (mul_pos (mul_pos h.q_s h.q_f6) h.q_mG1)]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_f2 h.q_P3), (mul_pos h.q_f6 h.q_mG1)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_f2 h.q_P3), (mul_pos h.q_f6 h.q_mG1)]
    · exact absurd (by decide) hw2
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Q0 h.q_f6)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Q0 h.q_f6)]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_D24]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_D24]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        refine le_of_mul_le_mul_left ?_ h.q_Q0
        linarith [(mul_pos h.q_a3 h.q_D24), (mul_pos h.q_Qd5 h.q_P3), (mul_pos (mul_pos h.q_gam h.q_Qd5) h.q_P2)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exact absurd hz (ne_of_gt (lt_of_mul_lt_mul_left (by linarith [(mul_pos h.q_a3 h.q_D24), (mul_pos h.q_Qd5 h.q_P3), (mul_pos (mul_pos h.q_gam h.q_Qd5) h.q_P2)]) h.q_Q0.le))
    · exact absurd (by decide) hw2
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Qd5 h.q_mG1)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Qd5 h.q_mG1)]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        refine le_of_mul_le_mul_left ?_ h.q_s
        linarith [(mul_pos h.q_Qd5 h.q_mG1), (mul_pos h.q_stm1 h.q_D24)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exact absurd hz (ne_of_gt (lt_of_mul_lt_mul_left (by linarith [(mul_pos h.q_Qd5 h.q_mG1), (mul_pos h.q_stm1 h.q_D24)]) h.q_s.le))
    · exact absurd (by decide) hw1
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Qd5 h.q_P2)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Qd5 h.q_P2)]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Q0 h.q_P2)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Q0 h.q_P2)]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_a3 h.q_P2)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_a3 h.q_P2)]
    · exact absurd (by decide) hw1
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_a3]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Qd4 h.q_P2)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Qd4 h.q_P2)]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Qd5 h.q_P2)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Qd5 h.q_P2)]
    · exact absurd (by decide) hw2
    · exact absurd (by decide) hw2
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_b4 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_b4 h.q_Q0)]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Q0 h.q_P2)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Q0 h.q_P2)]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Q0 h.q_P3)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Q0 h.q_P3)]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_b4]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Q0 h.q_f6)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Q0 h.q_f6)]
    · exact absurd (by decide) hw1
  · intro i
    rcases mzc4 i with rfl | rfl | rfl | rfl
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_E6]
      · intro hz
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_E6]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_E6]
      · intro hz
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_E6]
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact lt_of_mul_lt_mul_left (by linarith [h.q_Q0]) h.q_Q0.le
    · simp only [mz4_add1, mz4_add2, cP1_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_b5]


set_option maxHeartbeats 4000000 in
theorem core_P2 (s t a4 b4 c4 a5 b5 c5 : ℝ) (h : MA s t a4 b4 c4 a5 b5 c5) :
    ∃ q0 s0, PivValid (Yp s t a4 b4 c4 a5 b5 c5) cP2 (rP2 (pa3 s t a4 a5) (pb3 s t b4 b5) (pc3 s t c4 c5) a5 b5 c5) sP2 q0 s0 := by
  refine exists_pivValid _ _ _ _ ((Yp s t a4 b4 c4 a5 b5 c5 2 - Yp s t a4 b4 c4 a5 b5 c5 1)) ((Yp s t a4 b4 c4 a5 b5 c5 0 - Yp s t a4 b4 c4 a5 b5 c5 1)) ?_ ?_
  · intro i w hw1 hw2
    rcases mzc4 i with rfl | rfl | rfl | rfl <;>
      rcases mzf7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide) hw1
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_c5 h.q_Q0)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_c5 h.q_Q0)]
    · exact absurd (by decide) hw2
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Q0 h.q_E3)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Q0 h.q_E3)]
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Q0 h.q_f2)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Q0 h.q_f2)]
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_c5]
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Q0 h.q_E6)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Q0 h.q_E6)]
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Q0 h.q_E6)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Q0 h.q_E6)]
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_a3 h.q_E6)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_a3 h.q_E6)]
    · exact absurd (by decide) hw1
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_a3]
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Qd4 h.q_E6)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Qd4 h.q_E6)]
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Qd5 h.q_E6)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Qd5 h.q_E6)]
    · exact absurd (by decide) hw2
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_D24]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_D24]
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        refine le_of_mul_le_mul_left ?_ h.q_Q0
        linarith [(mul_pos h.q_a3 h.q_D24), (mul_pos h.q_Qd4 h.q_E3), (mul_pos (mul_pos h.q_bet h.q_Qd4) h.q_E6)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exact absurd hz (ne_of_gt (lt_of_mul_lt_mul_left (by linarith [(mul_pos h.q_a3 h.q_D24), (mul_pos h.q_Qd4 h.q_E3), (mul_pos (mul_pos h.q_bet h.q_Qd4) h.q_E6)]) h.q_Q0.le))
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Qd4 h.q_E6)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Qd4 h.q_E6)]
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Qd4 h.q_mG5)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Qd4 h.q_mG5)]
    · exact absurd (by decide) hw2
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        refine le_of_mul_le_mul_left ?_ h.q_t
        linarith [(mul_pos h.q_Qd4 h.q_mG5), (mul_pos h.q_stm1 h.q_D24)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exact absurd hz (ne_of_gt (lt_of_mul_lt_mul_left (by linarith [(mul_pos h.q_Qd4 h.q_mG5), (mul_pos h.q_stm1 h.q_D24)]) h.q_t.le))
    · exact absurd (by decide) hw1
    · exact absurd (by decide) hw2
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        refine le_of_mul_le_mul_left ?_ h.q_Q0
        linarith [(mul_pos h.q_c3 h.q_D24), (mul_pos h.q_E3 h.q_mG1), (mul_pos (mul_pos h.q_t h.q_f2) h.q_E3), (mul_pos (mul_pos h.q_bet h.q_Q0) h.q_f2)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exact absurd hz (ne_of_gt (lt_of_mul_lt_mul_left (by linarith [(mul_pos h.q_c3 h.q_D24), (mul_pos h.q_E3 h.q_mG1), (mul_pos (mul_pos h.q_t h.q_f2) h.q_E3), (mul_pos (mul_pos h.q_bet h.q_Q0) h.q_f2)]) h.q_Q0.le))
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_Q0 h.q_f2)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_Q0 h.q_f2)]
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_P3 h.q_E3), (mul_pos (mul_pos h.q_t h.q_f2) h.q_mG5)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_P3 h.q_E3), (mul_pos (mul_pos h.q_t h.q_f2) h.q_mG5)]
    · exact absurd (by decide) hw1
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [(mul_pos h.q_f2 h.q_mG5), (mul_pos h.q_f6 h.q_E3)]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [(mul_pos h.q_f2 h.q_mG5), (mul_pos h.q_f6 h.q_E3)]
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_D24]
      · intro hz
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_D24]
  · intro i
    rcases mzc4 i with rfl | rfl | rfl | rfl
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact lt_of_mul_lt_mul_left (by linarith [h.q_Q0]) h.q_Q0.le
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_P2]
      · intro hz
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_P2]
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_P2]
      · intro hz
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R] at hz ⊢
        exfalso; linarith [h.q_P2]
    · simp only [mz4_add1, mz4_add2, cP2_eval]
      refine ⟨?_, ?_⟩
      · simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        exact le_of_eq (by ring)
      · intro _
        simp only [RimCell.omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3, rP1, rP2, rT6, rT3, rT6R, rT3R, sP1, sP2, sT6, sT3, sT6R, sT3R]
        linarith [h.q_c4]


/-! ### the moat facts in determinant form -/

theorem mG1_det_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg1 : F.f 4 (x 2) < F.f 4 (x 3)) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det = -Y 4 1 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_6 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have hb4 : 0 < Y 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 4 0 4 6 1 3 2
    (by decide) (by decide) (by decide)
  have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have h32 : 0 < ⟪F.N 4, x 3 - x 2⟫ := by rw [F.inner_sub]; linarith
  rw [h1] at hcr; nlinarith

theorem mG5_det_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg5 : F.f 2 (x 6) < F.f 2 (x 3)) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h1 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det = -Y 5 2 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_2 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 2 2 5 0 1 3 6
    (by decide) (by decide) (by decide)
  have hcr' : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det * ⟪F.N 2, x 3 - x 6⟫ =
      (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det * F.f 2 (x 1) := by
    have e1 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 1 - Y 2]).det =
        (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    have e2 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 3 - Y 6]).det =
        (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 6]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [e1, e2] at hcr; linarith
  have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have h63 : 0 < ⟪F.N 2, x 3 - x 6⟫ := by rw [F.inner_sub]; linarith
  rw [h1] at hcr'; nlinarith

/-! ### frame coordinates and the atoms -/

theorem frameY_Yp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    frameY x 1 0 2 6 = Yp s t (frameY x 1 0 2 6 4 0) (frameY x 1 0 2 6 4 1) (frameY x 1 0 2 6 4 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) := by
  have hE := frameE_det_ne_of_fac F
  have hy3 := frameY_hx3 hx3
  have h3 : ∀ k : Fin 3, frameY x 1 0 2 6 3 k = frameY x 1 0 2 6 0 k +
      s * (frameY x 1 0 2 6 4 k - frameY x 1 0 2 6 0 k) +
      t * (frameY x 1 0 2 6 5 k - frameY x 1 0 2 6 0 k) := by
    intro k; have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  have h30 := h3 0
  have h31 := h3 1
  have h32 := h3 2
  rw [frameY_0 hE] at h30 h31 h32
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h30 h31 h32
  funext v c
  fin_cases v <;> fin_cases c <;>
    simp [Yp, pa3, pb3, pc3, frameY_0 hE, frameY_1, frameY_2 hE, frameY_6 hE] <;>
    first | linarith | skip

theorem y3_eqs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    frameY x 1 0 2 6 3 0 = 1 + s * (frameY x 1 0 2 6 4 0 - 1) + t * (frameY x 1 0 2 6 5 0 - 1) ∧
    frameY x 1 0 2 6 3 1 = s * frameY x 1 0 2 6 4 1 + t * frameY x 1 0 2 6 5 1 ∧
    frameY x 1 0 2 6 3 2 = s * frameY x 1 0 2 6 4 2 + t * frameY x 1 0 2 6 5 2 := by
  have hE := frameE_det_ne_of_fac F
  have hy3 := frameY_hx3 hx3
  have h3 : ∀ k : Fin 3, frameY x 1 0 2 6 3 k = frameY x 1 0 2 6 0 k +
      s * (frameY x 1 0 2 6 4 k - frameY x 1 0 2 6 0 k) +
      t * (frameY x 1 0 2 6 5 k - frameY x 1 0 2 6 0 k) := by
    intro k; have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  refine ⟨?_, ?_, ?_⟩
  · have := h3 0; rw [frameY_0 hE] at this; simpa using this
  · have := h3 1; rw [frameY_0 hE] at this; simp at this; linarith
  · have := h3 2; rw [frameY_0 hE] at this; simp at this; linarith

set_option maxRecDepth 100000 in
theorem ma_of_F {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hΔ : 0 < Minimality.Delta24 x)
    (hb3 : 1 < frameY x 1 0 2 6 3 1) (hc3 : 1 < frameY x 1 0 2 6 3 2)
    (hmG1 : F.f 4 (x 2) < F.f 4 (x 3)) (hmG5 : F.f 2 (x 6) < F.f 2 (x 3))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6)) :
    MA s t (frameY x 1 0 2 6 4 0) (frameY x 1 0 2 6 4 1) (frameY x 1 0 2 6 4 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) := by
  have hE := frameE_det_ne_of_fac F
  have hYY := frameY_Yp F hx3
  obtain ⟨h3a, h3b, h3c⟩ := y3_eqs F hx3
  have ha3 : 0 < frameY x 1 0 2 6 3 0 := coord_pos_2 F 3 (Or.inl rfl)
  have ha4 : 0 < frameY x 1 0 2 6 4 0 := coord_pos_2 F 4 (Or.inr (Or.inl rfl))
  have hb4 : 0 < frameY x 1 0 2 6 4 1 := coord_pos_1 F 4 (Or.inr (Or.inl rfl))
  have hc4 : 0 < frameY x 1 0 2 6 4 2 := coord_pos_0 F 4 (Or.inr (Or.inl rfl))
  have ha5 : 0 < frameY x 1 0 2 6 5 0 := coord_pos_2 F 5 (Or.inr (Or.inr rfl))
  have hb5 : 0 < frameY x 1 0 2 6 5 1 := coord_pos_1 F 5 (Or.inr (Or.inr rfl))
  have hc5 : 0 < frameY x 1 0 2 6 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have d1 := d0345_pos F 1 (Or.inl rfl)
  have d2 := d0345_pos F 2 (Or.inr (Or.inl rfl))
  have d6 := d0345_pos F 6 (Or.inr (Or.inr rfl))
  have q4 := det_236_w_pos F 4 (by decide)
  have q5 := det_236_w_pos F 5 (by decide)
  have p2 := d046_neg F 2 (Or.inr (Or.inl rfl))
  have p3 := d046_neg F 3 (Or.inr (Or.inr (Or.inl rfl)))
  have p5 := d046_neg F 5 (Or.inr (Or.inr (Or.inr rfl)))
  have e3 := d025_neg F 3 (Or.inr (Or.inl rfl))
  have e4 := d025_neg F 4 (Or.inr (Or.inr (Or.inl rfl)))
  have e6 := d025_neg F 6 (Or.inr (Or.inr (Or.inr rfl)))
  have k0 := d346_pos F 0 (Or.inl rfl)
  have k1 := d346_pos F 1 (Or.inr (Or.inl rfl))
  have k2 := d346_pos F 2 (Or.inr (Or.inr (Or.inl rfl)))
  have k5 := d346_pos F 5 (Or.inr (Or.inr (Or.inr rfl)))
  have g1 := mG1_det_pos F hmG1
  have g5 := mG5_det_pos F hmG5
  have hst := s_add_t_gt_one F hx3
  have pA := hPhiA
  have pB := hPhiB
  -- omega facts
  have eo : ∀ v : Fin 7, frameY x 1 0 2 6 v 0 = oblX0 x v ∧ frameY x 1 0 2 6 v 1 = oblX2 x v ∧
      frameY x 1 0 2 6 v 2 = oblX6 x v := fun v => by
    have := frameY_eq_obl hE v
    exact ⟨by simp [this], by simp [this], by simp [this]⟩
  have hr : 0 < frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1 := by
    have h := hC.2.1
    unfold Minimality.omega4 at h
    rw [← (eo 4).1, ← (eo 4).2.1, ← (eo 4).2.2] at h
    exact (div_pos_iff_of_pos_right hb4).1 h
  have ho5 : 0 < frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 1 - 1 := by
    have h := hC.2.2.1
    unfold Minimality.omega5 at h
    rw [← (eo 5).1, ← (eo 5).2.1, ← (eo 5).2.2] at h
    exact (div_pos_iff_of_pos_right hc5).1 h
  have hdel : frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 4 1 * frameY x 1 0 2 6 5 2 * Minimality.Delta24 x =
      (frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1) * (frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1) *
        (frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 1 - 1)
      - (frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1) * frameY x 1 0 2 6 4 1 * frameY x 1 0 2 6 5 2
      - (frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1) * frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 5 2
      - (frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 1 - 1) * frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 4 1
      - 2 * frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 4 1 * frameY x 1 0 2 6 5 2 := by
    unfold Minimality.Delta24 Minimality.omega3 Minimality.omega4 Minimality.omega5
    rw [← (eo 3).1, ← (eo 3).2.1, ← (eo 3).2.2, ← (eo 4).1, ← (eo 4).2.1, ← (eo 4).2.2,
      ← (eo 5).1, ← (eo 5).2.1, ← (eo 5).2.2]
    field_simp
  have hDpos : 0 < frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 4 1 * frameY x 1 0 2 6 5 2 *
      Minimality.Delta24 x := mul_pos (mul_pos (mul_pos ha3 hb4) hc5) hΔ
  rw [hdel] at hDpos
  rw [h3a, h3b, h3c] at hDpos
  rw [h3b] at hb3
  rw [h3c] at hc3
  rw [h3a] at ha3
  try dsimp only at d1
  rw [hYY] at d1
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at d1
  try dsimp only at d2
  rw [hYY] at d2
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at d2
  try dsimp only at d6
  rw [hYY] at d6
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at d6
  try dsimp only at q4
  rw [hYY] at q4
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at q4
  try dsimp only at q5
  rw [hYY] at q5
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at q5
  try dsimp only at p2
  rw [hYY] at p2
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at p2
  try dsimp only at p3
  rw [hYY] at p3
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at p3
  try dsimp only at p5
  rw [hYY] at p5
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at p5
  try dsimp only at e3
  rw [hYY] at e3
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at e3
  try dsimp only at e4
  rw [hYY] at e4
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at e4
  try dsimp only at e6
  rw [hYY] at e6
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at e6
  try dsimp only at k0
  rw [hYY] at k0
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at k0
  try dsimp only at k1
  rw [hYY] at k1
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at k1
  try dsimp only at k2
  rw [hYY] at k2
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at k2
  try dsimp only at k5
  rw [hYY] at k5
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at k5
  try dsimp only at g1
  rw [hYY] at g1
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at g1
  try dsimp only at g5
  rw [hYY] at g5
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at g5
  simp only [PhiA, PhiB] at pA pB
  try dsimp only at pA
  rw [hYY] at pA
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at pA
  try dsimp only at pB
  rw [hYY] at pB
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Yp, pa3, pb3, pc3] at pB
  exact
    { q_s := hs, q_t := ht, q_a4 := ha4, q_b4 := hb4, q_c4 := hc4, q_a5 := ha5, q_b5 := hb5,
      q_c5 := hc5, q_a3 := by linarith, q_bet := by linarith, q_gam := by linarith,
      q_b3 := by linarith, q_c3 := by linarith, q_S := by linarith, q_Q0 := by linarith,
      q_r := hr, q_om5 := ho5, q_f1 := by linarith, q_f2 := by linarith, q_f6 := by linarith,
      q_Qd4 := by linarith, q_Qd5 := by linarith, q_P2 := by linarith, q_P3 := by linarith,
      q_P5 := by linarith, q_E3 := by linarith, q_E4 := by linarith, q_E6 := by linarith,
      q_K0 := by linarith, q_K1 := by linarith, q_K2 := by linarith, q_K5 := by linarith,
      q_stm1 := by linarith, q_D24 := lt_of_lt_of_eq hDpos (by ring), q_mG1 := by linarith, q_mG5 := by linarith,
      q_PhiA := by linarith, q_PhiB := by linarith }

/-! ### the final arithmetic -/

theorem final_arith (G : Fin 3 → Fin 3 → ℝ) (hsym : ∀ a b, G a b = G b a)
    (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ)
    (hG00 : 0 < G 0 0) (h01 : G 0 1 ≤ 0) (h02 : G 0 2 ≤ 0) (h12 : G 1 2 ≤ 0)
    (ha3 : 0 < a3) (hb4 : 0 < b4) (hc5 : 0 < c5) (hS : 0 < b3 + c3 - 1)
    (hm1 : 0 < (a4 + c4 - 1) * (b3 + c3 - 1) - b4 * a3)
    (hm2 : 0 < (a5 + b5 - 1) * (b3 + c3 - 1) - c5 * a3)
    (p1 : pairG G (pivC (rP1 a3 b3 c3 a4 b4 c4) sP1) ≤ 0)
    (p2 : pairG G (pivC (rP2 a3 b3 c3 a5 b5 c5) sP2) ≤ 0)
    (p6 : pairG G (pivC (rT6 a3 b3 c3) sT6) ≤ 0)
    (p6r : pairG G (pivC (rT6R a3 b3 c3) sT6R) ≤ 0)
    (p3 : a3 < b3 + c3 - 1 → pairG G (pivC (rT3 a3 b3 c3) sT3) ≤ 0)
    (p3r : a3 < b3 + c3 - 1 → pairG G (pivC (rT3R a3 b3 c3) sT3R) ≤ 0) : False := by
  have hQ : 0 < a3 + (b3 + c3 - 1) := by linarith
  have hid4 : c5 * (a3 + (b3 + c3 - 1)) * ((b3 + c3 - 1) * pairG G (pivC (rP1 a3 b3 c3 a4 b4 c4) sP1) +
      ((a4 + c4 - 1) * (b3 + c3 - 1) - b4 * a3) * pairG G (pivC (rT6R a3 b3 c3) sT6R)) +
      b4 * (a3 + (b3 + c3 - 1)) * ((b3 + c3 - 1) * pairG G (pivC (rP2 a3 b3 c3 a5 b5 c5) sP2) +
      ((a5 + b5 - 1) * (b3 + c3 - 1) - c5 * a3) * pairG G (pivC (rT6 a3 b3 c3) sT6)) =
      b4 * c5 * (a3 + (b3 + c3 - 1)) ^ 2 * (2 * a3 * G 0 0 + (a3 - (b3 + c3 - 1)) * (-G 0 1 - G 0 2)
        - 2 * (b3 + c3 - 1) * G 1 2) := by
    simp only [pairG, pivC, Fin.sum_univ_three, rP1, rP2, rT6, rT6R, sP1, sP2, sT6, sT6R,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsym 1 0, hsym 2 0, hsym 2 1]
    ring
  by_cases hc : b3 + c3 - 1 ≤ a3
  · have hpos : 0 < b4 * c5 * (a3 + (b3 + c3 - 1)) ^ 2 * (2 * a3 * G 0 0 +
        (a3 - (b3 + c3 - 1)) * (-G 0 1 - G 0 2) - 2 * (b3 + c3 - 1) * G 1 2) := by
      apply mul_pos (mul_pos (mul_pos hb4 hc5) (pow_pos hQ 2))
      have := mul_nonneg (sub_nonneg.2 hc) (by linarith : 0 ≤ -G 0 1 - G 0 2)
      have := mul_nonneg hS.le (neg_nonneg.2 h12)
      nlinarith [mul_pos ha3 hG00]
    have t1 := mul_nonpos_of_nonneg_of_nonpos hS.le p1
    have t2 := mul_nonpos_of_nonneg_of_nonpos hm1.le p6r
    have t3 := mul_nonpos_of_nonneg_of_nonpos hS.le p2
    have t4 := mul_nonpos_of_nonneg_of_nonpos hm2.le p6
    have u1 : 0 ≤ c5 * (a3 + (b3 + c3 - 1)) := mul_nonneg hc5.le hQ.le
    have u2 : 0 ≤ b4 * (a3 + (b3 + c3 - 1)) := mul_nonneg hb4.le hQ.le
    have ha := mul_nonpos_of_nonneg_of_nonpos u1 (add_nonpos t1 t2)
    have hb := mul_nonpos_of_nonneg_of_nonpos u2 (add_nonpos t3 t4)
    linarith [hid4, ha, hb, hpos]
  · push Not at hc
    have hid6 : (b3 + c3 - 1) * (c5 * (a3 + (b3 + c3 - 1)) *
        ((b3 + c3 - 1) * pairG G (pivC (rP1 a3 b3 c3 a4 b4 c4) sP1) +
        ((a4 + c4 - 1) * (b3 + c3 - 1) - b4 * a3) * pairG G (pivC (rT6R a3 b3 c3) sT6R)) +
        b4 * (a3 + (b3 + c3 - 1)) * ((b3 + c3 - 1) * pairG G (pivC (rP2 a3 b3 c3 a5 b5 c5) sP2) +
        ((a5 + b5 - 1) * (b3 + c3 - 1) - c5 * a3) * pairG G (pivC (rT6 a3 b3 c3) sT6))) +
        b4 * c5 * (a3 + (b3 + c3 - 1)) ^ 2 * ((b3 + c3 - 1) - a3) *
        (pairG G (pivC (rT3 a3 b3 c3) sT3) + pairG G (pivC (rT3R a3 b3 c3) sT3R)) =
        b4 * c5 * (a3 + (b3 + c3 - 1)) ^ 2 * (2 * a3 ^ 2 * G 0 0 - 2 * (b3 + c3 - 1) ^ 2 * G 1 2) := by
      simp only [pairG, pivC, Fin.sum_univ_three, rP1, rP2, rT6, rT6R, rT3, rT3R, sP1, sP2, sT6,
        sT6R, sT3, sT3R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsym 1 0,
        hsym 2 0, hsym 2 1]
      ring
    have hpos : 0 < b4 * c5 * (a3 + (b3 + c3 - 1)) ^ 2 *
        (2 * a3 ^ 2 * G 0 0 - 2 * (b3 + c3 - 1) ^ 2 * G 1 2) := by
      apply mul_pos (mul_pos (mul_pos hb4 hc5) (pow_pos hQ 2))
      nlinarith [mul_pos ha3 ha3, mul_pos (mul_pos ha3 ha3) hG00, mul_nonneg (sq_nonneg (b3 + c3 - 1)) (neg_nonneg.2 h12)]
    have q3 := p3 hc
    have q3r := p3r hc
    have t1 := mul_nonpos_of_nonneg_of_nonpos hS.le p1
    have t2 := mul_nonpos_of_nonneg_of_nonpos hm1.le p6r
    have t3 := mul_nonpos_of_nonneg_of_nonpos hS.le p2
    have t4 := mul_nonpos_of_nonneg_of_nonpos hm2.le p6
    have u1 : 0 ≤ c5 * (a3 + (b3 + c3 - 1)) := mul_nonneg hc5.le hQ.le
    have u2 : 0 ≤ b4 * (a3 + (b3 + c3 - 1)) := mul_nonneg hb4.le hQ.le
    have u3 : 0 ≤ b4 * c5 * (a3 + (b3 + c3 - 1)) ^ 2 * ((b3 + c3 - 1) - a3) :=
      mul_nonneg (mul_nonneg (mul_nonneg hb4.le hc5.le) (sq_nonneg _)) (by linarith)
    have ha := mul_nonpos_of_nonneg_of_nonpos u1 (add_nonpos t1 t2)
    have hb := mul_nonpos_of_nonneg_of_nonpos u2 (add_nonpos t3 t4)
    have hc' := mul_nonpos_of_nonneg_of_nonpos u3 (add_nonpos q3 q3r)
    have hd := mul_nonpos_of_nonneg_of_nonpos hS.le (add_nonpos ha hb)
    linarith [hid6, hd, hc', hpos]

set_option maxHeartbeats 8000000 in
theorem leaf_of_piv {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hinj : Function.Injective x) {k : ℕ} [NeZero k] (hk : 3 ≤ k) (cyc : ZMod k → Fin 7)
    (hcyc : Function.Injective cyc) (ρ σ q0 s0 : Fin 3 → ℝ)
    (h : PivValid (frameY x 1 0 2 6) cyc ρ σ q0 s0)
    (hp : 0 < pairG (frameGram x 1 0 2 6) (pivC ρ σ)) : IsRupert (univ.image x) :=
  pivLeaf_poly x 1 0 2 6 hE hinj hk cyc hcyc ρ σ q0 s0 h.1 h.2.1 h.2.2.1 h.2.2.2 hp

theorem moat_rupert {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hΔ : 0 < Minimality.Delta24 x)
    (hb3 : 1 < frameY x 1 0 2 6 3 1) (hc3 : 1 < frameY x 1 0 2 6 3 2)
    (hmG1 : F.f 4 (x 2) < F.f 4 (x 3)) (hmG5 : F.f 2 (x 6) < F.f 2 (x 3))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0) :
    IsRupert (univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have hinj := EdgeViewLink.inj_of_fac24 F
  have hYY := frameY_Yp F hx3
  obtain ⟨h3a, h3b, h3c⟩ := y3_eqs F hx3
  have hMA := ma_of_F F hC hs ht hx3 hΔ hb3 hc3 hmG1 hmG5 hPhiA hPhiB
  by_contra hnot
  have nonpos : ∀ {k : ℕ} [NeZero k] (hk : 3 ≤ k) (cyc : ZMod k → Fin 7)
      (hcyc : Function.Injective cyc) (ρ σ q0 s0 : Fin 3 → ℝ),
      PivValid (frameY x 1 0 2 6) cyc ρ σ q0 s0 →
      pairG (frameGram x 1 0 2 6) (pivC ρ σ) ≤ 0 := fun hk cyc hcyc ρ σ q0 s0 h =>
    not_lt.1 fun hp => hnot (leaf_of_piv hE hinj hk cyc hcyc ρ σ q0 s0 h hp)
  obtain ⟨q1, s1, h1⟩ := core_P1 s t _ _ _ _ _ _ hMA
  obtain ⟨q2, s2, h2⟩ := core_P2 s t _ _ _ _ _ _ hMA
  obtain ⟨q6, s6, h6⟩ := core_T6 s t _ _ _ _ _ _ hMA
  obtain ⟨q6r, s6r, h6r⟩ := core_T6R s t _ _ _ _ _ _ hMA
  rw [← hYY] at h1 h2 h6 h6r
  have hsym := frameGram_symm x 1 0 2 6
  have hG00 : 0 < frameGram x 1 0 2 6 0 0 := by
    have := frameGram_quad x 1 0 2 6 hE ![1, 0, 0] (by
      intro h; have := congrFun h 0; simp at this)
    simpa [Fin.sum_univ_three] using this
  refine final_arith (frameGram x 1 0 2 6) hsym (pa3 s t _ _) (pb3 s t _ _) (pc3 s t _ _) _ _ _ _ _ _
    hG00 (hGo 0 1 (by decide)) (hGo 0 2 (by decide)) (hGo 1 2 (by decide))
    (by unfold pa3; linarith [hMA.q_a3]) (hMA.q_b4) (hMA.q_c5)
    (by unfold pb3 pc3; linarith [hMA.q_S])
    (by unfold pa3 pb3 pc3; nlinarith [mul_pos hMA.q_gam hMA.q_P2, hMA.q_P3])
    (by unfold pa3 pb3 pc3; nlinarith [mul_pos hMA.q_bet hMA.q_E6, hMA.q_E3])
    (nonpos (by norm_num) cP1 cP1_inj _ _ q1 s1 h1)
    (nonpos (by norm_num) cP2 cP2_inj _ _ q2 s2 h2)
    (nonpos (by norm_num) cT6 cT6_inj _ _ q6 s6 h6)
    (nonpos (by norm_num) cT6R cT6R_inj _ _ q6r s6r h6r) ?_ ?_
  · intro _
    obtain ⟨q, s0, h⟩ := core_T3 s t _ _ _ _ _ _ hMA
    rw [← hYY] at h
    exact nonpos (by norm_num) cT3 cT3_inj _ _ q s0 h
  · intro _
    obtain ⟨q, s0, h⟩ := core_T3R s t _ _ _ _ _ _ hMA
    rw [← hYY] at h
    exact nonpos (by norm_num) cT3R cT3R_inj _ _ q s0 h

/-- Exact sample (`s = 1`, `t = 1/2`) satisfying every polynomial hypothesis of the lemma, so that
the hypotheses are not vacuous. -/
example : MA 1 (1 / 2) 4 (1 / 2) 2 (7 / 2) (3 / 2) 1 := by
  constructor <;> norm_num

end Minimality.T24.Moat
