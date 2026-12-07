/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TMH

@[expose] public section

/-!
# Type 24 `T \ H`: the square family `K_sq` (`Type24TMH3`)

Formalizes `OB1-TMH3-HT` with the Addendum A169: on the type-24 locus `T` (closed core `g1, g3, g5, g6`
with `s, t > 1` coming from the strict disjunctions) with `Phi_A < 0`, three pivot triples
`R1 = (0,2,3,4; q012; sig1)`, `R2 = (0,2,3,5 or 2,3,5; l0; -sig1)`, `R3 / R3' = (0,5,3,6; rho3 / rho3'; q016)`
combine to the rank-one square `c * q016 q016^T` (`sq_id_R3`, `sq_id_R3p`), which is in the OB1 dual cone
(`tmhSq_dualOK`, `tmhSq_cover`).  The sign facts of the `5 x 20` rho-literals, sigma-literals and the
strict witnesses (open-cone perturbation `exists_M`, `leaf_gen`) are polynomial inequalities in the eight
free coordinates `a4 b4 c4 a5 b5 c5 s t`, proved by explicit product / sum certificates from the facet
signs (`SqPrim`) and the derived signs `PhiB > 0`, `K > 0` (A169 `P1`, `C3`) (`SqDer`).
Main theorem: `tmhSq_isRupert`.  Everything is proved: no hypothesis of the spec is carried.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Minimality.T24.TMH3

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.TMH

/-! ### 0. Coordinates -/

/-- the seven points in the frame, with `x3` free -/
noncomputable def Pc (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![a3, b3, c3], ![a4, b4, c4], ![a5, b5, c5], ![0, 0, 1]]

/-- the seven points in the frame with Lemma M substituted -/
noncomputable def Pc8 (a4 b4 c4 a5 b5 c5 s t : ℝ) : Fin 7 → Fin 3 → ℝ :=
  Pc (1 + s * (a4 - 1) + t * (a5 - 1)) (s * b4 + t * b5) (s * c4 + t * c5) a4 b4 c4 a5 b5 c5

/-- cycle `(2, 3, 5)` for `R2**` -/
def cR2s : ZMod 3 → Fin 7 := ![2, 3, 5]

theorem cR2s_inj : Function.Injective cR2s := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | simp_all [cR2s]

theorem z3_cases : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem z4_01 : (0 : ZMod 4) + 1 = 1 := by decide
theorem z4_11 : (1 : ZMod 4) + 1 = 2 := by decide
theorem z4_21 : (2 : ZMod 4) + 1 = 3 := by decide
theorem z4_31 : (3 : ZMod 4) + 1 = 0 := by decide
theorem z4_02 : (0 : ZMod 4) + 2 = 2 := by decide
theorem z4_12 : (1 : ZMod 4) + 2 = 3 := by decide
theorem z4_22 : (2 : ZMod 4) + 2 = 0 := by decide
theorem z4_32 : (3 : ZMod 4) + 2 = 1 := by decide
theorem z3_01 : (0 : ZMod 3) + 1 = 1 := by decide
theorem z3_11 : (1 : ZMod 3) + 1 = 2 := by decide
theorem z3_21 : (2 : ZMod 3) + 1 = 0 := by decide
theorem z3_02 : (0 : ZMod 3) + 2 = 2 := by decide
theorem z3_12 : (1 : ZMod 3) + 2 = 0 := by decide
theorem z3_22 : (2 : ZMod 3) + 2 = 1 := by decide

attribute [local simp] z4_01 z4_11 z4_21 z4_31 z4_02 z4_12 z4_22 z4_32
  z3_01 z3_11 z3_21 z3_02 z3_12 z3_22

/-! ### 1. Generic leaf: strict witness by open-cone perturbation -/

theorem det_lin_last (u v ρ d : Fin 3 → ℝ) (M : ℝ) :
    (Matrix.of ![u, v, M • ρ + d]).det =
      M * (Matrix.of ![u, v, ρ]).det + (Matrix.of ![u, v, d]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- open-cone lemma: `a i ≥ 0` and (`a i > 0` or `b i > 0`) for all `i` gives one `M` with
`M a i + b i > 0` for all `i`. -/
theorem exists_M {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (h : ∀ i ∈ S, 0 ≤ a i ∧ (0 < a i ∨ 0 < b i)) : ∃ M : ℝ, ∀ i ∈ S, 0 < M * a i + b i := by
  classical
  have key : ∀ S : Finset ι, (∀ i ∈ S, 0 ≤ a i ∧ (0 < a i ∨ 0 < b i)) →
      ∃ M0 : ℝ, ∀ M, M0 ≤ M → ∀ i ∈ S, 0 < M * a i + b i := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert j S hj ih =>
      intro h
      obtain ⟨M0, hM0⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      obtain ⟨haj, hj'⟩ := h j (Finset.mem_insert_self _ _)
      rcases hj' with hpos | hb
      · refine ⟨max M0 (|b j| / a j + 1), fun M hM i hi => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · have h1 : (|b i| / a i + 1) * a i = |b i| + a i := by field_simp
          have h2 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hM) haj
          nlinarith [neg_abs_le (b i)]
        · exact hM0 M ((le_max_left _ _).trans hM) i hi
      · refine ⟨max M0 0, fun M hM i hi => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · nlinarith [mul_nonneg ((le_max_right _ _).trans hM) haj]
        · exact hM0 M ((le_max_left _ _).trans hM) i hi
  obtain ⟨M0, hM0⟩ := key S h
  exact ⟨M0, hM0 M0 le_rfl⟩

/-- A pivot leaf from explicit sign data in coordinates `Yc`, with the strict witness `q0` built
by `exists_M` from the direction `dq` and the strict witness `s0` given. -/
theorem leaf_gen {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (hinj : Function.Injective x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (cyc : ZMod k → Fin 7) (hcyc : Function.Injective cyc)
    (Yc : Fin 7 → Fin 3 → ℝ) (hY : frameY x 1 0 2 6 = Yc) (ρ σ dq s0 : Fin 3 → ℝ)
    (hρ : ∀ i : ZMod k, ∀ w : Fin 7, w ≠ cyc i → w ≠ cyc (i + 1) →
      0 ≤ (Matrix.of ![Yc (cyc (i + 1)) - Yc (cyc i), Yc w - Yc (cyc i), ρ]).det ∧
      (0 < (Matrix.of ![Yc (cyc (i + 1)) - Yc (cyc i), Yc w - Yc (cyc i), ρ]).det ∨
       0 < (Matrix.of ![Yc (cyc (i + 1)) - Yc (cyc i), Yc w - Yc (cyc i), dq]).det))
    (hσ : ∀ i : ZMod k, 0 ≤ omega σ (Yc (cyc (i + 1)) - Yc (cyc i)) (Yc (cyc (i + 2)) - Yc (cyc i)))
    (hs0 : ∀ i : ZMod k, 0 < omega s0 (Yc (cyc (i + 1)) - Yc (cyc i))
      (Yc (cyc (i + 2)) - Yc (cyc i)))
    (h : 0 < pairG (frameGram x 1 0 2 6) (pivC ρ σ)) : IsRupert (univ.image x) := by
  subst hY
  classical
  set S : Finset (ZMod k × Fin 7) :=
    univ.filter (fun p => p.2 ≠ cyc p.1 ∧ p.2 ≠ cyc (p.1 + 1)) with hS
  obtain ⟨M, hM⟩ := exists_M S
    (fun p => (Matrix.of ![frameY x 1 0 2 6 (cyc (p.1 + 1)) - frameY x 1 0 2 6 (cyc p.1),
      frameY x 1 0 2 6 p.2 - frameY x 1 0 2 6 (cyc p.1), ρ]).det)
    (fun p => (Matrix.of ![frameY x 1 0 2 6 (cyc (p.1 + 1)) - frameY x 1 0 2 6 (cyc p.1),
      frameY x 1 0 2 6 p.2 - frameY x 1 0 2 6 (cyc p.1), dq]).det)
    (fun p hp => by
      have := (Finset.mem_filter.1 hp).2
      exact hρ p.1 p.2 this.1 this.2)
  refine pivLeaf_poly x 1 0 2 6 hE hinj hk cyc hcyc ρ σ (M • ρ + dq) s0
    (fun i w h1 h2 => (hρ i w h1 h2).1) ?_ hσ hs0 h
  intro i w h1 h2
  rw [det_lin_last]
  exact hM (i, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)

/-! ### 2. The square certificate -/

theorem tmhSq_dualOK (q : Fin 3 → ℝ) (hq : q 2 ≠ 0) (c : ℝ) (hc : 0 < c) :
    DualOK (fun a b => c * (q a * q b)) := by
  apply dualOK_of_sq
  · intro a; nlinarith [sq_nonneg (q a)]
  · exact ⟨2, by have := sq_pos_of_ne_zero hq; nlinarith⟩
  · intro a b _
    right
    nlinarith [sq_nonneg (q a * q b)]

/-- `pivC q (-q) = q q^T` -/
theorem pivC_neg_self (q : Fin 3 → ℝ) (a b : Fin 3) : pivC q (-q) a b = q a * q b := by
  simp only [pivC, Pi.neg_apply]; ring

/-- **Step 2.** Three pivot leaves whose positive combination is a positive multiple of
`q q^T` (`q 2 ≠ 0`) give `IsRupert`, with no other hypothesis on the metric than OB1. -/
theorem tmhSq_cover {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (C1 C2 C3 : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ) (hq : q 2 ≠ 0) (c : ℝ) (hc : 0 < c)
    (l1 l2 l3 : ℝ) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (hid : ∀ a b, l1 * C1 a b + l2 * C2 a b + l3 * C3 a b = c * (q a * q b))
    (h1 : 0 < pairG (frameGram x 1 0 2 6) C1 → IsRupert (univ.image x))
    (h2 : 0 < pairG (frameGram x 1 0 2 6) C2 → IsRupert (univ.image x))
    (h3 : 0 < pairG (frameGram x 1 0 2 6) C3 → IsRupert (univ.image x)) :
    IsRupert (univ.image x) := by
  refine ob1_frame_cover (ι := Fin 3) (κ := Empty) (ν := Empty)
    (IsRupert (univ.image x)) x 1 0 2 6 hE hGo
    (fun _ => 0) (fun i => i.elim)
    ![C1, C2, C3] ?_ (fun _ => Empty) (fun j => j.elim) (fun j => j.elim) ?_
  · intro t
    fin_cases t
    · exact h1
    · exact h2
    · exact h3
  · intro _
    refine ⟨![l1, l2, l3], fun j => j.elim, fun i => i.elim, ?_, fun j => j.elim, fun i => i.elim, ?_⟩
    · intro t; fin_cases t <;> assumption
    · have hD := tmhSq_dualOK q hq c hc
      convert hD using 1
      ext a b
      simp only [Fin.sum_univ_three, Fin.isEmpty, Fintype.sum_empty, add_zero, sub_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact hid a b


set_option linter.unusedVariables false in
noncomputable def Dl8 (a4 b4 c4 a5 b5 c5 s t : ℝ) : ℝ := c4*b5 - b4*c5
set_option linter.unusedVariables false in
noncomputable def ny8 (a4 b4 c4 a5 b5 c5 s t : ℝ) : ℝ := c4*(a5-1) - c5*(a4-1)
set_option linter.unusedVariables false in
noncomputable def nz8 (a4 b4 c4 a5 b5 c5 s t : ℝ) : ℝ := b5*(a4-1) - b4*(a5-1)
set_option linter.unusedVariables false in
noncomputable def mA8 (a4 b4 c4 a5 b5 c5 s t : ℝ) : ℝ :=
  ((s*b4 + t*b5) + (s*c4 + t*c5) - 1) * ny8 a4 b4 c4 a5 b5 c5 s t - (1 + s*(a4-1) + t*(a5-1)) * Dl8 a4 b4 c4 a5 b5 c5 s t
set_option linter.unusedVariables false in
noncomputable def PhiB8 (a4 b4 c4 a5 b5 c5 s t : ℝ) : ℝ :=
  (1 + s*(a4-1) + t*(a5-1)) * Dl8 a4 b4 c4 a5 b5 c5 s t - ((s*b4 + t*b5) + (s*c4 + t*c5) - 1) * nz8 a4 b4 c4 a5 b5 c5 s t
set_option linter.unusedVariables false in
noncomputable def rhoR1c (a4 b4 c4 a5 b5 c5 s t : ℝ) : Fin 3 → ℝ := ![ny8 a4 b4 c4 a5 b5 c5 s t, Dl8 a4 b4 c4 a5 b5 c5 s t, 0]
set_option linter.unusedVariables false in
noncomputable def sigR1c (a4 b4 c4 a5 b5 c5 s t : ℝ) : Fin 3 → ℝ := ![(1 + s*(a4-1) + t*(a5-1))+(s*b4 + t*b5)-1, 0, (s*c4 + t*c5)]
set_option linter.unusedVariables false in
noncomputable def dqR1c (a4 b4 c4 a5 b5 c5 s t : ℝ) : Fin 3 → ℝ := ![(1 + s*(a4-1) + t*(a5-1)), (s*b4 + t*b5)-1, (s*c4 + t*c5)]
set_option linter.unusedVariables false in
noncomputable def rhoR2c (a4 b4 c4 a5 b5 c5 s t : ℝ) : Fin 3 → ℝ := ![(1 + s*(a4-1) + t*(a5-1))*(ny8 a4 b4 c4 a5 b5 c5 s t-nz8 a4 b4 c4 a5 b5 c5 s t), PhiB8 a4 b4 c4 a5 b5 c5 s t, mA8 a4 b4 c4 a5 b5 c5 s t]
set_option linter.unusedVariables false in
noncomputable def sigR2c (a4 b4 c4 a5 b5 c5 s t : ℝ) : Fin 3 → ℝ := ![-((1 + s*(a4-1) + t*(a5-1))+(s*b4 + t*b5)-1), 0, -(s*c4 + t*c5)]
set_option linter.unusedVariables false in
noncomputable def dqR2c (a4 b4 c4 a5 b5 c5 s t : ℝ) : Fin 3 → ℝ := ![-(1 + s*(a4-1) + t*(a5-1)), -(s*b4 + t*b5), -(s*c4 + t*c5)]
set_option linter.unusedVariables false in
noncomputable def rhoR3c (a4 b4 c4 a5 b5 c5 s t : ℝ) : Fin 3 → ℝ := ![a5*((s*b4 + t*b5)-1) - (1 + s*(a4-1) + t*(a5-1))*(b5-1), 0, c5*((s*b4 + t*b5)-1) - (s*c4 + t*c5)*(b5-1)]
set_option linter.unusedVariables false in
noncomputable def rhoR3pc (a4 b4 c4 a5 b5 c5 s t : ℝ) : Fin 3 → ℝ := ![a5+b5-1, 0, c5]
set_option linter.unusedVariables false in
noncomputable def sigR3c (a4 b4 c4 a5 b5 c5 s t : ℝ) : Fin 3 → ℝ := ![nz8 a4 b4 c4 a5 b5 c5 s t, 0, Dl8 a4 b4 c4 a5 b5 c5 s t]
set_option linter.unusedVariables false in
noncomputable def dqR3c (a4 b4 c4 a5 b5 c5 s t : ℝ) : Fin 3 → ℝ := ![a4-1, b4, c4]
set_option linter.unusedVariables false in
noncomputable def s0e1 (a4 b4 c4 a5 b5 c5 s t : ℝ) : Fin 3 → ℝ := ![1, 0, 0]
set_option linter.unusedVariables false in
noncomputable def s0e2 (a4 b4 c4 a5 b5 c5 s t : ℝ) : Fin 3 → ℝ := ![0, 1, 0]
set_option linter.unusedVariables false in
noncomputable def q016c (a4 b4 c4 a5 b5 c5 s t : ℝ) : Fin 3 → ℝ := ![nz8 a4 b4 c4 a5 b5 c5 s t, 0, Dl8 a4 b4 c4 a5 b5 c5 s t]

structure SqPrim (a4 b4 c4 a5 b5 c5 s t : ℝ) : Prop where
  f_b4 : 0 < b4
  f_c4 : 0 < c4
  f_a5 : 0 < a5
  f_b5 : 0 < b5
  f_c5 : 0 < c5
  f_S1 : 0 < s - 1
  f_T1 : 0 < t - 1
  f_s : 0 < s
  f_t : 0 < t
  f_d012_3 : 0 < c4*s + c5*t
  f_d016_3 : 0 < b4*s + b5*t
  f_d025_3 : 0 < -a4*c5*s + a5*c4*s - b4*c5*s + b5*c4*s - c4*s + c5*s
  f_d025_4 : 0 < -a4*c5 + a5*c4 - b4*c5 + b5*c4 - c4 + c5
  f_d025_6 : 0 < a5 + b5 + c5 - 1
  f_d046_5 : 0 < a4*b5 - a5*b4 - b4*c5 + b4 + b5*c4 - b5
  f_d126_3 : 0 < a4*s + a5*t - s - t + 1
  f_d235_1 : 0 < -a4*c5*s + a5*c4*s + c5*s + c5*t - c5
  f_d235_6 : 0 < -a4*b5*s - a4*c5*s + a4*s + a5*b4*s + a5*c4*s + a5*t - a5 + b5*s + b5*t - b5 + c5*s + c5*t - c5 - s - t + 1
  f_d236_0 : 0 < a4*s + a5*t + b4*s + b5*t + c4*s + c5*t - s - t
  f_d236_4 : 0 < a4*b5*t + a4*c5*t + a4*s - a4 - a5*b4*t - a5*c4*t + a5*t + b4*s + b4*t - b4 + c4*s + c4*t - c4 - s - t + 1
  f_d0345_1 : 0 < -b4*c5 + b5*c4
  f_B3 : 0 < b4*s + b5*t - 1
  f_C3 : 0 < c4*s + c5*t - 1
  f_w5 : 0 < a5 + b5 - 1
  f_mA : 0 < -a4*b5*c4*s - a4*b5*c5*t - a4*c4*c5*s - a4*c5^2*t + a4*c5 + a5*b4*c4*s + a5*b4*c5*t + a5*c4^2*s + a5*c4*c5*t - a5*c4 - b4*c4*s - b4*c5*t + b4*c5 + b5*c4*s - b5*c4 + b5*c5*t - c4^2*s + c4*c5*s - c4*c5*t + c4 + c5^2*t - c5
  f_G5 : 0 ≤ -a4*c5*s + a5*c4*s - a5 - b4*c5*s + b5*c4*s - b5 - c4*s + c5*s - c5 + 1
  f_G6 : 0 ≤ -a4*b5*s + a4*b5 + a4*c5*t + a4*s - a4 + a5*b4*s - a5*b4 - a5*c4*t + a5*t + b4*c5*s + b4*c5*t - b4*c5 - b5*c4*s - b5*c4*t + b5*c4 + b5*s + b5*t - b5 + c4*s + c4*t - c4 - s - t + 1

structure SqDer (a4 b4 c4 a5 b5 c5 s t : ℝ) : Prop where
  PhiB : 0 < -a4*b4*b5*s - a4*b4*c5*s - a4*b5^2*t - a4*b5*c5*t + a4*b5 + a5*b4^2*s + a5*b4*b5*t + a5*b4*c4*s - a5*b4 + a5*b5*c4*t - b4^2*s + b4*b5*s - b4*b5*t - b4*c4*s + b4*c5*s - b4*c5 + b4 + b5^2*t - b5*c4*t + b5*c4 + b5*c5*t - b5
  K : 0 < -a4*b5*t - a4*c5*t + a4 + a5*b4*t + a5*c4*t - b4*t + b4 + b5*t - c4*t + c4 + c5*t - 1
  ny : 0 < -a4*c5 + a5*c4 - c4 + c5
  nyz : 0 < -a4*b5 - a4*c5 + a5*b4 + a5*c4 - b4 + b5 - c4 + c5
  c34 : 0 < c4*s - c4 + c5*t
  c35 : 0 < c4*s + c5*t - c5
  b35 : 0 < b4*s + b5*t - b5
  st1 : 0 < s + t - 1
  b34 : 0 < b4*s - b4 + b5*t
  a3 : 0 < a4*s + a5*t - s - t + 1
  b3 : 0 < b4*s + b5*t
  c3 : 0 < c4*s + c5*t
  e0 : 0 < a4*s + a5*t + b4*s + b5*t + c4*s + c5*t - s - t
  Sg : 0 < b4*s + b5*t + c4*s + c5*t - 1

theorem sqDer {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) :
    SqDer a4 b4 c4 a5 b5 c5 s t := by
  have ha3 : 0 < a4*s + a5*t - s - t + 1 := by linarith [h.f_d126_3]
  have hb3 : 0 < b4*s + b5*t := by linarith [h.f_d016_3]
  have hc3 : 0 < c4*s + c5*t := by linarith [h.f_d012_3]
  have he0 : 0 < a4*s + a5*t + b4*s + b5*t + c4*s + c5*t - s - t := by linarith [h.f_d236_0]
  have hSg : 0 < b4*s + b5*t + c4*s + c5*t - 1 := by linarith [h.f_B3, h.f_C3]
  have hc34 : 0 < c4*s - c4 + c5*t := by nlinarith [mul_pos h.f_c4 h.f_S1, mul_pos h.f_c5 h.f_t]
  have hc35 : 0 < c4*s + c5*t - c5 := by nlinarith [mul_pos h.f_c4 h.f_s, mul_pos h.f_c5 h.f_T1]
  have hb35 : 0 < b4*s + b5*t - b5 := by nlinarith [mul_pos h.f_b4 h.f_s, mul_pos h.f_b5 h.f_T1]
  have hb34 : 0 < b4*s - b4 + b5*t := by nlinarith [mul_pos h.f_b4 h.f_S1, mul_pos h.f_b5 h.f_t]
  have hst1 : 0 < s + t - 1 := by linarith [h.f_S1, h.f_t]
  have hPhiB : 0 < -a4*b4*b5*s - a4*b4*c5*s - a4*b5^2*t - a4*b5*c5*t + a4*b5 + a5*b4^2*s + a5*b4*b5*t + a5*b4*c4*s - a5*b4 + a5*b5*c4*t - b4^2*s + b4*b5*s - b4*b5*t - b4*c4*s + b4*c5*s - b4*c5 + b4 + b5^2*t - b5*c4*t + b5*c4 + b5*c5*t - b5 := by
    have e : (c4*s + c5*t) * (-a4*b4*b5*s - a4*b4*c5*s - a4*b5^2*t - a4*b5*c5*t + a4*b5 + a5*b4^2*s + a5*b4*b5*t + a5*b4*c4*s - a5*b4 + a5*b5*c4*t - b4^2*s + b4*b5*s - b4*b5*t - b4*c4*s + b4*c5*s - b4*c5 + b4 + b5^2*t - b5*c4*t + b5*c4 + b5*c5*t - b5) = (-b4*c5 + b5*c4) * (a4*s + a5*t + b4*s + b5*t + c4*s + c5*t - s - t) + (b4*s + b5*t) * (-a4*b5*c4*s - a4*b5*c5*t - a4*c4*c5*s - a4*c5^2*t + a4*c5 + a5*b4*c4*s + a5*b4*c5*t + a5*c4^2*s + a5*c4*c5*t - a5*c4 - b4*c4*s - b4*c5*t + b4*c5 + b5*c4*s - b5*c4 + b5*c5*t - c4^2*s + c4*c5*s - c4*c5*t + c4 + c5^2*t - c5) := by ring
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hc3.le (not_lt.1 hn)
    nlinarith [mul_pos h.f_d0345_1 he0, mul_pos hb3 h.f_mA]
  have hK : 0 < -a4*b5*t - a4*c5*t + a4 + a5*b4*t + a5*c4*t - b4*t + b4 + b5*t - c4*t + c4 + c5*t - 1 := by
    have e : (b4*s + b5*t) * (-a4*b5*t - a4*c5*t + a4 + a5*b4*t + a5*c4*t - b4*t + b4 + b5*t - c4*t + c4 + c5*t - 1) = b4 * (a4*s + a5*t + b4*s + b5*t + c4*s + c5*t - s - t) + t * (-a4*b4*b5*s - a4*b4*c5*s - a4*b5^2*t - a4*b5*c5*t + a4*b5 + a5*b4^2*s + a5*b4*b5*t + a5*b4*c4*s - a5*b4 + a5*b5*c4*t - b4^2*s + b4*b5*s - b4*b5*t - b4*c4*s + b4*c5*s - b4*c5 + b4 + b5^2*t - b5*c4*t + b5*c4 + b5*c5*t - b5) := by ring
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hb3.le (not_lt.1 hn)
    nlinarith [mul_pos h.f_b4 he0, mul_pos h.f_t hPhiB]
  have hny : 0 < -a4*c5 + a5*c4 - c4 + c5 := by
    have e : (b4*s + b5*t + c4*s + c5*t - 1) * (-a4*c5 + a5*c4 - c4 + c5) = (-a4*b5*c4*s - a4*b5*c5*t - a4*c4*c5*s - a4*c5^2*t + a4*c5 + a5*b4*c4*s + a5*b4*c5*t + a5*c4^2*s + a5*c4*c5*t - a5*c4 - b4*c4*s - b4*c5*t + b4*c5 + b5*c4*s - b5*c4 + b5*c5*t - c4^2*s + c4*c5*s - c4*c5*t + c4 + c5^2*t - c5) + (a4*s + a5*t - s - t + 1) * (-b4*c5 + b5*c4) := by ring
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hSg.le (not_lt.1 hn)
    nlinarith [mul_pos ha3 h.f_d0345_1, h.f_mA]
  have hnyz : 0 < -a4*b5 - a4*c5 + a5*b4 + a5*c4 - b4 + b5 - c4 + c5 := by
    have e : (b4*s + b5*t + c4*s + c5*t - 1) * (-a4*b5 - a4*c5 + a5*b4 + a5*c4 - b4 + b5 - c4 + c5) = (-a4*b5*c4*s - a4*b5*c5*t - a4*c4*c5*s - a4*c5^2*t + a4*c5 + a5*b4*c4*s + a5*b4*c5*t + a5*c4^2*s + a5*c4*c5*t - a5*c4 - b4*c4*s - b4*c5*t + b4*c5 + b5*c4*s - b5*c4 + b5*c5*t - c4^2*s + c4*c5*s - c4*c5*t + c4 + c5^2*t - c5) + (-a4*b4*b5*s - a4*b4*c5*s - a4*b5^2*t - a4*b5*c5*t + a4*b5 + a5*b4^2*s + a5*b4*b5*t + a5*b4*c4*s - a5*b4 + a5*b5*c4*t - b4^2*s + b4*b5*s - b4*b5*t - b4*c4*s + b4*c5*s - b4*c5 + b4 + b5^2*t - b5*c4*t + b5*c4 + b5*c5*t - b5) := by ring
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hSg.le (not_lt.1 hn)
    nlinarith [h.f_mA, hPhiB]
  exact ⟨hPhiB, hK, hny, hnyz, hc34, hc35, hb35, hst1, hb34, ha3, hb3, hc3, he0, hSg⟩

theorem R1_rho {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) :
    ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR1 i → w ≠ cR1 (i + 1) →
      0 ≤ (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 i), rhoR1c a4 b4 c4 a5 b5 c5 s t]).det ∧ (0 < (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 i), rhoR1c a4 b4 c4 a5 b5 c5 s t]).det ∨ 0 < (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 i), dqR1c a4 b4 c4 a5 b5 c5 s t]).det) := by
  intro i w h1 h2
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | skip
  · -- rho edge 0->2 vs 1
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d012_3]
  · -- rho edge 0->2 vs 3
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_d012_3)])
  · -- rho edge 0->2 vs 4
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_c4 h.f_d025_4)])
  · -- rho edge 0->2 vs 5
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_c5 h.f_d025_4)])
  · -- rho edge 0->2 vs 6
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d025_4])
  · -- rho edge 2->3 vs 0
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_d012_3)])
  · -- rho edge 2->3 vs 1
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos d.ny h.f_d012_3)])
  · -- rho edge 2->3 vs 4
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 d.c34)])
  · -- rho edge 2->3 vs 5
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 d.c35)])
  · -- rho edge 2->3 vs 6
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_mA])
  · -- rho edge 3->4 vs 0
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_t h.f_d025_4)]
  · -- rho edge 3->4 vs 1
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d0345_1 d.c34)])
  · -- rho edge 3->4 vs 2
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 d.c34)])
  · -- rho edge 3->4 vs 5
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 d.st1)]
  · -- rho edge 3->4 vs 6
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d046_5 d.c34)])
  · -- rho edge 4->0 vs 1
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_c4 h.f_d0345_1)])
  · -- rho edge 4->0 vs 2
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_c4 h.f_d025_4)])
  · -- rho edge 4->0 vs 3
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_t h.f_d025_4)]
  · -- rho edge 4->0 vs 5
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d025_4]
  · -- rho edge 4->0 vs 6
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_c4 h.f_d046_5)])
theorem R1_sig {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) :
    ∀ i : ZMod 4, 0 ≤ omega (sigR1c a4 b4 c4 a5 b5 c5 s t) (Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 i))
      (Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 (i + 2)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 i)) := by
  intro i
  rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
  · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos (mul_pos h.f_d025_4 h.f_t) h.f_B3)]
  · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos (mul_pos h.f_d025_4 h.f_t) h.f_d016_3)]
  · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_t h.f_d025_4)]
theorem R1_s0 {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) :
    ∀ i : ZMod 4, 0 < omega (s0e1 a4 b4 c4 a5 b5 c5 s t) (Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 i))
      (Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 (i + 2)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR1 i)) := by
  intro i
  rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d012_3]
  · have hfR1s01_0 : 0 < -b4*c5*t + b5*c4*t + c4*s - c4 + c5*t := by linarith [d.c34, (mul_pos h.f_t h.f_d0345_1)]
    simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [hfR1s01_0]
  · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_t h.f_d0345_1)]
  · simp [cR1, rhoR1c, dqR1c, sigR1c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_c4]
theorem leaf_R1 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (hinj : Function.Injective x)
    {a4 b4 c4 a5 b5 c5 s t : ℝ} (hY : frameY x 1 0 2 6 = Pc8 a4 b4 c4 a5 b5 c5 s t)
    (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) :
    0 < pairG (frameGram x 1 0 2 6) (pivC (rhoR1c a4 b4 c4 a5 b5 c5 s t) (sigR1c a4 b4 c4 a5 b5 c5 s t)) → IsRupert (univ.image x) :=
  leaf_gen hE hinj (by norm_num) cR1 cR1_inj (Pc8 a4 b4 c4 a5 b5 c5 s t) hY _ _ (dqR1c a4 b4 c4 a5 b5 c5 s t) (s0e1 a4 b4 c4 a5 b5 c5 s t)
    (R1_rho h d) (R1_sig h) (R1_s0 h d)

theorem R2p_rho {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) (hbr : 0 ≤ a4*b5*s + a4*c5*s - a5*b4*s - a5*c4*s + a5 + b4*s - b5*s + b5 + c4*s - c5*s + c5 - 1) :
    ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR2 i → w ≠ cR2 (i + 1) →
      0 ≤ (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 i), rhoR2c a4 b4 c4 a5 b5 c5 s t]).det ∧ (0 < (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 i), rhoR2c a4 b4 c4 a5 b5 c5 s t]).det ∨ 0 < (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 i), dqR2c a4 b4 c4 a5 b5 c5 s t]).det) := by
  intro i w h1 h2
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | skip
  · -- rho edge 0->2 vs 1
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_mA])
  · -- rho edge 0->2 vs 3
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_d236_0)])
  · -- rho edge 0->2 vs 4
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 d.K)])
  · -- rho edge 0->2 vs 5
    have hfR2pr0w5d_0 : 0 < -a4*c5*s + a5*c4*s - b4*c5*s + b5*c4*s - c4*s + c5*s - c5 := by linarith [h.f_w5, h.f_G5]
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_nonneg h.f_d025_4.le hbr)]
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [hfR2pr0w5d_0]
  · -- rho edge 0->2 vs 6
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos d.nyz h.f_d236_0)])
  · -- rho edge 2->3 vs 0
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_d236_0)])
  · -- rho edge 2->3 vs 1
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_d126_3)])
  · -- rho edge 2->3 vs 4
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_d236_4)])
  · -- rho edge 2->3 vs 5
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_d235_6)])
  · -- rho edge 2->3 vs 6
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d126_3]
  · -- rho edge 3->5 vs 0
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_s h.f_d0345_1)]
  · -- rho edge 3->5 vs 1
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d0345_1 h.f_d235_6)])
  · -- rho edge 3->5 vs 2
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_d235_6)])
  · -- rho edge 3->5 vs 4
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d0345_1 d.st1)]
  · -- rho edge 3->5 vs 6
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d046_5 h.f_d235_6)])
  · -- rho edge 5->0 vs 1
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_nonneg h.f_d0345_1.le hbr)]
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_s h.f_d0345_1)]
  · -- rho edge 5->0 vs 2
    have hfR2pr3w2d_0 : 0 < -a4*c5*s + a5*c4*s - b4*c5*s + b5*c4*s - c4*s + c5*s - c5 := by linarith [h.f_w5, h.f_G5]
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_nonneg h.f_d025_4.le hbr)]
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [hfR2pr3w2d_0]
  · -- rho edge 5->0 vs 3
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_s h.f_d0345_1)]
  · -- rho edge 5->0 vs 4
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d0345_1]
  · -- rho edge 5->0 vs 6
    have hfR2pr3w6d_0 : 0 < a4*b5*s - a5*b4*s - b4*c5*s + b4*s + b5*c4*s - b5*s + b5 := by linarith [h.f_b5, (mul_pos h.f_s h.f_d046_5)]
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_nonneg h.f_d046_5.le hbr)]
    · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [hfR2pr3w6d_0]
theorem R2p_sig {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) :
    ∀ i : ZMod 4, 0 ≤ omega (sigR2c a4 b4 c4 a5 b5 c5 s t) (Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 i))
      (Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 (i + 2)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 i)) := by
  intro i
  rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
  · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos (mul_pos h.f_d025_4 h.f_s) h.f_B3)]
  · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos (mul_pos h.f_d025_4 h.f_s) h.f_d016_3)]
  · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_s h.f_d025_4)]
theorem R2p_s0 {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) :
    ∀ i : ZMod 4, 0 < omega (s0e2 a4 b4 c4 a5 b5 c5 s t) (Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 i))
      (Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 (i + 2)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2 i)) := by
  intro i
  rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d012_3]
  · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d235_1]
  · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_s d.ny)]
  · simp [cR2, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_c5]
theorem leaf_R2p {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (hinj : Function.Injective x)
    {a4 b4 c4 a5 b5 c5 s t : ℝ} (hY : frameY x 1 0 2 6 = Pc8 a4 b4 c4 a5 b5 c5 s t)
    (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) (hbr : 0 ≤ a4*b5*s + a4*c5*s - a5*b4*s - a5*c4*s + a5 + b4*s - b5*s + b5 + c4*s - c5*s + c5 - 1) :
    0 < pairG (frameGram x 1 0 2 6) (pivC (rhoR2c a4 b4 c4 a5 b5 c5 s t) (sigR2c a4 b4 c4 a5 b5 c5 s t)) → IsRupert (univ.image x) :=
  leaf_gen hE hinj (by norm_num) cR2 cR2_inj (Pc8 a4 b4 c4 a5 b5 c5 s t) hY _ _ (dqR2c a4 b4 c4 a5 b5 c5 s t) (s0e2 a4 b4 c4 a5 b5 c5 s t)
    (R2p_rho h d hbr) (R2p_sig h) (R2p_s0 h d)

theorem R2s_rho {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) (hbr : 0 < -a4*b5*s - a4*c5*s + a5*b4*s + a5*c4*s - a5 - b4*s + b5*s - b5 - c4*s + c5*s - c5 + 1) :
    ∀ i : ZMod 3, ∀ w : Fin 7, w ≠ cR2s i → w ≠ cR2s (i + 1) →
      0 ≤ (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s i), rhoR2c a4 b4 c4 a5 b5 c5 s t]).det ∧ (0 < (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s i), rhoR2c a4 b4 c4 a5 b5 c5 s t]).det ∨ 0 < (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s i), dqR2c a4 b4 c4 a5 b5 c5 s t]).det) := by
  intro i w h1 h2
  rcases z3_cases i with rfl | rfl | rfl <;> fin_cases w <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | skip
  · -- rho edge 2->3 vs 0
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_d236_0)])
  · -- rho edge 2->3 vs 1
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_d126_3)])
  · -- rho edge 2->3 vs 4
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_d236_4)])
  · -- rho edge 2->3 vs 5
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_d235_6)])
  · -- rho edge 2->3 vs 6
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d126_3]
  · -- rho edge 3->5 vs 0
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_s h.f_d0345_1)]
  · -- rho edge 3->5 vs 1
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d0345_1 h.f_d235_6)])
  · -- rho edge 3->5 vs 2
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_d235_6)])
  · -- rho edge 3->5 vs 4
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d0345_1 d.st1)]
  · -- rho edge 3->5 vs 6
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d046_5 h.f_d235_6)])
  · -- rho edge 5->2 vs 0
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 hbr)])
  · -- rho edge 5->2 vs 1
    have hfR2sr2w1_0 : 0 < a4^2*b5*c5*s + a4^2*c5^2*s - a4*a5*b4*c5*s - a4*a5*b5*c4*s - 2*a4*a5*c4*c5*s + a4*a5*c5 + a4*b4*c5*s - 2*a4*b5*c5*s - a4*b5*c5*t + a4*b5*c5 + a4*c4*c5*s - 2*a4*c5^2*s - a4*c5^2*t + a4*c5^2 + a5^2*b4*c4*s + a5^2*c4^2*s - a5^2*c4 - a5*b4*c4*s + a5*b4*c5*s + a5*b4*c5*t + a5*b5*c4*s - a5*b5*c4 - a5*c4^2*s + 2*a5*c4*c5*s + a5*c4*c5*t - a5*c4*c5 + a5*c4 - a5*c5 - b4*c5*s - b4*c5*t + b4*c5 + b5*c5*s + b5*c5*t - b5*c5 - c4*c5*s - c4*c5*t + c4*c5 + c5^2*s + c5^2*t - c5^2 := by linarith [h.f_mA, (mul_pos d.ny hbr)]
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [hfR2sr2w1_0])
  · -- rho edge 5->2 vs 3
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_d235_6)])
  · -- rho edge 5->2 vs 4
    have hfR2sr2w4_0 : 0 < -a4*b5*s - a4*b5*t - a4*c5*s - a4*c5*t + a4 + a5*b4*s + a5*b4*t + a5*c4*s + a5*c4*t - a5 - b4*s - b4*t + b4 + b5*s + b5*t - b5 - c4*s - c4*t + c4 + c5*s + c5*t - c5 := by linarith [d.K, hbr]
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 hfR2sr2w4_0)])
  · -- rho edge 5->2 vs 6
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos d.nyz h.f_d235_6)])
theorem R2s_sig {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) :
    ∀ i : ZMod 3, 0 ≤ omega (sigR2c a4 b4 c4 a5 b5 c5 s t) (Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s i))
      (Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s (i + 2)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s i)) := by
  intro i
  rcases z3_cases i with rfl | rfl | rfl
  · simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos (mul_pos h.f_d025_4 h.f_s) h.f_B3)]
  · simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos (mul_pos h.f_d025_4 h.f_s) h.f_B3)]
  · simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos (mul_pos h.f_d025_4 h.f_s) h.f_B3)]
theorem R2s_s0 {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) :
    ∀ i : ZMod 3, 0 < omega (s0e2 a4 b4 c4 a5 b5 c5 s t) (Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s i))
      (Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s (i + 2)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR2s i)) := by
  intro i
  rcases z3_cases i with rfl | rfl | rfl
  · simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d235_1]
  · simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d235_1]
  · simp [cR2s, rhoR2c, dqR2c, sigR2c, s0e2, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d235_1]
theorem leaf_R2s {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (hinj : Function.Injective x)
    {a4 b4 c4 a5 b5 c5 s t : ℝ} (hY : frameY x 1 0 2 6 = Pc8 a4 b4 c4 a5 b5 c5 s t)
    (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) (hbr : 0 < -a4*b5*s - a4*c5*s + a5*b4*s + a5*c4*s - a5 - b4*s + b5*s - b5 - c4*s + c5*s - c5 + 1) :
    0 < pairG (frameGram x 1 0 2 6) (pivC (rhoR2c a4 b4 c4 a5 b5 c5 s t) (sigR2c a4 b4 c4 a5 b5 c5 s t)) → IsRupert (univ.image x) :=
  leaf_gen hE hinj (by norm_num) cR2s cR2s_inj (Pc8 a4 b4 c4 a5 b5 c5 s t) hY _ _ (dqR2c a4 b4 c4 a5 b5 c5 s t) (s0e2 a4 b4 c4 a5 b5 c5 s t)
    (R2s_rho h d hbr) (R2s_sig h) (R2s_s0 h)

theorem R3_rho {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) (hbr : 0 ≤ 1 - b5) :
    ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR3 i → w ≠ cR3 (i + 1) →
      0 ≤ (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i), rhoR3c a4 b4 c4 a5 b5 c5 s t]).det ∧ (0 < (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i), rhoR3c a4 b4 c4 a5 b5 c5 s t]).det ∨ 0 < (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i), dqR3c a4 b4 c4 a5 b5 c5 s t]).det) := by
  intro i w h1 h2
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | skip
  · -- rho edge 0->5 vs 1
    have hfR3r0w1_0 : 0 < b4*c5*s - b5*c4*s + c4*s + c5*t - c5 := by linarith [(mul_pos h.f_c5 h.f_B3), (mul_nonneg h.f_d012_3.le hbr)]
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_b5 hfR3r0w1_0)])
  · -- rho edge 0->5 vs 2
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_nonneg (mul_nonneg hbr h.f_s.le) h.f_d025_4.le)]
    · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d025_4]
  · -- rho edge 0->5 vs 3
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos (mul_pos h.f_d025_4 h.f_s) d.b35)])
  · -- rho edge 0->5 vs 4
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 d.b35)])
  · -- rho edge 0->5 vs 6
    have hfR3r0w6_0 : 0 < -a4*b5*s + a4*s + a5*b4*s + a5*t - a5 + b4*c5*s - b5*c4*s + b5*s + b5*t - b5 + c4*s + c5*t - c5 - s - t + 1 := by linarith [(mul_pos h.f_d025_6 h.f_B3), (mul_nonneg h.f_d236_0.le hbr)]
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_b5 hfR3r0w6_0)])
  · -- rho edge 5->3 vs 0
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos (mul_pos h.f_d025_4 h.f_s) d.b35)])
  · -- rho edge 5->3 vs 1
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos d.b35 h.f_d235_1)])
  · -- rho edge 5->3 vs 2
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_T1)]
  · -- rho edge 5->3 vs 4
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos (mul_pos h.f_d025_4 d.st1) d.b35)])
  · -- rho edge 5->3 vs 6
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos d.b35 h.f_d235_6)])
  · -- rho edge 3->6 vs 0
    have hfR3r2w0_0 : 0 < -a4*b5*s + a4*s + a5*b4*s + a5*t - a5 + b4*c5*s - b5*c4*s + b5*s + b5*t - b5 + c4*s + c5*t - c5 - s - t + 1 := by linarith [(mul_pos h.f_d025_6 h.f_B3), (mul_nonneg h.f_d236_0.le hbr)]
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d016_3 hfR3r2w0_0)])
  · -- rho edge 3->6 vs 1
    have hfR3r2w1_0 : 0 < -a4*b5*s + a4*s + a5*b4*s + a5*t - a5 + b5*s + b5*t - b5 - s - t + 1 := by linarith [(mul_pos h.f_a5 h.f_B3), (mul_nonneg h.f_d126_3.le hbr)]
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d016_3 hfR3r2w1_0)])
  · -- rho edge 3->6 vs 2
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_B3 h.f_d235_6)])
  · -- rho edge 3->6 vs 4
    have hfR3r2w4w_0 : 0 ≤ -a4*b4*b5*s^2 + a4*b4*b5*s + a4*b4*c5*s*t + a4*b4*s^2 - a4*b4*s - a4*b5^2*s*t + a4*b5*c5*t^2 - a4*b5*c5*t + a4*b5*s*t + a5*b4^2*s^2 - a5*b4^2*s + a5*b4*b5*s*t - a5*b4*c4*s*t + a5*b4*s*t - a5*b4*s - a5*b4*t + a5*b4 - a5*b5*c4*t^2 + a5*b5*c4*t + a5*b5*t^2 - a5*b5*t + b4^2*c5*s^2 + b4^2*c5*s*t - b4^2*c5*s - b4*b5*c4*s^2 - b4*b5*c4*s*t + b4*b5*c4*s + b4*b5*c5*s*t + b4*b5*c5*t^2 - b4*b5*c5*t + b4*b5*s^2 + b4*b5*s*t - 2*b4*b5*s - b4*b5*t + b4*b5 + b4*c4*s^2 + b4*c4*s*t - b4*c4*s - b4*c5*s - b4*c5*t + b4*c5 - b4*s^2 - b4*s*t + 2*b4*s + b4*t - b4 - b5^2*c4*s*t - b5^2*c4*t^2 + b5^2*c4*t + b5^2*s*t + b5^2*t^2 - b5^2*t + b5*c4*s*t + b5*c4*t^2 - b5*c4*t - b5*s*t - b5*t^2 + b5*t := by linarith [(mul_nonneg h.f_d236_4.le hbr), (mul_nonneg h.f_B3.le h.f_G6)]
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [hfR3r2w4w_0]
    · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_t h.f_d046_5)]
  · -- rho edge 3->6 vs 5
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos d.b35 h.f_d235_6)])
  · -- rho edge 6->0 vs 1
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_b4]
  · -- rho edge 6->0 vs 2
    have hfR3r3w2_0 : 0 < -a4*b5*s + a4*s + a5*b4*s + a5*t - a5 + b4*c5*s - b5*c4*s + b5*s + b5*t - b5 + c4*s + c5*t - c5 - s - t + 1 := by linarith [(mul_pos h.f_d025_6 h.f_B3), (mul_nonneg h.f_d236_0.le hbr)]
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [hfR3r3w2_0])
  · -- rho edge 6->0 vs 3
    have hfR3r3w3_0 : 0 < -a4*b5*s + a4*s + a5*b4*s + a5*t - a5 + b4*c5*s - b5*c4*s + b5*s + b5*t - b5 + c4*s + c5*t - c5 - s - t + 1 := by linarith [(mul_pos h.f_d025_6 h.f_B3), (mul_nonneg h.f_d236_0.le hbr)]
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d016_3 hfR3r3w3_0)])
  · -- rho edge 6->0 vs 4
    have hfR3r3w4_0 : 0 < -a4*b5*s + a4*s + a5*b4*s + a5*t - a5 + b4*c5*s - b5*c4*s + b5*s + b5*t - b5 + c4*s + c5*t - c5 - s - t + 1 := by linarith [(mul_pos h.f_d025_6 h.f_B3), (mul_nonneg h.f_d236_0.le hbr)]
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_b4 hfR3r3w4_0)])
  · -- rho edge 6->0 vs 5
    have hfR3r3w5_0 : 0 < -a4*b5*s + a4*s + a5*b4*s + a5*t - a5 + b4*c5*s - b5*c4*s + b5*s + b5*t - b5 + c4*s + c5*t - c5 - s - t + 1 := by linarith [(mul_pos h.f_d025_6 h.f_B3), (mul_nonneg h.f_d236_0.le hbr)]
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_b5 hfR3r3w5_0)])
theorem R3_sig {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) :
    ∀ i : ZMod 4, 0 ≤ omega (sigR3c a4 b4 c4 a5 b5 c5 s t) (Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i))
      (Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 (i + 2)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i)) := by
  intro i
  rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
  · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d046_5 d.b35)]
  · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d046_5 h.f_d016_3)]
  · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_b5 h.f_d046_5)]
theorem R3_s0 {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) :
    ∀ i : ZMod 4, 0 < omega (s0e1 a4 b4 c4 a5 b5 c5 s t) (Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i))
      (Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 (i + 2)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i)) := by
  intro i
  rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_s h.f_d0345_1)]
  · have hfR3s01_0 : 0 < -b4*c5*s + b4*s + b5*c4*s + b5*t - b5 := by linarith [d.b35, (mul_pos h.f_s h.f_d0345_1)]
    simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [hfR3s01_0]
  · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d016_3]
  · simp [cR3, rhoR3c, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_b5]
theorem leaf_R3 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (hinj : Function.Injective x)
    {a4 b4 c4 a5 b5 c5 s t : ℝ} (hY : frameY x 1 0 2 6 = Pc8 a4 b4 c4 a5 b5 c5 s t)
    (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) (hbr : 0 ≤ 1 - b5) :
    0 < pairG (frameGram x 1 0 2 6) (pivC (rhoR3c a4 b4 c4 a5 b5 c5 s t) (sigR3c a4 b4 c4 a5 b5 c5 s t)) → IsRupert (univ.image x) :=
  leaf_gen hE hinj (by norm_num) cR3 cR3_inj (Pc8 a4 b4 c4 a5 b5 c5 s t) hY _ _ (dqR3c a4 b4 c4 a5 b5 c5 s t) (s0e1 a4 b4 c4 a5 b5 c5 s t)
    (R3_rho h d hbr) (R3_sig h d) (R3_s0 h d)

theorem R3p_rho {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) (hbr : 0 ≤ b5 - 1) :
    ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cR3 i → w ≠ cR3 (i + 1) →
      0 ≤ (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i), rhoR3pc a4 b4 c4 a5 b5 c5 s t]).det ∧ (0 < (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i), rhoR3pc a4 b4 c4 a5 b5 c5 s t]).det ∨ 0 < (Matrix.of ![Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i), Pc8 a4 b4 c4 a5 b5 c5 s t w - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i), dqR3c a4 b4 c4 a5 b5 c5 s t]).det) := by
  intro i w h1 h2
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | skip
  · -- rho edge 0->5 vs 1
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_b5 h.f_c5)])
  · -- rho edge 0->5 vs 2
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d025_4]
  · -- rho edge 0->5 vs 3
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos (mul_pos h.f_b5 h.f_s) h.f_d025_4)])
  · -- rho edge 0->5 vs 4
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_b5 h.f_d025_4)])
  · -- rho edge 0->5 vs 6
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_b5 h.f_d025_6)])
  · -- rho edge 5->3 vs 0
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos (mul_pos h.f_b5 h.f_s) h.f_d025_4)])
  · -- rho edge 5->3 vs 1
    have hfR3pr1w1_0 : 0 < -a4*b5*c5*s + a5*b5*c4*s - b4*b5*c5*s + b4*c5*s + b5^2*c4*s - b5*c4*s + b5*c5*s + b5*c5*t - b5*c5 := by linarith [(mul_pos h.f_b5 h.f_d025_3), (mul_pos h.f_c5 d.b35)]
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [hfR3pr1w1_0])
  · -- rho edge 5->3 vs 2
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_nonneg (mul_nonneg hbr h.f_s.le) h.f_d025_4.le)]
    · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_4 h.f_T1)]
  · -- rho edge 5->3 vs 4
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos (mul_pos h.f_d025_4 h.f_b5) d.st1)])
  · -- rho edge 5->3 vs 6
    have hfR3pr1w6_0 : 0 < -a4*b5*c5*s + a5*b4*s + a5*b5*c4*s + a5*b5*t - a5*b5 - b4*b5*c5*s + b4*b5*s + b4*c5*s - b4*s + b5^2*c4*s + b5^2*t - b5^2 - b5*c4*s + b5*c5*s + b5*c5*t - b5*c5 - b5*t + b5 := by linarith [(mul_nonneg h.f_b5.le h.f_G5), (mul_pos h.f_d016_3 h.f_d025_6)]
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [hfR3pr1w6_0])
  · -- rho edge 3->6 vs 0
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_6 h.f_d016_3)])
  · -- rho edge 3->6 vs 1
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_w5 h.f_d016_3)])
  · -- rho edge 3->6 vs 2
    have hfR3pr2w2_0 : 0 < -a4*c5*s + a5*b4*s + a5*b5*t + a5*c4*s - a5 + b4*b5*s - b4*s + b5^2*t + b5*c4*s + b5*c5*t - b5*t - b5 - c4*s + c5*s - c5 + 1 := by linarith [h.f_d235_6, (mul_nonneg h.f_d236_0.le hbr)]
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [hfR3pr2w2_0])
  · -- rho edge 3->6 vs 4
    have hfR3pr2w4w_0 : 0 ≤ a4*b5*c5*t + a5*b4*s - a5*b4 - a5*b5*c4*t + a5*b5*t + b4*b5*c5*t + b4*b5*s - b4*b5 + b4*c5*s - b4*c5 - b4*s + b4 - b5^2*c4*t + b5^2*t + b5*c4*t - b5*t := by linarith [(mul_nonneg h.f_b5.le h.f_G6), (mul_nonneg (mul_pos h.f_S1 h.f_d046_5).le hbr)]
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [hfR3pr2w4w_0]
    · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_t h.f_d046_5)]
  · -- rho edge 3->6 vs 5
    have hfR3pr2w5_0 : 0 < -a4*b5*c5*s + a5*b4*s + a5*b5*c4*s + a5*b5*t - a5*b5 - b4*b5*c5*s + b4*b5*s + b4*c5*s - b4*s + b5^2*c4*s + b5^2*t - b5^2 - b5*c4*s + b5*c5*s + b5*c5*t - b5*c5 - b5*t + b5 := by linarith [(mul_nonneg h.f_b5.le h.f_G5), (mul_pos h.f_d016_3 h.f_d025_6)]
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [hfR3pr2w5_0])
  · -- rho edge 6->0 vs 1
    refine ⟨?_, Or.inr ?_⟩
    · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
    · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_b4]
  · -- rho edge 6->0 vs 2
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d025_6])
  · -- rho edge 6->0 vs 3
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d025_6 h.f_d016_3)])
  · -- rho edge 6->0 vs 4
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_b4 h.f_d025_6)])
  · -- rho edge 6->0 vs 5
    refine ⟨?_, Or.inl ?_⟩ <;> (simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_b5 h.f_d025_6)])
theorem R3p_sig {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) :
    ∀ i : ZMod 4, 0 ≤ omega (sigR3c a4 b4 c4 a5 b5 c5 s t) (Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i))
      (Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 (i + 2)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i)) := by
  intro i
  rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith
  · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d046_5 d.b35)]
  · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_d046_5 h.f_d016_3)]
  · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_b5 h.f_d046_5)]
theorem R3p_s0 {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) :
    ∀ i : ZMod 4, 0 < omega (s0e1 a4 b4 c4 a5 b5 c5 s t) (Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 (i + 1)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i))
      (Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 (i + 2)) - Pc8 a4 b4 c4 a5 b5 c5 s t (cR3 i)) := by
  intro i
  rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [(mul_pos h.f_s h.f_d0345_1)]
  · have hfR3ps01_0 : 0 < -b4*c5*s + b4*s + b5*c4*s + b5*t - b5 := by linarith [d.b35, (mul_pos h.f_s h.f_d0345_1)]
    simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [hfR3ps01_0]
  · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_d016_3]
  · simp [cR3, rhoR3pc, dqR3c, sigR3c, s0e1, Dl8, ny8, nz8, mA8, PhiB8, Pc8, Pc, omega, Matrix.det_fin_three] <;> linarith [h.f_b5]
theorem leaf_R3p {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (hinj : Function.Injective x)
    {a4 b4 c4 a5 b5 c5 s t : ℝ} (hY : frameY x 1 0 2 6 = Pc8 a4 b4 c4 a5 b5 c5 s t)
    (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t) (hbr : 0 ≤ b5 - 1) :
    0 < pairG (frameGram x 1 0 2 6) (pivC (rhoR3pc a4 b4 c4 a5 b5 c5 s t) (sigR3c a4 b4 c4 a5 b5 c5 s t)) → IsRupert (univ.image x) :=
  leaf_gen hE hinj (by norm_num) cR3 cR3_inj (Pc8 a4 b4 c4 a5 b5 c5 s t) hY _ _ (dqR3c a4 b4 c4 a5 b5 c5 s t) (s0e1 a4 b4 c4 a5 b5 c5 s t)
    (R3p_rho h d hbr) (R3p_sig h d) (R3p_s0 h d)



theorem g3_det_nonpos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4)) :
    let Y := frameY x 1 0 2 6
    (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 4]).det ≤ 0 := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 6 2 3 5 1 6 4
    (by decide) (by decide) (by decide)
  have hd1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * (-1) :=
    d235_pos_of_r418 F 1 (by decide)
  have hf1 : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have h64 : ⟪F.N 6, x 6 - x 4⟫ ≤ 0 := by rw [F.inner_sub]; linarith
  nlinarith

theorem g6_det_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5)) :
    let Y := frameY x 1 0 2 6
    0 ≤ (Matrix.of ![Y 6 - Y 4, Y 2 - Y 5, Y 6 - Y 3]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 8 4 6 3 0 2 5
    (by decide) (by decide) (by decide)
  have hn : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det < 0 := d046_neg F 3 (by decide)
  have e0 : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 0 - Y 4]).det =
      -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have e2 : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 5, Y 6 - Y 3]).det =
      (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 2 - Y 5]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have hf0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have h25 : ⟪F.N 8, x 2 - x 5⟫ ≤ 0 := by rw [F.inner_sub]; linarith
  rw [e0] at hcr
  rw [e2]
  nlinarith

theorem fin7_cases' : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
theorem fin3_cases' : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem frameY_eq_Pc8 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    frameY x 1 0 2 6 = Pc8 (frameY x 1 0 2 6 4 0) (frameY x 1 0 2 6 4 1) (frameY x 1 0 2 6 4 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t := by
  have Y0 := frameY_0 hE
  have Y1 : frameY x 1 0 2 6 1 = ![0, 0, 0] := frameY_1
  have Y2 := frameY_2 hE
  have Y6 := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h30 : frameY x 1 0 2 6 3 0 = 1 + s * (frameY x 1 0 2 6 4 0 - 1) + t * (frameY x 1 0 2 6 5 0 - 1) := by
    have h := congrFun hy3 0; rw [Y0] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero] at h
    linarith
  have h31 : frameY x 1 0 2 6 3 1 = s * frameY x 1 0 2 6 4 1 + t * frameY x 1 0 2 6 5 1 := by
    have h := congrFun hy3 1; rw [Y0] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  have h32 : frameY x 1 0 2 6 3 2 = s * frameY x 1 0 2 6 4 2 + t * frameY x 1 0 2 6 5 2 := by
    have h := congrFun hy3 2; rw [Y0] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  funext i k
  rcases fin7_cases' i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin3_cases' k with rfl | rfl | rfl <;>
    first
    | (simp [Pc8, Pc, Y0, Y1, Y2, Y6]; done)
    | (simp [Pc8, Pc]; done)
    | (simp [Pc8, Pc]; linarith [h30, h31, h32])

theorem sq_id_R3 (a4 b4 c4 a5 b5 c5 s t : ℝ) : ∀ a b : Fin 3,
    (PhiB8 a4 b4 c4 a5 b5 c5 s t)*(((s*b4 + t*b5)) - b5) * pivC (rhoR1c a4 b4 c4 a5 b5 c5 s t) (sigR1c a4 b4 c4 a5 b5 c5 s t) a b + (Dl8 a4 b4 c4 a5 b5 c5 s t)*(((s*b4 + t*b5)) - b5) * pivC (rhoR2c a4 b4 c4 a5 b5 c5 s t) (sigR2c a4 b4 c4 a5 b5 c5 s t) a b +
      (mA8 a4 b4 c4 a5 b5 c5 s t)*((s*b4 + t*b5)) * pivC (rhoR3c a4 b4 c4 a5 b5 c5 s t) (sigR3c a4 b4 c4 a5 b5 c5 s t) a b = s*(((s*b4 + t*b5))-1)*(mA8 a4 b4 c4 a5 b5 c5 s t) * ((q016c a4 b4 c4 a5 b5 c5 s t) a * (q016c a4 b4 c4 a5 b5 c5 s t) b) := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [pivC, rhoR1c, sigR1c, rhoR2c, sigR2c, rhoR3c, sigR3c, q016c, Dl8, ny8, nz8, mA8, PhiB8] <;> ring

theorem sqcert_R3 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t)
    (h1 : 0 < pairG (frameGram x 1 0 2 6) (pivC (rhoR1c a4 b4 c4 a5 b5 c5 s t) (sigR1c a4 b4 c4 a5 b5 c5 s t)) → IsRupert (univ.image x))
    (h2 : 0 < pairG (frameGram x 1 0 2 6) (pivC (rhoR2c a4 b4 c4 a5 b5 c5 s t) (sigR2c a4 b4 c4 a5 b5 c5 s t)) → IsRupert (univ.image x))
    (h3 : 0 < pairG (frameGram x 1 0 2 6) (pivC (rhoR3c a4 b4 c4 a5 b5 c5 s t) (sigR3c a4 b4 c4 a5 b5 c5 s t)) → IsRupert (univ.image x)) :
    IsRupert (univ.image x) := by
  have hPhiB : 0 < PhiB8 a4 b4 c4 a5 b5 c5 s t := by simp only [PhiB8, Dl8, ny8, nz8]; linarith [d.PhiB]
  have hDl : 0 < Dl8 a4 b4 c4 a5 b5 c5 s t := by simp only [Dl8]; linarith [h.f_d0345_1]
  have hmA : 0 < mA8 a4 b4 c4 a5 b5 c5 s t := by simp only [mA8, Dl8, ny8]; linarith [h.f_mA]
  have hb3 : 0 < (s*b4 + t*b5) := by linarith [d.b3]
  have hb35 : 0 < (s*b4 + t*b5) - b5 := by linarith [d.b35]
  have hB3 : 0 < (s*b4 + t*b5) - 1 := by linarith [h.f_B3]
  have hs : 0 < s := h.f_s
  have hb5 : 0 < b5 := h.f_b5
  refine tmhSq_cover hE hGo _ _ _ (q016c a4 b4 c4 a5 b5 c5 s t) ?_ (s*(((s*b4 + t*b5))-1)*(mA8 a4 b4 c4 a5 b5 c5 s t)) ?_ ((PhiB8 a4 b4 c4 a5 b5 c5 s t)*(((s*b4 + t*b5)) - b5)) ((Dl8 a4 b4 c4 a5 b5 c5 s t)*(((s*b4 + t*b5)) - b5)) ((mA8 a4 b4 c4 a5 b5 c5 s t)*((s*b4 + t*b5))) ?_ ?_ ?_
    (sq_id_R3 a4 b4 c4 a5 b5 c5 s t) h1 h2 h3
  · simp only [q016c]; exact (by simpa [Dl8] using hDl.ne')
  · positivity
  · positivity
  · positivity
  · positivity

theorem sq_id_R3p (a4 b4 c4 a5 b5 c5 s t : ℝ) : ∀ a b : Fin 3,
    (PhiB8 a4 b4 c4 a5 b5 c5 s t)*b5 * pivC (rhoR1c a4 b4 c4 a5 b5 c5 s t) (sigR1c a4 b4 c4 a5 b5 c5 s t) a b + (Dl8 a4 b4 c4 a5 b5 c5 s t)*b5 * pivC (rhoR2c a4 b4 c4 a5 b5 c5 s t) (sigR2c a4 b4 c4 a5 b5 c5 s t) a b +
      (mA8 a4 b4 c4 a5 b5 c5 s t)*((s*b4 + t*b5)) * pivC (rhoR3pc a4 b4 c4 a5 b5 c5 s t) (sigR3c a4 b4 c4 a5 b5 c5 s t) a b = s*(mA8 a4 b4 c4 a5 b5 c5 s t) * ((q016c a4 b4 c4 a5 b5 c5 s t) a * (q016c a4 b4 c4 a5 b5 c5 s t) b) := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [pivC, rhoR1c, sigR1c, rhoR2c, sigR2c, rhoR3pc, sigR3c, q016c, Dl8, ny8, nz8, mA8, PhiB8] <;> ring

theorem sqcert_R3p {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    {a4 b4 c4 a5 b5 c5 s t : ℝ} (h : SqPrim a4 b4 c4 a5 b5 c5 s t) (d : SqDer a4 b4 c4 a5 b5 c5 s t)
    (h1 : 0 < pairG (frameGram x 1 0 2 6) (pivC (rhoR1c a4 b4 c4 a5 b5 c5 s t) (sigR1c a4 b4 c4 a5 b5 c5 s t)) → IsRupert (univ.image x))
    (h2 : 0 < pairG (frameGram x 1 0 2 6) (pivC (rhoR2c a4 b4 c4 a5 b5 c5 s t) (sigR2c a4 b4 c4 a5 b5 c5 s t)) → IsRupert (univ.image x))
    (h3 : 0 < pairG (frameGram x 1 0 2 6) (pivC (rhoR3pc a4 b4 c4 a5 b5 c5 s t) (sigR3c a4 b4 c4 a5 b5 c5 s t)) → IsRupert (univ.image x)) :
    IsRupert (univ.image x) := by
  have hPhiB : 0 < PhiB8 a4 b4 c4 a5 b5 c5 s t := by simp only [PhiB8, Dl8, ny8, nz8]; linarith [d.PhiB]
  have hDl : 0 < Dl8 a4 b4 c4 a5 b5 c5 s t := by simp only [Dl8]; linarith [h.f_d0345_1]
  have hmA : 0 < mA8 a4 b4 c4 a5 b5 c5 s t := by simp only [mA8, Dl8, ny8]; linarith [h.f_mA]
  have hb3 : 0 < (s*b4 + t*b5) := by linarith [d.b3]
  have hb35 : 0 < (s*b4 + t*b5) - b5 := by linarith [d.b35]
  have hB3 : 0 < (s*b4 + t*b5) - 1 := by linarith [h.f_B3]
  have hs : 0 < s := h.f_s
  have hb5 : 0 < b5 := h.f_b5
  refine tmhSq_cover hE hGo _ _ _ (q016c a4 b4 c4 a5 b5 c5 s t) ?_ (s*(mA8 a4 b4 c4 a5 b5 c5 s t)) ?_ ((PhiB8 a4 b4 c4 a5 b5 c5 s t)*b5) ((Dl8 a4 b4 c4 a5 b5 c5 s t)*b5) ((mA8 a4 b4 c4 a5 b5 c5 s t)*((s*b4 + t*b5))) ?_ ?_ ?_
    (sq_id_R3p a4 b4 c4 a5 b5 c5 s t) h1 h2 h3
  · simp only [q016c]; exact (by simpa [Dl8] using hDl.ne')
  · positivity
  · positivity
  · positivity
  · positivity

/-- **The square family `K_sq` on `T` with `Φ_A < 0`.** -/
theorem tmhSq_isRupert {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hg13 : F.f 4 (x 3) < F.f 4 (x 2) ∨ F.f 6 (x 6) < F.f 6 (x 4))
    (hg56 : F.f 2 (x 3) < F.f 2 (x 6) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hPA : PhiA (frameY x 1 0 2 6) < 0) : IsRupert (univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have hinj := EdgeViewLink.inj_of_fac24 F
  have hs1 : 1 < s := s_gt_one F hC hs ht hx3 hg5 hg6 hg56
  have ht1 : 1 < t := t_gt_one F hC hs ht hx3 hg1 hg3 hg13
  have hb3raw : 1 < frameY x 1 0 2 6 3 1 := by
    have := b3_gt_one F hC hg1
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa using hc.symm ▸ this
  have hc3raw : 1 < frameY x 1 0 2 6 3 2 := by
    have := c3_gt_one F hC hg5
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 2) heq
    simpa using hc.symm ▸ this
  have hw4raw : 0 < frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1 := by
    have h4 := frameY_eq_obl hE 4
    have e0 : frameY x 1 0 2 6 4 0 = oblX0 x 4 := by rw [h4]; simp
    have e1 : frameY x 1 0 2 6 4 1 = oblX2 x 4 := by rw [h4]; simp
    have e2 : frameY x 1 0 2 6 4 2 = oblX6 x 4 := by rw [h4]; simp
    have hb := coord_pos_1 F 4 (by decide)
    rw [e1] at hb
    have := hC.2.1
    unfold Minimality.omega4 at this
    rw [e0, e2]; exact (div_pos_iff_of_pos_right hb).1 this
  have hw5raw : 0 < frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 1 - 1 := by
    have h4 := frameY_eq_obl hE 5
    have e0 : frameY x 1 0 2 6 5 0 = oblX0 x 5 := by rw [h4]; simp
    have e1 : frameY x 1 0 2 6 5 1 = oblX2 x 5 := by rw [h4]; simp
    have e2 : frameY x 1 0 2 6 5 2 = oblX6 x 5 := by rw [h4]; simp
    have hb := coord_pos_0 F 5 (by decide)
    rw [e2] at hb
    have := hC.2.2.1
    unfold Minimality.omega5 at this
    rw [e0, e1]; exact (div_pos_iff_of_pos_right hb).1 this
  have hY0 := frameY_eq_Pc8 hE hx3
  generalize frameY x 1 0 2 6 4 0 = a4 at hY0
  generalize frameY x 1 0 2 6 4 1 = b4 at hY0
  generalize frameY x 1 0 2 6 4 2 = c4 at hY0
  generalize frameY x 1 0 2 6 5 0 = a5 at hY0
  generalize frameY x 1 0 2 6 5 1 = b5 at hY0
  generalize frameY x 1 0 2 6 5 2 = c5 at hY0
  have hprim : SqPrim a4 b4 c4 a5 b5 c5 s t := {
    f_b4 := by
      have h' := coord_pos_1 F 4 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_c4 := by
      have h' := coord_pos_0 F 4 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_a5 := by
      have h' := coord_pos_2 F 5 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_b5 := by
      have h' := coord_pos_1 F 5 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_c5 := by
      have h' := coord_pos_0 F 5 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_S1 := by linarith [hs1]
    f_T1 := by linarith [ht1]
    f_s := hs
    f_t := ht
    f_d012_3 := by
      have h' := coord_pos_0 F 3 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_d016_3 := by
      have h' := coord_pos_1 F 3 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_d025_3 := by
      have h' := d025_neg F 3 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_d025_4 := by
      have h' := d025_neg F 4 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_d025_6 := by
      have h' := d025_neg F 6 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_d046_5 := by
      have h' := d046_neg F 5 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_d126_3 := by
      have h' := coord_pos_2 F 3 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_d235_1 := by
      have h' := d235_pos_of_r418 F 1 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_d235_6 := by
      have h' := d235_pos_of_r418 F 6 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_d236_0 := by
      have h' := d236_pos F 0 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_d236_4 := by
      have h' := d236_pos F 4 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_d0345_1 := by
      have h' := d0345_pos F 1 (by decide)
      try dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_B3 := by have h' := hb3raw; rw [hY0] at h'; simp [Pc8, Pc] at h'; linarith
    f_C3 := by have h' := hc3raw; rw [hY0] at h'; simp [Pc8, Pc] at h'; linarith
    f_w5 := by have h' := hw5raw; rw [hY0] at h'; simp [Pc8, Pc] at h'; linarith
    f_mA := by
      have h' := hPA
      unfold PhiA at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_G5 := by
      have h' := g5_det_nonneg F hg5
      dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
    f_G6 := by
      have h' := g6_det_nonneg F hg6
      dsimp only at h'
      rw [hY0] at h'
      simp [Pc8, Pc, Matrix.det_fin_three] at h'
      linarith
  }
  have hder := sqDer hprim
  rcases le_total b5 1 with hb | hb
  · have hbr3 : 0 ≤ 1 - b5 := by linarith
    rcases le_or_gt 0 (a4*b5*s + a4*c5*s - a5*b4*s - a5*c4*s + a5 + b4*s - b5*s + b5 + c4*s - c5*s + c5 - 1) with hL | hL
    · exact sqcert_R3 hE hGo hprim hder (leaf_R1 hE hinj hY0 hprim hder)
        (leaf_R2p hE hinj hY0 hprim hder hL) (leaf_R3 hE hinj hY0 hprim hder hbr3)
    · exact sqcert_R3 hE hGo hprim hder (leaf_R1 hE hinj hY0 hprim hder)
        (leaf_R2s hE hinj hY0 hprim hder (by linarith)) (leaf_R3 hE hinj hY0 hprim hder hbr3)
  · have hbr3 : 0 ≤ b5 - 1 := by linarith
    rcases le_or_gt 0 (a4*b5*s + a4*c5*s - a5*b4*s - a5*c4*s + a5 + b4*s - b5*s + b5 + c4*s - c5*s + c5 - 1) with hL | hL
    · exact sqcert_R3p hE hGo hprim hder (leaf_R1 hE hinj hY0 hprim hder)
        (leaf_R2p hE hinj hY0 hprim hder hL) (leaf_R3p hE hinj hY0 hprim hder hbr3)
    · exact sqcert_R3p hE hGo hprim hder (leaf_R1 hE hinj hY0 hprim hder)
        (leaf_R2s hE hinj hY0 hprim hder (by linarith)) (leaf_R3p hE hinj hY0 hprim hder hbr3)

/-! ### Satisfiability on two real shapes (`S_I` and `S_b5r06` of Carbon A168 sec. 5) -/

/-- shape `S_I`: `x4 = (5, 1/100, 4)`, `x5 = (4, 1/2, 21/10)`, `s = 2`, `t = 12`; branch `R2'`, `R3`. -/
example : SqPrim 5 (1/100) 4 4 (1/2) (21/10) 2 12 := by constructor <;> norm_num

/-- shape `S_b5r06`: branch `R2**`, `R3'`. -/
example : SqPrim (11/10) (1/20) 1 (5/2) (23/20) (1/20) 2 3 := by constructor <;> norm_num

end Minimality.T24.TMH3
