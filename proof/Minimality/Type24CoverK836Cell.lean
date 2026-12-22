module

public import Minimality.Type24CoverLeaves
public import Minimality.Type24CoverCell
public import Minimality.Type24CoverOB1
public import Minimality.Type24CoverCircuit
public import Minimality.Type24CoverK836

/-!
# Type24CoverK836Cell

First shape-cell theorem (a semialgebraic set of shapes) in circuit form around `k00836`
(`OB1-K836-CELL-SPEC.md`).

Replaces the single-shape hypothesis `frameY x 1 0 2 6 = Yd` of `k836_rupert` by `K836Cell Y`,
a conjunction of:
- pivot-leaf validity literals for the 5 symbolic triples (`436`, `574`, `591`, `741`, `904`),
- instance facet/det sign literals (`IF5`, `IF7`, `IF8`, `IR0`, `IR1`, `IR3`, `IR4`), and
- circuit-minor sign literals (`α_i ≥ 0`, `β_c ≥ 0`, and positive diagonal) for choices `e1`, `e2`, `e3`
  (with `e0` handled directly by `symOuter u u` and `u₀ ≠ 0` from `IF5`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option linter.dupNamespace false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CornerEQ Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.Circuit Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.CoverOB1.K836

namespace Minimality.CoverOB1.K836Cell

/-! ### Generic lemmas L1 (facet sign from frame dets) and L2 (circuit DualOK) -/

section L1

private theorem det_linear_cramer (l0 l1 l2 : ℝ) (v1 v2 vw vab : Fin 3 → ℝ)
    (h1 : l0 * v1 0 + l1 * v1 1 + l2 * v1 2 = 0)
    (h2 : l0 * v2 0 + l1 * v2 1 + l2 * v2 2 = 0) :
    (l0 * vab 0 + l1 * vab 1 + l2 * vab 2) * (Matrix.of ![v1, v2, vw]).det =
      (l0 * vw 0 + l1 * vw 1 + l2 * vw 2) * (Matrix.of ![v1, v2, vab]).det := by
  have hid :
      (l0 * vab 0 + l1 * vab 1 + l2 * vab 2) * (Matrix.of ![v1, v2, vw]).det -
      (l0 * vw 0 + l1 * vw 1 + l2 * vw 2) * (Matrix.of ![v1, v2, vab]).det =
      (l0 * v1 0 + l1 * v1 1 + l2 * v1 2) * (Matrix.of ![v2, vw, vab]).det -
      (l0 * v2 0 + l1 * v2 1 + l2 * v2 2) * (Matrix.of ![v1, vw, vab]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [h1, h2, zero_mul, zero_mul, sub_self] at hid
  linarith

/-- **L1 (facet sign from frame determinants):** for `F : S0xFac 9 s0x_S24 x`, a facet `t`
containing `j1, j2, j3` and missing `w`, and any `a, b`:
`⟪F.N t, x a - x b⟫ * det(Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1) =
  F.f t (x w) * det(Y j2 - Y j1, Y j3 - Y j1, Y a - Y b)`. -/
theorem facet_inner_det_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (Y : Fin 7 → Fin 3 → ℝ)
    (hY : ∀ i, frameY x 1 0 2 6 i = Y i)
    (t : Fin 9) (j1 j2 j3 w a b : Fin 7)
    (hj1 : j1 ∈ s0x_S24 t) (hj2 : j2 ∈ s0x_S24 t) (hj3 : j3 ∈ s0x_S24 t) :
    ⟪F.N t, x a - x b⟫ * (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det =
      F.f t (x w) * (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y a - Y b]).det := by
  let E := frameE x 1 0 2 6
  have hsub : ∀ i j : Fin 7, x i - x j = emb E (Y i - Y j) := fun i j => by
    rw [← hY i, ← hY j, frame_eq x 1 0 2 6 hE i, frame_eq x 1 0 2 6 hE j]
    simp only [emb, Matrix.mulVec_sub, WithLp.toLp_sub]
    abel
  let L : (Fin 3 → ℝ) → ℝ := fun u => ⟪F.N t, emb E u⟫
  let l0 := L (Pi.single 0 1)
  let l1 := L (Pi.single 1 1)
  let l2 := L (Pi.single 2 1)
  have hL : ∀ u : Fin 3 → ℝ, L u = l0 * u 0 + l1 * u 1 + l2 * u 2 := by
    intro u
    have hu : u = u 0 • Pi.single 0 (1 : ℝ) + u 1 • Pi.single 1 (1 : ℝ) +
        u 2 • Pi.single 2 (1 : ℝ) := by
      ext c; fin_cases c <;> simp
    have hemb : ∀ (r : ℝ) (v : Fin 3 → ℝ), emb E (r • v) = r • emb E v := fun r v => by
      simp [emb, Matrix.mulVec_smul]
    have hemb_add : ∀ v1 v2 : Fin 3 → ℝ, emb E (v1 + v2) = emb E v1 + emb E v2 := fun v1 v2 => by
      simp [emb, Matrix.mulVec_add]
    conv_lhs => rw [hu]
    simp only [L, hemb_add, hemb, inner_add_right, inner_smul_right, l0, l1, l2]
    ring
  have hL_diff : ∀ i j : Fin 7, ⟪F.N t, x i - x j⟫ = L (Y i - Y j) := fun i j => by
    simp only [L, ← hsub i j]
  have hf1 : F.f t (x j1) = 0 := F.zero t j1 hj1
  have hf2 : F.f t (x j2) = 0 := F.zero t j2 hj2
  have hf3 : F.f t (x j3) = 0 := F.zero t j3 hj3
  have h1 : l0 * (Y j2 - Y j1) 0 + l1 * (Y j2 - Y j1) 1 + l2 * (Y j2 - Y j1) 2 = 0 := by
    rw [← hL, ← hL_diff, F.inner_sub, hf2, hf1, sub_self]
  have h2 : l0 * (Y j3 - Y j1) 0 + l1 * (Y j3 - Y j1) 1 + l2 * (Y j3 - Y j1) 2 = 0 := by
    rw [← hL, ← hL_diff, F.inner_sub, hf3, hf1, sub_self]
  have hcr := det_linear_cramer l0 l1 l2 (Y j2 - Y j1) (Y j3 - Y j1) (Y w - Y j1) (Y a - Y b) h1 h2
  rw [← hL, ← hL, ← hL_diff, ← hL_diff, F.inner_sub t w j1, hf1, sub_zero] at hcr
  exact hcr

end L1

section L2

/-- Cramer circuit multiplier `α_i = s * (-1)^i * det(symCoords R_j on Pi, j ≠ i)`. -/
def circuitAlpha {m : ℕ} (R : Fin (m + 1) → Fin 3 → Fin 3 → ℝ)
    (Pi : Fin m → Fin 6) (s : ℝ) (i : Fin (m + 1)) : ℝ :=
  s * (-1 : ℝ) ^ (i : ℕ) *
    (Matrix.of fun (j : Fin m) (p : Fin m) => symCoords (R (i.succAbove j)) (Pi p)).det

/-- Circuit coordinate evaluation `β_c = ∑ i, α_i * symCoords (R_i) c`. -/
def circuitBeta {m : ℕ} (R : Fin (m + 1) → Fin 3 → Fin 3 → ℝ)
    (Pi : Fin m → Fin 6) (s : ℝ) (c : Fin 6) : ℝ :=
  ∑ i : Fin (m + 1), circuitAlpha R Pi s i * symCoords (R i) c

private theorem symCoords_linear_comb {m : ℕ} (α : Fin (m + 1) → ℝ)
    (R : Fin (m + 1) → Fin 3 → Fin 3 → ℝ) (c : Fin 6) :
    symCoords (fun a b => ∑ i : Fin (m + 1), α i * R i a b) c =
      ∑ i : Fin (m + 1), α i * symCoords (R i) c := by
  fin_cases c <;> simp [symCoords, Finset.sum_neg_distrib]

end L2

/-! ### Frame helpers for general `Y` -/

section FrameY

theorem sub_emb_of {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    (Y : Fin 7 → Fin 3 → ℝ) (hY : ∀ i, frameY x 1 0 2 6 i = Y i) (i j : Fin 7) :
    x i - x j = emb (frameE x 1 0 2 6) (Y i - Y j) := by
  rw [← hY i, ← hY j, frame_eq x 1 0 2 6 hE i, frame_eq x 1 0 2 6 hE j]
  simp only [emb, Matrix.mulVec_sub, WithLp.toLp_sub]
  abel

theorem det3_of {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0)
    (Y : Fin 7 → Fin 3 → ℝ) (hY : ∀ i, frameY x 1 0 2 6 i = Y i)
    (a b c d e f : Fin 7) :
    Minimality.det3 (x a - x b) (x c - x d) (x e - x f) =
      (frameE x 1 0 2 6).det * (Matrix.of ![Y a - Y b, Y c - Y d, Y e - Y f]).det := by
  rw [sub_emb_of hE Y hY a b, sub_emb_of hE Y hY c d, sub_emb_of hE Y hY e f, det3_emb]

end FrameY

/-! ### Symbolic pivot rows, instance rows, and `K836Cell` -/

def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def n26_3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cross3 (Y 6 - Y 2) (Y 3 - Y 2)
def n02_5 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cross3 (Y 2 - Y 0) (Y 5 - Y 0)
def n60_4 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cross3 (Y 0 - Y 6) (Y 4 - Y 6)

/-- Symbolic `ρ` for the 5 pivot triples `T436, T574, T591, T741, T904`. -/
def rhoT (Y : Fin 7 → Fin 3 → ℝ) : Fin 5 → Fin 3 → ℝ
  | 0 => Y 2 - Y 3
  | 1 => cross3 (n26_3 Y) ![0, 0, 1]
  | 2 => cross3 (n02_5 Y) (n26_3 Y)
  | 3 => cross3 (n26_3 Y) (n60_4 Y)
  | 4 => Y 0 - Y 6

/-- Symbolic `σ` for the 5 pivot triples `T436, T574, T591, T741, T904`. -/
def sigT (Y : Fin 7 → Fin 3 → ℝ) : Fin 5 → Fin 3 → ℝ
  | 0 => Y 5 - Y 0
  | 1 => Y 4 - Y 0
  | 2 => Y 2 - Y 6
  | 3 => Y 6 - Y 0
  | 4 => Y 1 - Y 2

/-- Pivot matrices `C_t = pivC (rhoT Y t) (sigT Y t)` for `t : Fin 5`. -/
noncomputable def C5 (Y : Fin 7 → Fin 3 → ℝ) (t : Fin 5) : Fin 3 → Fin 3 → ℝ :=
  pivC (rhoT Y t) (sigT Y t)

/-- Instance rows `M0..M3` as a function of `Y`. -/
noncomputable def MrowY (Y : Fin 7 → Fin 3 → ℝ) : Fin 4 → Fin 3 → Fin 3 → ℝ :=
  ![symOuter (Y 5 - Y 0) (Y 5 - Y 0),
    symOuter (Y 2 - Y 5) (Y 5 - Y 0),
    symOuter (Y 5 - Y 4) (Y 5 - Y 0),
    symOuter (Y 5 - Y 6) (Y 5 - Y 0)]

/-- Validity literals for `pivLeaf_poly` at shape `Y`. -/
def PivValid (Y : Fin 7 → Fin 3 → ℝ) {k : ℕ} [NeZero k] (cyc : ZMod k → Fin 7)
    (ρ σ q0 s0 : Fin 3 → ℝ) : Prop :=
  (∀ i : ZMod k, ∀ w : Fin 7, w ≠ cyc i → w ≠ cyc (i + 1) →
    0 ≤ (Matrix.of ![Y (cyc (i + 1)) - Y (cyc i), Y w - Y (cyc i), ρ]).det) ∧
  (∀ i : ZMod k, ∀ w : Fin 7, w ≠ cyc i → w ≠ cyc (i + 1) →
    0 < (Matrix.of ![Y (cyc (i + 1)) - Y (cyc i), Y w - Y (cyc i), q0]).det) ∧
  (∀ i : ZMod k, 0 ≤ omega σ (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i))) ∧
  (∀ i : ZMod k, 0 < omega s0 (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)))

/-- Circuit row lists for `e1, e2, e3` (with `e0` handled directly by `M0 = symOuter u u`). -/
noncomputable def rowsE1 (Y : Fin 7 → Fin 3 → ℝ) : Fin 4 → Fin 3 → Fin 3 → ℝ :=
  ![C5 Y 0, C5 Y 3, C5 Y 4, MrowY Y 1]

noncomputable def rowsE2 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![C5 Y 1, C5 Y 2, MrowY Y 2]

noncomputable def rowsE3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![C5 Y 1, C5 Y 2, MrowY Y 3]

def piE1 : Fin 3 → Fin 6 := ![1, 2, 5]
def piE2 : Fin 2 → Fin 6 := ![2, 4]
def piE3 : Fin 2 → Fin 6 := ![3, 4]

/-- **The semialgebraic cell `K836Cell Y`** around `k00836` (`OB1-K836-CELL-SPEC.md`, sec. 5). -/
def K836Cell (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  -- (a) Pivot-leaf validity for T436, T574, T591, T741, T904
  PivValid Y cA (rhoT Y 0) (sigT Y 0) qA qA ∧
  PivValid Y cB (rhoT Y 1) (sigT Y 1) qB qB ∧
  PivValid Y cB (rhoT Y 2) (sigT Y 2) qB qB ∧
  PivValid Y cC (rhoT Y 3) (sigT Y 3) qC qC ∧
  PivValid Y cD (rhoT Y 4) (sigT Y 4) qD qD ∧
  -- (b) Instance 04625/62/5+@05-3-1+ facet and det literals
  0 < (Matrix.of ![Y 2 - Y 1, Y 6 - Y 1, Y 5 - Y 0]).det *
        (Matrix.of ![Y 2 - Y 1, Y 6 - Y 1, Y 0 - Y 1]).det ∧
  (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 0]).det *
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det < 0 ∧
  (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 5 - Y 0]).det *
    (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, Y 0 - Y 3]).det < 0 ∧
  (Matrix.of ![Y 0 - Y 1, Y 2 - Y 1, Y 6 - Y 1]).det *
    (Matrix.of ![Y 4 - Y 0, Y 2 - Y 6, Y 5 - Y 0]).det < 0 ∧
  (Matrix.of ![Y 0 - Y 1, Y 2 - Y 1, Y 6 - Y 1]).det *
    (Matrix.of ![Y 6 - Y 4, Y 2 - Y 6, Y 5 - Y 0]).det < 0 ∧
  0 < (Matrix.of ![Y 0 - Y 1, Y 2 - Y 1, Y 6 - Y 1]).det *
        (Matrix.of ![Y 5 - Y 2, Y 2 - Y 6, Y 5 - Y 0]).det ∧
  (Matrix.of ![Y 0 - Y 1, Y 2 - Y 1, Y 6 - Y 1]).det *
    (Matrix.of ![Y 0 - Y 5, Y 2 - Y 6, Y 3 - Y 0]).det < 0 ∧
  -- (c) Circuit minor sign literals for e1, e2, e3
  (∀ i : Fin 4, 0 ≤ circuitAlpha (rowsE1 Y) piE1 (-1) i) ∧
  0 < circuitBeta (rowsE1 Y) piE1 (-1) 0 ∧
  0 ≤ circuitBeta (rowsE1 Y) piE1 (-1) 3 ∧
  0 ≤ circuitBeta (rowsE1 Y) piE1 (-1) 4 ∧
  (∀ i : Fin 3, 0 ≤ circuitAlpha (rowsE2 Y) piE2 (-1) i) ∧
  0 ≤ circuitBeta (rowsE2 Y) piE2 (-1) 0 ∧
  0 ≤ circuitBeta (rowsE2 Y) piE2 (-1) 1 ∧
  0 ≤ circuitBeta (rowsE2 Y) piE2 (-1) 3 ∧
  0 ≤ circuitBeta (rowsE2 Y) piE2 (-1) 5 ∧
  (0 < circuitBeta (rowsE2 Y) piE2 (-1) 0 ∨ 0 < circuitBeta (rowsE2 Y) piE2 (-1) 1) ∧
  (∀ i : Fin 3, 0 ≤ circuitAlpha (rowsE3 Y) piE3 (-1) i) ∧
  0 ≤ circuitBeta (rowsE3 Y) piE3 (-1) 0 ∧
  0 ≤ circuitBeta (rowsE3 Y) piE3 (-1) 1 ∧
  0 ≤ circuitBeta (rowsE3 Y) piE3 (-1) 2 ∧
  0 ≤ circuitBeta (rowsE3 Y) piE3 (-1) 5 ∧
  (0 < circuitBeta (rowsE3 Y) piE3 (-1) 0 ∨ 0 < circuitBeta (rowsE3 Y) piE3 (-1) 1 ∨
    0 < circuitBeta (rowsE3 Y) piE3 (-1) 2)

/-! ### Symmetry helpers for `pivC` and `symOuter` -/

private theorem pivC_symm (ρ σ : Fin 3 → ℝ) (a b : Fin 3) : pivC ρ σ a b = pivC ρ σ b a := by
  simp only [pivC]; ring

private theorem symOuter_symm (u v : Fin 3 → ℝ) (a b : Fin 3) :
    symOuter u v a b = symOuter u v b a := by
  simp only [symOuter]; ring

/-! ### Main cell theorem -/

/-! ### Satisfiability at the centre `Yd` -/

section Sat

private theorem pivValid_Yd_0 : PivValid Yd cA (rhoT Yd 0) (sigT Yd 0) qA qA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i w h1 h2
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Yd, rhoT, sigT, cA, qA]
  · intro i w h1 h2
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Yd, rhoT, sigT, cA, qA]
  · intro i
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Yd, rhoT, sigT, cA, qA]
  · intro i
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Yd, rhoT, sigT, cA, qA]

private theorem pivValid_Yd_1 : PivValid Yd cB (rhoT Yd 1) (sigT Yd 1) qB qB := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i w h1 h2
    rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Yd, rhoT, sigT, n26_3, cross3, cB, qB]
  · intro i w h1 h2
    rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Yd, rhoT, sigT, n26_3, cross3, cB, qB]
  · intro i
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Yd, rhoT, sigT, n26_3, cross3, cB, qB]
  · intro i
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Yd, rhoT, sigT, n26_3, cross3, cB, qB]

private theorem pivValid_Yd_2 : PivValid Yd cB (rhoT Yd 2) (sigT Yd 2) qB qB := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i w h1 h2
    rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Yd, rhoT, sigT, n26_3, n02_5, cross3, cB, qB]
  · intro i w h1 h2
    rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Yd, rhoT, sigT, n26_3, n02_5, cross3, cB, qB]
  · intro i
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Yd, rhoT, sigT, n26_3, n02_5, cross3, cB, qB]
  · intro i
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Yd, rhoT, sigT, n26_3, n02_5, cross3, cB, qB]

private theorem pivValid_Yd_3 : PivValid Yd cC (rhoT Yd 3) (sigT Yd 3) qC qC := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i w h1 h2
    rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Yd, rhoT, sigT, n26_3, n60_4, cross3, cC, qC]
  · intro i w h1 h2
    rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Yd, rhoT, sigT, n26_3, n60_4, cross3, cC, qC]
  · intro i
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Yd, rhoT, sigT, n26_3, n60_4, cross3, cC, qC]
  · intro i
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Yd, rhoT, sigT, n26_3, n60_4, cross3, cC, qC]

private theorem pivValid_Yd_4 : PivValid Yd cD (rhoT Yd 4) (sigT Yd 4) qD qD := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i w h1 h2
    rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Yd, rhoT, sigT, cD, qD]
  · intro i w h1 h2
    rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Yd, rhoT, sigT, cD, qD]
  · intro i
    rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Yd, rhoT, sigT, cD, qD]
  · intro i
    rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Yd, rhoT, sigT, cD, qD]

/-- A second point `Y1 ≠ Yd` inside the `h* = 7.249e-4` box (`dY3[2] = 1/2000`, `0345` coplanar). -/
noncomputable def Y1 : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
  ![969/1000, 119/125, 1943/2000], ![951/1000, 13/250, 983/1000],
  ![31759/31250, 123067/125000, 54309/1000000], ![0, 0, 1]]

private theorem pivValid_Y1_0 : PivValid Y1 cA (rhoT Y1 0) (sigT Y1 0) qA qA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i w h1 h2
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Y1, rhoT, sigT, cA, qA]
  · intro i w h1 h2
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Y1, rhoT, sigT, cA, qA]
  · intro i
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Y1, rhoT, sigT, cA, qA]
  · intro i
    rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Y1, rhoT, sigT, cA, qA]

private theorem pivValid_Y1_1 : PivValid Y1 cB (rhoT Y1 1) (sigT Y1 1) qB qB := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i w h1 h2
    rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Y1, rhoT, sigT, n26_3, cross3, cB, qB]
  · intro i w h1 h2
    rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Y1, rhoT, sigT, n26_3, cross3, cB, qB]
  · intro i
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Y1, rhoT, sigT, n26_3, cross3, cB, qB]
  · intro i
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Y1, rhoT, sigT, n26_3, cross3, cB, qB]

private theorem pivValid_Y1_2 : PivValid Y1 cB (rhoT Y1 2) (sigT Y1 2) qB qB := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i w h1 h2
    rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Y1, rhoT, sigT, n26_3, n02_5, cross3, cB, qB]
  · intro i w h1 h2
    rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Y1, rhoT, sigT, n26_3, n02_5, cross3, cB, qB]
  · intro i
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Y1, rhoT, sigT, n26_3, n02_5, cross3, cB, qB]
  · intro i
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Y1, rhoT, sigT, n26_3, n02_5, cross3, cB, qB]

private theorem pivValid_Y1_3 : PivValid Y1 cC (rhoT Y1 3) (sigT Y1 3) qC qC := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i w h1 h2
    rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Y1, rhoT, sigT, n26_3, n60_4, cross3, cC, qC]
  · intro i w h1 h2
    rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Y1, rhoT, sigT, n26_3, n60_4, cross3, cC, qC]
  · intro i
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Y1, rhoT, sigT, n26_3, n60_4, cross3, cC, qC]
  · intro i
    rcases zc4 i with rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Y1, rhoT, sigT, n26_3, n60_4, cross3, cC, qC]

private theorem pivValid_Y1_4 : PivValid Y1 cD (rhoT Y1 4) (sigT Y1 4) qD qD := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i w h1 h2
    rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Y1, rhoT, sigT, cD, qD]
  · intro i w h1 h2
    rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 |
        norm_num [Matrix.det_fin_three, Y1, rhoT, sigT, cD, qD]
  · intro i
    rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Y1, rhoT, sigT, cD, qD]
  · intro i
    rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [omega, Matrix.det_fin_three, Y1, rhoT, sigT, cD, qD]

end Sat

end Minimality.CoverOB1.K836Cell
